/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite-dimensional variational principle

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; a nonempty finite index `n`, a Hermitian
  Hamiltonian `H : Matrix (Fin n) (Fin n) ℂ`, and nonzero trial states `ψ` supply the hypotheses.
- **Physical idealizations**: States live in a finite-dimensional complex Euclidean space,
  observables are Hermitian matrices, the energy is the Rayleigh quotient, and a two-state trial
  carries complex normalized coefficients.
- **Validity regime**: Nonempty finite dimension and a Hermitian Hamiltonian; the excited-state
  bound additionally requires orthogonality to every ground-energy basis vector, including all
  degenerate ones, and the perturbation family is affine in its real parameter along a
  differentiable normalized eigenstate path.
- **Failure modes**: A non-Hermitian matrix can still have an all-real spectrum, as the upper
  triangular `![[1, 1], [0, 2]]` does (without an orthonormal eigenbasis): Hermitian is sufficient
  but not necessary for a real spectrum alone, whereas having both a real spectrum and an
  orthonormal eigenbasis is equivalent to being Hermitian. Missing orthogonality to one
  ground-state vector removes the guaranteed Rayleigh lower bound for the excited state, and at
  `ψ = 0` the quotient is undefined.
- **Regime-independent results**: `rayleigh_ge_groundEnergy`, `groundEnergy_attained` and
  `hellmann_feynman` hold for every Hermitian matrix and every admissible path.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Chemlib.QuantumChemistry.VariationalPrinciple

variable {n : ℕ}

/-- Hamiltonian action in the Euclidean norm. -/
def hermOp (H : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  H.toEuclideanLin

/-- Energy expectation divided by the squared state norm. -/
def rayleigh (H : Matrix (Fin n) (Fin n) ℂ) (ψ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (inner ℂ ψ (hermOp H ψ)).re / ‖ψ‖ ^ 2

/-- Least eigenvalue of a Hermitian Hamiltonian. -/
def groundEnergy [Nonempty (Fin n)] (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

private theorem apply_basis {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (i : Fin n) :
    hermOp H (hH.eigenvectorBasis i) = (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  have h := congrFun (hH.mulVec_eigenvectorBasis i) j
  change _ = hH.eigenvalues i • (hH.eigenvectorBasis i) j at h
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  exact h

private theorem ofReal_expectation {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    ((inner ℂ ψ (hermOp H ψ)).re : ℂ) = inner ℂ ψ (hermOp H ψ) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).coe_re_inner_self_apply ψ

private theorem inner_eq_sum_eigenvalues (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ ψ (hermOp H ψ)).re =
      ∑ i, hH.eigenvalues i * ‖inner ℂ (hH.eigenvectorBasis i) ψ‖ ^ 2 := by
  rw [← hH.eigenvectorBasis.sum_inner_mul_inner ψ (hermOp H ψ), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsym : (hermOp H).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  rw [← hsym, apply_basis hH, inner_smul_left, ← inner_conj_symm ψ (hH.eigenvectorBasis i)]
  change ((starRingEnd ℂ) _ * ((starRingEnd ℂ) (hH.eigenvalues i : ℂ) * _)).re = _
  rw [Complex.conj_ofReal, mul_left_comm, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
  simp [Complex.sq_norm]

private theorem variational_lower_bound [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (_hψ : ψ ≠ 0) :
    groundEnergy H hH * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (hermOp H ψ)).re := by
  rw [inner_eq_sum_eigenvalues H hH, ← hH.eigenvectorBasis.sum_sq_norm_inner_right ψ,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le hH.eigenvalues hi) (sq_nonneg _)

theorem rayleigh_ge_groundEnergy [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) : groundEnergy H hH ≤ rayleigh H ψ :=
  (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ))).2 (variational_lower_bound H hH ψ hψ)

theorem localExtremum_is_eigenvector
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0)
    (hextr : IsLocalExtrOn (hermOp H).toContinuousLinearMap.reApplyInnerSelf
      (Metric.sphere 0 ‖ψ‖) ψ) :
    ∃ (lam : ℝ), hermOp H ψ = (lam : ℂ) • ψ := by
  have hsa : IsSelfAdjoint (hermOp H).toContinuousLinearMap :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH)
  exact ⟨_, Module.End.mem_eigenspace_iff.mp (hsa.hasEigenvector_of_isLocalExtrOn hψ hextr).1⟩

private theorem expectation_of_eigen {H : Matrix (Fin n) (Fin n) ℂ}
    {ψ : EuclideanSpace ℂ (Fin n)} {e : ℝ} (he : hermOp H ψ = (e : ℂ) • ψ) :
    (inner ℂ ψ (hermOp H ψ)).re = e * ‖ψ‖ ^ 2 := by
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((e : ℂ) * (‖ψ‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem variational_eq_iff [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    ((inner ℂ ψ (hermOp H ψ)).re = groundEnergy H hH * ‖ψ‖ ^ 2) ↔
      hermOp H ψ = (groundEnergy H hH : ℂ) • ψ := by
  refine ⟨fun h => ?_, expectation_of_eigen⟩
  have hmin : IsMinOn (hermOp H).toContinuousLinearMap.reApplyInnerSelf
      (Metric.sphere 0 ‖ψ‖) ψ := by
    apply isMinOn_iff.mpr
    intro x hx
    have hnx : ‖x‖ = ‖ψ‖ := by simpa using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnx.trans_ne (norm_ne_zero_iff.mpr hψ))
    have hsym : (hermOp H).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    change (inner ℂ (hermOp H ψ) ψ).re ≤ (inner ℂ (hermOp H x) x).re
    rw [hsym, hsym, h, ← hnx]
    exact variational_lower_bound H hH x hx0
  obtain ⟨e, he⟩ := localExtremum_is_eigenvector H hH ψ hψ (Or.inl hmin.isLocalMinOn)
  have hval := (expectation_of_eigen he).symm.trans h
  rwa [mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)) hval] at he

theorem rayleigh_eq_groundEnergy_iff [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    rayleigh H ψ = groundEnergy H hH ↔ hermOp H ψ = (groundEnergy H hH : ℂ) • ψ := by
  rw [rayleigh, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)), variational_eq_iff H hH ψ hψ]

theorem groundEnergy_attained [Nonempty (Fin n)]
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 ∧ rayleigh H ψ = groundEnergy H hH := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  have hn := hH.eigenvectorBasis.orthonormal.1 i
  refine ⟨_, hn, (rayleigh_eq_groundEnergy_iff H hH _ (norm_ne_zero_iff.mp
      (hn.trans_ne one_ne_zero))).2 ?_⟩
  simpa only [groundEnergy, hi] using apply_basis hH i

theorem stationaryPoint_is_eigenvector
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0)
    (hstat : ∀ v : EuclideanSpace ℂ (Fin n), inner ℂ v ψ = 0 →
      2 * (inner ℂ v (hermOp H ψ)).re = 0) :
    ∃ (lam : ℝ), hermOp H ψ = (lam : ℂ) • ψ := by
  let e := rayleigh H ψ
  -- The residual belongs to the tangent space, so stationarity tests its own squared norm.
  let v := hermOp H ψ - (e : ℂ) • ψ
  have he : e * ‖ψ‖ ^ 2 = (inner ℂ ψ (hermOp H ψ)).re :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))
  have hv : inner ℂ v ψ = 0 := by
    apply inner_eq_zero_symm.mpr
    rw [show v = _ from rfl, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change _ - (e : ℂ) * (‖ψ‖ : ℂ) ^ 2 = 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, he, ofReal_expectation hH, sub_self]
  have hs := hstat v hv
  have hvnorm : ‖v‖ ^ 2 = 0 := by
    rw [@norm_sq_eq_re_inner ℂ]
    have hi : inner ℂ v v = inner ℂ v (hermOp H ψ) := by
      nth_rw 2 [show v = _ from rfl]
      rw [inner_sub_right, inner_smul_right, hv, mul_zero, sub_zero]
    rw [hi]
    change (inner ℂ v (hermOp H ψ)).re = 0
    linarith
  exact ⟨e, sub_eq_zero.mp (show v = 0 from norm_eq_zero.mp (by simpa using hvnorm))⟩

theorem excited_state_bound [Nonempty (Fin n)] (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) (μ : ℝ)
    (horth : ∀ i, hH.eigenvalues i = groundEnergy H hH →
      inner ℂ ψ (hH.eigenvectorBasis i) = 0)
    (hμ : ∀ i, hH.eigenvalues i = groundEnergy H hH ∨ μ ≤ hH.eigenvalues i) :
    μ ≤ (inner ℂ ψ (hermOp H ψ)).re / ‖ψ‖ ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ))).2
  rw [inner_eq_sum_eigenvalues H hH, ← hH.eigenvectorBasis.sum_sq_norm_inner_right ψ,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hμ i with hi | hi
  · simp [inner_eq_zero_symm.mp (horth i hi)]
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

/-- Energy in a two-state trial basis with complex amplitudes. -/
def linVar2 (a c : ℝ) (b : ℂ) (s t : ℂ) : ℝ :=
  a * ‖s‖ ^ 2 + 2 * (starRingEnd ℂ s * b * t).re + c * ‖t‖ ^ 2

/-- Smaller root of the two-state secular equation. -/
def secRootMinus (a c : ℝ) (b : ℂ) : ℝ :=
  (a + c) / 2 - Real.sqrt (((a - c) / 2) ^ 2 + ‖b‖ ^ 2)

private theorem norm_sq_linear_combination (k : ℝ) (b s t : ℂ) :
    ‖(k : ℂ) * s + b * t‖ ^ 2 =
      k ^ 2 * ‖s‖ ^ 2 + 2 * k * (starRingEnd ℂ s * b * t).re + ‖b‖ ^ 2 * ‖t‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem secular_two (a c : ℝ) (b : ℂ) :
    0 ≤ ((a - c) / 2) ^ 2 + ‖b‖ ^ 2 ∧
      (∃ s t : ℂ, ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1 ∧ linVar2 a c b s t = secRootMinus a c b ∧
        ∀ s' t' : ℂ, ‖s'‖ ^ 2 + ‖t'‖ ^ 2 = 1 → secRootMinus a c b ≤ linVar2 a c b s' t') := by
  have hD : 0 ≤ ((a - c) / 2) ^ 2 + ‖b‖ ^ 2 := by positivity
  refine ⟨hD, ?_⟩
  let r := secRootMinus a c b
  let k := a - r
  have hs := Real.sq_sqrt hD
  have hmag : |(a - c) / 2| ≤ Real.sqrt (((a - c) / 2) ^ 2 + ‖b‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hk : 0 ≤ k := by
    dsimp [k, r, secRootMinus]
    linarith [neg_le_abs ((a - c) / 2)]
  have hc : r ≤ c := by
    dsimp [r, secRootMinus]
    linarith [le_abs_self ((a - c) / 2)]
  have hprod : k * (c - r) = ‖b‖ ^ 2 := by
    dsimp [k, r, secRootMinus]
    nlinarith only [hs]
  rcases hk.eq_or_lt with hk0 | hkpos
  · have hb : b = 0 := by
      rw [← hk0, zero_mul] at hprod
      simpa using hprod.symm
    have ha : a = r := sub_eq_zero.mp hk0.symm
    refine ⟨1, 0, by simp, by simpa [linVar2] using ha, ?_⟩
    intro s t hunit
    change r ≤ linVar2 a c b s t
    simp only [linVar2, hb, mul_zero, zero_mul, Complex.zero_re, add_zero]
    calc
      r = r * (‖s‖ ^ 2 + ‖t‖ ^ 2) := by rw [hunit, mul_one]
      _ ≤ a * ‖s‖ ^ 2 + c * ‖t‖ ^ 2 := by
        rw [mul_add, ha]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  · -- Completing the square gives a bound and identifies the null direction (-b, k).
    have hgap (s t : ℂ) (hunit : ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1) :
        k * (linVar2 a c b s t - r) = ‖(k : ℂ) * s + b * t‖ ^ 2 := by
      rw [norm_sq_linear_combination, ← hprod, linVar2]
      nth_rw 1 [← mul_one r, ← hunit]
      dsimp [k]
      ring
    let d := Real.sqrt (‖b‖ ^ 2 + k ^ 2)
    have hd : 0 < d :=
        Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hkpos))
    have hd2 : d ^ 2 = ‖b‖ ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
    let s : ℂ := -b / (d : ℂ)
    let t : ℂ := (k : ℂ) / (d : ℂ)
    have hunit : ‖s‖ ^ 2 + ‖t‖ ^ 2 = 1 := by
      simp only [s, t, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd, abs_of_pos hkpos, div_pow, ← add_div, ← hd2]
      exact div_self (pow_ne_zero _ hd.ne')
    refine ⟨s, t, hunit, ?_, ?_⟩
    · have he := hgap s t hunit
      have hzero : (k : ℂ) * s + b * t = 0 := by dsimp [s, t]; ring
      rw [hzero, norm_zero, zero_pow (by decide)] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hkpos.ne')
    · intro s' t' hunit'
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
        ((hgap s' t' hunit').symm ▸ sq_nonneg _) hkpos)

private theorem affine_action (H0 V : Matrix (Fin n) (Fin n) ℂ) (x : ℝ)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    hermOp (H0 + (x : ℂ) • V) ψ = hermOp H0 ψ + x • hermOp V ψ := by
  simp only [hermOp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem hellmann_feynman (H0 V : Matrix (Fin n) (Fin n) ℂ) (hH0 : H0.IsHermitian)
    (hV : V.IsHermitian) (γ γ' : ℝ → EuclideanSpace ℂ (Fin n)) (E : ℝ → ℝ)
    (hγ : ∀ lam : ℝ, HasDerivAt γ (γ' lam) lam)
    (hnorm : ∀ lam : ℝ, inner ℂ (γ lam) (γ lam) = 1)
    (heig : ∀ lam : ℝ, hermOp (H0 + (lam : ℂ) • V) (γ lam) = (E lam : ℂ) • γ lam) :
    ∀ lam : ℝ, HasDerivAt E ((inner ℂ (γ lam) (hermOp V (γ lam))).re) lam := by
  intro lam
  let A (x : ℝ) := hermOp (H0 + (x : ℂ) • V)
  -- Differentiate the complex normalization before cancelling the two path terms.
  have hnorm' : inner ℂ (γ lam) (γ' lam) + inner ℂ (γ' lam) (γ lam) = 0 := by
    have h := (hγ lam).inner ℂ (hγ lam)
    rw [show (fun x => inner ℂ (γ x) (γ x)) = fun _ => 1 from funext hnorm] at h
    exact h.unique (hasDerivAt_const _ _)
  have hfixed (M : Matrix (Fin n) (Fin n) ℂ) :
      HasDerivAt (fun x => hermOp M (γ x)) (hermOp M (γ' lam)) lam :=
    ((hermOp M).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt lam (hγ lam)
  have hpath : HasDerivAt (fun x => A x (γ x))
      (A lam (γ' lam) + hermOp V (γ lam)) lam := by
    have h := HasDerivAt.add (hfixed H0) ((hasDerivAt_id lam).smul (hfixed V))
    simpa only [A, affine_action, id_eq, one_smul, Pi.smul_apply, add_assoc] using! h
  have hvalue (x : ℝ) : inner ℂ (γ x) (A x (γ x)) = (E x : ℂ) := by
    rw [show A x (γ x) = _ from heig x, inner_smul_right, hnorm, mul_one]
  have hself : (A lam).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (hH0.add (hV.smul (show IsSelfAdjoint (lam : ℂ) by simp [IsSelfAdjoint])))
  have h := (hγ lam).inner ℂ hpath
  rw [show (fun x => inner ℂ (γ x) (A x (γ x))) = fun x => (E x : ℂ) from funext hvalue,
    inner_add_right, ← hself, show A lam (γ lam) = _ from heig lam,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have hcancel (v : ℂ) :
      (E lam : ℂ) * inner ℂ (γ lam) (γ' lam) + v +
        (E lam : ℂ) * inner ℂ (γ' lam) (γ lam) = v := by
    calc
      _ = (E lam : ℂ) * (inner ℂ (γ lam) (γ' lam) + inner ℂ (γ' lam) (γ lam)) + v := by ring
      _ = v := by rw [hnorm', mul_zero, zero_add]
  rw [hcancel] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt lam h

end Chemlib.QuantumChemistry.VariationalPrinciple

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.VariationalPrinciple

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem

variable {Q V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [QuantumHamiltonianSystem Q V] (q : Q) (x y : (op q).domain)

/-- Trial energy above the specified lower bound. -/
def trialExcess : Quantity Energy :=
  ⟨QuantumHamiltonianSystem.rayleigh q x - QuantumHamiltonianSystem.energyLowerBound q⟩

/-- Nonzero trial vectors give nonnegative excess in every coherent system. -/
@[chemlib_simp] theorem trialExcess_nonneg (hx : x.val ≠ 0) (u : UnitScale) :
    toUnits u (0 : Quantity Energy) ≤ toUnits u (trialExcess q x) :=
  toUnits_le_toUnits u (sub_nonneg.mpr (rayleigh_lower_bound q x hx) :
    0 ≤ QuantumHamiltonianSystem.rayleigh q x - QuantumHamiltonianSystem.energyLowerBound q)

/-- Trial energy differences cancel the common lower bound. -/
@[chemlib_simp] theorem trialExcess_sub :
    trialExcess q y - trialExcess q x = (transitionEnergy q x y : Quantity Energy) := by
  unfold trialExcess transitionEnergy
  chemlib_units

end Chemlib.QuantumChemistry.VariationalPrinciple
