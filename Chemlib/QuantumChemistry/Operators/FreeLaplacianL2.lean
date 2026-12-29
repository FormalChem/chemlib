/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.SelfAdjoint
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The free Laplacian on Euclidean space

The Fourier convention uses cycles per unit length. Thus the kinetic energy in units
with ℏ²/(2m) = 1 has symbol 4π²‖ξ‖². Its maximal multiplier domain is precisely H².

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped InnerProductSpace Topology ContDiff Real

/-- Euclidean configuration space, also identified with frequency space. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Complex square-integrable wave functions with Lebesgue measure. -/
abbrev L2Space (d : ℕ) := Lp (α := E d) ℂ 2 volume

variable {d : ℕ}

/-- Kinetic energy at frequency ξ. -/
def freeSymbol (ξ : E d) : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2

/-- Fourier transform of the formal negative Laplacian. -/
def freeWeighted (ψ : L2Space d) (ξ : E d) : ℂ := freeSymbol ξ * 𝓕 ψ ξ

/-- The weighted transform respects addition almost everywhere. -/
theorem freeWeighted_add (u v : L2Space d) :
    freeWeighted (u + v) =ᵐ[volume] freeWeighted u + freeWeighted v := by
  filter_upwards [Lp.coeFn_add (𝓕 u) (𝓕 v)] with ξ h
  unfold freeWeighted
  have ha : 𝓕 (u + v) = 𝓕 u + 𝓕 v := (Lp.fourierTransformₗᵢ (E d) ℂ).map_add u v
  rw [ha, h, Pi.add_apply, mul_add]
  rfl

/-- The weighted transform respects scalar multiplication almost everywhere. -/
theorem freeWeighted_smul (c : ℂ) (u : L2Space d) :
    freeWeighted (c • u) =ᵐ[volume] c • freeWeighted u := by
  filter_upwards [Lp.coeFn_smul c (𝓕 u)] with ξ h
  simp [freeWeighted, fourier_smul, h, mul_left_comm]

/-- Maximal L² domain of the free kinetic energy. -/
def freeLaplacianDom (d : ℕ) : Submodule ℂ (L2Space d) where
  carrier := {u | MemLp (freeWeighted u) 2 volume}
  zero_mem' := by
    change MemLp (freeWeighted (0 : L2Space d)) 2 volume
    have h := freeWeighted_smul 0 (0 : L2Space d)
    simp only [zero_smul] at h
    exact MemLp.zero.ae_eq h.symm
  add_mem' := fun {u v} hu hv =>
    (MemLp.add hu hv).ae_eq (freeWeighted_add u v).symm
  smul_mem' := fun c u hu =>
    (MemLp.const_smul hu c).ae_eq (freeWeighted_smul c u).symm

/-- The maximal domain condition in terms of the Fourier transform. -/
theorem mem_freeLaplacianDom (u : L2Space d) :
    u ∈ freeLaplacianDom d ↔ MemLp (freeWeighted u) 2 volume := Iff.rfl

/-- Removing the Fourier normalization gives the homogeneous second-order weight. -/
theorem freeLaplacian_memLp_norm_sq (u : freeLaplacianDom d) :
    MemLp (fun ξ => (↑(‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 u.val ξ) 2 volume := by
  have h := ((mem_freeLaplacianDom _).mp u.property).const_mul
    (↑(4 * π ^ 2 : ℝ) : ℂ)⁻¹
  refine h.ae_eq (Eventually.of_forall fun ξ => ?_)
  have hn : (↑(4 * π ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 4 * π ^ 2 ≠ 0)
  rw [freeWeighted, freeSymbol, Complex.ofReal_mul (4 * π ^ 2) _,
    mul_assoc (↑(4 * π ^ 2 : ℝ) : ℂ), inv_mul_cancel_left₀ hn]

private theorem bessel_mem (u : L2Space d) :
    u ∈ freeLaplacianDom d ↔
      MemLp (fun ξ => (↑(1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 u ξ) 2 volume := by
  constructor
  · intro h
    refine ((Lp.memLp (𝓕 u)).add (freeLaplacian_memLp_norm_sq ⟨u, h⟩)).ae_eq
      (Eventually.of_forall fun ξ => ?_)
    simp [add_mul]
  · intro h
    refine ((h.sub (Lp.memLp (𝓕 u))).const_mul (↑(4 * π ^ 2 : ℝ) : ℂ)).ae_eq
      (Eventually.of_forall fun ξ => ?_)
    simp [freeWeighted, freeSymbol, add_mul, mul_assoc]

private theorem weighted_distribution (u : L2Space d) (w : E d → ℂ)
    (hw : w.HasTemperateGrowth) :
    (∃ v : L2Space d, smulLeftCLM ℂ w (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) ↔
      MemLp (fun ξ => w ξ * u ξ) 2 volume := by
  constructor
  · rintro ⟨v, hv⟩
    apply (Lp.memLp v).ae_eq
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp v).locallyIntegrable (by norm_num))
      (LocallyIntegrable.continuous_mul hw.1.continuous
        ((Lp.memLp u).locallyIntegrable (by norm_num)))
    intro g hg hc
    have hs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    have he := congrArg (fun T : TemperedDistribution (E d) ℂ => T (hs.toSchwartzMap hd)) hv
    simpa [Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply hw,
      Complex.real_smul, mul_assoc, mul_left_comm] using he.symm
  · intro h
    refine ⟨h.toLp _, ?_⟩
    ext1 g
    simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.smulLeftCLM_apply hw]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with ξ hξ
    simp [hξ, mul_assoc, mul_left_comm]

/-- The maximal kinetic energy domain agrees with Mathlib's inhomogeneous H². -/
theorem freeLaplacianDom_iff_memSobolev (u : L2Space d) :
    u ∈ freeLaplacianDom d ↔ MemSobolev 2 2 (Lp.toTemperedDistribution u) := by
  rw [bessel_mem, memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq]
  simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  exact (weighted_distribution (𝓕 u)
    (fun ξ => ↑(1 + ‖ξ‖ ^ 2 : ℝ)) (by
      simpa using (show (fun ξ : E d => (↑((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth
        from by fun_prop))).symm


private theorem cutoff_tendsto (u : L2Space d) (v : ℕ → L2Space d)
    (hv : ∀ n, ⇑(v n) =ᵐ[volume] {ξ : E d | ‖ξ‖ ≤ n}.indicator u) :
    Tendsto v atTop (𝓝 u) := by
  let F (n : ℕ) (ξ : E d) := ‖(v n - u) ξ‖ ^ 2
  have he (n : ℕ) : ∀ᵐ ξ ∂volume, F n ξ = if ‖ξ‖ ≤ n then 0 else ‖u ξ‖ ^ 2 := by
    filter_upwards [hv n, Lp.coeFn_sub (v n) u] with ξ h hs
    unfold F
    rw [hs, Pi.sub_apply, h]
    by_cases hξ : ‖ξ‖ ≤ n <;> simp [Set.indicator, hξ]
  have ht : Tendsto (fun n => ∫ ξ, F n ξ) atTop (𝓝 (∫ _ : E d, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ => ‖u ξ‖ ^ 2)
    · exact fun n => ((Lp.memLp (v n - u)).integrable_norm_pow (by norm_num)).aestronglyMeasurable
    · exact (Lp.memLp u).integrable_norm_pow (by norm_num)
    · intro n
      filter_upwards [he n] with ξ h
      rw [h]
      split <;> simp
    · filter_upwards [ae_all_iff.mpr he] with ξ h
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ξ‖)]
        with n hn
      rw [h n, ite_eq_left hn]
  have hi (n : ℕ) : (∫ ξ, F n ξ) = ‖v n - u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [F, real_inner_self_eq_norm_sq]
  simp only [hi, integral_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using ht.sqrt


/-- Inverse transforms of frequency cutoffs approximate every L² state. -/
theorem freeLaplacianDom_dense (d : ℕ) :
    Dense (freeLaplacianDom d : Set (L2Space d)) := by
  intro u
  let s (n : ℕ) := {ξ : E d | ‖ξ‖ ≤ n}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le measurable_norm measurable_const
  have hm (n : ℕ) := (Lp.memLp (𝓕 u)).indicator (hs n).nullMeasurableSet
  let v (n : ℕ) := (hm n).toLp _
  have hv (n : ℕ) : ⇑(v n) =ᵐ[volume] (s n).indicator (𝓕 u : L2Space d) := (hm n).coeFn_toLp
  have ht := (Lp.fourierTransformₗᵢ (E d) ℂ).symm.continuous.continuousAt.tendsto.comp
    (cutoff_tendsto (𝓕 u) v hv)
  change Tendsto (fun n => 𝓕⁻ (v n)) atTop (𝓝 (𝓕⁻ (𝓕 u))) at ht
  rw [fourierInv_fourier_eq] at ht
  apply mem_closure_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  rw [SetLike.mem_coe, mem_freeLaplacianDom]
  unfold freeWeighted
  rw [fourier_fourierInv_eq]
  apply ((Lp.memLp (v n)).norm.const_mul (4 * π ^ 2 * (n : ℝ) ^ 2)).mono'
  · exact (show Continuous (fun ξ : E d => (freeSymbol ξ : ℂ)) by
      unfold freeSymbol
      fun_prop).aestronglyMeasurable.mul (Lp.memLp (v n)).aestronglyMeasurable
  filter_upwards [hv n] with ξ h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, freeSymbol,
    abs_of_nonneg (by positivity)]
  by_cases hx : ξ ∈ s n
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity))
      (norm_nonneg _)
  · simp [h, Set.indicator_of_notMem hx]

/-- Negative Laplacian as an inverse Fourier transform on the maximal domain. -/
def freeLaplacianAction (d : ℕ) : freeLaplacianDom d →ₗ[ℂ] L2Space d where
  toFun u := (Lp.fourierTransformₗᵢ (E d) ℂ).symm
    (((mem_freeLaplacianDom _).mp u.property).toLp _)
  map_add' u v := by
    rw [← (Lp.fourierTransformₗᵢ (E d) ℂ).symm.map_add]
    congr 1
    exact Lp.ext ((((mem_freeLaplacianDom _).mp (u + v).property).coeFn_toLp.trans
      (freeWeighted_add u.val v.val)).trans ((Lp.coeFn_add _ _).trans
        ((((mem_freeLaplacianDom _).mp u.property).coeFn_toLp).add
          ((mem_freeLaplacianDom _).mp v.property).coeFn_toLp)).symm)
  map_smul' c u := by
    change _ = c • _
    rw [← (Lp.fourierTransformₗᵢ (E d) ℂ).symm.map_smul]
    congr 1
    apply Lp.ext
    refine (((mem_freeLaplacianDom _).mp (c • u).property).coeFn_toLp.trans
      (freeWeighted_smul c u.val)).trans ((Lp.coeFn_smul _ _).trans ?_).symm
    filter_upwards [((mem_freeLaplacianDom _).mp u.property).coeFn_toLp] with ξ h
    rw [Pi.smul_apply, Pi.smul_apply, h]

/-- Fourier representation of the action, independent of the chosen representatives. -/
theorem freeLaplacianAction_fourier (u : freeLaplacianDom d) :
    (fun ξ => 𝓕 (freeLaplacianAction d u) ξ) =ᵐ[volume] freeWeighted u.val := by
  change (fun ξ => 𝓕 (𝓕⁻ (((mem_freeLaplacianDom _).mp u.property).toLp _)) ξ) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  exact ((mem_freeLaplacianDom _).mp u.property).coeFn_toLp

/-- The real Fourier symbol can be moved between the two slots of the inner product. -/
theorem freeLaplacianL2_symmetric (u v : freeLaplacianDom d) :
    ⟪freeLaplacianAction d u, v.val⟫_ℂ = ⟪u.val, freeLaplacianAction d v⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq u.val, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [freeLaplacianAction_fourier u, freeLaplacianAction_fourier v] with ξ hu hv
  rw [hu, hv]
  change ⟪(freeSymbol ξ : ℂ) • 𝓕 u.val ξ, 𝓕 v.val ξ⟫_ℂ =
    ⟪𝓕 u.val ξ, (freeSymbol ξ : ℂ) • 𝓕 v.val ξ⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Self-adjoint realization of −Δ on H², packaged with its dense symmetric domain. -/
def freeLaplacianL2 (d : ℕ) : DenselyDefinedSymmetricOp (L2Space d) where
  domain := freeLaplacianDom d
  dense := freeLaplacianDom_dense d
  op := freeLaplacianAction d
  symmetric := freeLaplacianL2_symmetric


/-- Plancherel identity for the L² norm of the kinetic energy operator. -/
theorem freeLaplacianL2_norm (u : freeLaplacianDom d) :
    ‖(freeLaplacianL2 d).op u‖ = (eLpNorm (freeWeighted u.val) 2 volume).toReal := by
  change ‖freeLaplacianAction d u‖ = _
  rw [← Lp.norm_fourier_eq, Lp.norm_def, eLpNorm_congr_ae (freeLaplacianAction_fourier u)]

/-- Kinetic energy has real, nonnegative expectation on its entire domain. -/
theorem freeLaplacianL2_nonneg (u : freeLaplacianDom d) :
    0 ≤ (⟪u.val, (freeLaplacianL2 d).op u⟫_ℂ).re ∧
      (⟪u.val, (freeLaplacianL2 d).op u⟫_ℂ).im = 0 := by
  refine ⟨?_, (freeLaplacianL2 d).expectation_real u⟩
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  change 0 ≤ RCLike.re (K := ℂ) _
  rw [← integral_re (L2.integrable_inner _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [freeLaplacianAction_fourier u] with ξ h
  change 0 ≤ (⟪𝓕 u.val ξ, 𝓕 (freeLaplacianAction d u) ξ⟫_ℂ).re
  rw [h]
  change 0 ≤ (⟪𝓕 u.val ξ, (freeSymbol ξ : ℂ) • 𝓕 u.val ξ⟫_ℂ).re
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((freeSymbol ξ : ℂ) * (↑‖𝓕 u.val ξ‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold freeSymbol
  positivity

private theorem shift_solution (z : ℂ) (a : ℝ) (ha : 0 < a)
    (hz : ∀ ξ : E d, a ≤ ‖(freeSymbol ξ : ℂ) - z‖) (y : L2Space d) :
    ∃ x : freeLaplacianDom d, (freeLaplacianL2 d).shift z x = y ∧
      ‖x.val‖ ≤ a⁻¹ * ‖y‖ := by
  let b (ξ : E d) := ((freeSymbol ξ : ℂ) - z)⁻¹
  have hn (ξ : E d) : (freeSymbol ξ : ℂ) - z ≠ 0 := norm_pos_iff.mp (ha.trans_le (hz ξ))
  have hb : Continuous b := by
    unfold b
    exact Continuous.inv₀ (by unfold freeSymbol; fun_prop) hn
  have hbound (ξ : E d) : ‖b ξ * 𝓕 y ξ‖ ≤ a⁻¹ * ‖𝓕 y ξ‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold b
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le ha (hz ξ)
  have hm : MemLp (fun ξ => b ξ * 𝓕 y ξ) 2 volume :=
    ((Lp.memLp (𝓕 y)).norm.const_mul a⁻¹).mono'
      (hb.aestronglyMeasurable.mul (Lp.memLp (𝓕 y)).aestronglyMeasurable)
      (Eventually.of_forall hbound)
  let x : L2Space d := 𝓕⁻ (hm.toLp _)
  have hx : (fun ξ => 𝓕 x ξ) =ᵐ[volume] fun ξ => b ξ * 𝓕 y ξ := by
    unfold x
    rw [fourier_fourierInv_eq]
    exact hm.coeFn_toLp
  have he : freeWeighted x =ᵐ[volume] (fun ξ => 𝓕 y ξ + z * 𝓕 x ξ) := by
    filter_upwards [hx] with ξ h
    have hmul : ((freeSymbol ξ : ℂ) - z) * 𝓕 x ξ = 𝓕 y ξ := by
      rw [h]
      exact mul_inv_cancel_left₀ (hn ξ) _
    rw [sub_mul] at hmul
    exact sub_eq_iff_eq_add.mp hmul
  have hd : x ∈ freeLaplacianDom d :=
    ((Lp.memLp (𝓕 y)).add ((Lp.memLp (𝓕 x)).const_mul z)).ae_eq he.symm
  refine ⟨⟨x, hd⟩, ?_, ?_⟩
  · let F := Lp.fourierTransformₗᵢ (E d) ℂ
    apply F.injective
    change F (freeLaplacianAction d ⟨x, hd⟩ - z • x) = F y
    rw [map_sub, map_smul, sub_eq_iff_eq_add]
    apply Lp.ext
    refine ((freeLaplacianAction_fourier ⟨x, hd⟩).trans he).trans
      ((Lp.coeFn_add (F y) (z • F x)).trans ?_).symm
    filter_upwards [Lp.coeFn_smul z (F x)] with ξ h
    rw [Pi.add_apply, h]
    rfl
  · change ‖x‖ ≤ _
    rw [← Lp.norm_fourier_eq x, ← Lp.norm_fourier_eq y]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hx] with ξ h
    rw [h]
    exact hbound ξ


private theorem imaginary_surjective (d : ℕ) (z : ℂ) (hz : |z.im| = 1) :
    Function.Surjective ((freeLaplacianL2 d).shift z) := by
  intro y
  have hb (ξ : E d) : 1 ≤ ‖(freeSymbol ξ : ℂ) - z‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simp [hz]
  obtain ⟨x, hx, _⟩ := shift_solution z 1 one_pos hb y
  exact ⟨x, hx⟩

/-- The free Laplacian is self-adjoint, by surjectivity at both imaginary shifts. -/
theorem freeLaplacianL2_selfAdjoint (d : ℕ) : (freeLaplacianL2 d).IsSelfAdjointOp := by
  apply ((freeLaplacianL2 d).isSelfAdjointOp_iff_surjective_shifts one_ne_zero).mpr
  exact ⟨imaginary_surjective d _ (by simp), imaginary_surjective d _ (by simp)⟩

/-- For positive λ, −Δ + λ is bijective and its inverse on L² has norm at most 1/λ. -/
theorem freeLaplacianL2_resolvent_bound (d : ℕ) {lam : ℝ} (hl : 0 < lam) :
    Function.Bijective ((freeLaplacianL2 d).shift (-(lam : ℂ))) ∧
      ∃ R : L2Space d →L[ℂ] L2Space d, ‖R‖ ≤ 1 / lam ∧
        ∀ x : freeLaplacianDom d, R ((freeLaplacianL2 d).op x + (lam : ℂ) • x.val) = x.val := by
  let A := freeLaplacianL2 d
  have h0 : A.LowerBound 0 := by
    intro x
    rw [zero_mul]
    exact (freeLaplacianL2_nonneg x).1
  have hj : Function.Bijective (A.shift (-(lam : ℂ))) := by
    simpa using DenselyDefinedSymmetricOp.real_shift_bijective
      (freeLaplacianL2_selfAdjoint d) h0 hl
  let e := LinearEquiv.ofBijective _ hj
  let k := A.domain.subtype.comp e.symm.toLinearMap
  have hb (ξ : E d) : lam ≤ ‖(freeSymbol ξ : ℂ) - -(lam : ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [sub_neg_eq_add, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    exact le_add_of_nonneg_left (by unfold freeSymbol; positivity)
  have hk (y : L2Space d) : ‖k y‖ ≤ lam⁻¹ * ‖y‖ := by
    obtain ⟨x, hx, h⟩ := shift_solution (-(lam : ℂ)) lam hl hb y
    change ‖(e.symm y).val‖ ≤ _
    have he : e x = y := hx
    rw [e.symm_apply_eq.mpr he.symm]
    exact h
  refine ⟨hj, k.mkContinuous _ hk, ?_, ?_⟩
  · rw [one_div]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  · intro x
    have he : (freeLaplacianL2 d).op x + (lam : ℂ) • x.val = e x := by
      change A.op x + (lam : ℂ) • x.val = A.op x - (-(lam : ℂ)) • x.val
      rw [neg_smul, sub_neg_eq_add]
    rw [he]
    exact congrArg Subtype.val (e.symm_apply_apply x)

/-- Free particle in units with kinetic coefficient ℏ²/(2m) fixed to one. -/
structure FreeParticleModel (d : ℕ) where
  /-- Positive particle mass in the chosen units. -/
  mass : ℝ
  /-- The particle has strictly positive mass. -/
  mass_pos : 0 < mass
  /-- Normalization of the kinetic coefficient in units with ℏ = 1. -/
  normalized : 2 * mass = 1

/-- The normalized free Hamiltonian has lower energy bound zero. -/
instance (d : ℕ) : QuantumHamiltonianSystem (FreeParticleModel d) (L2Space d) where
  op _ := freeLaplacianL2 d
  energyLowerBound _ := 0
  lowerBound _ x := by
    rw [zero_mul, (freeLaplacianL2 d).symmetric]
    exact (freeLaplacianL2_nonneg x).1

/-- Every nonzero free trial state has nonnegative Rayleigh quotient. -/
theorem FreeParticleModel.rayleigh_nonneg (q : FreeParticleModel d) (x : freeLaplacianDom d)
    (hx : x.val ≠ 0) : 0 ≤ QuantumHamiltonianSystem.rayleigh q x :=
  QuantumHamiltonianSystem.rayleigh_lower_bound q x hx

open Chemlib.Foundations.Units

/-- The trial bound survives conversion from normalized to physical energy. -/
theorem FreeParticleModel.scaled_bound (q : FreeParticleModel d)
    (x : freeLaplacianDom d) (hx : x.val ≠ 0) (e : Quantity Energy) (he : 0 ≤ e.value) :
    (0 : ℝ) • e ≤ QuantumHamiltonianSystem.rayleigh q x • e :=
  mul_le_mul_of_nonneg_right (q.rayleigh_nonneg x hx) he

end Chemlib.QuantumChemistry.Operators
