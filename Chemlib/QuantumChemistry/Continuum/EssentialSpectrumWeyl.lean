/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.Unbounded
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Essential spectrum by singular sequences

## Physical Scope

This module gives a sequence-level interface for spectral points of a closed operator.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open Filter Set
open Chemlib.QuantumChemistry.Operators
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A resolvent value has a bounded inverse on the whole Hilbert space. -/
def IsResolventValue (T : H →ₗ.[ℂ] H) (z : ℂ) : Prop :=
  ∃ R : H →L[ℂ] H, ∃ hdom : ∀ x : H, R x ∈ T.domain,
    (∀ x : H, T ⟨R x, hdom x⟩ - z • R x = x) ∧
      (∀ u : T.domain, R (T u - z • (u : H)) = u)

/-- The operator spectrum, defined by failure of the resolvent equations. -/
def operatorSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ¬ IsResolventValue T z}

/-- The point spectrum of a partially defined operator. -/
def pointSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ u : T.domain, (u : H) ≠ 0 ∧ T u = z • (u : H)}

/-- A singular sequence is normalized, weakly null, and asymptotically an eigenvector. -/
def IsSingularWeylSeq (T : H →ₗ.[ℂ] H) (z : ℂ) (u : ℕ → T.domain) : Prop :=
  (∀ n, ‖(u n : H)‖ = 1) ∧
    (∀ v : H, Tendsto (fun n => ⟪v, (u n : H)⟫_ℂ) atTop (𝓝 0)) ∧
      Tendsto (fun n => ‖T (u n) - z • (u n : H)‖) atTop (𝓝 0)

/-- The essential spectrum is the set detected by singular sequences. -/
def essentialSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ u, IsSingularWeylSeq T z u}

/-- Weak convergence to zero is carried to norm convergence by a compact-type map. -/
def IsWeaklyCompactOp (K : H →L[ℂ] H) : Prop :=
  ∀ u : ℕ → H, (∀ v : H, Tendsto (fun n => ⟪v, u n⟫_ℂ) atTop (𝓝 0)) →
    Tendsto (fun n => ‖K (u n)‖) atTop (𝓝 0)

/-- Add a bounded operator without changing a partial operator domain. -/
abbrev addBounded (T : H →ₗ.[ℂ] H) (K : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  { domain := T.domain
    toFun := T.toFun + (K.comp T.domain.subtypeL).toLinearMap }

theorem addBounded_apply (T : H →ₗ.[ℂ] H) (K : H →L[ℂ] H) (u : T.domain) :
    addBounded T K u = T u + K (u : H) := by
  rfl

theorem addBounded_apply_cast (T : H →ₗ.[ℂ] H) (K : H →L[ℂ] H)
    (u : (addBounded T K).domain) :
    addBounded T K u = T (⟨(u : H), u.property⟩ : T.domain) + K (u : H) := by
  rfl

/-- The resolvent excludes every singular Weyl sequence. -/
theorem mem_operatorSpectrum_of_mem_essentialSpectrum
    {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ essentialSpectrum T) :
    z ∈ operatorSpectrum T := by
  rcases hz with ⟨u, hu⟩
  rcases hu with ⟨hnorm, _, hres⟩
  intro hresolvent
  rcases hresolvent with ⟨R, hRdom, hRright, hRleft⟩
  let r : ℕ → H := fun n => T (u n) - z • (u n : H)
  have hzero : Tendsto (fun n => ‖R (r n)‖) atTop (𝓝 0) := by
    have harg : Tendsto r atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hres
    have hmap : Tendsto (fun n => R (r n)) atTop (𝓝 (R 0)) := by
      exact (R.continuous.tendsto (0 : H)).comp harg
    have hn := tendsto_norm.comp hmap
    simpa [Function.comp_def, norm_zero] using hn
  have hone : Tendsto (fun n => ‖R (r n)‖) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [hRleft]
    exact (hnorm n).symm
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

/-- A symmetric operator has only real essential spectral points. -/
theorem essentialSpectrum_real_of_symmetric
    {T : H →ₗ.[ℂ] H} (hT : T.IsFormalAdjoint T) {z : ℂ}
    (hz : z ∈ essentialSpectrum T) : z.im = 0 := by
  rcases hz with ⟨u, hu⟩
  rcases hu with ⟨hnorm, _, hres⟩
  by_contra hz0
  have hzpos : 0 < |z.im| := abs_pos.mpr hz0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hres).2 |z.im| hzpos)
  have hbound (n : ℕ) : |z.im| ≤ ‖T (u n) - z • (u n : H)‖ := by
    have hinner : (⟪(u n : H), T (u n) - z • (u n : H)⟫_ℂ).im = -z.im := by
      rw [inner_sub_right, inner_smul_right]
      have hreal : (⟪(u n : H), T (u n)⟫_ℂ).im = 0 :=
        expectation_im hT (u n)
      have hnormsq : ⟪(u n : H), (u n : H)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hnorm n]
        norm_num
      rw [hnormsq]
      simp [hreal]
    calc
      |z.im| = |(⟪(u n : H), T (u n) - z • (u n : H)⟫_ℂ).im| := by
        rw [hinner, abs_neg]
      _ ≤ ‖⟪(u n : H), T (u n) - z • (u n : H)⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖(u n : H)‖ * ‖T (u n) - z • (u n : H)‖ := norm_inner_le_norm _ _
      _ = ‖T (u n) - z • (u n : H)‖ := by rw [hnorm n, one_mul]
  exact (not_lt_of_ge (hbound N)) (hN N le_rfl)

/-- Singular sequences are unchanged by weakly compact bounded perturbations. -/
theorem essentialSpectrum_add_compact (T : H →ₗ.[ℂ] H) (K : H →L[ℂ] H)
    (hK : IsWeaklyCompactOp K) :
    essentialSpectrum (addBounded T K) = essentialSpectrum T := by
  ext z
  constructor
  · rintro ⟨u, hu⟩
    let uT : ℕ → T.domain := fun n => ⟨u n, u n |>.property⟩
    have hunit : ∀ n, ‖(uT n : H)‖ = 1 := by simpa [uT] using hu.1
    have hweak : ∀ v : H, Tendsto (fun n => ⟪v, (uT n : H)⟫_ℂ) atTop (𝓝 0) := by
      intro v
      simpa [uT] using hu.2.1 v
    refine ⟨uT, hunit, hweak, ?_⟩
    have hKseq := hK (fun n => (u n : H)) hu.2.1
    have hnew : Tendsto (fun n => (addBounded T K) (u n) - z • (u n : H)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hu.2.2
    have hkvec : Tendsto (fun n => K (u n : H)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hKseq
    have hsub : Tendsto (fun n =>
        (addBounded T K) (u n) - z • (u n : H) - K (u n : H)) atTop (𝓝 0) := by
      simpa only [sub_zero] using hnew.sub hkvec
    have hold : Tendsto (fun n => T (uT n) - z • (uT n : H)) atTop (𝓝 0) := by
      apply hsub.congr'
      filter_upwards with n
      rw [addBounded_apply_cast]
      have huT : (⟨(u n : H), (u n).property⟩ : T.domain) = uT n := by
        apply Subtype.ext
        rfl
      rw [huT]
      abel
    simpa [Function.comp_def, uT, norm_zero] using tendsto_norm.comp hold
  · rintro ⟨u, hu⟩
    let uA : ℕ → (addBounded T K).domain := fun n => ⟨u n, u n |>.property⟩
    have hunit : ∀ n, ‖(uA n : H)‖ = 1 := by simpa [uA] using hu.1
    have hweak : ∀ v : H, Tendsto (fun n => ⟪v, (uA n : H)⟫_ℂ) atTop (𝓝 0) := by
      intro v
      simpa [uA] using hu.2.1 v
    refine ⟨uA, hunit, hweak, ?_⟩
    have hKseq := hK (fun n => (u n : H)) hu.2.1
    have hold : Tendsto (fun n => T (u n) - z • (u n : H)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hu.2.2
    have hkvec : Tendsto (fun n => K (u n : H)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hKseq
    have hadd : Tendsto (fun n =>
        T (u n) - z • (u n : H) + K (u n : H)) atTop (𝓝 0) := by
      simpa only [zero_add] using hold.add hkvec
    have hnew : Tendsto (fun n =>
        (addBounded T K) (uA n) - z • (uA n : H)) atTop (𝓝 0) := by
      apply hadd.congr'
      filter_upwards with n
      rw [addBounded_apply_cast]
      have huA : (⟨(uA n : H), (uA n).property⟩ : T.domain) = u n := by
        apply Subtype.ext
        rfl
      rw [huA]
      abel
    simpa [Function.comp_def, uA, norm_zero] using tendsto_norm.comp hnew

/-- A finite sum of rank-one maps is weakly compact. -/
def IsFiniteRankOp (K : H →L[ℂ] H) : Prop :=
  ∃ m : ℕ, ∃ x y : Fin m → H, K = ∑ i, InnerProductSpace.rankOne ℂ (x i) (y i)

theorem isWeaklyCompactOp_of_finiteRank {K : H →L[ℂ] H} (hK : IsFiniteRankOp K) :
    IsWeaklyCompactOp K := by
  rcases hK with ⟨m, x, y, rfl⟩
  intro u hu
  have hterm (i : Fin m) : Tendsto (fun n =>
      ‖InnerProductSpace.rankOne ℂ (x i) (y i) (u n)‖) atTop (𝓝 0) := by
    have hi := hu (y i)
    simpa [InnerProductSpace.rankOne_apply, norm_smul] using
      (tendsto_norm.comp hi).mul_const ‖x i‖
  have hsum : ∀ (m : ℕ) (f : Fin m → ℕ → ℝ),
      (∀ i, Tendsto (f i) atTop (𝓝 0)) →
        Tendsto (fun n => ∑ i, f i n) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero =>
        intro f hf
        exact tendsto_const_nhds
    | succ k ih =>
        intro f hf
        simpa [Fin.sum_univ_succ] using
          (hf 0).add (ih (fun i => f i.succ) (fun i => hf i.succ))
  have hsum' := hsum m (fun i n => ‖InnerProductSpace.rankOne ℂ (x i) (y i) (u n)‖) hterm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum'
  · intro n
    positivity
  · intro n
    change ‖(∑ i : Fin m, InnerProductSpace.rankOne ℂ (x i) (y i)) (u n)‖ ≤
      ∑ i : Fin m, ‖InnerProductSpace.rankOne ℂ (x i) (y i) (u n)‖
    simpa using norm_sum_le (Finset.univ : Finset (Fin m))
      (fun i => InnerProductSpace.rankOne ℂ (x i) (y i) (u n))

/-- An orthonormal eigen-sequence is weak-null by Bessel's inequality, and is essential. -/
def IsOrthonormalEigenSeq (T : H →ₗ.[ℂ] H) (z : ℂ) (e : ℕ → T.domain) : Prop :=
  (∀ n, ‖(e n : H)‖ = 1) ∧
    (∀ m n, m ≠ n → ⟪(e m : H), (e n : H)⟫_ℂ = 0) ∧
      (∀ n, T (e n) = z • (e n : H))

theorem infinitesimal_orthonormal_eigenvectors_mem_essentialSpectrum
    {T : H →ₗ.[ℂ] H} {z : ℂ} {e : ℕ → T.domain}
    (he : IsOrthonormalEigenSeq T z e) : z ∈ essentialSpectrum T := by
  have ho : Orthonormal ℂ (fun n => (e n : H)) := ⟨he.1, he.2.1⟩
  have hweak : ∀ v : H, Tendsto (fun n => ⟪v, (e n : H)⟫_ℂ) atTop (𝓝 0) := by
    intro v
    have hs : Summable (fun n => ‖⟪(e n : H), v⟫_ℂ‖ ^ 2) :=
      Orthonormal.inner_products_summable v ho
    have hs0 : Tendsto (fun n => ‖⟪(e n : H), v⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
      hs.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs0
    have hn' : Tendsto (fun n => Real.sqrt (‖⟪(e n : H), v⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hsqrt
    have hn0 : Tendsto (fun n => ‖⟪(e n : H), v⟫_ℂ‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg] using hn'
    have hnormeq : ∀ n, ‖⟪v, (e n : H)⟫_ℂ‖ = ‖⟪(e n : H), v⟫_ℂ‖ := by
      intro n
      rw [← inner_conj_symm]
      exact norm_star _
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert hn0 using 1
    funext n
    exact hnormeq n
  refine ⟨e, he.1, hweak, ?_⟩
  simpa [he.2.2]

theorem finite_dim_eigenspace_of_not_mem_essentialSpectrum
    {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∉ essentialSpectrum T) :
    ¬ ∃ e : ℕ → T.domain, IsOrthonormalEigenSeq T z e := by
  rintro ⟨e, he⟩
  exact hz (infinitesimal_orthonormal_eigenvectors_mem_essentialSpectrum he)

/-- The diagonal operator with eigenvalues approaching `c` on `lp ℂ 2`. -/
def shiftDiagOp (c : ℝ) :
    Chemlib.QuantumChemistry.Operators.Diagonal.Space →ₗ.[ℂ]
      Chemlib.QuantumChemistry.Operators.Diagonal.Space :=
  Chemlib.QuantumChemistry.Operators.Diagonal.multiplier (fun n => c + 1 / (n + 1 : ℝ))

/-- The coordinate vectors form singular sequences for the diagonal witness. -/
theorem shiftDiag_basis_isSingularWeylSeq (c : ℝ) :
    ∃ e : ℕ → (shiftDiagOp c).domain,
      IsSingularWeylSeq (shiftDiagOp c) (c : ℂ) e := by
  let w : ℕ → ℝ := fun n => c + 1 / (n + 1 : ℝ)
  let b : ℕ → Chemlib.QuantumChemistry.Operators.Diagonal.Space :=
    fun n => lp.single 2 n (1 : ℂ)
  have hbmem (n : ℕ) : b n ∈ (shiftDiagOp c).domain := by
    change b n ∈ (Chemlib.QuantumChemistry.Operators.Diagonal.multiplier w).domain
    rw [Chemlib.QuantumChemistry.Operators.Diagonal.mem_domain_iff]
    have heq : (fun k => (w k : ℂ) * b n k) =
        ⇑((w n : ℂ) • b n) := by
      funext k
      change (w k : ℂ) * b n k = (w n : ℂ) * b n k
      by_cases hk : k = n
      · rw [hk]
      · simp [b, lp.single_apply_ne _ _ _ hk]
    rw [heq]
    exact lp.memℓp _
  let e : ℕ → (shiftDiagOp c).domain := fun n => ⟨b n, hbmem n⟩
  have hnorm : ∀ n, ‖(e n : Chemlib.QuantumChemistry.Operators.Diagonal.Space)‖ = 1 := by
    intro n
    simp [e, b, lp.norm_single]
  have hweak : ∀ v : Chemlib.QuantumChemistry.Operators.Diagonal.Space,
      Tendsto (fun n => ⟪v, (e n : Chemlib.QuantumChemistry.Operators.Diagonal.Space)⟫_ℂ)
        atTop (𝓝 0) := by
    intro v
    have hs : Summable (fun n => ‖v n‖ ^ (2 : ℝ)) := by
      convert (lp.memℓp v).summable (by norm_num) using 1; norm_num
    have hs0 : Tendsto (fun n => ‖v n‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact hs.tendsto_cofinite_zero
    have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs0
    have hnormv : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
    have hv0 : Tendsto (fun n => v n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnormv
    have hc := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hv0
    simpa [Function.comp_def, e, b, lp.inner_single_right] using hc
  have heig : ∀ n, shiftDiagOp c (e n) = (w n : ℂ) • (e n :
      Chemlib.QuantumChemistry.Operators.Diagonal.Space) := by
    intro n
    apply lp.ext
    funext k
    by_cases hk : k = n
    · subst k
      simp [shiftDiagOp, e, b, w,
        Chemlib.QuantumChemistry.Operators.Diagonal.multiplier_apply]
    · simp [shiftDiagOp, e, b, w, hk,
        Chemlib.QuantumChemistry.Operators.Diagonal.multiplier_apply]
  have hres : Tendsto (fun n => ‖shiftDiagOp c (e n) - (c : ℂ) • (e n :
      Chemlib.QuantumChemistry.Operators.Diagonal.Space)‖) atTop (𝓝 0) := by
    have hdiv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hnormdiv : Tendsto (fun n : ℕ => ‖((1 / (n + 1 : ℝ) : ℝ) : ℂ)‖)
        atTop (𝓝 0) := by
      convert hdiv using 1
      funext n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      positivity
    convert hnormdiv using 1
    funext n
    rw [heig n, ← sub_smul]
    simp [w, hnorm n, norm_smul]
  exact ⟨e, hnorm, hweak, hres⟩

/-- The limiting value belongs to the essential spectrum of the diagonal witness. -/
theorem shiftDiag_mem_essentialSpectrum (c : ℝ) :
    (c : ℂ) ∈ essentialSpectrum (shiftDiagOp c) := by
  rcases shiftDiag_basis_isSingularWeylSeq c with ⟨e, he⟩
  exact ⟨e, he⟩

/-- Weakly compact perturbations leave the diagonal witness essential spectrum unchanged. -/
theorem shiftDiag_add_finiteRank_essentialSpectrum (c : ℝ)
    {K : Chemlib.QuantumChemistry.Operators.Diagonal.Space →L[ℂ]
      Chemlib.QuantumChemistry.Operators.Diagonal.Space} (hK : IsFiniteRankOp K) :
    essentialSpectrum (addBounded (shiftDiagOp c) K) = essentialSpectrum (shiftDiagOp c) :=
  essentialSpectrum_add_compact _ _ (isWeaklyCompactOp_of_finiteRank hK)

end Chemlib.QuantumChemistry.Continuum
