/-
Copyright (c) 2027 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Strongly continuous contraction semigroups

## Physical Scope

This module records elementary semigroup estimates and generator identities on real normed
spaces.  The only analytic assumptions are contraction, strong continuity, and the displayed
one-sided generator limits.
-/

@[expose] public section
noncomputable section

namespace Chemlib.Dynamics.Continuum

open Filter Set
open scoped Topology InnerProductSpace
open InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strongly continuous contraction semigroup on a real normed space. -/
structure C0ContractionSemigroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The time-indexed continuous linear operator. -/
  T : ℝ → E →L[ℝ] E
  map_zero : T 0 = ContinuousLinearMap.id ℝ E
  map_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  contraction : ∀ t, 0 ≤ t → ‖T t‖ ≤ 1
  strong_continuous : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)

/-- The one-sided generator value at a vector. -/
def HasGeneratorAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : C0ContractionSemigroup E) (x y : E) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (S.T t x - x)) (nhdsWithin 0 (Ioi 0)) (nhds y)

private theorem nhdsWithin_zero_Ioi_neBot : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := by
  rw [nhdsWithin_neBot]
  intro u hu
  rcases Metric.mem_nhds_iff.mp hu with ⟨ε, hε, hball⟩
  have hepos : 0 < ε / 2 := by linarith
  refine ⟨ε / 2, hball ?_, hepos⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hepos]
  linarith

theorem hasGeneratorAt_unique {S : C0ContractionSemigroup E} {x y₁ y₂ : E}
    (h₁ : HasGeneratorAt S x y₁) (h₂ : HasGeneratorAt S x y₂) : y₁ = y₂ := by
  letI : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_zero_Ioi_neBot
  exact tendsto_nhds_unique h₁ h₂

theorem semigroup_norm_le {S : C0ContractionSemigroup E} {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖S.T t x‖ ≤ ‖x‖ := by
  calc
    ‖S.T t x‖ ≤ ‖S.T t‖ * ‖x‖ := S.T t |>.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (S.contraction t ht) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

theorem hasGeneratorAt_semigroup {S : C0ContractionSemigroup E} {x y : E} {t : ℝ}
    (ht : 0 ≤ t) (hxy : HasGeneratorAt S x y) :
    HasGeneratorAt S (S.T t x) (S.T t y) := by
  have hcomp : Tendsto (fun z : E => S.T t z) (nhds y) (nhds (S.T t y)) :=
    (S.T t).continuous.continuousAt
  have h := hcomp.comp hxy
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [show S.T s (S.T t x) = S.T (s + t) x by
    rw [S.map_add s t hs.le ht, ContinuousLinearMap.comp_apply],
    add_comm s t, S.map_add t s ht hs.le, ContinuousLinearMap.comp_apply]
  change S.T t (s⁻¹ • (S.T s x - x)) = _
  rw [map_smul, smul_sub, map_sub, ← smul_sub]

theorem orbit_hasDerivWithinAt {S : C0ContractionSemigroup E} {x y : E} {t : ℝ}
    (ht : 0 ≤ t) (hxy : HasGeneratorAt S x y) :
    HasDerivWithinAt (fun s => S.T s x) (S.T t y) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hxy' : Tendsto (fun h : ℝ => h⁻¹ • (S.T h x - x))
      (nhdsWithin 0 (Ioi 0)) (nhds y) := hxy
  have hcont : Tendsto (fun z : E => S.T t z) (nhds y) (nhds (S.T t y)) :=
    (S.T t).continuous.continuousAt
  have hshift : Tendsto (fun s : ℝ => s - t)
      (nhdsWithin t (Ici t \ {t})) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hid : Tendsto id (nhdsWithin t (Ici t \ {t})) (nhds t) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.sub_const t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs.2))
  have hc := hcont.comp (hxy'.comp hshift)
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : 0 < s - t := sub_pos.mpr (lt_of_le_of_ne hs.1 (Ne.symm hs.2))
  have hdecomp : s = t + (s - t) := by ring
  rw [slope]
  change S.T t ((s - t)⁻¹ • (S.T (s - t) x - x)) =
    (s - t)⁻¹ • (S.T s x - S.T t x)
  change S.T t ((s - t)⁻¹ • (S.T (s - t) x - x)) = _
  rw [map_smul, smul_sub, map_sub, ← smul_sub]
  congr 1
  rw [hdecomp, S.map_add t (s - t) ht hst.le, ContinuousLinearMap.comp_apply]
  simp

theorem dissipative_of_contraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : C0ContractionSemigroup H} {x y : H}
    (hxy : HasGeneratorAt S x y) : ⟪x, y⟫_ℝ ≤ 0 := by
  letI : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_zero_Ioi_neBot
  have hlim : Tendsto (fun t : ℝ => ⟪x, t⁻¹ • (S.T t x - x)⟫_ℝ)
      (nhdsWithin 0 (Ioi 0)) (nhds (⟪x, y⟫_ℝ)) := by
    have hi : Tendsto (fun z : H => ⟪x, z⟫_ℝ) (nhds y) (nhds (⟪x, y⟫_ℝ)) := by
      change Tendsto (innerSL ℝ x) (nhds y) (nhds ((innerSL ℝ x) y))
      exact (innerSL ℝ x).continuous.continuousAt
    exact hi.comp hxy
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hnorm : ‖S.T t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 (semigroup_norm_le ht.le x)
  have hquad : 2 * ⟪x, S.T t x - x⟫_ℝ + ‖S.T t x - x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_comm x (S.T t x),
      real_inner_self_eq_norm_sq]
    nlinarith
  have hs : 0 < t := ht
  rw [real_inner_smul_right]
  have hnonneg : 0 ≤ ‖S.T t x - x‖ ^ 2 := sq_nonneg _
  have hinv : 0 ≤ t⁻¹ := le_of_lt (inv_pos.mpr hs)
  have hc : ⟪x, S.T t x - x⟫_ℝ ≤ 0 := by nlinarith [hquad, hnonneg]
  exact mul_nonpos_of_nonneg_of_nonpos hinv hc

theorem lumerPhillips_resolvent_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Submodule ℝ H} (A : D →ₗ[ℝ] H)
    (hA : ∀ u : D, ⟪(u : H), A u⟫_ℝ ≤ 0) {lam : ℝ} (hlam : 0 < lam) (u : D) :
    lam * ‖(u : H)‖ ≤ ‖lam • (u : H) - A u‖ := by
  have hsq : (lam * ‖(u : H)‖) ^ 2 ≤ ‖lam • (u : H) - A u‖ ^ 2 := by
    rw [norm_sub_sq_real]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    rw [real_inner_smul_left]
    nlinarith [sq_nonneg ‖A u‖, hA u]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

theorem resolvent_identity {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {D : Submodule ℝ H} (A : D →ₗ[ℝ] H)
    {R_lam R_mu : H →L[ℝ] H} {lam mu : ℝ}
    (hD_lam : ∀ x, R_lam x ∈ D) (hD_mu : ∀ x, R_mu x ∈ D)
    (h_lam : ∀ x, lam • R_lam x - A ⟨R_lam x, hD_lam x⟩ = x)
    (h_mu : ∀ x, mu • R_mu x - A ⟨R_mu x, hD_mu x⟩ = x)
    (h_left : ∀ u : D, R_mu (mu • (u : H) - A u) = u) (x : H) :
    R_mu x - R_lam x = (lam - mu) • R_mu (R_lam x) := by
  let u : D := ⟨R_lam x, hD_lam x⟩
  have _hmu := h_mu x
  have hu : lam • (u : H) - A u = x := by simpa [u] using h_lam x
  have h := h_left u
  have hrewrite : mu • (u : H) - A u = x + (mu - lam) • (u : H) := by
    rw [← hu]
    module
  rw [hrewrite, map_add, map_smul] at h
  have h' : R_mu x + (mu - lam) • R_mu (R_lam x) = R_lam x := by
    simpa [u] using h
  calc
    R_mu x - R_lam x = R_mu x -
        (R_mu x + (mu - lam) • R_mu (R_lam x)) := by rw [h']
    _ = -(mu - lam) • R_mu (R_lam x) := by
      rw [neg_smul]
      abel
    _ = (lam - mu) • R_mu (R_lam x) := by
      congr 1
      ring

theorem trotter_power_error_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : E →L[ℝ] E} (hU : ‖U‖ ≤ 1) (_hV : ‖V‖ ≤ 1) (n : ℕ) (x : E) :
    ‖(U ^ n) x - (V ^ n) x‖ ≤
      ∑ k ∈ Finset.range n, ‖U ((V ^ k) x) - V ((V ^ k) x)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', pow_succ']
      change ‖U ((U ^ n) x) - V ((V ^ n) x)‖ ≤
        ∑ k ∈ Finset.range (Nat.succ n), ‖U ((V ^ k) x) - V ((V ^ k) x)‖
      calc
        ‖U ((U ^ n) x) - V ((V ^ n) x)‖ ≤
            ‖U ((U ^ n) x - (V ^ n) x)‖ +
              ‖U ((V ^ n) x) - V ((V ^ n) x)‖ := by
                have hdecomp : U ((U ^ n) x) - V ((V ^ n) x) =
                    U ((U ^ n) x - (V ^ n) x) +
                      (U ((V ^ n) x) - V ((V ^ n) x)) := by
                  rw [map_sub]
                  abel
                rw [hdecomp]
                exact norm_add_le _ _
        _ ≤ ‖(U ^ n) x - (V ^ n) x‖ +
              ‖U ((V ^ n) x) - V ((V ^ n) x)‖ := by
                gcongr
                exact (U.le_opNorm _).trans
                  ((mul_le_mul_of_nonneg_right hU
                    (norm_nonneg ((U ^ n) x - (V ^ n) x))).trans_eq (by simp))
        _ ≤ _ := by
          simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using
            (add_le_add_right ih ‖U ((V ^ n) x) - V ((V ^ n) x)‖)

/-- Scalar multiplication by an exponentially decaying factor. -/
def expDecaySemigroup (α : ℝ) (hα : 0 < α) : C0ContractionSemigroup ℝ where
  T t := Real.exp (-α * t) • ContinuousLinearMap.id ℝ ℝ
  map_zero := by simp
  map_add s t hs ht := by
    apply ContinuousLinearMap.ext
    intro x
    change Real.exp (-α * (s + t)) * x =
      (Real.exp (-α * s) * (Real.exp (-α * t) * x))
    rw [show -α * (s + t) = (-α * s) + (-α * t) by ring, Real.exp_add]
    ring
  contraction t ht := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
    intro x
    change ‖Real.exp (-α * t) * x‖ ≤ 1 * ‖x‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    have he : Real.exp (-α * t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg x)).trans_eq (by simp)
  strong_continuous x := by
    have hcont : Continuous (fun t : ℝ => Real.exp (-α * t) * x) := by
      fun_prop
    simpa [ContinuousLinearMap.id_apply, smul_eq_mul] using hcont.continuousOn

theorem expDecaySemigroup_hasGenerator (α : ℝ) (hα : 0 < α) (x : ℝ) :
    HasGeneratorAt (expDecaySemigroup α hα) x (-α * x) := by
  have harg : HasDerivAt (fun t : ℝ => -α * t) (-α) 0 := by
    simpa using (hasDerivAt_id (𝕜 := ℝ) 0).const_mul (-α)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-α * t)) (-α) 0 := by
    have h := (Real.hasDerivAt_exp ((fun t : ℝ => -α * t) 0)).comp 0 harg
    simpa [Function.comp_def] using h
  have hcurve : HasDerivAt (fun t : ℝ => Real.exp (-α * t) * x) (-α * x) 0 :=
    hexp.mul_const x
  have h := hcurve.tendsto_slope_zero_right
  unfold HasGeneratorAt
  simpa [expDecaySemigroup, smul_eq_mul] using h

end Chemlib.Dynamics.Continuum
