/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Dynamics.CaratheodoryFlow
public import Chemlib.Dynamics.NagumoTangency
public import Chemlib.Dynamics.Flow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Nonnegative and positive mass-action trajectories

## Physical scope

For natural stoichiometries a channel consuming species i has a factor of its
concentration. Nonnegative coefficients include inactive channels. A real-exponent
model such as ReactionNetworkR need not have this property. For example a sink
with velocity -1/x gives x(t)² = x(0)² - 2t while x is positive and reaches the
boundary in finite time. The polynomial argument below does not cover that case.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Dynamics.PositiveInvariance

open Chemlib.Kinetics Set Filter Real
open scoped NNReal Topology

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  {N : ReactionNetwork S C R} {k : Rates R}

/-- Each reaction contributes nonnegative velocity on the corresponding zero face. -/
theorem inward (N : ReactionNetwork S C R) (hk : ∀ r, 0 ≤ k r)
    {z : S → ℝ} (hz : ∀ j, 0 ≤ z j) {i : S} (hi : z i = 0) :
    0 ≤ N.massActionVF k z i := by
  rw [N.massActionVF_apply]
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases h : N.complexVec (N.source r) i = 0
  · have hm : 0 ≤ monomial (N.complexVec (N.source r)) z :=
      Finset.prod_nonneg fun j _ => pow_nonneg (hz j) _
    refine mul_nonneg (mul_nonneg (hk r) hm) ?_
    simp [ReactionNetwork.rxnVec, h]
  · have hm : monomial (N.complexVec (N.source r)) z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_pow h])
    simp [hm]

/-- The polynomial field has a common Lipschitz constant on each bounded box. -/
theorem lipschitz_box (N : ReactionNetwork S C R) (k : Rates R) (B : ℝ) :
    ∃ K, LipschitzOnWith K (N.massActionVF k) (Icc (fun _ => -B) (fun _ => B)) := by
  have hf : ContDiff ℝ 1 (N.massActionVF k) := by
    apply contDiff_pi.mpr
    intro i
    simp_rw [N.massActionVF_apply, monomial]
    fun_prop
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    hf.locallyLipschitz.locallyLipschitzOn

variable {x : ℝ → S → ℝ} {x₀ : S → ℝ} {T B : ℝ} {K : ℝ≥0}
  (hk : ∀ r, 0 ≤ k r) (hx : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
  (h₀ : ∀ i, 0 ≤ x 0 i) (hb : ∀ t ∈ Icc 0 T, ∀ i, |x t i| ≤ B)
  (hl : LipschitzOnWith K (N.massActionVF k) (Icc (fun _ => -B) (fun _ => B)))

include hk hl in
private theorem compare_face {z y : S → ℝ} {i : S} (hz : ∀ j, |z j| ≤ B)
    (hy : ∀ j, y j ∈ Icc 0 B) (hi : y i = 0) {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ j, |y j - z j| ≤ a) : -(K : ℝ) * a ≤ N.massActionVF k z i := by
  have hB := (hy i).1.trans (hy i).2
  have he := (dist_le_pi_dist (N.massActionVF k y) (N.massActionVF k z) i).trans
    (hl.dist_le_mul y (show y ∈ Icc (fun _ => -B) (fun _ => B) from
      ⟨fun j => (neg_nonpos.mpr hB).trans (hy j).1, fun j => (hy j).2⟩) z
      ⟨fun j => (abs_le.mp (hz j)).1, fun j => (abs_le.mp (hz j)).2⟩)
  have hdist : dist y z ≤ a :=
    (dist_pi_le_iff ha).mpr fun j => by rw [Real.dist_eq]; exact hd j
  rw [Real.dist_eq] at he
  have hn := inward N hk (fun j => (hy j).1) hi
  linarith only [hn, (le_abs_self _).trans
    (he.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))]

include hk hx h₀ hb hl in
/-- At a negative minimum of the exponentially weighted coordinates the left
slope would be nonpositive, contradicting comparison with the projected state. -/
theorem nonneg_of_lipschitz {t : ℝ} (ht : t ∈ Icc 0 T) (i : S) : 0 ≤ x t i := by
  let A := (K : ℝ) + 1
  let f (j : S) (u : ℝ) := x u j * exp (-A * u)
  have hc (j : S) : ContinuousOn (f j) (Icc 0 T) := by
    have hxc : ContinuousOn x (Icc 0 T) :=
      fun u hu => (hx.1.2 u hu.1).continuousWithinAt.mono Icc_subset_Ici_self
    exact ((continuous_apply j).comp_continuousOn hxc).mul (by fun_prop)
  choose w hw hm using fun j => isCompact_Icc.exists_isMinOn ⟨t, ht⟩ (hc j)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (fun j => f j (w j))
    ⟨i, Finset.mem_univ _⟩
  let s := w j
  have hs : s ∈ Icc 0 T := hw j
  have hmin (l : S) (u : ℝ) (hu : u ∈ Icc 0 T) : f j s ≤ f l u :=
    (hj l (Finset.mem_univ _)).trans (hm l hu)
  by_contra! hneg
  have hjs : x s j < 0 := by
    have he := (hmin i t ht).trans_lt (mul_neg_of_neg_of_pos hneg (exp_pos _))
    exact neg_of_mul_neg_left he (exp_pos _).le
  have hs0 : 0 < s := hs.1.lt_of_ne (by intro e; rw [← e] at hjs; exact hjs.not_ge (h₀ j))
  let y (l : S) := max (x s l) 0
  have hy (l : S) : y l ∈ Icc 0 B :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hb s hs l))
      ((abs_nonneg _).trans (hb s hs l))⟩
  have hd (l : S) : |y l - x s l| ≤ -x s j := by
    have he : x s j ≤ x s l := (mul_le_mul_iff_left₀ (exp_pos (-A * s))).mp (hmin l s hs)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    unfold y
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  have hv := compare_face hk hl (hb s hs) hy (max_eq_right hjs.le) (neg_nonneg.mpr hjs.le) hd
  have hder := (hasDerivAt_pi.mp (hx.2 s hs0) j).fun_mul
    ((hasDerivAt_id' s).const_mul (-A)).exp
  have hp : 0 < N.massActionVF k (x s) j * exp (-A * s) +
      x s j * (exp (-A * s) * (-A * 1)) := by
    have hp : 0 < N.massActionVF k (x s) j - A * x s j := by unfold A; linarith
    linarith only [mul_pos hp (exp_pos (-A * s))]
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).1
  have he : ∀ᶠ u in 𝓝[<] s, slope (f j) s u ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs0)]
      with u hu hu0
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin j u
      ⟨hu0, (le_of_lt hu).trans hs.2⟩)) (sub_nonpos.mpr (le_of_lt hu))
  exact hp.not_ge (le_of_tendsto hslope he)

include hk hx h₀ in
/-- Nonnegative initial data remain nonnegative on the entire forward orbit. -/
theorem nonneg {t : ℝ} (ht : 0 ≤ t) (i : S) : 0 ≤ x t i := by
  have hc : ContinuousOn x (Icc 0 t) :=
    fun s hs => (hx.1.2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨b, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨L, hL⟩ := lipschitz_box N k b
  refine nonneg_of_lipschitz hk hx h₀ ?_ hL ⟨ht, le_rfl⟩ i
  intro s hs j
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (x s) j).trans (h s hs)

include hk hx h₀ hb hl in
/-- A box Lipschitz constant bounds the fractional loss of every positive species. -/
theorem exponential_lower_bound {i : S} (hi : 0 < x 0 i) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < x 0 i * exp (-(K : ℝ) * t) ∧ x 0 i * exp (-(K : ℝ) * t) ≤ x t i := by
  let f (u : ℝ) := x u i * exp (K * u)
  let g (u : ℝ) := N.massActionVF k (x u) i * exp (K * u) +
    x u i * (exp (K * u) * (K * 1))
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt f (g u) (Icc 0 T) u :=
    ((hasDerivWithinAt_pi.mp (hx.1.2 u hu.1) i).mono Icc_subset_Ici_self).fun_mul
      ((hasDerivAt_id' u).const_mul (K : ℝ)).exp.hasDerivWithinAt
  have hm : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) ?_
    intro u hu
    have hu' := interior_subset hu
    have hz := nonneg_of_lipschitz hk hx h₀ hb hl hu'
    let y := Function.update (x u) i 0
    have hy (j : S) : y j ∈ Icc 0 B := by
      by_cases h : j = i
      · simp [y, h, (abs_nonneg _).trans (hb u hu' i)]
      · rw [show y j = x u j from Function.update_of_ne h _ _]
        exact ⟨hz j, (le_abs_self _).trans (hb u hu' j)⟩
    have he : ∀ j, |y j - x u j| ≤ x u i := by
      intro j
      by_cases h : j = i <;> simp [y, h, abs_of_nonneg (hz i), hz i]
    have hv := compare_face hk hl (hb u hu') hy (Function.update_self i 0 (x u)) (hz i) he
    unfold g
    linarith only [mul_le_mul_of_nonneg_right hv (exp_pos (K * u)).le]
  have he := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [f, mul_zero, exp_zero, mul_one] at he
  refine ⟨mul_pos hi (exp_pos _), ?_⟩
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr he

include hk hx h₀ hb in
/-- All positive coordinates have one uniform exponential bound on the bounded slab. -/
theorem exists_exponential_lower_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, 0 < x 0 i → ∀ t ∈ Icc 0 T,
      0 < x 0 i * exp (-M * t) ∧ x 0 i * exp (-M * t) ≤ x t i := by
  obtain ⟨L, hL⟩ := lipschitz_box N k B
  exact ⟨L, L.coe_nonneg, fun _ hi _ ht => exponential_lower_bound hk hx h₀ hb hL hi ht⟩

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

include hk hx h₀ hb hl in
/-- The lower bound compares concentration readings in any coherent system. -/
theorem concentration_bound (u : UnitScale) {i : S} (hi : 0 < x 0 i)
    (t : Quantity (base .time)) (ht : t.value ∈ Icc 0 T) :
    toUnits u (⟨x 0 i⟩ : Quantity Concentration) * exp (-(K : ℝ) * t.value) ≤
      toUnits u (⟨x t.value i⟩ : Quantity Concentration) := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (exponential_lower_bound hk hx h₀ hb hl hi ht).2
    (dimScale_pos u _).le

end Chemlib.Dynamics.PositiveInvariance

noncomputable section

namespace Chemlib.Dynamics.PositiveInvariance

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics Chemlib.Foundations Set MeasureTheory

/-- A passive removal law cannot drive a depleted coordinate out of the orthant. -/
@[chemlib_simp] theorem drained_face {M : Type*} [LinearTransportLaw M] (m : M) (v : ℝ) :
    v - LinearTransportLaw.J m 0 = v := by
  rw [LinearTransportLaw.flux_zero, sub_zero]

/-- Combining the integral trajectory and the face condition gives an integral lower
bound on each species and a tangent initial velocity. -/
theorem integral_and_tangent {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R]
    {N : ReactionNetwork S C R} {k : Rates R} {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hk : ∀ r, 0 ≤ k r) (hx : IsGlobalForwardSolution (N.massActionVF k) x₀ x)
    (h₀ : ∀ i, 0 ≤ x 0 i) {T : ℝ} (ht : 0 < T) (i : S) :
    -x 0 i ≤ (∫ t in (0 : ℝ)..T, N.massActionVF k (x t) i) ∧
    N.massActionVF k (x 0) i ∈ posTangentConeAt (Ici (0 : ℝ)) (x 0 i) := by
  constructor
  · rw [← hx.massAction_caratheodory.equation i 0 T le_rfl ht.le]
    linarith only [nonneg hk hx h₀ ht.le i]
  · apply NagumoTangency.solution_velocity_mem_tangent (u := fun t => x t i) ht
    · exact (hasDerivWithinAt_pi.mp (hx.1.2 0 le_rfl) i).mono Icc_subset_Ici_self
    · exact fun _ h => nonneg hk hx h₀ h.1 i

/-- Integrated first-order loss for a constant comparison frequency. -/
def lossExponent
    (k : Quantity Frequency) (t : Quantity (base .time)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (k * t)

/-- SI value of the integrated first-order loss for a constant comparison frequency. -/
@[chemlib_simp] theorem lossExponent_value
    (k : Quantity Frequency) (t : Quantity (base .time)) :
    (lossExponent k t).value =
      k.value * t.value := by
  unfold lossExponent
  chemlib_units

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_lossExponent (u : UnitScale)
    (k : Quantity Frequency) (t : Quantity (base .time)) :
    toUnits u (lossExponent k t) =
      toUnits u k * toUnits u t := by
  rw [lossExponent, toUnits_cast, toUnits_mul]

end Chemlib.Dynamics.PositiveInvariance

end
