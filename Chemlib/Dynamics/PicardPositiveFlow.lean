/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Dynamics.LaSalle

public import Chemlib.Dynamics.PositiveInvariance
public import Chemlib.Kinetics.ReactionNetworkClass
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Dynamics.OmegaLimit

/-!
# Positive Picard trajectories and forward LaSalle invariance

A one-sided minimum argument applies even at the last time of a local solution.
Conservation confines every such solution to a common box. Picard steps from
this box have a uniform duration, and Gronwall uniqueness identifies overlaps.
The final result uses only nonnegative time, encoded by the additive monoid ℝ≥0.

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

namespace Chemlib.Dynamics.PicardPositiveFlow

open Chemlib.Kinetics Set Filter Real
open scoped NNReal Topology

variable {S : Type*} [Fintype S] {F : (S → ℝ) → S → ℝ}
  {x y : ℝ → S → ℝ} {x₀ : S → ℝ} {T B : ℝ} {K : ℝ≥0}

private theorem in_box {z : S → ℝ} (hz : ‖z‖ ≤ B) :
    z ∈ Icc (fun _ => -B) (fun _ => B) := by
  have h (i : S) := abs_le.mp ((norm_le_pi_norm z i).trans hz)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

section Invariance

variable (hin : ∀ z : S → ℝ, (∀ i, 0 ≤ z i) → ∀ i, z i = 0 → 0 ≤ F z i)
  (hl : LipschitzOnWith K F (Icc (fun _ => -B) (fun _ => B)))

include hin hl in
private theorem compare_face {z y : S → ℝ} {i : S} (hz : ∀ j, |z j| ≤ B)
    (hy : ∀ j, y j ∈ Icc 0 B) (hi : y i = 0) {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ j, |y j - z j| ≤ a) : -(K : ℝ) * a ≤ F z i := by
  have hB := (hy i).1.trans (hy i).2
  have he := (dist_le_pi_dist (F y) (F z) i).trans
    (hl.dist_le_mul y (show y ∈ Icc (fun _ => -B) (fun _ => B) from
      ⟨fun j => (neg_nonpos.mpr hB).trans (hy j).1, fun j => (hy j).2⟩) z
      ⟨fun j => (abs_le.mp (hz j)).1, fun j => (abs_le.mp (hz j)).2⟩)
  have hdist : dist y z ≤ a :=
    (dist_pi_le_iff ha).mpr fun j => by rw [Real.dist_eq]; exact hd j
  rw [Real.dist_eq] at he
  have hn := hin y (fun j => (hy j).1) i hi
  linarith only [hn, (le_abs_self _).trans
    (he.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))]

include hin hl in
/-- At a negative minimum of the exponentially weighted coordinates the left
slope would be nonpositive, contradicting comparison with the projected state. -/
private theorem nonneg_box (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t)
    (h₀ : ∀ i, 0 ≤ x 0 i) (hb : ∀ t ∈ Icc 0 T, ∀ i, |x t i| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : S) : 0 ≤ x t i := by
  let A := (K : ℝ) + 1
  let f (j : S) (u : ℝ) := x u j * exp (-A * u)
  have hc (j : S) : ContinuousOn (f j) (Icc 0 T) := by
    have hxc : ContinuousOn x (Icc 0 T) :=
      fun u hu => (hx u hu).continuousWithinAt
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
  have hv := compare_face hin hl (hb s hs) hy (max_eq_right hjs.le) (neg_nonneg.mpr hjs.le) hd
  have hder := (hasDerivWithinAt_pi.mp (hx s hs) j).fun_mul
    ((hasDerivAt_id' s).const_mul (-A)).exp.hasDerivWithinAt
  have hp : 0 < F (x s) j * exp (-A * s) +
      x s j * (exp (-A * s) * (-A * 1)) := by
    have hp : 0 < F (x s) j - A * x s j := by unfold A; linarith
    linarith only [mul_pos hp (exp_pos (-A * s))]
  have hmem : Icc 0 T \ {s} ∈ 𝓝[<] s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs0)]
      with u hu hu0
    exact ⟨⟨hu0, (le_of_lt hu).trans hs.2⟩, ne_of_lt hu⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_le_of_mem hmem)
  have he : ∀ᶠ u in 𝓝[<] s, slope (f j) s u ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs0)]
      with u hu hu0
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin j u
      ⟨hu0, (le_of_lt hu).trans hs.2⟩)) (sub_nonpos.mpr (le_of_lt hu))
  exact hp.not_ge (le_of_tendsto hslope he)

include hin in
/-- Inward pointing locally Lipschitz fields preserve the orthant on closed segments. -/
theorem nonneg_segment (hF : LocallyLipschitz F)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t)
    (h₀ : ∀ i, 0 ≤ x 0 i) {t : ℝ} (ht : t ∈ Icc 0 T) (i : S) : 0 ≤ x t i := by
  have hc : ContinuousOn x (Icc 0 T) := fun u hu => (hx u hu).continuousWithinAt
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := fun _ : S => -b) (b := fun _ => b)) hF.locallyLipschitzOn
  exact nonneg_box hin hL hx h₀ (fun u hu j => (norm_le_pi_norm _ j).trans (hb u hu)) ht i

end Invariance

variable {C R : Type*} [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  {N : ReactionNetwork S C R} {k : Rates R}

/-- Every finite mass-action segment stays nonnegative, including its last point. -/
theorem massAction_nonneg (hk : ∀ r, 0 ≤ k r) (h₀ : ∀ i, 0 ≤ x₀ i)
    (hx : IsForwardSolutionSegment (N.massActionVF k) x₀ x T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : S) : 0 ≤ x t i := by
  have hc : ContinuousOn x (Icc 0 T) := fun u hu => (hx.2 u hu).continuousWithinAt
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨L, hL⟩ := PositiveInvariance.lipschitz_box N k b
  exact nonneg_box (fun _ hz _ hi => PositiveInvariance.inward N hk hz hi) hL hx.2
    (hx.1.symm ▸ h₀) (fun u hu j => (norm_le_pi_norm _ j).trans (hb u hu)) ht i

/-- Gronwall uniqueness on any common segment, with no prescribed range bound. -/
theorem segment_unique (hx : IsForwardSolutionSegment (N.massActionVF k) x₀ x T)
    (hy : IsForwardSolutionSegment (N.massActionVF k) x₀ y T) : EqOn x y (Icc 0 T) := by
  have cx : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy.2 t ht).continuousWithinAt
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  obtain ⟨L, hL⟩ := PositiveInvariance.lipschitz_box N k (max a b)
  have hm {t : ℝ} (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => N.massActionVF k)
    (s := fun _ => Icc (fun _ => -max a b) (fun _ => max a b)) (fun _ _ => hL)
    cx (fun t ht => (hx.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hm ht))
    (fun t ht => in_box ((ha t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
    cy (fun t ht => (hy.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hm ht))
    (fun t ht => in_box ((hb t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
    (hx.1.trans hy.1.symm)

/-- One Picard duration works at every initial time and every state of a bounded box. -/
theorem uniform_step (N : ReactionNetwork S C R) (k : Rates R) (B : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, ∀ z : S → ℝ, ‖z‖ ≤ B →
      ∃ u : ℝ → S → ℝ, u a = z ∧ ∀ t ∈ Icc a (a + d),
        HasDerivWithinAt u (N.massActionVF k (u t)) (Icc a (a + d)) t := by
  obtain ⟨L, hL⟩ := PositiveInvariance.lipschitz_box N k (B + 1)
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hL.continuousOn
  let D : ℝ≥0 := ⟨max b 0 + 1, by positivity⟩
  have hD : 0 < (D : ℝ) := by change 0 < max b 0 + 1; positivity
  let d := (D : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hD
  refine ⟨d, hd, fun a z hz => ?_⟩
  have hsub : Metric.closedBall z (1 : ℝ) ⊆
      Icc (fun _ => -(B + 1)) (fun _ => B + 1) := by
    intro u hu
    apply in_box
    rw [← dist_zero_right, add_comm B]
    exact (dist_triangle u z 0).trans (add_le_add hu (by simpa using hz))
  let t₀ : Icc a (a + d) := ⟨a, le_rfl, le_add_of_nonneg_right hd.le⟩
  have hp : IsPicardLindelof (fun _ => N.massActionVF k) t₀ z 1 0 D L := by
    refine ⟨fun _ _ => hL.mono hsub, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ u hu
      exact (hb u (hsub hu)).trans ((le_max_left b 0).trans (le_add_of_nonneg_right zero_le_one))
    · simp [t₀, d, hD.le, mul_inv_cancel₀ hD.ne']
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self le_rfl)

/-- Local existence, nonnegativity and uniqueness up to equality on the time domain. -/
theorem local_exists_unique (N : ReactionNetwork S C R) (hk : ∀ r, 0 ≤ k r)
    (h₀ : ∀ i, 0 ≤ x₀ i) :
    ∃ T > 0, ∃ x, IsForwardSolutionSegment (N.massActionVF k) x₀ x T ∧
      (∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i) ∧
      ∀ y, IsForwardSolutionSegment (N.massActionVF k) x₀ y T → EqOn x y (Icc 0 T) := by
  obtain ⟨d, hd, step⟩ := uniform_step N k ‖x₀‖
  obtain ⟨x, hx⟩ := step 0 x₀ le_rfl
  rw [zero_add] at hx
  exact ⟨d, hd, x, hx, fun _ => massAction_nonneg hk h₀ hx, fun _ => segment_unique hx⟩

variable {w : S → ℝ}

/-- A left null vector of the reaction vectors gives a first integral on any segment. -/
theorem segment_mass (hwN : ∀ r, ∑ i, w i * N.rxnVec r i = 0)
    (hx : IsForwardSolutionSegment (N.massActionVF k) x₀ x T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∑ i, w i * x t i = ∑ i, w i * x₀ i := by
  let g (s : ℝ) := ∑ i, w i * x s i
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt g 0 (Icc 0 T) s := by
    have hz : ∑ i, w i * N.massActionVF k (x s) i = 0 := by
      simp_rw [N.massActionVF_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro r _
      simp_rw [mul_left_comm (w _) (k r * _), ← Finset.mul_sum, hwN, mul_zero]
    nth_rw 1 [← hz]
    exact HasDerivWithinAt.fun_sum fun i _ =>
      (hasDerivWithinAt_pi.mp (hx.2 s hs) i).const_mul (w i)
  have hc : ContinuousOn g (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have hdi (s : ℝ) (hs : s ∈ interior (Icc 0 T)) :=
    (hd s (interior_subset hs)).mono interior_subset
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc hdi (fun _ _ => le_rfl)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc hdi (fun _ _ => le_rfl)
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [← hx.1]
  exact le_antisymm (ha h0 ht ht.1) (hm h0 ht ht.1)

/-- The conserved total divided by the least weight bounds every local trajectory.
For an empty species set we use one as the lower bound for weights. -/
theorem mass_bound (hk : ∀ r, 0 ≤ k r) (h₀ : ∀ i, 0 ≤ x₀ i) (hw : ∀ i, 0 < w i)
    (hwN : ∀ r, ∑ i, w i * N.rxnVec r i = 0) :
    ∃ B : ℝ, ‖x₀‖ ≤ B ∧ ∀ T x, IsForwardSolutionSegment (N.massActionVF k) x₀ x T →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ B := by
  obtain ⟨m, hm, hmw⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ w i := by
    cases isEmpty_or_nonempty S with
    | inl h => exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
      exact ⟨w j, hw j, fun i => hj i (Finset.mem_univ _)⟩
  let M := ∑ i, w i * x₀ i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (h₀ i)
  have bound (z : S → ℝ) (hz : ∀ i, 0 ≤ z i) (he : ∑ i, w i * z i = M) : ‖z‖ ≤ M / m := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hM hm.le)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hz i), le_div_iff₀ hm, mul_comm, ← he]
    exact (mul_le_mul_of_nonneg_right (hmw i) (hz i)).trans
      (Finset.single_le_sum (f := fun j => w j * z j)
        (fun j _ => mul_nonneg (hw j).le (hz j)) (Finset.mem_univ i))
  exact ⟨M / m, bound x₀ h₀ rfl, fun _ _ hx _ ht =>
    bound _ (massAction_nonneg hk h₀ hx ht) (segment_mass hwN hx ht)⟩

omit [DecidableEq S] [Fintype S] in
private theorem join_segment [Finite S] {d : ℝ} (hT : 0 ≤ T)
    (hx : IsForwardSolutionSegment F x₀ x T) (he : y T = x T)
    (hy : ∀ t ∈ Icc T (T + d), HasDerivWithinAt y (F (y t)) (Icc T (T + d)) t) :
    ∃ z, IsForwardSolutionSegment F x₀ z (T + d) := by
  let := Fintype.ofFinite S
  let z := fun t => if t ≤ T then x t else y t
  have hl : EqOn z x (Icc 0 T) := fun _ ht => ite_eq_left ht.2
  have hr : EqOn z y (Icc T (T + d)) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact (ite_eq_left le_rfl).trans he.symm
    · exact ite_eq_right h.not_ge
  have left (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt z (F (z t)) (Icc 0 T) t := by
    rw [hl ht]
    exact (hx.2 t ht).congr_of_mem (fun _ h => hl h) ht
  have right (t : ℝ) (ht : t ∈ Icc T (T + d)) :
      HasDerivWithinAt z (F (z t)) (Icc T (T + d)) t := by
    rw [hr ht]
    exact (hy t ht).congr_of_mem (fun _ h => hr h) ht
  refine ⟨z, (hl (left_mem_Icc.mpr hT)).trans hx.1, fun t ht => ?_⟩
  rcases lt_trichotomy t T with h | rfl | h
  · apply (left t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)]
      with u hu hu' using ⟨hu.1, hu'⟩
  · rw [← Icc_union_Icc_eq_Icc hT ht.2]
    exact (left _ ⟨hT, le_rfl⟩).union (right _ ⟨le_rfl, ht.2⟩)
  · apply (right t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)]
      with u hu hu' using ⟨hu', hu.2⟩

omit [DecidableEq S] [Fintype S] in
private theorem restrict_segment [Finite S] {U : ℝ} (h : T ≤ U)
    (hx : IsForwardSolutionSegment F x₀ x U) : IsForwardSolutionSegment F x₀ x T := by
  let := Fintype.ofFinite S
  exact ⟨hx.1, fun t ht => (hx.2 t (Icc_subset_Icc_right h ht)).mono (Icc_subset_Icc_right h)⟩

/-- A uniform a priori bound on segments suffices to continue through all finite times. -/
theorem global_of_bound (h₀ : ‖x₀‖ ≤ B)
    (hb : ∀ T x, IsForwardSolutionSegment (N.massActionVF k) x₀ x T →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ B) :
    ∃ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x := by
  obtain ⟨d, hd, step⟩ := uniform_step N k B
  have segments (n : ℕ) :
      ∃ x, IsForwardSolutionSegment (N.massActionVF k) x₀ x (n * d + d) := by
    induction n with
    | zero => simpa [IsForwardSolutionSegment] using step 0 x₀ h₀
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      have ht : 0 ≤ (n : ℝ) * d + d := by positivity
      obtain ⟨y, he, hy⟩ := step _ _ (hb _ _ hx _ (right_mem_Icc.mpr ht))
      rw [Nat.cast_succ, add_mul, one_mul]
      exact join_segment ht hx he hy
  have all (T : ℝ) : ∃ x, IsForwardSolutionSegment (N.massActionVF k) x₀ x T := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
    obtain ⟨x, hx⟩ := segments n
    exact ⟨x, restrict_segment (((div_lt_iff₀ hd).mp hn).le.trans
      (le_add_of_nonneg_right hd.le)) hx⟩
  choose u hu using all
  let z := fun t => u t t
  have agree (T : ℝ) : EqOn z (u T) (Icc 0 T) := fun t ht =>
    segment_unique (hu t) (restrict_segment ht.2 (hu T)) (right_mem_Icc.mpr ht.1)
  refine ⟨z, (isGlobalForwardSolution_iff_ici _ _ _).mpr ⟨(hu 0).1, fun t ht => ?_⟩⟩
  have h : t < t + 1 := lt_add_one t
  have hm : t ∈ Icc 0 (t + 1) := ⟨ht, h.le⟩
  rw [agree _ hm]
  have hnear : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)]
      with s hs hs' using ⟨hs, hs'⟩
  exact (((hu _).2 t hm).mono_of_mem_nhdsWithin hnear).congr_of_eventuallyEq
    (eventually_of_mem hnear fun _ hs => agree _ hs) (agree _ hm)

/-- Conservative networks have a global nonnegative solution preserving weighted mass. -/
theorem global_exists (hk : ∀ r, 0 ≤ k r) (h₀ : ∀ i, 0 ≤ x₀ i) (hw : ∀ i, 0 < w i)
    (hwN : ∀ r, ∑ i, w i * N.rxnVec r i = 0) :
    ∃ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x ∧
      ∀ t ≥ 0, (∀ i, 0 ≤ x t i) ∧ ∑ i, w i * x t i = ∑ i, w i * x₀ i := by
  obtain ⟨_, hz, hb⟩ := mass_bound hk h₀ hw hwN
  obtain ⟨x, hx⟩ := global_of_bound hz hb
  refine ⟨x, hx, fun t ht => ?_⟩
  have hs : IsForwardSolutionSegment (N.massActionVF k) x₀ x t :=
    ⟨hx.1.1, fun s hs => (hx.1.2 s hs.1).mono Icc_subset_Ici_self⟩
  exact ⟨massAction_nonneg hk h₀ hs (right_mem_Icc.mpr ht),
    segment_mass hwN hs (right_mem_Icc.mpr ht)⟩

open ReactionNetworkSystem in
/-- Class-provided positive rates discharge the kinetic sign condition. -/
theorem system_global {A : Type*} [ReactionNetworkSystem A S] (a : A)
    (h₀ : ∀ i, 0 ≤ x₀ i) (hw : ∀ i, 0 < w i)
    (hwN : ∀ r, ∑ i, w i * (toNetwork a).rxnVec r i = 0) :
    ∃ x, IsGlobalForwardSolution ((toNetwork a).massActionVF (rateConst a)) x₀ x ∧
      ∀ t ≥ 0, (∀ i, 0 ≤ x t i) ∧ ∑ i, w i * x t i = ∑ i, w i * x₀ i :=
  global_exists (fun r => (rateConst_pos a r).le) h₀ hw hwN

open Chemlib.Foundations.Units in
/-- A reaction rate integrated over one time step has concentration dimension. -/
theorem step_concentration (v : Quantity ReactionRate) (d : Quantity (base .time)) :
    (Quantity.cast (e := Concentration) (by dim_eq) (v * d)).value = v.value * d.value := rfl

section Semiflow

variable {E : Type*} [MetricSpace E]

/-- The largest forward invariant subset of a given set, for nonnegative time. -/
def forwardCore (φ : Flow ℝ≥0 E) (U : Set E) : Set E := {y | ∀ t, φ t y ∈ U}

/-- The orbit condition describes the greatest invariant subset for a semiflow. -/
theorem forwardCore_greatest (φ : Flow ℝ≥0 E) (U : Set E) :
    IsGreatest {A : Set E | A ⊆ U ∧ IsInvariant φ A} (forwardCore φ U) := by
  refine ⟨⟨fun y hy => ?_, fun t y hy s => ?_⟩, fun A hA y hy t => hA.1 (hA.2 t hy)⟩
  · simpa using hy 0
  · simpa only [← φ.map_add] using hy (s + t)

/-- Forward LaSalle principle. Every cluster point stays forever in the limiting
level of the Lyapunov function. No extension to negative time is required. -/
theorem laSalle (φ : Flow ℝ≥0 E) {U : Set E} (hc : IsCompact U)
    (hi : ∀ t, φ t '' U ⊆ U) {z : E} (hz : z ∈ U)
    {V : E → ℝ} (hv : ContinuousOn V U) (hd : ∀ y ∈ U, ∀ t, V (φ t y) ≤ V y) :
    ∃ c : ℝ, Tendsto (fun t => V (φ t z)) atTop (𝓝 c) ∧
      omegaLimit atTop φ {z} ⊆ forwardCore φ {y ∈ U | V y = c} := by
  have orbit (t : ℝ≥0) : φ t z ∈ U := hi t ⟨z, hz, rfl⟩
  have ha : Antitone (fun t => V (φ t z)) := by
    intro s t h
    simpa only [← φ.map_add, tsub_add_cancel_of_le h] using hd _ (orbit s) (t - s)
  obtain ⟨a, _, hmin⟩ := hc.exists_isMinOn ⟨z, hz⟩ hv
  have hb : BddBelow (range fun t => V (φ t z)) :=
    ⟨V a, by rintro _ ⟨t, rfl⟩; exact hmin (orbit t)⟩
  have hlim := tendsto_atTop_ciInf ha hb
  have hinv := Flow.isInvariant_omegaLimit atTop φ {z} (fun t =>
    tendsto_atTop_mono (fun s => le_add_self) tendsto_id)
  refine ⟨_, hlim, fun y hy t => ?_⟩
  have hcl := (mem_omegaLimit_singleton_iff_mapClusterPt atTop φ z _).mp (hinv t hy)
  obtain ⟨u, hu, ht⟩ := hcl.exists_seq_tendsto
  have hm : ∀ᶠ n in atTop, φ (u n) z ∈ U := Eventually.of_forall fun n => orbit _
  have hU := hc.isClosed.mem_of_tendsto hu hm
  exact ⟨hU, tendsto_nhds_unique ((hv _ hU).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu, hm⟩)) (hlim.comp ht)⟩

/-- Energy trapping on a sampled positive orbit, with no backward continuation needed. -/
theorem sampled_sublevel {X : Type*} (m : DynamicalFlow X)
    {x : X} (hx : x ∈ m.invariantSet) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (m.flow t)^[n] x ∈ m.invariantSet ∩ {y | m.energy y ≤ m.energy x} := by
  rw [m.flow_iterate hx ht]
  exact LaSalle.orbit_sublevel m hx (mul_nonneg (Nat.cast_nonneg n) ht)

end Semiflow

end Chemlib.Dynamics.PicardPositiveFlow

end
