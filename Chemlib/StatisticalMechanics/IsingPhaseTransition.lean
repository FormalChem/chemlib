/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.IsingChain
public import Chemlib.StatisticalMechanics.MeanFieldMagnetization
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.DimEq
public import Mathlib.Analysis.Convex.Deriv

/-!
# Field selection and finite-box Peierls estimates

`uniform_order` requires a supplied `Ensemble` satisfying the Peierls contour perimeter,
count and cover hypotheses. `singleton_ensemble` supplies a witness for `L = 1`.
Contour extraction for arbitrary boxes is not constructed here.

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

namespace Chemlib.StatisticalMechanics.IsingPhaseTransition

open Real Filter Set Topology MeanFieldMagnetization
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems


open IsingChain in
/-- Analytic and unique bulk free energy, finite zero-field correlation length for
ferromagnetic coupling, and vanishing spontaneous magnetization at positive temperature. -/
theorem chain (T J h : ℝ) (hT : 0 < T) (hJ : 0 < J) :
    AnalyticAt ℝ (fun t => freeEnergy t⁻¹ J h) T ∧
    (∃! f, Tendsto (fun n : ℕ => -(T⁻¹)⁻¹ * (log (partition T⁻¹ J h n) / (n + 1)))
      atTop (𝓝 f)) ∧
    (∃ ξ : ℝ, 0 < ξ ∧ ∀ r : ℕ, |tanh (T⁻¹ * J) ^ r| = exp (-(r : ℝ) / ξ)) ∧
    Tendsto (fun x => -deriv (freeEnergy T⁻¹ J) x) (𝓝[>] 0) (𝓝 0) := by
  have hb := inv_pos.mpr hT
  have hf := free_energy_limit ⟨T⁻¹, J, h, hb⟩
  exact ⟨free_energy_analytic (analyticAt_id.inv hT.ne') analyticAt_const analyticAt_const hb,
    ⟨_, hf, fun _ hy => tendsto_nhds_unique hy hf⟩,
    correlation_length _ _ (tanh_pos (mul_pos hb hJ)).ne', spontaneous_magnetization _ _ hb⟩

namespace CurieWeiss

variable {β K h x y : ℝ}

private theorem tanh_inc : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_tanh x).deriv]
  exact sub_pos.mpr (tanh_sq_lt_one x)

/-- Mean-field response minus the trial magnetization. -/
def gap (β K h x : ℝ) := tanh (β * (K * x + h)) - x

private theorem gap_cont (β K h : ℝ) : Continuous (gap β K h) :=
  (continuous_tanh.comp (by fun_prop : Continuous fun x => β * (K * x + h))).sub continuous_id

private theorem gap_concave (hb : 0 < β) (hk : 0 < K) (hh : 0 ≤ h) :
    StrictConcaveOn ℝ (Ici 0) (gap β K h) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (gap_cont ..).continuousOn
  rw [interior_Ici]
  intro x hx y _ hxy
  have hd (z : ℝ) : deriv (gap β K h) z =
      (1 - tanh (β * (K * z + h)) ^ 2) * (β * K) - 1 := by
    have hu : HasDerivAt (fun w => β * (K * w + h)) (β * K) z := by
      simpa using (((hasDerivAt_id z).const_mul K).add_const h).const_mul β
    exact (((hasDerivAt_tanh _).comp z hu).sub (hasDerivAt_id z)).deriv
  rw [hd, hd]
  have hp := tanh_pos (mul_pos hb (add_pos_of_pos_of_nonneg (mul_pos hk hx) hh))
  have ht : tanh (β * (K * x + h)) < tanh (β * (K * y + h)) := by
    apply tanh_inc
    gcongr
  have hs : 1 - tanh (β * (K * y + h)) ^ 2 < 1 - tanh (β * (K * x + h)) ^ 2 := by
    nlinarith
  linarith [mul_lt_mul_of_pos_right hs (mul_pos hb hk)]

private theorem between (hb : 0 < β) (hk : 0 < K) (hh : 0 ≤ h)
    (hx : 0 < x) (hxy : x < y) (hy : 0 ≤ gap β K h y) : 0 < gap β K h x := by
  have hy' := hx.trans hxy
  have h₀ : 0 ≤ gap β K h 0 := by
    simp only [gap, mul_zero, zero_add, sub_zero]
    simpa using tanh_inc.monotone (mul_nonneg hb.le hh)
  have ha := div_pos (sub_pos.mpr hxy) hy'
  have hc := (gap_concave hb hk hh).2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy'.le)
    hy'.ne ha (div_pos hx hy') (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hy'.ne'] at hc
  exact lt_of_le_of_lt (add_nonneg (mul_nonneg ha.le h₀)
    (mul_nonneg (div_pos hx hy').le hy)) hc

/-- A positive field gives a positive fixed point. -/
theorem exists_root (hb : 0 < β) (K : ℝ) (hh : 0 < h) :
    ∃ x, 0 < x ∧ gap β K h x = 0 := by
  have hp : 0 < gap β K h 0 := by simpa [gap] using tanh_pos (mul_pos hb hh)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' zero_le_one (gap_cont β K h).continuousOn
    (show (0 : ℝ) ∈ Icc (gap β K h 1) (gap β K h 0) from
      ⟨sub_nonpos.mpr (tanh_lt_one _).le, hp.le⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; exact hp.ne' he), he⟩

/-- Positive-field branch. -/
def plusRoot (hb : 0 < β) (K : ℝ) (hh : 0 < h) := (exists_root hb K hh).choose

/-- Equilibrium selection, taking the positive phase at coexistence. -/
def magnetization (hb : 0 < β) (K h : ℝ) :=
  if hh : 0 < h then plusRoot hb K hh
  else if hn : h < 0 then -plusRoot hb K (neg_pos.mpr hn)
  else if 1 < β * K then spontaneous (β * K)⁻¹ else 0

private theorem above (hb : 0 < β) (hk : 0 < K) (hh : 0 < h)
    (hx : 0 < x) (he : gap β K h x = 0) (hy : x < y) : gap β K h y < 0 := by
  by_contra! hn
  exact (between hb hk hh.le hx hy hn).ne' he

private theorem positive_min (hb : 0 < β) (hk : 0 < K) (hh : 0 < h)
    (hx : 0 < x) (he : gap β K h x = 0) (y : ℝ) (hne : y ≠ x) :
    mfFreeEnergy β K h x < mfFreeEnergy β K h y := by
  let f := mfFreeEnergy β K h
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun z => (mfFreeEnergy_hasDerivAt β K h z hb.ne').continuousAt
  have hd (z : ℝ) : deriv f z = K * (-gap β K h z) := by
    rw [show f = _ from rfl, (mfFreeEnergy_hasDerivAt β K h z hb.ne').deriv, gap, neg_sub]
  have aux (z : ℝ) (hz : 0 ≤ z) (hne' : z ≠ x) : f x < f z := by
    rcases lt_or_gt_of_ne hne' with hz' | hz'
    · have ha : StrictAntiOn f (Icc 0 x) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc ..) hc.continuousOn
        intro w hw
        rw [interior_Icc] at hw
        rw [hd]
        exact mul_neg_of_pos_of_neg hk (neg_neg_of_pos
          (between hb hk hh.le hw.1 hw.2 he.ge))
      exact ha ⟨hz, hz'.le⟩ ⟨hx.le, le_rfl⟩ hz'
    have hm : StrictMonoOn f (Ici x) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      intro w hw
      rw [interior_Ici] at hw
      rw [hd]
      exact mul_pos hk (neg_pos.mpr (above hb hk hh hx he hw))
    exact hm le_rfl hz'.le hz'
  rcases le_or_gt 0 y with hy | hy
  · exact aux y hy hne
  have hle : f x ≤ f (-y) := by
    rcases eq_or_ne (-y) x with e | e
    · rw [e]
    exact (aux _ (neg_pos.mpr hy).le e).le
  apply hle.trans_lt
  have ha : |β * (K * y + h)| < |β * (K * -y + h)| := by
    rw [abs_mul, abs_mul]
    apply mul_lt_mul_of_pos_left _ (abs_pos.mpr hb.ne')
    rw [abs_of_pos (add_pos (mul_pos hk (neg_pos.mpr hy)) hh)]
    exact abs_lt.mpr (by constructor <;> linarith [mul_neg_of_pos_of_neg hk hy])
  have hl := log_lt_log (mul_pos (by norm_num : (0 : ℝ) < 2) (cosh_pos _))
    (mul_lt_mul_of_pos_left (cosh_lt_cosh.mpr ha) (by norm_num : (0 : ℝ) < 2))
  unfold f mfFreeEnergy
  rw [neg_sq]
  linarith [mul_lt_mul_of_pos_left hl (inv_pos.mpr hb)]

/-- Every nonzero field selects a unique global minimum with the field's sign. -/
theorem field_selection (hb : 0 < β) (hk : 0 < K) (hh : h ≠ 0) :
    let m := magnetization hb K h
    0 < h * m ∧ ∀ y, y ≠ m → mfFreeEnergy β K h m < mfFreeEnergy β K h y := by
  rcases lt_or_gt_of_ne hh with hn | hp
  · have hp := neg_pos.mpr hn
    have he := (exists_root hb K hp).choose_spec
    simp only [magnetization, dite_eq_right hn.not_gt, dite_eq_left hn]
    refine ⟨mul_pos_of_neg_of_neg hn (neg_neg_of_pos he.1), fun y hy => ?_⟩
    have symm (z : ℝ) : mfFreeEnergy β K (-h) (-z) = mfFreeEnergy β K h z := by
      simp only [mfFreeEnergy, neg_sq, mul_neg, ← neg_add, cosh_neg]
    rw [← symm, ← symm y, neg_neg]
    exact positive_min hb hk hp he.1 he.2 _ (by
      intro e
      apply hy
      simpa [plusRoot] using congrArg Neg.neg e)
  have he := (exists_root hb K hp).choose_spec
  simp only [magnetization, dite_eq_left hp]
  exact ⟨mul_pos hp he.1, positive_min hb hk hp he.1 he.2⟩

private theorem limits (hb : 0 < β) (hk : 0 < K) (hx : 0 ≤ x)
    (he : SelfConsistent β K 0 x) (hmax : ∀ y, x < y → gap β K 0 y < 0) :
    Tendsto (magnetization hb K) (𝓝[>] 0) (𝓝 x) ∧
    Tendsto (magnetization hb K) (𝓝[<] 0) (𝓝 (-x)) := by
  have hr : Tendsto (magnetization hb K) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      rw [magnetization, dite_eq_left hh]
      apply ha.trans_le
      by_contra! hlt
      obtain ⟨hp, hz⟩ := (exists_root hb K hh).choose_spec
      have hn := above hb hk hh hp hz hlt
      have ht := tanh_inc (show β * (K * x + 0) < β * (K * x + h) by gcongr)
      unfold SelfConsistent at he
      unfold gap at hn
      linarith
    intro y hy
    have hc : Continuous (fun h => gap β K h y) :=
      (continuous_tanh.comp (by fun_prop : Continuous fun h => β * (K * y + h))).sub
        continuous_const
    filter_upwards [self_mem_nhdsWithin,
      (hc.continuousAt (x := 0)).continuousWithinAt.eventually (gt_mem_nhds (hmax y hy))]
      with h hh hn
    change 0 < h at hh
    change gap β K h y < 0 at hn
    rw [magnetization, dite_eq_left hh]
    have hz : gap β K h (plusRoot hb K hh) = 0 := (exists_root hb K hh).choose_spec.2
    by_contra! hle
    rcases hle.eq_or_lt with e | e
    · exact hn.ne (e.symm ▸ hz)
    exact hn.not_ge (between hb hk hh.le (hx.trans_lt hy) e hz.ge).le
  refine ⟨hr, ?_⟩
  have hn : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by simpa using
    (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  apply (hr.comp hn).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h < 0 at hh
  simp only [Function.comp_apply, magnetization, dite_eq_left (neg_pos.mpr hh),
    dite_eq_right hh.not_gt, dite_eq_left hh]


/-- Below the critical temperature the two limits differ by twice the ordered moment.
The two limiting values minimize the zero-field energy. -/
theorem jump (hb : 0 < β) (hk : 0 < K) (hc : 1 < β * K) :
    let m := spontaneous (β * K)⁻¹
    let f := mfFreeEnergy β K 0
    Tendsto (magnetization hb K) (𝓝[>] 0) (𝓝 m) ∧
    Tendsto (magnetization hb K) (𝓝[<] 0) (𝓝 (-m)) ∧
    m - (-m) = 2 * m ∧ 0 < 2 * m ∧ ¬ContinuousAt (magnetization hb K) 0 ∧
    f (-m) = f m ∧ (∀ y, y ≠ -m → y ≠ m → f m < f y) := by
  have ht : (β * K)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (mul_pos hb hk), inv_lt_one_of_one_lt₀ hc⟩
  have hp := (spontaneous_mem ht).1
  have he := (ordered_solutions (β := β) (K := K) ht (inv_inv _).symm _).mpr
    (Or.inr (Or.inr rfl))
  have hlim := limits hb hk hp.le he (by
    intro y hy
    by_contra! hn
    have hpos := between hb hk le_rfl hp hy hn
    exact hpos.ne' (sub_eq_zero.mpr he.symm))
  have hf := ordered_extrema hb hk ht (inv_inv _).symm
  refine ⟨hlim.1, hlim.2, by ring, by positivity, ?_, hf.1, hf.2.1⟩
  intro h
  have e := tendsto_nhds_unique hlim.1 (h.continuousWithinAt (s := Ioi 0))
  have g := tendsto_nhds_unique hlim.2 (h.continuousWithinAt (s := Iio 0))
  linarith

/-- At and above the critical temperature the unique zero-field minimum is continuous. -/
theorem disordered (hb : 0 < β) (hk : 0 < K) (hc : β * K ≤ 1) :
    ContinuousAt (magnetization hb K) 0 ∧ magnetization hb K 0 = 0 ∧
    ∀ y, y ≠ 0 → mfFreeEnergy β K 0 0 < mfFreeEnergy β K 0 y := by
  have he : magnetization hb K 0 = 0 := by simp [magnetization, hc.not_gt]
  have hlim := limits hb hk (le_refl 0) (by simp [SelfConsistent]) (by
    intro y hy
    unfold gap
    rw [add_zero, ← mul_assoc]
    exact sub_neg.mpr ((tanh_lt_self (mul_pos (mul_pos hb hk) hy)).trans_le
      (by simpa using mul_le_mul_of_nonneg_right hc hy.le)))
  refine ⟨?_, he, fun y => subcritical_minimizer β K y hb hk hc⟩
  rw [continuousAt_iff_punctured_nhds, he, ← nhdsLT_sup_nhdsGT]
  exact (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa using hlim.2).sup hlim.1

end CurieWeiss

namespace Peierls

/-- Sites in a square of side L. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- True represents a plus spin. -/
abbrev SpinConfig (L : ℕ) := Site L → Bool

/-- Each row and column has L+1 bonds, including the two exterior bonds. -/
abbrev Bond (L : ℕ) := Bool × Fin L × Fin (L + 1)

variable {L : ℕ}

/-- Endpoint on the chosen side of a bond. Exterior endpoints are pinned to plus. -/
def endpoint (e : Bond L) (right : Bool) : Option (Site L) :=
  let i := e.2.2.val
  let j := e.2.1
  let k := if right then i else i - 1
  if !right && i == 0 then none
  else if hk : k < L then some (if e.1 then (j, ⟨k, hk⟩) else (⟨k, hk⟩, j))
  else none

/-- Spin extended to the exterior. -/
def spin (s : SpinConfig L) : Option (Site L) → Bool
  | none => true
  | some i => s i

/-- Region indicator with exterior value false. -/
def inside (A : Finset (Site L)) : Option (Site L) → Bool
  | none => false
  | some i => decide (i ∈ A)

/-- Dual contour as the cut of its interior. The estimate also allows several loops. -/
def cut (A : Finset (Site L)) : Finset (Bond L) :=
  Finset.univ.filter fun e => inside A (endpoint e false) ≠ inside A (endpoint e true)

/-- All bonds crossed by the contour are unsatisfied. -/
def Occurs (A : Finset (Site L)) (s : SpinConfig L) : Prop :=
  ∀ e ∈ cut A, spin s (endpoint e false) ≠ spin s (endpoint e true)

/-- Spin reversal in the interior of a contour. -/
def flip (A : Finset (Site L)) (s : SpinConfig L) : SpinConfig L :=
  fun i => if i ∈ A then !(s i) else s i

/-- Reversing the same region twice recovers the input. -/
theorem flip_injective (A : Finset (Site L)) : Function.Injective (flip A) := by
  apply Function.Involutive.injective
  intro s
  funext i
  by_cases hi : i ∈ A <;> simp [flip, hi]

private theorem spin_flip (A : Finset (Site L)) (s : SpinConfig L) (i : Option (Site L)) :
    spin (flip A s) i = if inside A i then !(spin s i) else spin s i := by
  cases i <;> simp [spin, flip, inside]

/-- Nearest-neighbor energy of a single bond. -/
def bondEnergy (J : ℝ) (s : SpinConfig L) (e : Bond L) :=
  if spin s (endpoint e false) = spin s (endpoint e true) then -J else J

/-- Square-lattice Hamiltonian with plus exterior. -/
def energy (J : ℝ) (s : SpinConfig L) := ∑ e : Bond L, bondEnergy J s e

private theorem bond_change (J : ℝ) {A : Finset (Site L)} {s : SpinConfig L}
    (hs : Occurs A s) (e : Bond L) :
    bondEnergy J s e - bondEnergy J (flip A s) e = if e ∈ cut A then 2 * J else 0 := by
  have h := hs e
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, bondEnergy, spin_flip] at h ⊢
  revert h
  cases inside A (endpoint e false) <;> cases inside A (endpoint e true) <;>
    cases spin s (endpoint e false) <;> cases spin s (endpoint e true) <;>
    simp_all <;> ring

/-- Exact energy gain for an occurring contour, including bonds to the exterior. -/
theorem energy_drop (J : ℝ) {A : Finset (Site L)} {s : SpinConfig L} (hs : Occurs A s) :
    energy J s - energy J (flip A s) = 2 * J * (cut A).card := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  simp only [bond_change J hs, ← Finset.sum_filter]
  simp [mul_comm]

/-- Boltzmann weight in the plus box. -/
def weight (β J : ℝ) (s : SpinConfig L) := exp (-β * energy J s)

/-- Finite Gibbs probability of an event. -/
def prob (β J : ℝ) (E : SpinConfig L → Prop) : ℝ := by
  classical
  exact (∑ s : SpinConfig L, if E s then weight β J s else 0) /
    ∑ s : SpinConfig L, weight β J s

private theorem Z_pos (β J : ℝ) (L : ℕ) : 0 < ∑ s : SpinConfig L, weight β J s :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- Peierls injection estimate for each fixed contour. -/
theorem contour_bound (β J : ℝ) (A : Finset (Site L)) :
    prob β J (Occurs A) ≤ exp (-2 * β * J * (cut A).card) := by
  classical
  unfold prob
  rw [div_le_iff₀ (Z_pos β J L), Finset.mul_sum, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (flip A) (flip_injective A).injOn (Finset.subset_univ _)
  · intro s hs
    have he := energy_drop J (Finset.mem_filter.mp hs).2
    unfold weight
    rw [← exp_add]
    exact exp_le_exp.mpr (by linear_combination -β * he)
  intro s _ _
  exact (mul_pos (exp_pos _) (exp_pos _)).le


/-- Contribution of perimeter n+4 under the classical rooted loop count. -/
def term (x : ℝ) (n : ℕ) :=
  ((n : ℝ) + 4) * 3 ^ (n + 4) * exp (-2 * x * ((n : ℝ) + 4))

/-- Sufficient low-temperature condition in the dimensionless coupling. -/
def Cold (x : ℝ) := 3 * exp (-2 * x) < 1 / 4

/-- An explicit sufficient threshold. -/
theorem cold_of_log {x : ℝ} (hx : log 12 / 2 < x) : Cold x := by
  have he : exp (log 12) < exp (2 * x) := exp_lt_exp.mpr (by linarith)
  rw [exp_log (by norm_num)] at he
  unfold Cold
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith

private theorem majorant {x : ℝ} (hx : Cold x) (n : ℕ) :
    term x n ≤ (1 / 64 : ℝ) * (1 / 2) ^ n := by
  have hn : (n : ℝ) + 4 ≤ 4 * 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * exp (-2 * x))
    (show 3 * exp (-2 * x) ≤ 1 / 4 from le_of_lt hx) (n + 4)
  calc
    term x n = (n + 4 : ℝ) * (3 * exp (-2 * x)) ^ (n + 4) := by
      rw [mul_pow, ← exp_natCast_mul]
      push_cast
      unfold term
      rw [mul_comm ((n : ℝ) + 4) (-2 * x), mul_assoc]
    _ ≤ (4 * 2 ^ n) * (1 / 4 : ℝ) ^ (n + 4) :=
      mul_le_mul hn hpow (by positivity) (by positivity)
    _ = _ := by
      rw [pow_add, show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]
      ring

/-- Absolute convergence and a strict bound for the entire perimeter tail. -/
theorem series {x : ℝ} (hx : Cold x) :
    Summable (term x) ∧ ∑' n, term x n < 1 / 2 := by
  have hg := (summable_geometric_two).mul_left (1 / 64 : ℝ)
  have hs := Summable.of_nonneg_of_le (fun n => by unfold term; positivity)
    (majorant hx) hg
  refine ⟨hs, (hs.tsum_le_tsum (majorant hx) hg).trans_lt ?_⟩
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

/-- A root index and a non-backtracking turn word give the classical count
whenever the encoding distinguishes the interiors. -/
theorem count_of_encoding (S : Finset (Finset (Site L))) (p : ℕ)
    (code : ↥S → Fin p × (Fin p → Fin 3)) (hinj : Function.Injective code) :
    S.card ≤ p * 3 ^ p := by
  simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective code hinj

/-- The series for any smaller loop counts is bounded by the classical majorant.
The index n corresponds to length n+4. -/
theorem counted_series {x : ℝ} (hx : Cold x) (c : ℕ → ℕ)
    (hc : ∀ n, c n ≤ (n + 4) * 3 ^ (n + 4)) :
    let w := fun n : ℕ => (c n : ℝ) * exp (-2 * x * (n + 4))
    Summable w ∧ ∑' n, w n ≤ ∑' n, term x n := by
  have h (n : ℕ) : (c n : ℝ) * exp (-2 * x * (n + 4)) ≤ term x n := by
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast hc n
  have hs := Summable.of_nonneg_of_le (fun n => by positivity) h (series hx).1
  exact ⟨hs, hs.tsum_le_tsum h (series hx).1⟩

/-- Geometric input to the estimate. Each layer lists interiors of contours around o
of perimeter n+4. The covering and classical counting estimates are explicit hypotheses. -/
structure Ensemble (o : Site L) where
  /-- Perimeter offsets realized in this box. -/
  lengths : Finset ℕ
  /-- Interiors grouped by perimeter. -/
  layer : ℕ → Finset (Finset (Site L))
  /-- Each listed interior contains the marked site. -/
  encloses : ∀ n ∈ lengths, ∀ A ∈ layer n, o ∈ A
  /-- The geometric perimeter is the size of the bond cut. -/
  perimeter : ∀ n ∈ lengths, ∀ A ∈ layer n, (cut A).card = n + 4
  /-- Classical upper bound from a root and at most three choices per step. -/
  count : ∀ n ∈ lengths, (layer n).card ≤ (n + 4) * 3 ^ (n + 4)
  /-- Every minus configuration is surrounded by at least one listed domain wall. -/
  cover : ∀ s : SpinConfig L, s o = false → ∃ n ∈ lengths, ∃ A ∈ layer n, Occurs A s

private theorem union_le {ι : Type} (β J : ℝ) (E : SpinConfig L → Prop)
    (S : Finset ι) (F : ι → SpinConfig L → Prop) (h : ∀ s, E s → ∃ i ∈ S, F i s) :
    prob β J E ≤ ∑ i ∈ S, prob β J (F i) := by
  classical
  unfold prob
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Z_pos β J L).le
  apply Finset.sum_le_sum
  intro s _
  have hn (i : ι) (_ : i ∈ S) : 0 ≤ if F i s then weight β J s else 0 := by
    split
    · exact (exp_pos _).le
    exact le_rfl
  split
  · next he =>
      obtain ⟨i, hi, hf⟩ := h s he
      simpa [hf] using Finset.single_le_sum hn hi
  exact Finset.sum_nonneg hn

/-- Summing the injection estimate over all admissible perimeters. -/
theorem union_bound {o : Site L} (C : Ensemble o) (β J : ℝ) (hc : Cold (β * J)) :
    prob β J (fun s => s o = false) ≤ ∑' n, term (β * J) n := by
  apply (union_le β J _ C.lengths (fun n s => ∃ A ∈ C.layer n, Occurs A s) C.cover).trans
  refine le_trans ?_ ((series hc).1.sum_le_tsum C.lengths (fun n _ => by unfold term; positivity))
  apply Finset.sum_le_sum
  intro n hn
  apply (union_le β J _ (C.layer n) Occurs (fun _ h => h)).trans
  let w := exp (-2 * (β * J) * ((n : ℝ) + 4))
  calc
    _ ≤ ∑ _A ∈ C.layer n, w := by
      apply Finset.sum_le_sum
      intro A hA
      apply (contour_bound β J A).trans
      rw [C.perimeter n hn A hA]
      unfold w
      push_cast
      rw [mul_assoc (-2 : ℝ) β J]
    _ = ((C.layer n).card : ℝ) * w := by simp
    _ ≤ term (β * J) n := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact_mod_cast C.count n hn

/-- Mean signed spin in the plus box. -/
def magnetization (β J : ℝ) (o : Site L) :=
  (∑ s : SpinConfig L, (if s o then (1 : ℝ) else -1) * weight β J s) /
    ∑ s : SpinConfig L, weight β J s

/-- The signed expectation is one minus twice the minus probability. -/
theorem magnetization_eq (β J : ℝ) (o : Site L) :
    magnetization β J o = 1 - 2 * prob β J (fun s => s o = false) := by
  classical
  unfold magnetization prob
  rw [← mul_div_assoc, div_eq_iff (Z_pos β J L).ne', sub_mul, one_mul,
    div_mul_cancel₀ _ (Z_pos β J L).ne', Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases hs : s o <;> simp [hs]; ring

/-- A supplied contour union bound suffices even without a finite enumeration. -/
theorem order_of_probability_bound (o : Site L) (β J : ℝ) (hx : Cold (β * J))
    (c : ℕ → ℕ) (hc : ∀ n, c n ≤ (n + 4) * 3 ^ (n + 4))
    (hp : prob β J (fun s => s o = false) ≤
      ∑' n : ℕ, (c n : ℝ) * exp (-2 * (β * J) * (n + 4))) :
    0 < 1 - 2 * ∑' n, term (β * J) n ∧
    1 - 2 * ∑' n, term (β * J) n ≤ magnetization β J o := by
  rw [magnetization_eq]
  constructor
  · linarith [(series hx).2]
  linarith [hp.trans (counted_series hx c hc).2]

/-- The lower bound depends only on βJ, uniformly in the side length and marked site.
`uniform_order` requires a supplied `Ensemble` satisfying the Peierls contour perimeter,
count and cover hypotheses. `singleton_ensemble` supplies a witness for `L = 1`.
Contour extraction for arbitrary boxes is not constructed here. -/
theorem uniform_order {o : Site L} (C : Ensemble o) (β J : ℝ) (hc : Cold (β * J)) :
    0 < 1 - 2 * ∑' n, term (β * J) n ∧
    1 - 2 * ∑' n, term (β * J) n ≤ magnetization β J o := by
  rw [magnetization_eq]
  constructor
  · linarith [(series hc).2]
  linarith [union_bound C β J hc]

/-- The four exterior bonds form the contour in a one-site box. -/
theorem singleton_ensemble (o : Site 1) : Nonempty (Ensemble o) := by
  have hc : cut ({o} : Finset (Site 1)) = Finset.univ := by
    ext e
    obtain ⟨d, i, j⟩ := e
    have hi : i = 0 := Subsingleton.elim _ _
    have ho : o = (0, 0) := Subsingleton.elim _ _
    subst i o
    fin_cases j <;> cases d <;> decide
  refine ⟨⟨{0}, fun _ => {{o}}, ?_, ?_, ?_, ?_⟩⟩
  · simp
  · simp [hc, Bond, Fintype.card_prod]
  · simp
  intro s hs
  refine ⟨0, by simp, {o}, by simp, ?_⟩
  intro e _
  obtain ⟨d, i, j⟩ := e
  have hf (a : Site 1) : s a = false := (Subsingleton.elim a o) ▸ hs
  fin_cases j <;> cases d <;> simp [spin, endpoint, hf]

end Peierls

/-- Critical temperature for effective exchange K, with the coordination factor absorbed. -/
def curiePoint (K : Quantity Energy) (k : BoltzmannConstant) : Quantity (base .temperature) :=
  Quantity.cast (by dim_eq) (K / boltzmannQuantity k)

/-- Critical temperature scales as exchange energy divided by Boltzmann's constant. -/
theorem curiePoint_units (K : Quantity Energy) (k : BoltzmannConstant) (u : UnitScale) :
    toUnits u (curiePoint K k) = toUnits u K / toUnits u (boltzmannQuantity k) := by
  rw [curiePoint, toUnits_cast, toUnits_div]

/-- The ordered mean-field regime is exactly the region below the Curie temperature. -/
theorem below_curie (K : Quantity Energy) (k : BoltzmannConstant) (t : PositiveTemperature)
    (u : UnitScale) :
    toUnits u (temperatureQuantity t) < toUnits u (curiePoint K k) ↔
      1 < (k.kB * t.T)⁻¹ * K.value := by
  rw [(toUnits_strictMono u _).lt_iff_lt, inv_mul_eq_div, one_lt_div (mul_pos k.kB_pos t.T_pos)]
  change t.T < K.value / k.kB ↔ _
  rw [lt_div_iff₀ k.kB_pos, mul_comm]

/-- Exchange in thermal units is invariant, including the Peierls threshold. -/
theorem peierls_in_units {L : ℕ} {o : Peierls.Site L} (C : Peierls.Ensemble o)
    (J : Quantity Energy) (k : BoltzmannConstant) (t : PositiveTemperature) (u : UnitScale)
    (h : log 12 / 2 < toUnits u J /
      (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t))) :
    0 < Peierls.magnetization (k.kB * t.T)⁻¹ J.value o := by
  rw [molecular_ratio_unit_invariant, ← inv_mul_eq_div (k.kB * t.T)] at h
  have hm := Peierls.uniform_order C _ _ (Peierls.cold_of_log h)
  exact hm.1.trans_le hm.2

end Chemlib.StatisticalMechanics.IsingPhaseTransition
