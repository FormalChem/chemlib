/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Dynamics.Flow
public import Chemlib.Foundations.UnitSystems
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Integral trajectories of time-dependent reaction systems

The integral equation is imposed on forward intervals. Values before the initial time
are immaterial, including for the almost-everywhere derivative assertion.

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

namespace Chemlib.Foundations.UnitSystems

open Chemlib.Foundations.Units

/-- Changing time and output units rescales the integral by the product of their scales.
The change of variables is unconditional because interval integrals use Bochner totalization. -/
theorem intervalIntegral_toUnits (u : UnitScale) (dIn dOut : Dimension) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f (x * dimScale u dIn) / dimScale u dOut) =
      (∫ t in (a * dimScale u dIn)..(b * dimScale u dIn), f t) / dimScale u (dIn + dOut) := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_right _ (dimScale_pos u dIn).ne', smul_eq_mul,
    ← div_eq_inv_mul, div_div, dimScale_add]

end Chemlib.Foundations.UnitSystems

namespace Chemlib.Dynamics

open Chemlib.Kinetics MeasureTheory Set Filter
open scoped Topology

/-- Reaction coefficients indexed by time and channel. -/
abbrev TimeVaryingRates (R : Type*) := ℝ → R → ℝ

/-- A measurable rate schedule with strictly positive channelwise lower bounds. -/
structure RateBox {R : Type*} (k : TimeVaryingRates R) (kMin kMax : Rates R) : Prop where
  /-- Each channel is measurable in time. -/
  measurable : ∀ r, Measurable (fun t => k t r)
  /-- Uniform positive lower endpoint. -/
  positive : ∀ r, 0 < kMin r
  /-- Forward rates stay in their prescribed intervals. -/
  bounds : ∀ t ≥ 0, ∀ r, k t r ∈ Icc (kMin r) (kMax r)

/-- A forward solution in integral form, with local integrability of the velocity. -/
structure IsCaratheodoryForwardSolution {S : Type*} (vf : ℝ → (S → ℝ) → S → ℝ)
    (x₀ : S → ℝ) (x : ℝ → S → ℝ) : Prop where
  /-- Initial concentration. -/
  initial : x 0 = x₀
  /-- Continuity includes the right-hand limit at time zero. -/
  continuous : ContinuousOn x (Ici 0)
  /-- Each species velocity is locally integrable along the trajectory. -/
  integrable : ∀ i s t, 0 ≤ s → s ≤ t →
    IntervalIntegrable (fun τ => vf τ (x τ) i) volume s t
  /-- Exact changes of concentration over forward time intervals. -/
  equation : ∀ i s t, 0 ≤ s → s ≤ t →
    x t i - x s i = ∫ τ in s..t, vf τ (x τ) i

variable {S : Type*} [Fintype S] {x₀ : S → ℝ} {x : ℝ → S → ℝ}

omit [Fintype S] in
/-- A time-dependent classical trajectory needs only right continuity at its initial time. -/
theorem IsCaratheodoryForwardSolution.of_classical [Finite S] {vf : ℝ → (S → ℝ) → S → ℝ}
    (h₀ : x 0 = x₀) (hx : ContinuousOn x (Ici 0))
    (hd : ∀ t > 0, HasDerivAt x (vf t (x t)) t)
    (hc : ContinuousOn (fun t => vf t (x t)) (Ici 0)) :
    IsCaratheodoryForwardSolution vf x₀ x := by
  let := Fintype.ofFinite S
  have hi (i : S) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      IntervalIntegrable (fun u => vf u (x u) i) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact ((continuous_apply i).comp_continuousOn hc).mono fun _ hu => hs.trans hu.1
  refine ⟨h₀, hx, hi, fun i s t hs hst => ?_⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (((continuous_apply i).comp_continuousOn hx).mono fun _ hu => hs.trans hu.1)
    (fun u hu => hasDerivAt_pi.mp (hd u (hs.trans_lt hu.1)) i) (hi i s t hs hst)).symm

omit [Fintype S] in
/-- The autonomous bridge only requires continuity of the velocity along the orbit. -/
theorem IsGlobalForwardSolution.caratheodory [Finite S] {f : (S → ℝ) → S → ℝ}
    (h : IsGlobalForwardSolution f x₀ x) (hc : ContinuousOn (fun t => f (x t)) (Ici 0)) :
    IsCaratheodoryForwardSolution (fun _ => f) x₀ x := by
  let := Fintype.ofFinite S
  exact IsCaratheodoryForwardSolution.of_classical h.1.1
    (fun t ht => (h.1.2 t ht).continuousWithinAt) h.2 hc

namespace IsCaratheodoryForwardSolution

variable {vf : ℝ → (S → ℝ) → S → ℝ} (h : IsCaratheodoryForwardSolution vf x₀ x)

include h

omit [Fintype S] in
/-- Recover the differential equation on the half-line by countably many local FTCs. -/
theorem ae_hasDerivAt (i : S) :
    ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt (fun s => x s i) (vf t (x t) i) t := by
  have hd := ae_all_iff.mpr fun n : ℕ =>
    (h.integrable i 0 n le_rfl (Nat.cast_nonneg n)).ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hd, show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht ht0 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have H := ht n
  rw [uIcc_of_le (Nat.cast_nonneg n)] at H
  apply ((H ⟨hpos, hn.le⟩ 0 ⟨le_rfl, Nat.cast_nonneg n⟩).add_const (x 0 i)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds (lt_of_le_of_ne hpos (Ne.symm ht0))] with s hs
  exact (sub_eq_iff_eq_add.mp (h.equation i 0 s le_rfl hs))

/-- A linear observable is conserved if the velocity annihilates it almost everywhere. -/
theorem conservation (c : S → ℝ)
    (hc : ∀ᵐ τ ∂volume.restrict (Ici 0), dotProduct c (vf τ (x τ)) = 0)
    {t : ℝ} (ht : 0 ≤ t) : dotProduct c (x t) = dotProduct c (x 0) := by
  apply sub_eq_zero.mp
  rw [← dotProduct_sub, dotProduct]
  simp only [Pi.sub_apply, h.equation _ 0 t le_rfl ht, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum
    (fun i _ => (h.integrable i 0 t le_rfl ht).const_mul (c i))]
  apply intervalIntegral.integral_zero_ae
  rw [uIoc_of_le ht]
  filter_upwards [ae_imp_of_ae_restrict hc] with u hu hu'
  exact hu hu'.1.le

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

omit [Fintype S] in
/-- The concentration step equals the integrated rate in any coherent time and rate units. -/
theorem concentrationStep (u : UnitScale) (i : S) (s t : Quantity (base .time))
    (hs : 0 ≤ s.value) (hst : s.value ≤ t.value) :
    toUnits u (⟨x t.value i - x s.value i⟩ : Quantity Concentration) =
      ∫ z in toUnits u s..toUnits u t,
        let τ := z * dimScale u (base .time)
        toUnits u (⟨vf τ (x τ) i⟩ : Quantity ReactionRate) := by
  rw [show (∫ z in toUnits u s..toUnits u t,
        let τ := z * dimScale u (base .time)
        toUnits u (⟨vf τ (x τ) i⟩ : Quantity ReactionRate)) = _ from
    intervalIntegral_toUnits u (base .time) ReactionRate (fun τ => vf τ (x τ) i)
      (toUnits u s) (toUnits u t)]
  unfold Chemlib.Foundations.UnitSystems.toUnits
  simp only [div_mul_cancel₀ _ (dimScale_pos u _).ne',
    show base .time + ReactionRate = Concentration by dim_eq, h.equation i _ _ hs hst]

end IsCaratheodoryForwardSolution

variable {C R : Type*} [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}

/-- Measurable bounded rates give integrable velocities on every continuous forward path. -/
theorem RateBox.massAction_intervalIntegrable {k : TimeVaryingRates R} {lo hi : Rates R}
    (hk : RateBox k lo hi) (N : ReactionNetwork S C R) (hx : ContinuousOn x (Ici 0))
    (i : S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun u => N.massActionVF (k u) (x u) i) volume s t := by
  let v (r : R) (u : ℝ) := k u r * monomial (N.complexVec (N.source r)) (x u) * N.rxnVec r i
  have he : (fun u => N.massActionVF (k u) (x u) i) = ∑ r, v r := by
    funext u
    rw [N.massActionVF_apply, Finset.sum_apply]
  rw [he]
  refine IntervalIntegrable.sum _ fun r _ => ?_
  have hb : IntervalIntegrable (fun u => k u r) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    refine Integrable.mono' (integrableOn_const (C := hi r) (s := Icc s t) (μ := volume)
      isCompact_Icc.measure_lt_top.ne)
      (hk.measurable r).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu' := hk.bounds u (hs.trans hu.1) r
    rw [Real.norm_eq_abs, abs_of_pos ((hk.positive r).trans_le hu'.1)]
    exact hu'.2
  have hm : Continuous (monomial (N.complexVec (N.source r))) := by
    unfold monomial
    fun_prop
  apply IntervalIntegrable.mul_const
  apply hb.mul_continuousOn
  rw [uIcc_of_le hst]
  exact (hm.comp_continuousOn hx).mono fun _ hu => hs.trans hu.1

/-- Constant-rate mass action has polynomial, hence continuous, velocity. -/
theorem IsGlobalForwardSolution.massAction_caratheodory {k : Rates R}
    (h : IsGlobalForwardSolution (N.massActionVF k) x₀ x) :
    IsCaratheodoryForwardSolution (fun _ => N.massActionVF k) x₀ x := by
  have hf : Continuous (N.massActionVF k) := by
    apply continuous_pi
    intro i
    simp_rw [N.massActionVF_apply, monomial]
    fun_prop
  exact h.caratheodory (hf.comp_continuousOn fun t ht => (h.1.2 t ht).continuousWithinAt)

/-- Reaction-column orthogonality suffices even with time-dependent rates. -/
theorem IsCaratheodoryForwardSolution.massAction_conservation {k : TimeVaryingRates R}
    (h : IsCaratheodoryForwardSolution (fun t => N.massActionVF (k t)) x₀ x)
    (c : S → ℝ) (hc : ∀ r, dotProduct c (N.rxnVec r) = 0)
    {t : ℝ} (ht : 0 ≤ t) : dotProduct c (x t) = dotProduct c (x 0) := by
  refine h.conservation c (Eventually.of_forall fun τ => ?_) ht
  rw [N.massActionVF_eq_sum, dotProduct_sum]
  simp only [dotProduct_smul, hc, smul_zero, Finset.sum_const_zero]


noncomputable section


open Chemlib.Foundations MeasureTheory Set

/-- Stoichiometric conservation for measurable flux trajectories without a classical
derivative at every time. -/
theorem IsCaratheodoryForwardSolution.stoich_conservation
    {M S R : Type*} [Fintype S] [Fintype R] [StoichiometricSystem M S R]
    (m : M) (v : ℝ → (S → ℝ) → R → ℝ) {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (h : IsCaratheodoryForwardSolution (fun t z => StoichiometricSystem.change m (v t z)) x₀ x)
    {w : S → ℝ} (hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (StoichiometricSystem.ν m))) {t : ℝ} (ht : 0 ≤ t) :
    dotProduct w (x t) = dotProduct w x₀ := by
  rw [← h.initial]
  exact h.conservation w (Filter.Eventually.of_forall fun _ =>
    StoichiometricSystem.conserved m hw _) ht

end

end Chemlib.Dynamics
