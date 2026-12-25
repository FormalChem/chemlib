/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Kinetics.Network
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets

/-!
# Finite mass-action systems

## Physical scope

Complex and reaction counts may vary between networks. The rate law uses concentrations
in fixed coherent units. Relative entropy compares positive states. Its static minimum
alone asserts neither existence of a balanced state nor convergence of trajectories.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Kinetics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- A family of labelled networks with positive mass-action constants. -/
class ReactionNetworkSystem (N : Type*) (S : outParam Type*) [Fintype S] [DecidableEq S] where
  /-- Number of labelled complexes. -/
  complexCount : N → ℕ
  /-- Number of labelled reaction channels. -/
  reactionCount : N → ℕ
  /-- Stoichiometry and directed incidence data. -/
  toNetwork : (n : N) → ReactionNetwork S (Fin (complexCount n)) (Fin (reactionCount n))
  /-- Rate constant in the chosen concentration and time units. -/
  rateConst : (n : N) → Fin (reactionCount n) → ℝ
  /-- Every labelled channel is active at positive concentrations. -/
  rateConst_pos : ∀ n r, 0 < rateConst n r

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S] (n : N)

/-- Deficiency is a subspace dimension. -/
theorem deficiency_nonneg : 0 ≤ (toNetwork n).deficiency := Nat.zero_le _

/-- Zero deficiency means the complex map kills no nonzero incidence vector. -/
theorem deficiency_eq_zero_iff : (toNetwork n).deficiency = 0 ↔
    LinearMap.ker (toNetwork n).complexMap ⊓ LinearMap.range (toNetwork n).incidenceMap = ⊥ :=
  Submodule.finrank_eq_zero

/-- Every reaction stays within one undirected linkage class. -/
theorem linkageClass_eq (r : Fin (reactionCount n)) :
    (toNetwork n).linkageClassOf ((toNetwork n).source r) =
      (toNetwork n).linkageClassOf ((toNetwork n).target r) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨r, rfl, rfl⟩)

/-- The number of linkage classes cannot exceed the number of complex labels. -/
theorem numLinkageClasses_le : (toNetwork n).numLinkageClasses ≤ complexCount n := by
  simpa [ReactionNetwork.numLinkageClasses] using
    Nat.card_le_card_of_surjective (toNetwork n).linkageClassOf Quotient.mk_surjective

/-- Weak reversibility places both endpoints in the same strong linkage class. -/
theorem strongClass_eq (h : (toNetwork n).IsWeaklyReversible) (r : Fin (reactionCount n)) :
    (toNetwork n).strongClassOf ((toNetwork n).source r) =
      (toNetwork n).strongClassOf ((toNetwork n).target r) :=
  Quotient.sound ⟨Relation.ReflTransGen.single ⟨r, rfl, rfl⟩, h r⟩

/-- Mass-action rate of a single channel. -/
def massActionFlux (c : S → ℝ) (r : Fin (reactionCount n)) :=
  rateConst n r * ∏ i, c i ^ (toNetwork n).complexVec ((toNetwork n).source r) i

/-- At positive concentrations all channel fluxes are positive. -/
theorem massActionFlux_pos {c : S → ℝ} (hc : IsPos c) (r : Fin (reactionCount n)) :
    0 < massActionFlux n c r :=
  mul_pos (rateConst_pos n r) (Finset.prod_pos fun i _ => pow_pos (hc i) _)

/-- The rate law preserves nonnegativity of channel fluxes on the boundary. -/
theorem massActionFlux_nonneg {c : S → ℝ} (hc : ∀ i, 0 ≤ c i) (r : Fin (reactionCount n)) :
    0 ≤ massActionFlux n c r :=
  mul_nonneg (rateConst_pos n r).le (Finset.prod_nonneg fun i _ => pow_nonneg (hc i) _)

/-- Species production from the net complex inflows. -/
def netFlux (c : S → ℝ) :=
  (toNetwork n).complexMap ((toNetwork n).incidenceMap (massActionFlux n c))

/-- Positive concentrations with equal total inflow and outflow at each complex. -/
def IsComplexBalanced (c : S → ℝ) : Prop :=
  IsPos c ∧ (toNetwork n).incidenceMap (massActionFlux n c) = 0

/-- Complex balance implies stationarity of every species. -/
theorem steady_of_complexBalanced {c : S → ℝ} (h : IsComplexBalanced n c) : netFlux n c = 0 := by
  rw [netFlux, h.2, map_zero]

/-- At zero deficiency a positive steady state is complex balanced. -/
theorem complexBalanced_of_steady {c : S → ℝ} (hc : IsPos c)
    (hd : (toNetwork n).deficiency = 0) (hs : netFlux n c = 0) : IsComplexBalanced n c := by
  refine ⟨hc, ?_⟩
  have hm : (toNetwork n).incidenceMap (massActionFlux n c) ∈
      LinearMap.ker (toNetwork n).complexMap ⊓ LinearMap.range (toNetwork n).incidenceMap :=
    ⟨hs, _, rfl⟩
  rw [(deficiency_eq_zero_iff n).mp hd] at hm
  exact hm

/-- Expanding incidence yields the usual stoichiometric rate equation. -/
theorem netFlux_eq_sum (c : S → ℝ) :
    netFlux n c = ∑ r, massActionFlux n c r • (toNetwork n).rxnVec r := by
  change (toNetwork n).complexMap
    (∑ r, massActionFlux n c r • (toNetwork n).incidenceColumn r) = _
  simp only [map_sum, map_smul, ReactionNetwork.complexMap_incidenceColumn]

/-- The instantaneous velocity belongs to the stoichiometric subspace. -/
theorem netFlux_mem (c : S → ℝ) : netFlux n c ∈ (toNetwork n).stoichSubspace := by
  rw [netFlux_eq_sum]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))

/-- A conservation vector annihilating the reaction columns annihilates the velocity. -/
theorem conservation (c ℓ : S → ℝ) (h : ∀ r, dotProduct ℓ ((toNetwork n).rxnVec r) = 0) :
    dotProduct ℓ (netFlux n c) = 0 := by
  rw [netFlux_eq_sum, dotProduct_sum]
  simp only [dotProduct_smul, h, smul_zero, Finset.sum_const_zero]

/-- Horn–Jackson relative entropy with reference concentration first. -/
def hornJacksonEnergy (ref c : S → ℝ) :=
  ∑ i, (c i * Real.log (c i / ref i) - c i + ref i)

private theorem term_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < a * Real.log (a / b) - a + b := by
  have h := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hb ha) (mt (div_eq_one_iff_eq ha.ne').mp hne.symm)) ha
  rw [Real.log_div hb.ne' ha.ne', mul_sub a (b / a), mul_div_cancel₀ _ ha.ne'] at h
  rw [Real.log_div ha.ne' hb.ne']
  linarith

private theorem term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  by_cases h : a = b
  · simp [h, hb.ne']
  exact (term_pos ha hb h).le

omit [DecidableEq S] in
/-- Relative entropy is nonnegative throughout the positive orthant. -/
theorem hornJacksonEnergy_nonneg {ref c : S → ℝ} (hr : IsPos ref) (hc : IsPos c) :
    0 ≤ hornJacksonEnergy ref c :=
  Finset.sum_nonneg fun i _ => term_nonneg (hc i) (hr i)

omit [DecidableEq S] in
/-- Only the reference state has zero relative entropy. -/
theorem hornJacksonEnergy_eq_zero_iff {ref c : S → ℝ} (hr : IsPos ref) (hc : IsPos c) :
    hornJacksonEnergy ref c = 0 ↔ c = ref := by
  constructor
  · intro h
    funext i
    by_contra hn
    exact (term_pos (hc i) (hr i) hn).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg (hc j) (hr j))).mp h i
        (Finset.mem_univ i))
  · rintro rfl
    simp [hornJacksonEnergy, (hc _).ne']

/-- A balanced reference strictly minimizes the energy over all positive concentrations. -/
theorem energy_pos_of_complexBalanced {ref c : S → ℝ} (hr : IsComplexBalanced n ref)
    (hc : IsPos c) (hne : c ≠ ref) : 0 < hornJacksonEnergy ref c :=
  lt_of_le_of_ne (hornJacksonEnergy_nonneg hr.1 hc)
    (Ne.symm (mt (hornJacksonEnergy_eq_zero_iff hr.1 hc).mp hne))

/-- Species production per volume per time. -/
def rateQuantity (c : S → ℝ) (i : S) : Quantity ReactionRate := ⟨netFlux n c i⟩

/-- Rate times elapsed time has concentration dimension. -/
theorem rate_time_dim : ReactionRate + base .time = Concentration := by dim_eq

/-- Concentration increment for a rate held fixed during the step. -/
def concentrationStep (c : S → ℝ) (i : S) (dt : Quantity (base .time)) : Quantity Concentration :=
  Quantity.cast rate_time_dim (rateQuantity n c i * dt)

/-- Complex balance gives zero concentration increment for any step length. -/
theorem concentrationStep_eq_zero {c : S → ℝ} (h : IsComplexBalanced n c) (i : S)
    (dt : Quantity (base .time)) : concentrationStep n c i dt = (0 : Quantity Concentration) := by
  apply Quantity.ext
  change netFlux n c i * dt.value = 0
  rw [steady_of_complexBalanced n h]
  exact zero_mul _

/-- The constant-rate increment scales coherently with time and rate. -/
theorem toUnits_concentrationStep (u : UnitScale) (c : S → ℝ) (i : S)
    (dt : Quantity (base .time)) : toUnits u (concentrationStep n c i dt) =
      toUnits u (rateQuantity n c i) * toUnits u dt := by
  rw [concentrationStep, toUnits_cast, toUnits_mul]

end ReactionNetworkSystem

end Chemlib.Kinetics
