/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore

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

universe uC uR

/-- A family of labelled networks with positive mass-action constants. -/
class ReactionNetworkSystem (N : Type*) (S : outParam Type*) [Fintype S] [DecidableEq S] where
  /-- Complex labels for each network. -/
  ComplexLabel : N → Type uC
  /-- Directed channel labels for each network. -/
  ReactionLabel : N → Type uR
  [finiteC : ∀ n, Fintype (ComplexLabel n)]
  [finiteR : ∀ n, Fintype (ReactionLabel n)]
  [decC : ∀ n, DecidableEq (ComplexLabel n)]
  [decR : ∀ n, DecidableEq (ReactionLabel n)]
  /-- Stoichiometry and directed incidence data. -/
  toNetwork : (n : N) → ReactionNetwork S (ComplexLabel n) (ReactionLabel n)
  /-- Rate constant in the chosen concentration and time units. -/
  rateConst : (n : N) → ReactionLabel n → ℝ
  /-- Every labelled channel is active at positive concentrations. -/
  rateConst_pos : ∀ n r, 0 < rateConst n r

attribute [instance_reducible, instance] ReactionNetworkSystem.finiteC ReactionNetworkSystem.finiteR
  ReactionNetworkSystem.decC ReactionNetworkSystem.decR

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S] (n : N)

/-- Deficiency is a subspace dimension. -/
theorem deficiency_nonneg : 0 ≤ (toNetwork n).deficiency := Nat.zero_le _

/-- Zero deficiency means the complex map kills no nonzero incidence vector. -/
theorem deficiency_eq_zero_iff : (toNetwork n).deficiency = 0 ↔
    LinearMap.ker (toNetwork n).complexMap ⊓ LinearMap.range (toNetwork n).incidenceMap = ⊥ :=
  Submodule.finrank_eq_zero

/-- Every reaction stays within one undirected linkage class. -/
theorem linkageClass_eq (r : ReactionLabel n) :
    (toNetwork n).linkageClassOf ((toNetwork n).source r) =
      (toNetwork n).linkageClassOf ((toNetwork n).target r) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨r, rfl, rfl⟩)

/-- The number of linkage classes cannot exceed the number of complex labels. -/
theorem numLinkageClasses_le : (toNetwork n).numLinkageClasses ≤ Fintype.card (ComplexLabel n) := by
  simpa [ReactionNetwork.numLinkageClasses] using
    Nat.card_le_card_of_surjective (toNetwork n).linkageClassOf Quotient.mk_surjective

/-- Weak reversibility places both endpoints in the same strong linkage class. -/
theorem strongClass_eq (h : (toNetwork n).IsWeaklyReversible) (r : ReactionLabel n) :
    (toNetwork n).strongClassOf ((toNetwork n).source r) =
      (toNetwork n).strongClassOf ((toNetwork n).target r) :=
  Quotient.sound ⟨Relation.ReflTransGen.single ⟨r, rfl, rfl⟩, h r⟩

/-- Mass-action rate of a single channel. -/
def massActionFlux (c : S → ℝ) (r : ReactionLabel n) :=
  rateConst n r * ∏ i, c i ^ (toNetwork n).complexVec ((toNetwork n).source r) i

/-- At positive concentrations all channel fluxes are positive. -/
theorem massActionFlux_pos {c : S → ℝ} (hc : IsPos c) (r : ReactionLabel n) :
    0 < massActionFlux n c r :=
  mul_pos (rateConst_pos n r) (Finset.prod_pos fun i _ => pow_pos (hc i) _)

/-- The rate law preserves nonnegativity of channel fluxes on the boundary. -/
theorem massActionFlux_nonneg {c : S → ℝ} (hc : ∀ i, 0 ≤ c i) (r : ReactionLabel n) :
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

noncomputable section

namespace Chemlib.Kinetics

variable {S : Type*} [Fintype S] [DecidableEq S]

namespace ReactionNetworkSystem

variable {N : Type*} [ReactionNetworkSystem N S] (a : N) (x : S → ℝ)

/-- Species velocity as a scalar sum of signed channel contributions. -/
theorem coordinate_flux (i : S) :
    netFlux a x i = ∑ j, massActionFlux a x j * (toNetwork a).rxnVec j i := by
  rw [netFlux_eq_sum, Finset.sum_apply]
  rfl

/-- A species never consumed in net stoichiometry has nonnegative production. -/
theorem production_nonneg (i : S) (hx : ∀ j, 0 ≤ x j)
    (h : ∀ j, 0 ≤ (toNetwork a).rxnVec j i) : 0 ≤ netFlux a x i := by
  rw [coordinate_flux]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (massActionFlux_nonneg a hx j) (h j)

/-- Species unchanged in every channel are constant reservoirs. -/
theorem reservoir_flux (i : S) (h : ∀ j, (toNetwork a).rxnVec j i = 0) :
    netFlux a x i = 0 := by
  simp [coordinate_flux, h]

/-- With unit activities the channel coefficients are directly observable. -/
theorem unit_flux (j : ReactionLabel a) :
    massActionFlux a (fun _ => 1) j = rateConst a j := by
  simp [massActionFlux]

/-- A mechanism with all channels inactive is stationary. -/
theorem steady_of_inactive (h : ∀ j, massActionFlux a x j = 0) : netFlux a x = 0 := by
  simp [netFlux_eq_sum, h]

end ReactionNetworkSystem

end Chemlib.Kinetics

end

noncomputable section

namespace Chemlib.Kinetics

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S]

/-- Extent per volume for a single channel frozen over one time step. -/
def channelStep [ReactionNetworkSystem N S] (n : N) (x : S → ℝ)
    (r : ReactionLabel n) (dt : Quantity (base .time)) : Quantity Concentration :=
  Quantity.cast (by dim_eq) ((⟨massActionFlux n x r⟩ : Quantity ReactionRate) * dt)

/-- Scalar extent per volume in SI coordinates. -/
@[chemlib_simp] theorem channelStep_value [ReactionNetworkSystem N S] (n : N) (x : S → ℝ)
    (r : ReactionLabel n) (dt : Quantity (base .time)) :
    (channelStep n x r dt).value = massActionFlux n x r * dt.value := rfl

/-- Converting a channel step agrees with multiplying the converted rate and duration. -/
@[chemlib_simp] theorem toUnits_channelStep [ReactionNetworkSystem N S] (n : N)
    (u : UnitScale) (x : S → ℝ)
    (r : ReactionLabel n) (dt : Quantity (base .time)) :
    toUnits u (channelStep n x r dt) =
      toUnits u (⟨massActionFlux n x r⟩ : Quantity ReactionRate) * toUnits u dt := by
  unfold channelStep
  chemlib_units

/-- Positive states and durations give strictly positive extent per volume. -/
theorem channelStep_pos [ReactionNetworkSystem N S] (n : N) {x : S → ℝ} (h : IsPos x)
    (r : ReactionLabel n) (dt : Quantity (base .time)) (ht : 0 < dt.value) :
    0 < (channelStep n x r dt).value := by
  rw [channelStep_value]
  have hf := massActionFlux_pos n h r
  chemlib_pos

end ReactionNetworkSystem

end Chemlib.Kinetics

end

noncomputable section

namespace Chemlib.Bridges

open Kinetics Kinetics.ReactionNetworkSystem

namespace NetworkRates

variable {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
  (n : N) (x : S → ℝ) (i j : ReactionLabel n)

/-- Ratio of positive channel fluxes. -/
theorem ratio_pos (hx : IsPos x) : 0 < massActionFlux n x i / massActionFlux n x j :=
  div_pos (massActionFlux_pos n hx i) (massActionFlux_pos n hx j)

/-- Equality of two rates can be checked with a dimensionless ratio. -/
theorem balance_iff (hx : IsPos x) :
    massActionFlux n x i / massActionFlux n x j = 1 ↔
      massActionFlux n x i = massActionFlux n x j :=
  div_eq_one_iff_eq (massActionFlux_pos n hx j).ne'

/-- Branches from a common source have the same concentration factor. -/
theorem branch_cross (h : (toNetwork n).source i = (toNetwork n).source j) :
    massActionFlux n x i * rateConst n j = massActionFlux n x j * rateConst n i := by
  unfold massActionFlux
  rw [h]
  ring

/-- The branching ratio is independent of positive activities. -/
theorem branch_ratio (hx : IsPos x) (h : (toNetwork n).source i = (toNetwork n).source j) :
    massActionFlux n x i / massActionFlux n x j = rateConst n i / rateConst n j := by
  apply (div_eq_div_iff (massActionFlux_pos n hx j).ne' (rateConst_pos n j).ne').mpr
  rw [branch_cross n x i j h, mul_comm]

/-- Balanced opposing channels cancel in the species velocity. -/
theorem pair_cancel (h : massActionFlux n x i = massActionFlux n x j)
    (hv : (toNetwork n).rxnVec i = -(toNetwork n).rxnVec j) :
    massActionFlux n x i • (toNetwork n).rxnVec i +
      massActionFlux n x j • (toNetwork n).rxnVec j = 0 := by
  simp [h, hv]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Extent accumulated at a frozen channel flux in a well-mixed volume. -/
def channelExtent (v : Quantity Volume) (dt : Quantity (base .time)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((⟨massActionFlux n x i⟩ : Quantity ReactionRate) * v * dt)

/-- Converting a frozen-rate extent uses the same volume and time scales. -/
@[chemlib_simp] theorem channelExtent_units (u : UnitScale) (v : Quantity Volume)
    (dt : Quantity (base .time)) :
    toUnits u (channelExtent n x i v dt) =
      toUnits u (⟨massActionFlux n x i⟩ : Quantity ReactionRate) * toUnits u v * toUnits u dt := by
  unfold channelExtent
  chemlib_units

/-- Common-source branching fixes the extent ratio for any positive exposure. -/
theorem extent_ratio (u : UnitScale) (v : Quantity Volume) (dt : Quantity (base .time))
    (hv : 0 < v.value) (ht : 0 < dt.value) (hx : IsPos x)
    (h : (toNetwork n).source i = (toNetwork n).source j) :
    toUnits u (channelExtent n x i v dt) / toUnits u (channelExtent n x j v dt) =
      rateConst n i / rateConst n j := by
  rw [dimensionless_ratio_unit_invariant]
  simp only [channelExtent, Quantity.cast_value, Quantity.mul_value,
    mul_div_mul_right _ _ ht.ne', mul_div_mul_right _ _ hv.ne', branch_ratio n x i j hx h]

end NetworkRates

end Chemlib.Bridges

end
