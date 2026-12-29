module

public import Chemlib.Kinetics.MassAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real and integer complexes

A source vector specifies both reaction orders and the source contribution to
stoichiometry. Negative or fractional orders are interpreted on the positive orthant.
The dimensional rate law uses activities relative to a reference concentration.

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

namespace Chemlib.Kinetics

open Finset Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge

/-- Real complexes permit fractional orders and inhibition by negative orders. -/
structure ReactionNetworkR (S C R : Type*) where
  /-- Real coefficient of each species in each complex. -/
  complexVecR : C → S → ℝ
  /-- Source label. -/
  source : R → C
  /-- Product label. -/
  target : R → C

/-- Signed integral complexes, without a nonnegativity restriction. -/
structure ReactionNetworkZ (S C R : Type*) where
  /-- Integer coefficient of each species in each complex. -/
  complexVecZ : C → S → ℤ
  /-- Source label. -/
  source : R → C
  /-- Product label. -/
  target : R → C

variable {S C R : Type*}

/-- Extend signed coefficients to the reals without changing the reaction graph. -/
def ReactionNetworkZ.toRealNetwork (N : ReactionNetworkZ S C R) : ReactionNetworkR S C R :=
  ⟨fun c i => N.complexVecZ c i, N.source, N.target⟩

/-- Product of real powers of the concentration coordinates. -/
def monomialR [Fintype S] (y x : S → ℝ) : ℝ := ∏ i, x i ^ y i

/-- Strict positivity is preserved for arbitrary real orders. -/
theorem monomialR_pos [Fintype S] (y : S → ℝ) {x : S → ℝ} (hx : IsPos x) :
    0 < monomialR y x := prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _

namespace ReactionNetworkR

variable (N : ReactionNetworkR S C R)

/-- Signed change in species per unit reaction extent. -/
def rxnVec (r : R) : S → ℝ := N.complexVecR (N.target r) - N.complexVecR (N.source r)

/-- The subspace of possible concentration changes. -/
def stoichSubspace := Submodule.span ℝ (Set.range N.rxnVec)

/-- Each directed reaction has a directed return path. -/
def IsWeaklyReversible : Prop :=
  ∀ r, Relation.ReflTransGen (fun a b => ∃ e, N.source e = a ∧ N.target e = b)
    (N.target r) (N.source r)

/-- Rate of one reaction in activity coordinates. -/
def massActionFluxR [Fintype S] (k : Rates R) (x : S → ℝ) (r : R) : ℝ :=
  k r * monomialR (N.complexVecR (N.source r)) x

/-- Positive coefficients and activities yield positive fluxes for all orders. -/
theorem massActionFluxR_pos [Fintype S] {k : Rates R} (hk : PosRates k)
    {x : S → ℝ} (hx : IsPos x) (r : R) : 0 < N.massActionFluxR k x r :=
  mul_pos (hk r) (monomialR_pos _ hx)

/-- Species velocity as the sum of signed reaction contributions. -/
def massActionVFR [Fintype S] [Fintype R] (k : Rates R) (x : S → ℝ) : S → ℝ :=
  ∑ r, N.massActionFluxR k x r • N.rxnVec r

/-- Real complex composition as a linear map on complex fluxes. -/
def complexMap [Fintype C] := ReactionNetwork.columnMap N.complexVecR

/-- Incidence columns depend only on reaction endpoints. -/
def incidenceMap [DecidableEq C] [Fintype R] :=
  ReactionNetwork.columnMap (fun r =>
    (Pi.single (N.target r) 1 - Pi.single (N.source r) 1 : C → ℝ))

/-- Dimension of the part of the incidence image invisible to the species map. -/
def deficiency [Fintype C] [DecidableEq C] [Fintype R] :=
  Module.finrank ℝ (LinearMap.ker N.complexMap ⊓ LinearMap.range N.incidenceMap :
    Submodule ℝ (C → ℝ))

/-- Positive activities and zero net flux at each complex. -/
def IsComplexBalanced [Fintype S] [DecidableEq C] [Fintype R] (k : Rates R) (x : S → ℝ) :=
  IsPos x ∧ N.incidenceMap (N.massActionFluxR k x) = 0

/-- The species velocity factors through complex flux balance. -/
theorem massActionVFR_eq_map [Fintype S] [Fintype C] [DecidableEq C] [Fintype R]
    (k : Rates R) (x : S → ℝ) :
    N.massActionVFR k x = N.complexMap (N.incidenceMap (N.massActionFluxR k x)) := by
  change _ = N.complexMap (∑ r, N.massActionFluxR k x r •
    (Pi.single (N.target r) 1 - Pi.single (N.source r) 1))
  simp only [map_sum, map_smul, map_sub, complexMap, ReactionNetwork.columnMap_single,
    massActionVFR, rxnVec]

/-- Complex balance implies zero species velocity for real coefficients. -/
theorem IsComplexBalanced.stationary [Fintype S] [Finite C] [DecidableEq C] [Fintype R]
    {k : Rates R} {x : S → ℝ} (h : N.IsComplexBalanced k x) : N.massActionVFR k x = 0 := by
  let := Fintype.ofFinite C
  rw [N.massActionVFR_eq_map, h.2, map_zero]

/-- A dimensional rate coefficient is multiplied only by dimensionless powers. -/
def channelRate [Fintype S] (k : R → Quantity ReactionRate) (c : S → Quantity Concentration)
    (ref : Quantity Concentration) (r : R) : Quantity ReactionRate :=
  monomialR (N.complexVecR (N.source r)) (fun i => (sameDimRatio (c i) ref).value) • k r

/-- The scalar rate law uses concentrations normalized by the common standard state. -/
theorem channelRate_value [Fintype S] (k : R → Quantity ReactionRate)
    (c : S → Quantity Concentration) (ref : Quantity Concentration) (r : R) :
    (N.channelRate k c ref r).value =
      N.massActionFluxR (fun e => (k e).value) (fun i => (c i).value / ref.value) r :=
  mul_comm _ _

/-- Positive dimensional inputs keep every fractional power in its physical domain. -/
theorem channelRate_pos [Fintype S] {k : R → Quantity ReactionRate} (hk : ∀ r, 0 < k r)
    {c : S → Quantity Concentration} (hc : ∀ i, 0 < c i)
    {ref : Quantity Concentration} (hr : 0 < ref) (r : R) :
    0 < (N.channelRate k c ref r).value := by
  rw [N.channelRate_value]
  exact N.massActionFluxR_pos (fun e => hk e) (fun i => div_pos (hc i) hr) r

end ReactionNetworkR

/-- Integer exponents give the ordinary signed power law. -/
theorem ReactionNetworkZ.massActionFluxR_eq_zpow [Fintype S] (N : ReactionNetworkZ S C R)
    (k : Rates R) (x : S → ℝ) (r : R) :
    N.toRealNetwork.massActionFluxR k x r =
      k r * ∏ i, x i ^ N.complexVecZ (N.source r) i := by
  simp [ReactionNetworkR.massActionFluxR, monomialR, toRealNetwork, Real.rpow_intCast]

namespace ReactionNetwork

variable [Fintype S] [Fintype C] [Fintype R] [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R)

/-- Extend natural multiplicities by the canonical scalar inclusion. -/
def toRealNetwork : ReactionNetworkR S C R :=
  ⟨fun c i => N.complexVec c i, N.source, N.target⟩

/-- Extending the scalars leaves the reaction vectors unchanged. -/
theorem toRealNetwork_rxnVec (r : R) : N.toRealNetwork.rxnVec r = N.rxnVec r := rfl

/-- The two definitions of deficiency agree. -/
theorem toRealNetwork_deficiency : N.toRealNetwork.deficiency = N.deficiency := rfl

/-- Weak reversibility depends only on the labeled graph. -/
theorem toRealNetwork_weaklyReversible :
    N.toRealNetwork.IsWeaklyReversible ↔ N.IsWeaklyReversible := Iff.rfl

/-- Natural real powers agree with the original channel monomials everywhere. -/
theorem massActionFluxR_ofNatNetwork (k : Rates R) (x : S → ℝ) (r : R) :
    N.toRealNetwork.massActionFluxR k x r = k r * monomial (N.complexVec (N.source r)) x := by
  simp [ReactionNetworkR.massActionFluxR, monomialR, monomial, toRealNetwork, Real.rpow_natCast]

/-- The natural specialization even extends to the boundary of the orthant. -/
theorem massActionVFR_eq_massActionVF (k : Rates R) :
    N.toRealNetwork.massActionVFR k = N.massActionVF k := by
  funext x
  simp only [ReactionNetworkR.massActionVFR, N.massActionVF_eq_sum, N.massActionFluxR_ofNatNetwork,
    N.toRealNetwork_rxnVec]

/-- On positive states the generalized law exactly recovers natural mass action. -/
theorem massActionVFR_ofNatNetwork (k : Rates R) {x : S → ℝ} (_hx : IsPos x) :
    N.toRealNetwork.massActionVFR k x = N.massActionVF k x :=
  congrFun (N.massActionVFR_eq_massActionVF k) x

/-- Complex balance is preserved and reflected by scalar extension. -/
theorem toRealNetwork_complexBalanced (k : Rates R) (x : S → ℝ) :
    N.toRealNetwork.IsComplexBalanced k x ↔ N.IsComplexBalanced k x := by
  have eq := funext (N.massActionFluxR_ofNatNetwork k x)
  rw [ReactionNetworkR.IsComplexBalanced, eq]
  rfl

end ReactionNetwork

noncomputable section


open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations

variable {S C R : Type*} [Fintype R]

/-- Signed complexes act by the integer difference of target and source. -/
instance signedStoichiometry : StoichiometricSystem (ReactionNetworkZ S C R) S R where
  ν N i r := N.complexVecZ (N.target r) i - N.complexVecZ (N.source r) i
  change N v := ∑ r, v r • N.toRealNetwork.rxnVec r
  balance N v := by
    funext i
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    change v r * N.toRealNetwork.rxnVec r i =
      ((N.complexVecZ (N.target r) i - N.complexVecZ (N.source r) i : ℤ) : ℝ) * v r
    simp [ReactionNetworkZ.toRealNetwork, ReactionNetworkR.rxnVec, mul_comm]

/-- Channel rate density from the amount converted per unit time. -/
def volumetricRate
    (flow : Quantity (base .amount - base .time)) (V : Quantity Volume) :
    Quantity ReactionRate :=
  Quantity.cast (by dim_eq) (flow / V)

/-- SI value of the channel rate density from the amount converted per unit time. -/
@[chemlib_simp] theorem volumetricRate_value
    (flow : Quantity (base .amount - base .time)) (V : Quantity Volume) :
    (volumetricRate flow V).value =
      flow.value / V.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_volumetricRate (u : UnitScale)
    (flow : Quantity (base .amount - base .time)) (V : Quantity Volume) :
    toUnits u (volumetricRate flow V) =
      toUnits u flow / toUnits u V := by
  unfold volumetricRate
  chemlib_units

end

end Chemlib.Kinetics

set_option linter.hashCommand false in
#lint only docBlame
