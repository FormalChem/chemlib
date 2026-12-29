module

public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Bridges.LatticeClosureIteration
public import Chemlib.Kinetics.Network
public import Chemlib.Kinetics.MassAction

/-!
# Greatest siphons on finite species sets

A nonnegative stationary state with positive rate constants can lose species only
inside a siphon. This is a restriction on equilibria, without a dynamical convergence
or uniform lower-bound assumption.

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

namespace Chemlib.Kinetics.ReactionNetwork

open Finset Chemlib.Foundations.LatticeClosureIteration Chemlib.Foundations.Units

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- One pruning step on finite sets, transported from the powerset order. -/
def siphonPrune (W : Finset S) : Finset S →o Finset S where
  toFun X := (siphonStep N W X).toFinite.toFinset
  monotone' _ _ h := by
    intro i hi
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact (siphonStep N W).monotone (Finset.coe_subset.mpr h) hi

/-- Every finite iterate agrees with the corresponding set iterate. -/
theorem coe_siphonPrune_iterate (W X : Finset S) (n : ℕ) :
    (↑((N.siphonPrune W)^[n] X) : Set S) = (siphonStep N W)^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (↑(siphonStep N W _).toFinite.toFinset : Set S) = _
    rw [Set.Finite.coe_toFinset, ih]

/-- After at most the number of species many steps the remaining set is a siphon. -/
def greatestSiphon (W : Finset S) : Finset S := (N.siphonPrune W)^[Nat.card S] W

/-- The finite iteration computes the greatest fixed point of the support contraction. -/
theorem coe_greatestSiphon (W : Finset S) :
    (N.greatestSiphon W : Set S) = (siphonStep N W).gfp := by
  rw [greatestSiphon, N.coe_siphonPrune_iterate, siphon_iterate_eq_gfp]

/-- The result contains every siphon in W and is itself a siphon in W. -/
theorem greatestSiphon_isGreatest (W : Finset S) :
    IsGreatest {X : Finset S | X ⊆ W ∧ N.IsSiphon X} (N.greatestSiphon W) := by
  have h := siphon_gfp_isGreatest N W
  rw [← N.coe_greatestSiphon] at h
  have eq (X : Finset S) : Siphon N (↑X : Set S) ↔ N.IsSiphon X := by
    simp [Siphon]
  exact ⟨⟨Finset.coe_subset.mp h.1.1, (eq _).mp h.1.2⟩, fun X hx =>
    Finset.coe_subset.mp (h.2 ⟨Finset.coe_subset.mpr hx.1, (eq X).mpr hx.2⟩)⟩

/-- No further deletion occurs after the species bound. -/
theorem siphonPrune_fixed (W : Finset S) :
    N.siphonPrune W (N.greatestSiphon W) = N.greatestSiphon W := by
  apply Finset.coe_injective
  change (↑(siphonStep N W (N.greatestSiphon W)).toFinite.toFinset : Set S) = _
  rw [Set.Finite.coe_toFinset, N.coe_greatestSiphon, OrderHom.map_gfp]

/-- A missing species cannot be produced at positive flux in a stationary state. -/
theorem zeroSet_isSiphon {k : Rates R} (hk : PosRates k) {x : S → ℝ} (hx : ∀ i, 0 ≤ x i)
    (he : N.massActionVF k x = 0) : N.IsSiphon (univ.filter fun i => x i = 0) := by
  intro r h
  obtain ⟨i, hi, ht⟩ := h
  have hzero := (mem_filter.mp hi).2
  let v := fun e => k e * monomial (N.complexVec (N.source e)) x
  have zero (e) (hs : N.complexVec (N.source e) i ≠ 0) : v e = 0 := by
    have hm : monomial (N.complexVec (N.source e)) x = 0 :=
      prod_eq_zero (mem_univ i) (by rw [hzero, zero_pow hs])
    exact mul_eq_zero_of_right _ hm
  have nonneg (e) (_ : e ∈ univ) : 0 ≤ v e * N.rxnVec e i := by
    by_cases hs : N.complexVec (N.source e) i = 0
    · exact mul_nonneg (mul_nonneg (hk _).le (prod_nonneg fun j _ => pow_nonneg (hx j) _))
        (by simp [rxnVec, hs])
    simp [zero e hs]
  have sumzero : ∑ e, v e * N.rxnVec e i = 0 := by
    rw [N.massActionVF_eq_sum] at he
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun he i
  by_contra no
  have absent (j) (hj : x j = 0) : N.complexVec (N.source r) j = 0 :=
    Nat.eq_zero_of_not_pos fun hp => no ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, hp⟩
  have hp : 0 < v r := by
    refine mul_pos (hk r) (prod_pos fun j _ => ?_)
    rcases (hx j).eq_or_lt with hz | pos
    · rw [absent j hz.symm, pow_zero]
      exact one_pos
    exact pow_pos pos _
  have hv : 0 < N.rxnVec r i := by simpa [rxnVec, absent i hzero] using ht
  exact (mul_pos hp hv).ne' ((sum_eq_zero_iff_of_nonneg nonneg).mp sumzero r (mem_univ r))

/-- If species outside W persist at a nonnegative equilibrium, every species pruned
from W must also have strictly positive concentration there. -/
theorem concentration_persistence (W : Finset S) (c : S → Quantity Concentration)
    (hc : ∀ i, 0 ≤ c i) (hout : ∀ i ∉ W, 0 < c i)
    {k : Rates R} (hk : PosRates k) (he : N.massActionVF k (fun i => (c i).value) = 0)
    (i : S) (hi : i ∉ N.greatestSiphon W) : 0 < c i := by
  have hz := N.zeroSet_isSiphon hk (fun j => hc j) he
  have sub : (univ.filter fun j => (c j).value = 0) ⊆ W := by
    intro j hj
    by_contra hn
    exact (show 0 < (c j).value from hout j hn).ne' (mem_filter.mp hj).2
  refine lt_of_le_of_ne (hc i) fun eq => hi ((N.greatestSiphon_isGreatest W).2 ⟨sub, hz⟩ ?_)
  exact mem_filter.mpr ⟨mem_univ _, congrArg Quantity.value eq.symm⟩

open Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics.ReactionNetworkSystem

variable {M : Type*} [ReactionNetworkSystem M S] (m : M)

/-- Away from a greatest siphon, a stationary state supports every channel whose
reactants lie entirely outside that siphon. -/
theorem flux_pos_outside_siphon (W : Finset S) (c : S → Quantity Concentration)
    (hc : ∀ i, 0 ≤ c i) (hout : ∀ i ∉ W, 0 < c i)
    (hs : netFlux m (fun i => (c i).value) = 0)
    (r : ReactionLabel m)
    (hr : ∀ i ∈ (toNetwork m).greatestSiphon W,
      (toNetwork m).complexVec ((toNetwork m).source r) i = 0) :
    0 < massActionFlux m (fun i => (c i).value) r := by
  refine mul_pos (rateConst_pos m r) (Finset.prod_pos fun i _ => ?_)
  by_cases hi : i ∈ (toNetwork m).greatestSiphon W
  · rw [hr i hi, pow_zero]
    exact one_pos
  exact pow_pos ((toNetwork m).concentration_persistence W c hc hout
    (rateConst_pos m) hs i hi) _

/-- If pruning leaves no possible missing species, all channels carry positive flux. -/
theorem active_of_empty_siphon (W : Finset S) (c : S → Quantity Concentration)
    (hc : ∀ i, 0 ≤ c i) (hout : ∀ i ∉ W, 0 < c i)
    (hs : netFlux m (fun i => (c i).value) = 0)
    (hw : (toNetwork m).greatestSiphon W = ∅) (r : ReactionLabel m) :
    0 < massActionFlux m (fun i => (c i).value) r :=
  massActionFlux_pos m (fun i => (toNetwork m).concentration_persistence W c hc hout
    (rateConst_pos m) hs i (by simp [hw])) r

/-- Amount of a surviving species in a well-mixed vessel. -/
def remainingAmount
    (c : Quantity Concentration) (V : Quantity Volume) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (c * V)

/-- SI value of the amount of a surviving species in a well-mixed vessel. -/
@[chemlib_simp] theorem remainingAmount_value
    (c : Quantity Concentration) (V : Quantity Volume) :
    (remainingAmount c V).value =
      c.value * V.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_remainingAmount (u : UnitScale)
    (c : Quantity Concentration) (V : Quantity Volume) :
    toUnits u (remainingAmount c V) =
      toUnits u c * toUnits u V := by
  unfold remainingAmount
  chemlib_units

end Chemlib.Kinetics.ReactionNetwork

end

set_option linter.hashCommand false in
#lint only docBlame
