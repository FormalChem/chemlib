module

public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Kinetics.DeficiencyZeroTheorem
public import Chemlib.Kinetics.ReversibleInterface
public import Chemlib.Foundations.StoichiometricSystemInterface
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.StoichTactics

/-!
# Finite mass-action realizations

Rates and concentrations use fixed coherent SI coordinates. A channel step holds its
incoming flux fixed, so it need not coincide with the integrated nonlinear trajectory.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Kinetics

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- A network with fixed label counts and strictly positive rate coefficients. -/
structure RatedNetwork (S : Type*) [Fintype S] [DecidableEq S] (c r : ℕ) where
  /-- Complexes and reaction endpoints. -/
  network : ReactionNetwork S (Fin c) (Fin r)
  /-- Rate coefficient of each channel. -/
  rates : Rates (Fin r)
  /-- Every channel is active in the positive orthant. -/
  positive : PosRates rates

instance ratedSystem {S : Type*} [Fintype S] [DecidableEq S] {c r : ℕ} :
    ReactionNetworkSystem (RatedNetwork S c r) S where
  complexCount _ := c
  reactionCount _ := r
  toNetwork := RatedNetwork.network
  rateConst := RatedNetwork.rates
  rateConst_pos := RatedNetwork.positive

/-- Two opposite unimolecular channels with species ordered A, B. -/
def exchangeNetwork : ReactionNetwork (Fin 2) (Fin 2) (Fin 2) where
  complexVec := ![![1, 0], ![0, 1]]
  source := id
  target := ![1, 0]

instance exchangeSystem :
    ReactionNetworkSystem ReversibleFirstOrder.ModelAssumptions (Fin 2) where
  complexCount _ := 2
  reactionCount _ := 2
  toNetwork _ := exchangeNetwork
  rateConst m := ![m.kf, m.kr]
  rateConst_pos m i := by
    fin_cases i
    · exact m.forward_pos
    · exact m.reverse_pos

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S]

/-- The positivity field provides the mass-action positivity predicate. -/
theorem positiveRates [ReactionNetworkSystem N S] (n : N) :
    PosRates (rateConst n) := rateConst_pos n

/-- Channel flux is the rate coefficient times the upstream source monomial. -/
theorem flux_monomial [ReactionNetworkSystem N S] (n : N) (x : S → ℝ)
    (r : Fin (reactionCount n)) :
    massActionFlux n x r =
      rateConst n r * monomial ((toNetwork n).complexVec ((toNetwork n).source r)) x := rfl

/-- Species velocity agrees with the Laplacian formulation. -/
theorem netFlux_massAction [ReactionNetworkSystem N S] (n : N) (x : S → ℝ) :
    netFlux n x = (toNetwork n).massActionVF (rateConst n) x := rfl

/-- Incidence balance is equivalent to vanishing of the complex Laplacian. -/
theorem balanced_iff [ReactionNetworkSystem N S] (n : N) (x : S → ℝ) :
    IsComplexBalanced n x ↔ (toNetwork n).IsComplexBalanced (rateConst n) x := Iff.rfl

/-- The integer stoichiometric matrix acts on the channel flux vector. -/
theorem stoich_change [ReactionNetworkSystem N S] (n : N) (x : S → ℝ) :
    StoichiometricSystem.change (StoichiometricSystem.KineticStoich.mk (toNetwork n))
      (massActionFlux n x) = netFlux n x :=
  StoichiometricSystem.change_massAction (toNetwork n) (rateConst n) x

/-- A conserved weight annihilates production at every concentration. -/
theorem conserved_weight [ReactionNetworkSystem N S] (n : N) (x w : S → ℝ)
    (hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (StoichiometryBridge.netStoichMatrix (toNetwork n)))) :
    dotProduct w (netFlux n x) = 0 := by
  have hm := netFlux_mem n x
  rw [← StoichiometryBridge.stoichSubspace_netStoichMatrix_eq] at hm
  chemlib_stoich

/-- Global forward solutions use the same vector field in both presentations. -/
theorem solution_iff [ReactionNetworkSystem N S] (n : N) (x₀ : S → ℝ) (x : ℝ → S → ℝ) :
    Dynamics.IsGlobalForwardSolution (netFlux n) x₀ x ↔
      Dynamics.IsGlobalForwardSolution ((toNetwork n).massActionVF (rateConst n)) x₀ x :=
  Iff.rfl

/-- The deficiency criterion expressed using the family's complex count. -/
theorem zero_iff_count [ReactionNetworkSystem N S] (n : N) :
    (toNetwork n).deficiency = 0 ↔
      Module.finrank ℝ (toNetwork n).stoichSubspace + (toNetwork n).numLinkageClasses =
        complexCount n := by
  rw [ReactionNetwork.deficiency_zero_iff_count, Fintype.card_fin]

/-- A positive steady witness at deficiency zero forces weak reversibility. -/
theorem weaklyReversible_of_steady [ReactionNetworkSystem N S] (n : N) {x : S → ℝ}
    (hd : (toNetwork n).deficiency = 0) (hp : IsPos x) (hz : netFlux n x = 0) :
    (toNetwork n).IsWeaklyReversible :=
  ((toNetwork n).deficiency_zero_with_witness (positiveRates n) hd ⟨hp, hz⟩).1

/-- Positive steady states are unique within a compatibility class at deficiency zero. -/
theorem unique_steady [ReactionNetworkSystem N S] (n : N) {x y : S → ℝ}
    (hd : (toNetwork n).deficiency = 0) (hp : IsPos x) (hx : netFlux n x = 0)
    (hy : (toNetwork n).PosCompatClass x y) (hz : netFlux n y = 0) : y = x :=
  ((toNetwork n).deficiency_zero_with_witness (positiveRates n) hd
    ⟨hp, hx⟩).2.2 y hy ⟨hy.1, hz⟩

/-- Extent per volume for a single channel frozen over one time step. -/
def channelStep [ReactionNetworkSystem N S] (n : N) (x : S → ℝ)
    (r : Fin (reactionCount n)) (dt : Quantity (base .time)) : Quantity Concentration :=
  Quantity.cast (by dim_eq) ((⟨massActionFlux n x r⟩ : Quantity ReactionRate) * dt)

/-- Scalar extent per volume in SI coordinates. -/
@[chemlib_simp] theorem channelStep_value [ReactionNetworkSystem N S] (n : N) (x : S → ℝ)
    (r : Fin (reactionCount n)) (dt : Quantity (base .time)) :
    (channelStep n x r dt).value = massActionFlux n x r * dt.value := rfl

/-- Converting a channel step agrees with multiplying the converted rate and duration. -/
@[chemlib_simp] theorem toUnits_channelStep [ReactionNetworkSystem N S] (n : N)
    (u : UnitScale) (x : S → ℝ)
    (r : Fin (reactionCount n)) (dt : Quantity (base .time)) :
    toUnits u (channelStep n x r dt) =
      toUnits u (⟨massActionFlux n x r⟩ : Quantity ReactionRate) * toUnits u dt := by
  unfold channelStep
  chemlib_units

/-- Positive states and durations give strictly positive extent per volume. -/
theorem channelStep_pos [ReactionNetworkSystem N S] (n : N) {x : S → ℝ} (h : IsPos x)
    (r : Fin (reactionCount n)) (dt : Quantity (base .time)) (ht : 0 < dt.value) :
    0 < (channelStep n x r dt).value := by
  rw [channelStep_value]
  have hf := massActionFlux_pos n h r
  chemlib_pos

/-- A paired network restricted to its forward labels. -/
def forwardSystem {c r : ℕ} (G : ReactionNetwork S (Fin c) (Fin r))
    (k : Fin r → EquilibriumFromKinetics.RatePair) : RatedNetwork S c r :=
  ⟨G, fun j => (k j).kf, fun j => (k j).forward_pos⟩

/-- Forward channels agree with the detailed balance representation. -/
theorem forward_flux {c r : ℕ} (G : ReactionNetwork S (Fin c) (Fin r))
    (k : Fin r → EquilibriumFromKinetics.RatePair) (x : S → ℝ) (j : Fin r) :
    massActionFlux (forwardSystem G k) x j = DetailedBalance.forwardFlux G k x j := rfl

/-- Detailed balance compares the forward realization with every reverse channel. -/
theorem paired_balance {c r : ℕ} (G : ReactionNetwork S (Fin c) (Fin r))
    (k : Fin r → EquilibriumFromKinetics.RatePair) (x : S → ℝ) :
    DetailedBalance.Balanced G k x ↔ IsPos x ∧
      ∀ j : Fin r, massActionFlux (forwardSystem G k) x j =
        DetailedBalance.reverseFlux G k x j := Iff.rfl

/-- The two directed channels reproduce signed production in the reversible interface. -/
theorem exchange_flux (m : ReversibleFirstOrder.ModelAssumptions) (x : Fin 2 → ℝ) :
    netFlux m x 1 = ReversibleInterface.netFlux m (x 0, x 1) := by
  change exchangeNetwork.massActionVF ![m.kf, m.kr] x 1 = m.kf * x 0 - m.kr * x 1
  rw [ReactionNetwork.massActionVF_apply]
  simp [Fin.sum_univ_two, Fin.prod_univ_two, monomial, ReactionNetwork.rxnVec, exchangeNetwork]
  ring

end ReactionNetworkSystem

end Chemlib.Kinetics
