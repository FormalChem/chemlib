module

public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Kinetics.ParallelReactions
public import Chemlib.Kinetics.Autocatalysis
public import Chemlib.Kinetics.LindemannFalloff
public import Chemlib.Kinetics.DetailedBalance

/-!
# Elementary and paired mass-action mechanisms
-/

@[expose] public section

noncomputable section

namespace Chemlib.Kinetics

open ReactionNetworkSystem

/-- Unimolecular conversion A → B. -/
structure FirstOrderDecayNetwork where
  /-- Decay rate. -/
  k : ℝ
  /-- Strict decay. -/
  positive : 0 < k

instance FirstOrderDecayNetwork.system :
    ReactionNetworkSystem FirstOrderDecayNetwork (Fin 2) where
  complexCount _ := 2
  reactionCount _ := 1
  toNetwork _ :=
    { complexVec := ![![1, 0],
        ![0, 1]]
      source := ![0]
      target := ![1] }
  rateConst n := ![n.k]
  rateConst_pos n i := by
    fin_cases i
    · exact n.positive

/-- Loss of A is gain of B. -/
theorem FirstOrderDecayNetwork.flux (n : FirstOrderDecayNetwork) (x : Fin 2 → ℝ) :
    netFlux n x = ![-n.k * x 0, n.k * x 0] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.prod_univ_succ, ReactionNetwork.rxnVec]

/-- The first coordinate obeys the integrated rate law's differential equation. -/
theorem FirstOrderDecayNetwork.solution (n : FirstOrderDecayNetwork) (x : ℝ → Fin 2 → ℝ) :
    FirstOrderRateLaws.IsSolution n.k (fun t => x t 0) ↔
      ∀ t, HasDerivAt (fun s => x s 0) (netFlux n (x t) 0) t := by
  simp [FirstOrderRateLaws.IsSolution, n.flux]

/-- Independent branches from A to B and C. -/
structure ParallelBranchingNetwork where
  /-- First rate. -/
  k₁ : ℝ
  /-- Second rate. -/
  k₂ : ℝ
  /-- Positive first coefficient. -/
  first : 0 < k₁
  /-- Positive second coefficient. -/
  second : 0 < k₂

instance ParallelBranchingNetwork.system :
    ReactionNetworkSystem ParallelBranchingNetwork (Fin 3) where
  complexCount _ := 3
  reactionCount _ := 2
  toNetwork _ :=
    { complexVec := ![![1, 0, 0],
        ![0, 1, 0],
        ![0, 0, 1]]
      source := ![0, 0]
      target := ![1, 2] }
  rateConst n := ![n.k₁, n.k₂]
  rateConst_pos n i := by
    fin_cases i
    · exact n.first
    · exact n.second

/-- Branching gives total first-order loss and two separate product rates. -/
theorem ParallelBranchingNetwork.flux (n : ParallelBranchingNetwork) (x : Fin 3 → ℝ) :
    netFlux n x =
      ![-ParallelReactions.totalRate ![n.k₁, n.k₂] * x 0, n.k₁ * x 0, n.k₂ * x 0] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.sum_univ_succ, Fin.prod_univ_succ, ReactionNetwork.rxnVec,
      ParallelReactions.totalRate]
  ring

/-- Activation, collisional relaxation and decay on A, M, A*, P. -/
structure LindemannMechanismNetwork where
  /-- Elementary coefficients. -/
  k : LindemannFalloff.RateConstants

instance LindemannMechanismNetwork.system :
    ReactionNetworkSystem LindemannMechanismNetwork (Fin 4) where
  complexCount _ := 4
  reactionCount _ := 3
  toNetwork _ :=
    { complexVec := ![![1, 1, 0, 0],
        ![0, 1, 1, 0],
        ![0, 0, 1, 0],
        ![0, 0, 0, 1]]
      source := ![0, 1, 2]
      target := ![1, 0, 3] }
  rateConst n := ![n.k.k₁, n.k.kr, n.k.k₂]
  rateConst_pos n i := by
    fin_cases i
    · exact n.k.activation_pos
    · exact n.k.deactivation_pos
    · exact n.k.reaction_pos

open LindemannFalloff in
/-- The bath is unchanged even when the intermediate is away from steady state. -/
theorem LindemannMechanismNetwork.flux (n : LindemannMechanismNetwork) (x : Fin 4 → ℝ) :
    netFlux n x = ![reactantBalance n.k (x 1) (x 0) (x 2), 0,
      excitedBalance n.k (x 1) (x 0) (x 2), productFlux n.k (x 2)] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.sum_univ_succ, Fin.prod_univ_succ, ReactionNetwork.rxnVec,
      reactantBalance, excitedBalance,
      activationFlux, deactivationFlux, productFlux, activation] <;> ring

/-- Closed batch reaction A + B → 2B. -/
structure AutocatalyticNetwork where
  /-- Autocatalytic reaction parameters. -/
  m : Autocatalysis.ModelAssumptions

instance AutocatalyticNetwork.system :
    ReactionNetworkSystem AutocatalyticNetwork (Fin 2) where
  complexCount _ := 2
  reactionCount _ := 1
  toNetwork _ :=
    { complexVec := ![![1, 1],
        ![0, 2]]
      source := ![0]
      target := ![1] }
  rateConst n := ![n.m.rate]
  rateConst_pos n i := by
    fin_cases i
    · exact n.m.rate_pos

/-- The closed-system flux conserves the sum of the two concentrations. -/
theorem AutocatalyticNetwork.flux (n : AutocatalyticNetwork) (x : Fin 2 → ℝ) :
    netFlux n x = ![-n.m.rate * x 0 * x 1, n.m.rate * x 1 * x 0] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.prod_univ_succ, ReactionNetwork.rxnVec] <;> ring

open Autocatalysis in
/-- The logistic product trajectory has exactly the network production rate. -/
theorem AutocatalyticNetwork.solution (n : AutocatalyticNetwork) (τ t : ℝ) :
    HasDerivAt (product n.m τ)
      (netFlux n ![n.m.total - product n.m τ t, product n.m τ t] 1) t := by
  rw [n.flux]
  exact product_hasDerivAt n.m τ t

/-- One orientation per reversible pair, including parallel pairs. -/
structure PairedReversibleNetwork (S : Type*) [Fintype S] [DecidableEq S] (c r : ℕ) where
  /-- Labelled complexes and chosen orientations. -/
  G : ReactionNetwork S (Fin c) (Fin r)
  /-- Forward and reverse coefficients. -/
  k : Fin r → EquilibriumFromKinetics.RatePair

open DetailedBalance

variable {S : Type*} [Fintype S] [DecidableEq S] {c r : ℕ}

instance : ReactionNetworkSystem (PairedReversibleNetwork S c r) S where
  complexCount _ := c
  reactionCount _ := r + r
  toNetwork n :=
    { complexVec := n.G.complexVec
      source := (directedChannels n.G).source ∘ finSumFinEquiv.symm
      target := (directedChannels n.G).target ∘ finSumFinEquiv.symm }
  rateConst n := directedRates n.k ∘ finSumFinEquiv.symm
  rateConst_pos n i := by
    change 0 < directedRates n.k (finSumFinEquiv.symm i)
    cases finSumFinEquiv.symm i with
    | inl j => exact (n.k j).forward_pos
    | inr j => exact (n.k j).reverse_pos

variable (n : PairedReversibleNetwork S c r)

/-- Reindexing preserves the signed velocity of the paired mechanism. -/
theorem PairedReversibleNetwork.flux (x : S → ℝ) :
    netFlux n x = velocity n.G n.k x := by
  rw [netFlux_eq_sum, velocity_eq_massActionVF, ReactionNetwork.massActionVF_eq_sum]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)

/-- With a detailed-balanced reference, positive stationary states balance every pair. -/
theorem PairedReversibleNetwork.steady {ref x : S → ℝ} (h : Balanced n.G n.k ref)
    (hx : IsPos x) : netFlux n x = 0 ↔ Balanced n.G n.k x := by
  rw [n.flux, steady_iff_balanced n.G n.k h hx]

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
theorem unit_flux (j : Fin (reactionCount a)) :
    massActionFlux a (fun _ => 1) j = rateConst a j := by
  simp [massActionFlux]

/-- A mechanism with all channels inactive is stationary. -/
theorem steady_of_inactive (h : ∀ j, massActionFlux a x j = 0) : netFlux a x = 0 := by
  simp [netFlux_eq_sum, h]

end ReactionNetworkSystem

end Chemlib.Kinetics

noncomputable section

namespace Chemlib.Kinetics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open ReactionNetworkSystem

/-- Amount of product formed per volume in a frozen first-order step. -/
def decayIncrement
    (k : Quantity Frequency) (c : Quantity Concentration) (dt : Quantity (base .time)) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq) ((k * c) * dt)

/-- SI value of the amount of product formed per volume in a frozen first-order step. -/
@[chemlib_simp] theorem decayIncrement_value
    (k : Quantity Frequency) (c : Quantity Concentration) (dt : Quantity (base .time)) :
    (decayIncrement k c dt).value =
      k.value * c.value * dt.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_decayIncrement (u : UnitScale)
    (k : Quantity Frequency) (c : Quantity Concentration) (dt : Quantity (base .time)) :
    toUnits u (decayIncrement k c dt) =
      toUnits u k * toUnits u c * toUnits u dt := by
  unfold decayIncrement
  chemlib_units

/-- The product coordinate of the network step realizes the dimensional first-order law. -/
@[chemlib_simp] theorem FirstOrderDecayNetwork.product_step (n : FirstOrderDecayNetwork)
    (x : Fin 2 → ℝ) (dt : Quantity (base .time)) :
    concentrationStep n x 1 dt = decayIncrement ⟨n.k⟩ ⟨x 0⟩ dt := by
  apply Quantity.ext
  change netFlux n x 1 * dt.value = n.k * x 0 * dt.value
  rw [n.flux]
  rfl

end Chemlib.Kinetics

end
