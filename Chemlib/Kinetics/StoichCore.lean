/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.DimensionalKinetics
public import Chemlib.Kinetics.DeficiencyZeroExistence

public import Chemlib.Kinetics.MassAction
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Chemlib.Thermodynamics.ChemicalPotential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Chemlib.Foundations.StoichiometricSystemInterface
public import Chemlib.Kinetics.ReversibleInterface
public import Chemlib.Foundations.QuantityBridge

/-!
# Stoichiometry and reversible mass action

## ModelAssumptions

- **Premise structure**: A finite reaction network supplies natural complex multiplicities.
  For directed channels, an involution pairs reverse labels. In the reversible formulation
  each label instead carries two positive rate coefficients.
- **Physical idealizations**: The system is closed to reservoir and electron exchange.
  Dimensionless concentrations serve as ideal activities. Chemical potentials are measured
  in units of the thermal energy, with `R * T = 1`.
- **Validity regime**: Channel detailed balance equates each flux with its labelled reverse.
  Complex-pair detailed balance compares totals over parallel channels. Complex balance
  equates total inflow and outflow at each complex. Markov generator detailed balance
  compares weighted transition rates between states and requires a separate generator.
- **Failure modes**: Aggregation may hide imbalances of parallel channels. Zero concentrations
  can invalidate cancellation in the reaction quotient and the logarithmic flux relation.
  The potential representation requires compatible forward and reverse coefficients.
- **Regime-independent results**: The signed integer columns and the vector field expansion
  apply at every state. The implications from channel balance to pair balance, complex
  balance and equilibrium use no potential representation.
-/

@[expose] public section

namespace Chemlib.Kinetics.StoichCore

open Thermodynamics
noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Net species count per reaction, with products counted positively. -/
def intStoich (i : S) (r : R) : ℤ :=
  (N.complexVec (N.target r) i : ℤ) - (N.complexVec (N.source r) i : ℤ)

/-- A closed network has no reservoir species and exchanges no electrons. -/
def toOpenStoich : OpenStoichiometry S PEmpty.{1} R :=
  ⟨intStoich N, fun e _ => PEmpty.elim e, fun _ => 0⟩

theorem rxnVec_eq_intStoich (i : S) (r : R) : (intStoich N i r : ℝ) = N.rxnVec r i := by
  simp [intStoich, ReactionNetwork.rxnVec]

/-- Reindexing by the reverse involution preserves all labels, including loops. -/
theorem isDetailedBalanced_of_channelDetailedBalanced {rev : R → R} {k : Rates R}
    {x : S → ℝ} (h : N.IsChannelDetailedBalanced rev k x) : N.IsDetailedBalanced k x := by
  refine ⟨h.1, fun a b => ?_⟩
  apply Fintype.sum_equiv (Function.Involutive.toPerm rev h.2.1)
  intro r
  obtain ⟨hs, ht, he⟩ := h.2.2 r
  simp only [Function.Involutive.coe_toPerm, hs, ht, and_comm]
  split
  · next hab => obtain ⟨rfl, rfl⟩ := hab; exact he
  · rfl

/-- Pairwise symmetry cancels the incoming and outgoing fluxes at every complex. -/
theorem isComplexBalanced_of_detailedBalanced {k : Rates R} {x : S → ℝ}
    (h : N.IsDetailedBalanced k x) : N.IsComplexBalanced k x := by
  refine ⟨h.1, ?_⟩
  funext a
  let v := fun r => k r * monomial (N.complexVec (N.source r)) x
  change (∑ r, v r • N.incidenceColumn r) a = 0
  have hp : ∑ b, N.pairFlux k x b a = ∑ b, N.pairFlux k x a b :=
    Finset.sum_congr rfl fun b _ => h.2 b a
  rw [← sub_eq_zero] at hp
  refine Eq.trans ?_ hp
  unfold ReactionNetwork.pairFlux
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_sub_distrib]
  by_cases hs : N.source r = a <;> by_cases ht : N.target r = a <;>
    simp [ReactionNetwork.incidenceColumn, v, hs, ht, eq_comm]

theorem isPosEquilibrium_of_channelDetailedBalanced {rev : R → R} {k : Rates R}
    {x : S → ℝ} (h : N.IsChannelDetailedBalanced rev k x) : N.IsPosEquilibrium k x :=
  (isComplexBalanced_of_detailedBalanced N
    (isDetailedBalanced_of_channelDetailedBalanced N h)).isPosEquilibrium N

variable (kf kr : Rates R)

/-- Both directions use mass action on the strictly positive orthant. -/
def reversibleMassActionKinetics (hkf : PosRates kf) (hkr : PosRates kr) :
    PositiveKinetics S R where
  domain := {x | IsPos x}
  forward r x := kf r * monomial (N.complexVec (N.source r)) x
  reverse r x := kr r * monomial (N.complexVec (N.target r)) x
  forward_pos _ hx r := mul_pos (hkf r) (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  reverse_pos _ hx r := mul_pos (hkr r) (Finset.prod_pos fun i _ => pow_pos (hx i) _)

variable (hkf : PosRates kf) (hkr : PosRates kr)

theorem reversibleMassAction_vectorField_apply (x : S → ℝ) (i : S) :
    (toOpenStoich N).vectorField (reversibleMassActionKinetics N kf kr hkf hkr) x i =
      ∑ r, (kf r * monomial (N.complexVec (N.source r)) x -
        kr r * monomial (N.complexVec (N.target r)) x) * N.rxnVec r i := by
  simp only [OpenStoichiometry.vectorField, blockFlux, toOpenStoich, rxnVec_eq_intStoich,
    PositiveKinetics.netFlux, reversibleMassActionKinetics, mul_comm]

theorem reversibleMassAction_flux_ratio {x : S → ℝ} (hx : IsPos x) (r : R) :
    (reversibleMassActionKinetics N kf kr hkf hkr).forward r x /
      (reversibleMassActionKinetics N kf kr hkf hkr).reverse r x =
      (kf r / kr r) * (ChemicalPotential.reactionQuotientNatRatio x
        (N.complexVec (N.target r)) (N.complexVec (N.source r)))⁻¹ := by
  have hpos := (reversibleMassActionKinetics N kf kr hkf hkr).reverse_pos x hx r
  rw [div_eq_iff hpos.ne', ChemicalPotential.reactionQuotientNatRatio, inv_div]
  simp only [reversibleMassActionKinetics, monomial, div_mul_div_comm]
  exact (div_mul_cancel₀ _ hpos.ne').symm

/-- The ideal activity product is the reciprocal of the product-to-reactant quotient. -/
def reversibleMassActionActivity :
    ActivityKinetics (toOpenStoich N) (reversibleMassActionKinetics N kf kr hkf hkr) where
  kForward := kf
  kReverse := kr
  kForward_pos := hkf
  kReverse_pos := hkr
  activity x i := x i
  activity_pos _ hx := hx
  ratio := by
    intro x hx r
    rw [reversibleMassAction_flux_ratio N kf kr hkf hkr hx,
      ChemicalPotential.reactionQuotientNatRatio_eq_int _ _ _ hx]
    simp only [ChemicalPotential.reactionQuotientInt, toOpenStoich, intStoich, zpow_neg,
      Finset.prod_inv_distrib]

/-- Compatible rate ratios give local detailed balance in thermal energy units. -/
def reversibleMassActionLDB (μ0 : S → ℝ)
    (hμ : ∀ r, Real.log (kf r / kr r) = -stoichPotential (intStoich N) μ0 r) :
    LocalDetailedBalance (toOpenStoich N) (reversibleMassActionKinetics N kf kr hkf hkr) where
  muX x i := ChemicalPotential.chemicalPotential (μ0 i) 1 1 (x i)
  muY e := PEmpty.elim e
  muElectron := 0
  balance := by
    intro x hx r
    rw [(reversibleMassActionActivity N kf kr hkf hkr).logRatio hx r]
    simp [reversibleMassActionActivity, hμ, toOpenStoich, OpenStoichiometry.externalAffinity,
      ChemicalPotential.chemicalPotential, stoichPotential, mul_add, Finset.sum_add_distrib,
      sub_eq_add_neg, add_comm]

theorem reversibleMassAction_entropyProduction_nonneg {x : S → ℝ} (hx : IsPos x) :
    0 ≤ (reversibleMassActionKinetics N kf kr hkf hkr).entropyProduction x :=
  entropyProduction_nonneg (reversibleMassActionKinetics N kf kr hkf hkr) hx

theorem reversibleMassAction_entropyProduction_eq_zero_iff {x : S → ℝ} (hx : IsPos x) :
    (reversibleMassActionKinetics N kf kr hkf hkr).entropyProduction x = 0 ↔
      ∀ r, kf r * monomial (N.complexVec (N.source r)) x =
        kr r * monomial (N.complexVec (N.target r)) x :=
  entropyProduction_eq_zero_iff (reversibleMassActionKinetics N kf kr hkf hkr) hx

include hkf hkr in
theorem reversibleMassAction_wegscheider_zpow (μ0 : S → ℝ)
    (hμ : ∀ r, Real.log (kf r / kr r) = -stoichPotential (intStoich N) μ0 r)
    (c : R → ℤ) (hc : ∀ i, ∑ r, intStoich N i r * c r = 0) :
    ∏ r, (kf r / kr r) ^ c r = 1 :=
  wegscheider_closed_loop_zpow (reversibleMassActionLDB N kf kr hkf hkr μ0 hμ)
    (reversibleMassActionActivity N kf kr hkf hkr) ⟨fun _ => 1, fun _ => zero_lt_one⟩
    c hc (fun e => PEmpty.elim e) (by simp [toOpenStoich])

/-- For A ⇌ B, the unequal coefficients 2 and 1 give equal positive fluxes at (1, 2).
The same state has vanishing velocity and entropy production with compatible potentials. -/
theorem stoichCore_witness :
    let net : ReactionNetwork (Fin 2) (Fin 2) Unit :=
      ⟨![![1, 0], ![0, 1]], fun _ => 0, fun _ => 1⟩
    let K := reversibleMassActionKinetics net (fun _ => 2) (fun _ => 1)
      (fun _ => by norm_num) (fun _ => zero_lt_one)
    ∃ μ0 x : Fin 2 → ℝ, IsPos x ∧ x 0 ≠ x 1 ∧
      (∀ r, Real.log (2 / 1) = -stoichPotential (intStoich net) μ0 r) ∧
      K.forward () x = 2 ∧ K.reverse () x = 2 ∧
      (toOpenStoich net).vectorField K x = 0 ∧ K.entropyProduction x = 0 := by
  intro net K
  let x : Fin 2 → ℝ := ![1, 2]
  have hx : IsPos x := by intro i; fin_cases i <;> norm_num [x]
  have hf : K.forward () x = 2 := by
    norm_num [K, reversibleMassActionKinetics, net, monomial, x, Fin.prod_univ_two]
  have hr : K.reverse () x = 2 := by
    norm_num [K, reversibleMassActionKinetics, net, monomial, x, Fin.prod_univ_two]
  have he (r : Unit) : K.forward r x = K.reverse r x := hf.trans hr.symm
  refine ⟨![0, -Real.log 2], x, hx, by norm_num [x], ?_, hf, hr, ?_,
    (entropyProduction_eq_zero_iff K hx).mpr he⟩
  · intro r
    norm_num [stoichPotential, intStoich, net, Fin.sum_univ_two]
  · funext i
    simp [OpenStoichiometry.vectorField, blockFlux, PositiveKinetics.netFlux, he]

open Chemlib.Foundations StoichiometricSystem

/-- Every conserved weight of the internal block annihilates the reversible velocity. -/
theorem reversibleMassAction_conserved (x : S → ℝ) {w : S → ℝ}
    (hw : w ∈ Stoichiometry.conservationSubspace (Stoichiometry.castReal
      (Thermodynamics.StoichiometryBridge.openInternalMatrix (toOpenStoich N)))) :
    dotProduct w ((toOpenStoich N).vectorField (reversibleMassActionKinetics N kf kr hkf hkr)
      x) = 0 :=
  StoichiometricSystem.conserved (InternalOpenStoich.mk (toOpenStoich N)) hw
    ((reversibleMassActionKinetics N kf kr hkf hkr).netFlux x)

/-- Evaluating a positive mechanism at a reaction label gives reversible branches. -/
instance channelInterface {X J : Type*} :
    ReversibleInterface (PositiveKinetics X J) (J × (X → ℝ)) where
  domain K := {p | p.2 ∈ K.domain}
  fwd K p := K.forward p.1 p.2
  rev K p := K.reverse p.1 p.2
  affinity K p := Real.log (K.forward p.1 p.2 / K.reverse p.1 p.2)
  fwd_pos K p h := K.forward_pos p.2 h p.1
  rev_pos K p h := K.reverse_pos p.2 h p.1
  ratio K p h := (Real.exp_log (div_pos (K.forward_pos p.2 h p.1)
    (K.reverse_pos p.2 h p.1))).symm

/-- The normalized net rate is determined by the activity quotient and the rate ratio. -/
theorem relative_flux_eq {x : S → ℝ} (hx : IsPos x) (r : R) :
    let K := reversibleMassActionKinetics N kf kr hkf hkr
    K.netFlux x r / K.forward r x = 1 - (kf r / kr r / N.channelQuotient x r)⁻¹ := by
  intro K
  have h := ReversibleInterface.relativeNetFlux_eq K (r, x) hx
  rw [Real.exp_neg, ← ReversibleInterface.ratio K (r, x) hx] at h
  change K.netFlux x r / K.forward r x = 1 - (K.forward r x / K.reverse r x)⁻¹ at h
  rw [h, reversibleMassAction_flux_ratio N kf kr hkf hkr hx, div_eq_mul_inv (kf r / kr r)]
  rfl

open Units

/-- A molar flux accumulated over a time interval has concentration units. -/
@[chemlib_simp] theorem channelIncrement_value (f b : Quantity ReactionRate)
    (dt : Quantity (base .time)) :
    (Quantity.cast (e := Concentration) (by dim_eq) ((f - b) * dt)).value =
      (f.value - b.value) * dt.value := rfl

end
end Chemlib.Kinetics.StoichCore

namespace Chemlib.Kinetics.StoichCore

open Chemlib.Foundations.Units

/-- A positive conserved pool stays constant up to the half-life of any
positive reference frequency along a global mass-action trajectory. -/
theorem pool_at_halfLife {M S : Type*} [Fintype S] [DecidableEq S]
    [ReactionNetworkSystem M S] (m : M) {x₀ w : S → ℝ}
    (h₀ : ∀ i, 0 ≤ x₀ i) (hw : ∀ i, 0 < w i)
    (hc : ∀ r, ∑ i, w i * (ReactionNetworkSystem.toNetwork m).rxnVec r i = 0)
    (k : Quantity Frequency) (hk : 0 < k.value) :
    ∃ x, Dynamics.IsCaratheodoryForwardSolution (fun _ => ReactionNetworkSystem.netFlux m) x₀ x ∧
      ∑ i, w i * x (DimensionalKinetics.firstOrderHalfLife k).value i = ∑ i, w i * x₀ i := by
  obtain ⟨x, hx, hp⟩ := DeficiencyZeroExistence.conservative_solution m h₀ hw hc
  exact ⟨x, hx, (hp _ (DimensionalKinetics.firstOrderHalfLife_pos k hk).le).2⟩

/-- Local detailed balance certifies nonnegative electrical dissipation
in dimensionless affinity coordinates. -/
theorem bv_passive (m : ReversibleInterface.ButlerVolmer) (η : ℝ) :
    0 ≤ Chemlib.Electrochemistry.bvCurrent m.i₀ m.α m.f η * (m.f * η) := by
  rw [← ReversibleInterface.bv_netFlux m η]
  exact ReversibleInterface.dissipation_nonneg m η (Set.mem_univ η)

end Chemlib.Kinetics.StoichCore
