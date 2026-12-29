/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Biochemistry.NucleicAcidMelting
public import Chemlib.ChemicalEngineering.ConversionSelectivity
public import Chemlib.ChemicalEngineering.FlashCalculation
public import Chemlib.ComputationalChemistry.Equivariance
public import Chemlib.ComputationalChemistry.MetropolisMonteCarlo
public import Chemlib.EnvironmentalAndGeochemistry.IsotopeMixing
public import Chemlib.Foundations.Stoichiometry
public import Chemlib.SpectroscopyAndPhotochemistry.SelectionRules
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.Structure.PointGroupOperations
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Thermodynamics.LeverRule
public import Chemlib.Thermodynamics.Thermochemistry
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units

/-!
# Equilibrium measures, mixture balances, reaction cycles and inversion symmetry

The Metropolis temperature parameter is thermal energy in reduced units. For an absolute
temperature in kelvin, substitute k_B T before taking the reciprocal. The duplex model uses
molar energies and RT. Mixture fractions can be inferred from a component only when its
two endpoint compositions differ.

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

namespace Chemlib.Bridges.ThermodynamicCrossDomain

open Matrix
open scoped Matrix
open Chemlib.ComputationalChemistry Chemlib.StatisticalMechanics
open Chemlib.Thermodynamics Chemlib.Biochemistry Chemlib.ChemicalEngineering
open Chemlib.EnvironmentalAndGeochemistry Chemlib.Foundations.Stoichiometry
open Chemlib.Structure.PointGroupOperations Chemlib.SpectroscopyAndPhotochemistry.SelectionRules

noncomputable section

section Canonical

open MetropolisMonteCarlo BoltzmannGibbs

variable {S : Type*} [Fintype S]

/-- The two normalizations agree term by term at reciprocal thermal energy. -/
theorem metropolis_eq_boltz (E : S → ℝ) (T : ℝ) :
    boltzmann E T = boltz T⁻¹ E := by
  have hw (i : S) : weight E T i = Real.exp (-(T⁻¹ * E i)) := by
    rw [weight, div_eq_mul_inv, neg_mul, mul_comm]
  funext i
  simp only [boltzmann, hw, boltz, Z]

variable [Nonempty S] [DecidableEq S]

/-- Every symmetric stochastic proposal preserves the canonical distribution. -/
theorem boltz_stationary (E : S → ℝ) {T : ℝ} (hT : 0 < T) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) (hs : ∀ i j, Q i j = Q j i) :
    boltz T⁻¹ E ᵥ* transition E T Q = boltz T⁻¹ E := by
  rw [← metropolis_eq_boltz]
  exact boltzmann_stationary E T hT hQ hs

/-- With irreducible transitions every stationary probability law is Boltzmann–Gibbs. -/
theorem stationary_eq_boltz (E : S → ℝ) {T : ℝ} (hT : 0 < T) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) (hs : ∀ i j, Q i j = Q j i)
    (hirr : ∀ i j, ∃ n : ℕ, 0 < (transition E T Q ^ n) i j)
    {p : S → ℝ} (hn : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hp : p ᵥ* transition E T Q = p) : p = boltz T⁻¹ E :=
  (unique_stationary E T hT hQ hs hirr hn hm hp).trans (metropolis_eq_boltz E T)

end Canonical

/-- Standard potentials are ordered duplex first, separated strands second. Their common
reference cancels from the association constant. -/
theorem association_eq_partitionConstant (H S R T μ : ℝ) :
    NucleicAcidMelting.association H S R T =
      ChemicalPotential.partitionConstant R T (μ + (H - T * S)) μ := by
  unfold NucleicAcidMelting.association ChemicalPotential.partitionConstant
  rw [show μ - (μ + (H - T * S)) = -(H - T * S) by ring]

section Mixtures

open FlashCalculation LeverRule IsotopeMixing

/-- Each component that separates determines the flash vapor fraction from its balance. -/
theorem flash_leverFractionV {ι : Type*} (z K : ι → ℝ) {β : ℝ}
    (hβ : β ∈ poleFreeInterval K) (i : ι) (hne : vapor z K β i ≠ liquid z K β i) :
    leverFractionV (z i) (liquid z K β i) (vapor z K β i) = β := by
  have hb := ((component_balance_iff (z := z) hβ i _ _).mpr ⟨rfl, rfl⟩).1
  exact (phaseFractions_unique hne (sub_add_cancel 1 β) hb.symm).2.symm

/-- Taking A as the first endpoint recovers its fraction of the light isotope. -/
theorem isotope_leverFractionL {q LA HA LB HB : ℝ} (hA : LA ≠ 0) (hB : LB ≠ 0)
    (hd : lightMixed q LA LB ≠ 0) (hne : HB / LB ≠ HA / LA) :
    leverFractionL (mixtureRatio q LA HA LB HB) (HA / LA) (HB / LB) =
      effectiveFraction q LA LB := by
  have hb := mixture_ratio_eq_mix (HA := HA) (HB := HB) hA hB hd
  exact (phaseFractions_unique hne (add_sub_cancel (effectiveFraction q LA LB) 1)
    hb.symm).1.symm

/-- For an interior mass fraction q, the ratio lever recovers q exactly when the two
light-isotope concentrations coincide. -/
theorem isotope_lever_eq_mass_iff {q LA HA LB HB : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hA : LA ≠ 0) (hB : LB ≠ 0) (hd : lightMixed q LA LB ≠ 0) (hne : HB / LB ≠ HA / LA) :
    leverFractionL (mixtureRatio q LA HA LB HB) (HA / LA) (HB / LB) = q ↔ LA = LB := by
  rw [isotope_leverFractionL hA hB hd hne, ← sub_eq_zero, effectiveFraction_sub q LA LB hd]
  simp [div_eq_zero_iff, hd, hq.ne', (sub_pos.mpr hq').ne', sub_eq_zero]

end Mixtures

section ReactionCycles

open Thermochemistry ConversionSelectivity

variable {S J : Type*} [Fintype S] [Fintype J]

omit [Fintype S] in
private theorem extent_sum (ν : StoichMatrix S J) (ξ : J → ℝ) :
    ∑ j, ξ j • (castReal ν).col j = (castReal ν) *ᵥ ξ := by
  ext i
  simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

/-- The kernel of the species balance matrix consists of enthalpy-neutral reaction cycles. -/
theorem hess_stoichiometric_cycle (ν : StoichMatrix S J) (ξ : J → ℝ) (h : S → ℝ)
    (hcycle : (castReal ν) *ᵥ ξ = 0) :
    ∑ j, ξ j * reactionEnthalpy ((castReal ν).col j) h = 0 :=
  hess_cycle _ ξ h ((extent_sum ν ξ).trans hcycle)

/-- The three-pool reactor's net enthalpy change equals the extent-weighted reaction sum. -/
theorem outlet_enthalpy (feed : ℝ) (ν : StoichMatrix (Fin 3) J) (ξ : J → ℝ)
    (h : Fin 3 → ℝ) :
    stateEnthalpy (outlet feed ν ξ) h - stateEnthalpy ![feed, 0, 0] h =
      ∑ j, ξ j * reactionEnthalpy ((castReal ν).col j) h := by
  rw [← reactionEnthalpy_eq_state_difference, outlet, add_sub_cancel_left]
  exact hess_sum _ ξ _ h (extent_sum ν ξ)

/-- Returning the outlet to the feed makes the reactor's Hess sum vanish. -/
theorem outlet_cycle (feed : ℝ) (ν : StoichMatrix (Fin 3) J) (ξ : J → ℝ)
    (h : Fin 3 → ℝ) (hc : outlet feed ν ξ = ![feed, 0, 0]) :
    ∑ j, ξ j * reactionEnthalpy ((castReal ν).col j) h = 0 := by
  rw [← outlet_enthalpy feed, hc, sub_self]

end ReactionCycles

section Inversion

open Equivariance

/-- Spatial inversion defines a central involution of the full orthogonal group. -/
def spatialInversion : CentralInvolution O3 where
  inv := ⟨inversion, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr inversion_orthogonal⟩
  sq := by
    apply Subtype.ext
    change inversion * inversion = (1 : Mat3)
    simp [inversion]
  central Q := by
    apply Subtype.ext
    change inversion * Q.val = Q.val * inversion
    simp [inversion]

/-- Orthogonal operations act on observables by pulling back their configuration argument.
The output coordinates stay fixed when testing the parity of each component. -/
def observableAction (N : Type*) : O3 →* Module.End ℝ (Config N → Vec3) where
  toFun Q :=
    { toFun := fun f r => f (applyOrth (Q⁻¹).val r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext r
    change f (applyOrth ((1 : O3)⁻¹).val r) = f r
    rw [inv_one]
    exact congrArg f (funext fun i => one_mulVec (r i))
  map_mul' Q P := by
    apply LinearMap.ext
    intro f
    funext r
    change f (applyOrth ((Q * P)⁻¹).val r) =
      f (applyOrth (P⁻¹).val (applyOrth (Q⁻¹).val r))
    rw [_root_.mul_inv_rev]
    exact congrArg f (funext fun i => (mulVec_mulVec (r i) (P⁻¹).val (Q⁻¹).val).symm)

variable {n : ℕ} {V : Config (Fin n) → ℝ}

/-- A point-group operation transforms each particle's force by its Cartesian matrix. -/
theorem force_equivariant (Q : O3) (hinv : IsO3Invariant V)
    {r : Config (Fin n)} (hd : DifferentiableAt ℝ V r) (i : Fin n) :
    force V (applyOrth Q.val r) i = Q.val *ᵥ force V r i :=
  force_orthogonal_equivariant hinv hd Q.property i

/-- The force as a function of configuration is an odd state under spatial inversion. -/
theorem force_odd (hinv : IsO3Invariant V) (hd : Differentiable ℝ V) (i : Fin n) :
    IsOddState spatialInversion (observableAction (Fin n)) (fun r => force V r i) := by
  unfold IsOddState
  funext r
  change force V (applyOrth (spatialInversion.inv⁻¹).val r) i = -force V r i
  rw [force_equivariant _ hinv (hd r), inverse_eq_transpose]
  change inversionᵀ *ᵥ force V r i = _
  simp [inversion, neg_mulVec]

/-- An invariant bilinear pairing of an even observable with a force vanishes. -/
theorem even_force_pairing_zero (hinv : IsO3Invariant V) (hd : Differentiable ℝ V)
    (i : Fin n) {B : (Config (Fin n) → Vec3) →ₗ[ℝ] (Config (Fin n) → Vec3) →ₗ[ℝ] ℝ}
    (hB : IsInvariantBilin (observableAction (Fin n)) B) {u : Config (Fin n) → Vec3}
    (hu : IsEvenState spatialInversion (observableAction (Fin n)) u) :
    B u (fun r => force V r i) = 0 :=
  invariantBilin_even_odd_eq_zero spatialInversion _ hB hu (force_odd hinv hd i)

end Inversion

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Energy scale for molecular Metropolis moves at a specified kelvin temperature. -/
def metropolisEnergy (k : BoltzmannConstant) (t : PositiveTemperature) : Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((⟨k.kB⟩ : Quantity Entropy) * (⟨t.T⟩ : Quantity (base .temperature)))

/-- The reduced temperature parameter is the product kB T. -/
@[chemlib_simp] theorem metropolisEnergy_value (k : BoltzmannConstant)
    (t : PositiveTemperature) : (metropolisEnergy k t).value = k.kB * t.T := rfl

/-- A symmetric stochastic proposal at kelvin temperature preserves molecular Gibbs weights. -/
theorem boltz_stationary_kelvin {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (k : BoltzmannConstant) (t : PositiveTemperature) (E : S → Quantity Energy)
    {Q : Matrix S S ℝ} (hQ : Q ∈ rowStochastic ℝ S) (hs : ∀ i j, Q i j = Q j i) :
    let ε := fun i => (E i).value
    let u := (metropolisEnergy k t).value
    BoltzmannGibbs.boltz u⁻¹ ε ᵥ* MetropolisMonteCarlo.transition ε u Q =
      BoltzmannGibbs.boltz u⁻¹ ε :=
  boltz_stationary _ (mul_pos k.kB_pos t.T_pos) hQ hs

open FlashCalculation LeverRule

/-- The bubble and dew inequalities select a unique physical flash. Both phases normalize
and every component with a nonunit distribution ratio recovers the same vapor fraction. -/
theorem physical_flash_lever {ι : Type*} [Fintype ι] {z K : ι → ℝ}
    (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1) (hK : ∀ i, 0 < K i)
    (hn : ∃ i, K i ≠ 1)
    (hb : 1 ≤ ∑ i, z i * K i) (hd : 1 ≤ ∑ i, z i / K i) :
    ∃! β, β ∈ Set.Icc (0 : ℝ) 1 ∧ rachfordRice z K β = 0 ∧
      (∑ i, liquid z K β i) = 1 ∧ (∑ i, vapor z K β i) = 1 ∧
      ∀ i, K i ≠ 1 → leverFractionV (z i) (liquid z K β i) (vapor z K β i) = β := by
  obtain ⟨β, ⟨hβ, hr⟩, hu⟩ := (unique_closed_root_iff hz hsum hK hn).mpr ⟨hb, hd⟩
  have hp := unitInterval_subset_poleFreeInterval hK hβ
  obtain ⟨hl, hv⟩ := (phase_normalization_iff hsum hp).mpr hr
  refine ⟨β, ⟨hβ, hr, hl, hv, ?_⟩, fun b h => hu b ⟨h.1, h.2.1⟩⟩
  intro i hi
  apply flash_leverFractionV z K hp i
  intro he
  unfold vapor liquid at he
  have h := (div_left_inj₀ (hp i).ne').mp he
  exact hi (mul_right_cancel₀ (hz i).ne' (h.trans (one_mul _).symm))

/-- When the species enthalpies change between steps, a closed reaction cycle retains
exactly the weighted deviations from any common enthalpy reference. -/
theorem hess_cycle_drift {S J : Type*} [Fintype S] [Fintype J] (ν : StoichMatrix S J)
    (ξ : J → ℝ) (h : J → S → ℝ) (ref : S → ℝ) (hc : (castReal ν) *ᵥ ξ = 0) :
    ∑ j, ξ j * Thermochemistry.reactionEnthalpy ((castReal ν).col j) (h j) =
      ∑ j, ξ j * Thermochemistry.reactionEnthalpy ((castReal ν).col j) (h j - ref) := by
  have hz := hess_stoichiometric_cycle ν ξ ref hc
  have hsub (v a b : S → ℝ) : Thermochemistry.reactionEnthalpy v (a - b) =
      Thermochemistry.reactionEnthalpy v a - Thermochemistry.reactionEnthalpy v b := by
    simp only [Thermochemistry.reactionEnthalpy, Thermochemistry.stateEnthalpy, dotProduct_sub]
    ring
  simp_rw [hsub, mul_sub]
  rw [Finset.sum_sub_distrib, hz, sub_zero]

end

end Chemlib.Bridges.ThermodynamicCrossDomain
