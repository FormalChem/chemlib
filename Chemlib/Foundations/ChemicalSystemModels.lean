/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ChemicalSystemClass

/-!
# Mixtures specified by an activity law

Amounts and activities are independent inputs. The ideal specialization uses strictly
positive amounts so that every mole fraction lies in the logarithm's physical domain.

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

namespace Chemlib.Foundations

open Premises Chemlib.Foundations.Units UnitSystems

/-- A composition and reference potentials at one thermal state. -/
structure MixtureSample (S : Type*) [Fintype S] where
  /-- Species amounts in moles. -/
  amount : S → ℝ
  /-- Absent species are permitted. -/
  nonneg : ∀ i, 0 ≤ amount i
  /-- The sample is nonempty. -/
  total_pos : 0 < ∑ i, amount i
  /-- Standard molar Gibbs energies. -/
  standard : S → ℝ
  /-- Common temperature and gas constant. -/
  thermal : ThermalState

/-- A sample with specified positive activities relative to its standard states. -/
structure ActivityMixtureState (S : Type*) [Fintype S] extends MixtureSample S where
  /-- Dimensionless species activities. -/
  a : S → ℝ
  /-- Activities admit physical logarithms. -/
  pos : ∀ i, 0 < a i

variable {S : Type*} [Fintype S]

/-- The activity law determines partial molar Gibbs energies. -/
instance : ChemicalMixture (ActivityMixtureState S) S where
  moles m := m.amount
  moles_nonneg m := m.nonneg
  totalMoles_pos m := m.total_pos
  chemPot m i := m.standard i + m.thermal.R * m.thermal.T * Real.log (m.a i)
  stdChemPot m := m.standard
  activity m := m.a
  activity_pos m := m.pos
  thermalState m := m.thermal

/-- An ideal sample in the interior of the composition simplex. -/
structure IdealMixtureState (S : Type*) [Fintype S] extends MixtureSample S where
  /-- Each species contributes to the sample. -/
  pos : ∀ i, 0 < amount i

/-- Ideal activities equal mole fractions. -/
def IdealMixtureState.asActivity (m : IdealMixtureState S) : ActivityMixtureState S :=
  ⟨m.toMixtureSample, fun i => m.amount i / ∑ j, m.amount j,
    fun i => div_pos (m.pos i) m.total_pos⟩

/-- Pull back all mixture observables along a state projection. -/
@[instance_reducible] def ChemicalMixture.comap {M N : Type*} [ChemicalMixture M S] (f : N → M) :
    ChemicalMixture N S where
  moles n := ChemicalMixture.moles (f n)
  moles_nonneg n := ChemicalMixture.moles_nonneg (f n)
  totalMoles_pos n := ChemicalMixture.totalMoles_pos (f n)
  chemPot n := ChemicalMixture.chemPot (f n)
  stdChemPot n := ChemicalMixture.stdChemPot (f n)
  activity n := ChemicalMixture.activity (f n)
  activity_pos n := ChemicalMixture.activity_pos (f n)
  thermalState n := ChemicalMixture.thermalState (f n)

/-- Ideal potentials use the same standard states as the activity model. -/
instance : ChemicalMixture (IdealMixtureState S) S :=
  ChemicalMixture.comap IdealMixtureState.asActivity

open ChemicalMixture

/-- The ideal activity law in terms of the mixture interface. -/
@[chemlib_simp] theorem IdealMixtureState.activity_eq (m : IdealMixtureState S) (i : S) :
    activity m i = moleFraction m i := rfl

/-- Activity corrections combine into a single logarithm for a reaction. -/
theorem ActivityMixtureState.reaction_eq (m : ActivityMixtureState S) (ν : S → ℝ) :
    reactionGibbs m ν = standardReactionGibbs m ν +
      m.thermal.R * m.thermal.T * Real.log (reactionQuotient m ν) :=
  reactionGibbs_eq_standard_add_log m ν fun _ => rfl

/-- A reaction energy is a signed sum of molar chemical potentials in any units. -/
theorem ChemicalMixture.toUnits_reaction {M : Type*} [ChemicalMixture M S]
    (m : M) (ν : S → ℝ) (u : UnitScale) :
    toUnits u (⟨reactionGibbs m ν⟩ : Quantity MolarEnergy) =
      ∑ i, ν i * toUnits u (chemPotQuantity m i) := by
  simp only [UnitSystems.toUnits, reactionGibbs, chemPotQuantity, Finset.sum_div, mul_div_assoc]

end Chemlib.Foundations
