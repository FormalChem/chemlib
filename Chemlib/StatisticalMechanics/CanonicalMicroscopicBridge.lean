/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.StatisticalMechanics.CanonicalSystem

/-!
# Finite canonical response from microscopic energies

## Physical scope

The energy levels and accessible states are fixed. Temperature is in energy units
with the Boltzmann constant set to one. The heat capacity is a temperature derivative.
-/

@[expose] public section

namespace Chemlib.StatisticalMechanics.CanonicalMicroscopicBridge

noncomputable section

open FinsetEnsemble CanonicalSystem CanonicalSystem.CanonicalEnsemble

/-- Microscopic input at a positive temperature in energy units. -/
structure Sample (α : Type*) where
  /-- Accessible microstates. -/
  states : Finset α
  /-- A partition sum needs at least one term. -/
  nonempty : states.Nonempty
  /-- Temperature-independent energy levels. -/
  energy : α → ℝ
  /-- Thermal energy. -/
  temp : ℝ
  /-- Positive temperature. -/
  positive : 0 < temp

variable {α : Type*} (m : Sample α)

/-- Mean energy as the bath temperature varies. -/
def energyAt (T : ℝ) : ℝ := expectation m.states T⁻¹ m.energy m.energy

/-- The first logarithmic derivative of the partition sum recovers the mean. -/
theorem log_partition_response (b : ℝ) :
    HasDerivAt (fun u => Real.log (partition m.states u m.energy))
      (-expectation m.states b m.energy m.energy) b :=
  log_partition_hasDerivAt_beta m.nonempty m.energy b

/-- Differentiating twice in inverse temperature gives the second cumulant. -/
theorem log_partition_curvature (b : ℝ) :
    HasDerivAt (deriv fun u => Real.log (partition m.states u m.energy))
      (variance m.states b m.energy m.energy) b := by
  rw [show (deriv fun u => Real.log (partition m.states u m.energy)) =
      fun u => -expectation m.states u m.energy m.energy from
    funext fun u => (log_partition_response m u).deriv]
  exact (expectation_energy_hasDerivAt_beta m.nonempty m.energy b).neg.congr_deriv
    (neg_neg _)

/-- The quotient rule for finite moments followed by the inverse-temperature chain rule. -/
theorem energy_response :
    HasDerivAt (energyAt m)
      ((m.temp⁻¹) ^ 2 * variance m.states m.temp⁻¹ m.energy m.energy) m.temp := by
  have hi := (hasDerivAt_id' m.temp).inv m.positive.ne'
  apply ((expectation_energy_hasDerivAt_beta m.nonempty m.energy m.temp⁻¹).comp
    m.temp hi).congr_deriv
  simp only [inv_pow, div_eq_mul_inv]
  ring

/-- Canonical observables with heat capacity measured by differentiating the mean. -/
instance Sample.ensemble : CanonicalEnsemble (Sample α) where
  invTemp x := x.temp⁻¹
  partitionZ x := partition x.states x.temp⁻¹ x.energy
  meanEnergy x := energyAt x x.temp
  energyVariance x := variance x.states x.temp⁻¹ x.energy x.energy
  freeEnergy x := FinsetEnsemble.freeEnergy x.states x.temp⁻¹ x.energy
  heatCapacity x := deriv (energyAt x) x.temp
  partitionZ_pos x := partition_pos x.nonempty _ _
  energyVariance_nonneg x := variance_nonneg x.nonempty _ _ _
  heatCapacity_eq x := (energy_response x).deriv
  freeEnergy_eq _ := rfl

/-- The measured response agrees with the finite canonical carrier at matching β. -/
theorem heatCapacity_eq_finset :
    heatCapacity m =
      heatCapacity (FinsetCanonical.mk m.states m.nonempty m.temp⁻¹ m.energy) :=
  (energy_response m).deriv

end

end Chemlib.StatisticalMechanics.CanonicalMicroscopicBridge

namespace Chemlib.StatisticalMechanics.CanonicalMicroscopicBridge

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Microscopic heat capacity from the energy derivative. -/
@[chemlib_thermo_simp] theorem sampleCapacityQuantity
    {A : Type*} (m : Sample A) (k : Quantity Entropy) :
    (⟨CanonicalSystem.heatCapacityPerParticle m k.value⟩ : Quantity Entropy) =
      deriv (energyAt m) m.temp • k := by
  change (⟨k.value * deriv (energyAt m) m.temp⟩ : Quantity Entropy) = _
  chemlib_units

/-- Unit conversion for `sampleCapacityQuantity`. -/
@[chemlib_simp] theorem toUnits_sampleCapacityQuantity (u : UnitScale)
    {A : Type*} (m : Sample A) (k : Quantity Entropy) :
    toUnits u (⟨CanonicalSystem.heatCapacityPerParticle m k.value⟩ : Quantity Entropy) =
      deriv (energyAt m) m.temp * toUnits u k := by
  rw [sampleCapacityQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.CanonicalMicroscopicBridge
