/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.IsingGibbsCoexistence
public import Chemlib.StatisticalMechanics.MeanFieldMagnetization
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.Basic
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass

/-!
# Dimensional Curie point and reduced mean-field coupling

The exchange energy is per bond. Coordination counts the neighbours of one spin.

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

namespace Chemlib.StatisticalMechanics.MeanFieldMagnetization

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises Chemlib.Foundations.QuantityBridge

/-- Curie temperature for exchange energy J and coordination z. -/
noncomputable def curiePoint (J : Quantity Energy) (z : ℕ) (k : BoltzmannConstant) :
    Quantity (base .temperature) := ⟨curieTemperature J.value z k.kB⟩

/-- Positive exchange and nonzero coordination give a positive Curie point. -/
theorem curiePoint_pos (J : Quantity Energy) (hJ : 0 < J.value) {z : ℕ} (hz : 0 < z)
    (k : BoltzmannConstant) : 0 < (curiePoint J z k).value := by
  change 0 < J.value * z / k.kB
  chemlib_pos

/-- At criticality the thermal energy equals the total exchange scale. -/
@[chemlib_thermo_simp] theorem criticalThermalEnergy (J : Quantity Energy) (z : ℕ)
    (k : BoltzmannConstant) :
    Quantity.cast (by dim_eq) (boltzmannQuantity k * curiePoint J z k) = (z : ℝ) • J := by
  have hk := k.kB_pos.ne'
  change (⟨k.kB * (J.value * z / k.kB)⟩ : Quantity Energy) = _
  chemlib_units

/-- The critical relation holds for readings in every coherent system. -/
@[chemlib_simp] theorem toUnits_criticalThermalEnergy (u : UnitScale) (J : Quantity Energy)
    (z : ℕ) (k : BoltzmannConstant) :
    toUnits u (boltzmannQuantity k) * toUnits u (curiePoint J z k) =
      z * toUnits u J := by
  have h := congrArg (toUnits u) (criticalThermalEnergy J z k)
  rwa [toUnits_cast, toUnits_mul, toUnits_smul] at h

/-- The reduced exchange is the dimensionless ratio βJ. -/
theorem reducedExchange (J : Quantity Energy) (k : BoltzmannConstant)
    (t : PositiveTemperature) :
    (sameDimRatio J (molecularThermalEnergyQuantity k t)).value =
      (k.kB * t.T)⁻¹ * J.value := by
  change J.value / (k.kB * t.T) = _
  rw [div_eq_inv_mul]

/-- Measuring J, k and T in another system preserves βJ. -/
theorem reducedExchange_invariant (u : UnitScale) (J : Quantity Energy)
    (k : BoltzmannConstant) (t : PositiveTemperature) :
    toUnits u J / (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t)) =
      (k.kB * t.T)⁻¹ * J.value := by
  rw [molecular_ratio_unit_invariant, div_eq_inv_mul]

/-- The control parameter of the mean-field equation is the Curie temperature ratio. -/
theorem reducedCoupling_eq_temperatureRatio (J : Quantity Energy) (z : ℕ)
    (k : BoltzmannConstant) (t : PositiveTemperature) :
    (k.kB * t.T)⁻¹ * (z * J.value) = (curiePoint J z k).value / t.T := by
  change _ = J.value * z / k.kB / t.T
  rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring


noncomputable section


open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open IsingGibbsCoexistence

/-- Express the sufficient Peierls condition using the mean-field scale per neighbor. -/
theorem splitting_of_curie_ratio (J h : Quantity Energy) (hh : 0 < h.value)
    (k : BoltzmannConstant) (t : PositiveTemperature)
    (hc : IsingPhaseTransition.Peierls.Cold ((curiePoint J 1 k).value / t.T)) :
    ∃ μ ν, IsGibbs (k.kB * t.T)⁻¹ J.value μ ∧ IsGibbs (k.kB * t.T)⁻¹ J.value ν ∧
      (fieldEnergy h μ).value < (fieldEnergy h ν).value := by
  rw [← reducedCoupling_eq_temperatureRatio, Nat.cast_one, one_mul] at hc
  exact field_splitting hc h hh


end


open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations.Units Chemlib.Foundations.Premises

/-- The canonical coupling inferred from the bath equals the Curie ratio. -/
theorem canonical_curie_ratio {M : Type*} [CanonicalEnsemble M] (m : M)
    (J : Quantity Energy) (z : ℕ) (k : BoltzmannConstant) (t : PositiveTemperature)
    (h : CanonicalEnsemble.invTemp m = (k.kB * t.T)⁻¹) :
    CanonicalEnsemble.invTemp m * (z * J.value) = (curiePoint J z k).value / t.T := by
  rw [h, reducedCoupling_eq_temperatureRatio]

end Chemlib.StatisticalMechanics.MeanFieldMagnetization
