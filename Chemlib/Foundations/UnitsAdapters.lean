/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.UnitsBridge
import Chemlib.Foundations.UnitSystems

/-!
# Thermal quantities in coherent units

## ModelAssumptions

- **Premise structure**: Each positive parameter supplies its SI magnitude. A thermal state
  supplies both temperature and the molar gas constant.
- **Physical idealizations**: Coherent unit changes multiply each base unit by a positive factor.
- **Validity regime**: Energy ratios use absolute temperature and a common system of units.
- **Failure modes**: An offset temperature scale requires a separate translation. Independent
  symbolic constants need a calibration relation to recover the Avogadro factor.
- **Regime-independent results**: Ratios of like dimensions are invariant. The Avogadro factor
  itself transforms as inverse amount of substance.
-/

namespace Chemlib.Foundations.UnitsAdapters

open Chemlib.Foundations.Units Chemlib.Foundations.Premises
open Chemlib.Foundations.UnitsBridge Chemlib.Foundations.UnitSystems

noncomputable section

/-- Absolute temperature. -/
def temperatureQuantity (t : PositiveTemperature) : Quantity (base .temperature) := ⟨t.T⟩

/-- Molar gas constant. -/
def gasConstantQuantity (r : GasConstant) : Quantity MolarEntropy := ⟨r.R⟩

/-- Boltzmann constant. -/
def boltzmannQuantity (k : BoltzmannConstant) : Quantity Entropy := ⟨k.kB⟩

/-- Faraday constant. -/
def faradayQuantity (f : FaradayConstant) : Quantity MolarCharge := ⟨f.F⟩

/-- Planck constant. -/
def planckQuantity (p : PlanckConstant) : Quantity Action := ⟨p.h⟩

/-- Molar thermal energy at the state's temperature. -/
def molarThermalEnergyQuantity (s : ThermalState) : Quantity MolarEnergy :=
  Quantity.cast molarEntropy_add_temperature
    (gasConstantQuantity s.toGasConstant * temperatureQuantity s.toPositiveTemperature)

/-- Thermal energy per particle. -/
def molecularThermalEnergyQuantity (k : BoltzmannConstant) (t : PositiveTemperature) :
    Quantity Energy :=
  Quantity.cast entropy_add_temperature (boltzmannQuantity k * temperatureQuantity t)

theorem temperatureQuantity_pos (t : PositiveTemperature) :
    0 < (temperatureQuantity t).value := t.T_pos

theorem gasConstantQuantity_pos (r : GasConstant) : 0 < (gasConstantQuantity r).value := r.R_pos

theorem boltzmannQuantity_pos (k : BoltzmannConstant) : 0 < (boltzmannQuantity k).value := k.kB_pos

theorem faradayQuantity_pos (f : FaradayConstant) : 0 < (faradayQuantity f).value := f.F_pos

theorem planckQuantity_pos (p : PlanckConstant) : 0 < (planckQuantity p).value := p.h_pos

theorem molarThermalEnergyQuantity_pos (s : ThermalState) :
    0 < (molarThermalEnergyQuantity s).value := mul_pos s.R_pos s.T_pos

theorem molecularThermalEnergyQuantity_pos (k : BoltzmannConstant) (t : PositiveTemperature) :
    0 < (molecularThermalEnergyQuantity k t).value := mul_pos k.kB_pos t.T_pos

theorem temperatureOf_temperatureQuantity (t : PositiveTemperature) :
    temperatureOf (temperatureQuantity t).value (temperatureQuantity_pos t) = t := rfl

theorem temperatureQuantity_thermalStateOfQuantity (q : Quantity (base .temperature))
    (hq : 0 < q.value) :
    temperatureQuantity (thermalStateOfQuantity q hq).toPositiveTemperature = q := rfl

theorem gasConstantQuantity_ofUnits : gasConstantQuantity gasConstantOfUnits = gasConstant := rfl

theorem boltzmannQuantity_ofUnits :
    boltzmannQuantity boltzmannConstantOfUnits = boltzmannConstant := rfl

theorem faradayQuantity_ofUnits : faradayQuantity faradayConstantOfUnits = faradayConstant := rfl

theorem planckQuantity_ofUnits : planckQuantity planckConstantOfUnits = planckConstant := rfl

variable (u : UnitScale)

theorem toUnits_pos {d : Dimension} {q : Quantity d} (hq : 0 < q.value) :
    0 < toUnits u q := div_pos hq (dimScale_pos u d)

theorem ofUnits_pos (d : Dimension) {x : ℝ} (hx : 0 < x) :
    0 < (ofUnits u d x).value := mul_pos hx (dimScale_pos u d)

/-- Interpret a positive reading in the given temperature unit and use the SI gas constant. -/
def thermalStateOfUnits (x : ℝ) (hx : 0 < x) : ThermalState :=
  thermalStateOfQuantity (ofUnits u (base .temperature) x) (ofUnits_pos u _ hx)

theorem thermalStateOfUnits_reading (x : ℝ) (hx : 0 < x) :
    toUnits u (temperatureQuantity (thermalStateOfUnits u x hx).toPositiveTemperature) = x :=
  toUnits_ofUnits u _ x

theorem thermalStateOfUnits_toUnits (q : Quantity (base .temperature)) (hq : 0 < q.value) :
    thermalStateOfUnits u (toUnits u q) (toUnits_pos u hq) = thermalStateOfQuantity q hq := by
  unfold thermalStateOfUnits
  simp only [ofUnits_toUnits]

theorem toUnits_molarThermalEnergy (s : ThermalState) :
    toUnits u (molarThermalEnergyQuantity s) =
      toUnits u (gasConstantQuantity s.toGasConstant) *
        toUnits u (temperatureQuantity s.toPositiveTemperature) := by
  rw [molarThermalEnergyQuantity, toUnits_cast, toUnits_mul]

theorem toUnits_molecularThermalEnergy (k : BoltzmannConstant) (t : PositiveTemperature) :
    toUnits u (molecularThermalEnergyQuantity k t) =
      toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t) := by
  rw [molecularThermalEnergyQuantity, toUnits_cast, toUnits_mul]

theorem dimensionless_ratio_unit_invariant {d : Dimension} (x y : Quantity d) :
    toUnits u x / toUnits u y = x.value / y.value := by
  rw [← toUnits_div, Chemlib.Foundations.UnitSystems.toUnits,
    Quantity.div_value, sub_self, dimScale_zero, div_one]

theorem molar_ratio_unit_invariant (E : Quantity MolarEnergy) (s : ThermalState) :
    toUnits u E / (toUnits u (gasConstantQuantity s.toGasConstant) *
      toUnits u (temperatureQuantity s.toPositiveTemperature)) = E.value / (s.R * s.T) := by
  rw [← toUnits_molarThermalEnergy, dimensionless_ratio_unit_invariant]
  rfl

theorem molecular_ratio_unit_invariant (E : Quantity Energy) (k : BoltzmannConstant)
    (t : PositiveTemperature) :
    toUnits u E / (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t)) =
      E.value / (k.kB * t.T) := by
  rw [← toUnits_molecularThermalEnergy, dimensionless_ratio_unit_invariant]
  rfl

theorem potential_ratio_unit_invariant (f : FaradayConstant) (φ : Quantity ElectricPotential)
    (s : ThermalState) :
    toUnits u (faradayQuantity f) * toUnits u φ /
      (toUnits u (gasConstantQuantity s.toGasConstant) *
        toUnits u (temperatureQuantity s.toPositiveTemperature)) =
      f.F * φ.value / (s.R * s.T) := by
  have h : MolarCharge + ElectricPotential = MolarEnergy := by
    rw [← molarEnergy_sub_molarCharge, add_comm, sub_add_cancel]
  rw [← toUnits_mul, ← toUnits_cast u h, molar_ratio_unit_invariant]
  rfl

theorem thermalEnergy_avogadro (t : PositiveTemperature) :
    toUnits u (molarThermalEnergyQuantity (thermalStateOf t.T t.T_pos)) =
      toUnits u avogadroConstant *
        toUnits u (molecularThermalEnergyQuantity boltzmannConstantOfUnits t) := by
  rw [← toUnits_mul, ← toUnits_cast u reciprocalAmount_add_energy]
  exact congrArg (toUnits u)
    (Quantity.ext (molarEnergy_eq_avogadro_mul_molecularEnergy t.T t.T_pos))

/-- Coherent scale with energy in thermochemical kilocalories and amount in moles.
Only the mass unit changes, to 4184 kilograms. -/
def thermochemScale : UnitScale where
  scale b := if b = .mass then 4184 else 1
  scale_pos b := by split <;> norm_num

theorem thermochemScale_kilocaloriePerMole :
    toUnits thermochemScale kilocaloriePerMole = 1 := by
  norm_num [Chemlib.Foundations.UnitSystems.toUnits, kilocaloriePerMole, MolarEnergy,
    two_smul, dimScale_sub, dimScale_add,
    dimScale_base, thermochemScale]

/-- One thermochemical kilocalorie per mole at 298.15 K. -/
theorem thermal_ratio_298_15 :
    let t := temperatureOf (29815 / 100) (by norm_num)
    toUnits siScale kilocaloriePerMole /
      (toUnits siScale gasConstant * toUnits siScale (temperatureQuantity t)) =
    toUnits thermochemScale kilocaloriePerMole /
      (toUnits thermochemScale gasConstant * toUnits thermochemScale (temperatureQuantity t)) := by
  let s := thermalStateOf (29815 / 100) (by norm_num)
  exact (molar_ratio_unit_invariant siScale kilocaloriePerMole s).trans
    (molar_ratio_unit_invariant thermochemScale kilocaloriePerMole s).symm

end
end Chemlib.Foundations.UnitsAdapters
