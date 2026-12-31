/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Electrochemistry.NernstEquation

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.Positivity

/-!
# Dimensional electrochemistry

## Physical Scope

Positive magnitudes are used throughout. The Nernst slope multiplies a natural logarithm with
positive electron count. A lumped ohmic resistance and a constant double-layer capacitance
describe the voltage drop and stored charge. Power uses the passive sign convention.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.DimensionalElectrochemistry

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Potential drop per current. -/
@[chemlib_dim] def Resistance : Dimension := ElectricPotential - base .current

/-- Charge per potential difference. -/
@[chemlib_dim] def Capacitance : Dimension := Charge - ElectricPotential

section

variable (T : Quantity (base .temperature))

/-- Thermal voltage. -/
def thermalVoltage (T : Quantity (base .temperature)) :
    Quantity ElectricPotential :=
  Quantity.cast (by dim_eq) ((gasConstant * T) / faradayConstant)

/-- Positivity of the thermal voltage. -/
theorem thermalVoltage_pos (hT : 0 < T.value) :
    0 < (thermalVoltage T).value :=
  div_pos (mul_pos gasConstant_pos hT) faradayConstant_pos

/-- Coherent unit conversion for the thermal voltage. -/
theorem thermalVoltage_toUnits (u : UnitScale)
    (_hT : 0 < T.value) :
    toUnits u (thermalVoltage T) =
      (toUnits u gasConstant * toUnits u T) / toUnits u faradayConstant := by
  simp only [thermalVoltage, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the thermal voltage. -/
theorem thermalVoltage_si (hT : 0 < T.value) :
    (thermalVoltage T).value =
      (gasConstantOfUnits.R * T.value) / faradayConstantOfUnits.F := by
  rw [gasConstantOfUnits_R, faradayConstantOfUnits_F]
  simpa only [toUnits_si] using thermalVoltage_toUnits T siScale hT

end

section

variable (T : Quantity (base .temperature)) (z : ℝ)

/-- Nernst slope magnitude. -/
def nernstSlope (T : Quantity (base .temperature)) (z : ℝ) :
    Quantity ElectricPotential :=
  Quantity.cast (by dim_eq) ((gasConstant * T) / (z • faradayConstant))

/-- Positivity of the Nernst slope magnitude. -/
theorem nernstSlope_pos (hT : 0 < T.value) (hz : 0 < z) :
    0 < (nernstSlope T z).value :=
  div_pos (mul_pos gasConstant_pos hT) (mul_pos hz faradayConstant_pos)

/-- Coherent unit conversion for the Nernst slope magnitude. -/
theorem nernstSlope_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hz : 0 < z) :
    toUnits u (nernstSlope T z) =
      (toUnits u gasConstant * toUnits u T) / (z * toUnits u faradayConstant) := by
  simp only [nernstSlope, toUnits_cast, toUnits_mul, toUnits_smul, toUnits_div]

/-- SI reading of the Nernst slope magnitude. -/
theorem nernstSlope_si (hT : 0 < T.value) (hz : 0 < z) :
    (nernstSlope T z).value =
      (gasConstantOfUnits.R * T.value) / (z * faradayConstantOfUnits.F) := by
  rw [gasConstantOfUnits_R, faradayConstantOfUnits_F]
  simpa only [toUnits_si] using nernstSlope_toUnits T z siScale hT hz

end

section

variable (I : Quantity (base .current)) (Ω : Quantity Resistance)

/-- Ohmic overpotential magnitude. -/
def ohmicDrop (I : Quantity (base .current)) (Ω : Quantity Resistance) :
    Quantity ElectricPotential :=
  Quantity.cast (by dim_eq) (I * Ω)

/-- Positivity of the ohmic overpotential magnitude. -/
theorem ohmicDrop_pos (hI : 0 < I.value) (hΩ : 0 < Ω.value) :
    0 < (ohmicDrop I Ω).value :=
  mul_pos hI hΩ

/-- Coherent unit conversion for the ohmic overpotential magnitude. -/
theorem ohmicDrop_toUnits (u : UnitScale)
    (_hI : 0 < I.value) (_hΩ : 0 < Ω.value) :
    toUnits u (ohmicDrop I Ω) =
      toUnits u I * toUnits u Ω := by
  simp only [ohmicDrop, toUnits_cast, toUnits_mul]

/-- SI reading of the ohmic overpotential magnitude. -/
theorem ohmicDrop_si (hI : 0 < I.value) (hΩ : 0 < Ω.value) :
    (ohmicDrop I Ω).value =
      I.value * Ω.value := by
  simpa only [toUnits_si] using ohmicDrop_toUnits I Ω siScale hI hΩ

end

section

variable (I : Quantity (base .current)) (φ : Quantity ElectricPotential)

/-- Electric power. -/
def electricPower (I : Quantity (base .current)) (φ : Quantity ElectricPotential) :
    Quantity Power :=
  Quantity.cast (by dim_eq) (I * φ)

/-- Positivity of the electric power. -/
theorem electricPower_pos (hI : 0 < I.value) (hφ : 0 < φ.value) :
    0 < (electricPower I φ).value :=
  mul_pos hI hφ

/-- Coherent unit conversion for the electric power. -/
theorem electricPower_toUnits (u : UnitScale)
    (_hI : 0 < I.value) (_hφ : 0 < φ.value) :
    toUnits u (electricPower I φ) =
      toUnits u I * toUnits u φ := by
  simp only [electricPower, toUnits_cast, toUnits_mul]

/-- SI reading of the electric power. -/
theorem electricPower_si (hI : 0 < I.value) (hφ : 0 < φ.value) :
    (electricPower I φ).value =
      I.value * φ.value := by
  simpa only [toUnits_si] using electricPower_toUnits I φ siScale hI hφ

end

section

variable (C : Quantity Capacitance) (φ : Quantity ElectricPotential)

/-- Double-layer charge magnitude. -/
def doubleLayerCharge (C : Quantity Capacitance) (φ : Quantity ElectricPotential) :
    Quantity Charge :=
  Quantity.cast (by dim_eq) (C * φ)

/-- Positivity of the double-layer charge magnitude. -/
theorem doubleLayerCharge_pos (hC : 0 < C.value) (hφ : 0 < φ.value) :
    0 < (doubleLayerCharge C φ).value :=
  mul_pos hC hφ

/-- Coherent unit conversion for the double-layer charge magnitude. -/
theorem doubleLayerCharge_toUnits (u : UnitScale)
    (_hC : 0 < C.value) (_hφ : 0 < φ.value) :
    toUnits u (doubleLayerCharge C φ) =
      toUnits u C * toUnits u φ := by
  simp only [doubleLayerCharge, toUnits_cast, toUnits_mul]

/-- SI reading of the double-layer charge magnitude. -/
theorem doubleLayerCharge_si (hC : 0 < C.value) (hφ : 0 < φ.value) :
    (doubleLayerCharge C φ).value =
      C.value * φ.value := by
  simpa only [toUnits_si] using doubleLayerCharge_toUnits C φ siScale hC hφ

end

end

open Chemlib.Foundations

/-- A fixed passive resistance converts a current into the dimensioned ohmic drop. -/
theorem ohmic_response {A : Type*} [LinearTransportLaw A] (a : A)
    (i : Quantity (base .current)) :
    (ohmicDrop i ⟨LinearTransportLaw.L a⟩).value = LinearTransportLaw.J a i.value := by
  rw [LinearTransportLaw.linear]
  exact mul_comm _ _

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Charge per mole of electrons in C/mol. -/
theorem faraday_charge :
    faradayConstant.value =
      96485.3321233100184 := by
  chemlib_convert

/-- Strict bounds for charge per mole of electrons in C/mol. -/
theorem faraday_charge_bounds :
    faradayConstant.value ∈
      Set.Ioo 96485.33 96485.34 := by
  chemlib_interval

/-- Elementary charge in coulombs. -/
theorem electron_charge :
    elementaryCharge.value =
      1602176634 / 10 ^ 28 := by
  chemlib_convert

/-- Strict bounds for elementary charge in coulombs. -/
theorem electron_charge_bounds :
    elementaryCharge.value ∈
      Set.Ioo 1.6021e-19 1.6022e-19 := by
  chemlib_interval

/-- Thermal voltage of a unit charge at 298.15 K in volts. -/
theorem ambient_voltage_bounds :
    (thermalVoltage ⟨298.15⟩).value ∈ Set.Ioo 0.02569 0.02570 := by
  change gasConstant.value * 298.15 / faradayConstant.value ∈ Set.Ioo 0.02569 0.02570
  chemlib_interval

/-- Nernst potential with a dimensionless reaction quotient logarithm. -/
noncomputable def nernstPotentialQuantity (E₀ : Quantity ElectricPotential)
    (T : Quantity (base .temperature)) (n Q : Quantity Dimensionless) :
    Quantity ElectricPotential :=
  E₀ - Quantity.cast (by dim_eq)
    ((gasConstant * T / (n * faradayConstant)) * Quantity.log Q)

/-- The dimensioned Nernst expression agrees with the scalar Nernst equation. -/
theorem nernstPotentialQuantity_bridge
    (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) :
    (nernstPotentialQuantity E₀ T n Q).value =
      Chemlib.Electrochemistry.NernstEquation.nernst E₀.value gasConstant.value T.value n.value
        faradayConstant.value Q.value := by
  rfl

/-- The Nernst potential has the logarithmic reaction-quotient derivative. -/
theorem nernst_log_derivative
    (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) (hT : 0 < T.value) (hn : 0 < n.value)
    (hQ : 0 < Q.value) :
    HasQuantityDerivAt (fun q : Quantity Dimensionless => nernstPotentialQuantity E₀ T n q)
      (Quantity.cast (by dim_eq)
        (-(gasConstant * T / (n * faradayConstant)) / Q)) Q := by
  change HasDerivAt
    (Chemlib.Electrochemistry.NernstEquation.nernst E₀.value gasConstant.value T.value
      n.value faradayConstant.value) _ Q.value
  exact Chemlib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log gasConstant_pos hT hn
    faradayConstant_pos hQ

end Chemlib.Electrochemistry.DimensionalElectrochemistry
