/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.Premises
import Chemlib.Foundations.Units

/-!
# SI constants and symbolic premises

## ModelAssumptions

- **Premise structure**: Each constant supplies a positive real magnitude. A thermal state
  combines a positive absolute temperature with the SI molar gas constant.
- **Physical idealizations**: The constants use the exact SI definitions.
- **Validity regime**: Temperature inputs are expressed in kelvins.
- **Failure modes**: A bare real carries no unit information. A reading in another scale
  requires conversion before constructing the state.
- **Regime-independent results**: The Avogadro factor relates molecular and molar energy
  at every positive temperature.
-/

namespace Chemlib.Foundations.UnitsBridge
open Chemlib.Foundations.Units
open Chemlib.Foundations.Premises
noncomputable section

/-- Symbolic molar gas constant populated from the exact 2019 SI `gasConstant`. -/
def gasConstantOfUnits : GasConstant :=
  ⟨gasConstant.value, gasConstant_pos⟩

/-- Symbolic Boltzmann constant populated from the exact 2019 SI `boltzmannConstant`. -/
def boltzmannConstantOfUnits : BoltzmannConstant :=
  ⟨boltzmannConstant.value, boltzmannConstant_pos⟩

/-- Symbolic Faraday constant populated from the exact 2019 SI `faradayConstant`. -/
def faradayConstantOfUnits : FaradayConstant :=
  ⟨faradayConstant.value, faradayConstant_pos⟩

/-- Symbolic Planck constant populated from the exact 2019 SI `planckConstant`. -/
def planckConstantOfUnits : PlanckConstant :=
  ⟨planckConstant.value, planckConstant_pos⟩

/-- Construct a `PositiveTemperature` premise record from a positive kelvin value `T`. -/
def temperatureOf (T : ℝ) (hT : 0 < T) : PositiveTemperature := ⟨T, hT⟩

/-- Construct a `ThermalState` at temperature `T` using the exact 2019 SI molar gas constant. -/
def thermalStateOf (T : ℝ) (hT : 0 < T) : ThermalState :=
  { T := T, T_pos := hT, R := gasConstant.value, R_pos := gasConstant_pos }

/-- Construct a `ThermalState` from a positive dimensioned temperature quantity `T`. -/
def thermalStateOfQuantity (T : Quantity (base .temperature)) (hT : 0 < T.value) :
    ThermalState :=
  thermalStateOf T.value hT

theorem gasConstantOfUnits_R : gasConstantOfUnits.R = gasConstant.value := rfl
theorem boltzmannConstantOfUnits_kB : boltzmannConstantOfUnits.kB = boltzmannConstant.value := rfl
theorem faradayConstantOfUnits_F : faradayConstantOfUnits.F = faradayConstant.value := rfl
theorem planckConstantOfUnits_h : planckConstantOfUnits.h = planckConstant.value := rfl
theorem thermalStateOf_T (T : ℝ) (hT : 0 < T) : (thermalStateOf T hT).T = T := rfl
theorem thermalStateOf_R (T : ℝ) (hT : 0 < T) :
    (thermalStateOf T hT).R = gasConstant.value := rfl
theorem thermalStateOfQuantity_value (T : Quantity (base .temperature)) (hT : 0 < T.value) :
    (thermalStateOfQuantity T hT).T = T.value := rfl

/-- Transported from `gasConstant_value_eq`. -/
theorem gasConstantOfUnits_eq_avogadro_mul_boltzmann :
    gasConstantOfUnits.R = avogadroConstant.value * boltzmannConstantOfUnits.kB :=
  gasConstant_value_eq

/-- Transported from `faradayConstant_value_eq`. -/
theorem faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge :
    faradayConstantOfUnits.F = avogadroConstant.value * elementaryCharge.value :=
  faradayConstant_value_eq

/-- Molar and molecular thermal energy scales agree: `R * T = N_A * (k_B * T)`. -/
theorem molarEnergy_eq_avogadro_mul_molecularEnergy (T : ℝ) (hT : 0 < T) :
    (thermalStateOf T hT).R * T = avogadroConstant.value * (boltzmannConstantOfUnits.kB * T) := by
  rw [thermalStateOf_R, boltzmannConstantOfUnits_kB, gasConstant_value_eq, mul_assoc]

/-- The dimension of `R` differs from that of `k_B` by one reciprocal mole. -/
theorem gasConstant_dimension_sub_boltzmann :
    MolarEntropy - Entropy = ReciprocalAmount := by
  funext i
  simp [MolarEntropy, Entropy, ReciprocalAmount, base]

end
end Chemlib.Foundations.UnitsBridge
