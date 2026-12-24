/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.Tactics

/-!
# Converting a molar activation barrier between coherent unit systems
-/

@[expose] public section

namespace Examples.ActivationEnergy
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- A molar activation barrier of 12 kcal/mol. -/
def barrier : Quantity MolarEnergy := (12 : ℝ) • kilocaloriePerMole

example : MolarEnergy - (MolarEntropy + base .temperature) = 0 := by chemlib_dim

example : toUnits siScale barrier = 50208 ∧ toUnits thermochemScale barrier = 12 := by
  unfold barrier
  rw [toUnits_smul, toUnits_smul, thermochemScale_kilocaloriePerMole, toUnits_si]
  norm_num [kilocaloriePerMole]

/-- The Arrhenius exponent uses the same scale for the barrier and RT. -/
def ratio (u : UnitScale) (T : ℝ) (hT : 0 < T) : ℝ :=
  let s := thermalStateOf T hT
  toUnits u barrier / (toUnits u (gasConstantQuantity s.toGasConstant) *
    toUnits u (temperatureQuantity s.toPositiveTemperature))

example (T : ℝ) (hT : 0 < T) : ratio siScale T hT = ratio thermochemScale T hT := by
  unfold ratio
  simp only [molar_ratio_unit_invariant]

end
end Examples.ActivationEnergy
