/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib.Foundations.UnitSystems
import Chemlib.Meta.Tactics

namespace ChemlibTest.UnitsAndPremises
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

example (p : Quantity Pressure) (v : Quantity MolarVolume) :
    (Quantity.cast (show Pressure + MolarVolume = MolarEnergy by dim_eq) (p * v)).value =
      p.value * v.value := by simp only [chemlib_simp]

example (s : ThermalState) :
    toUnits siScale (molarThermalEnergyQuantity s) = s.R * s.T := by
  rw [toUnits_molarThermalEnergy, toUnits_si, toUnits_si]
  rfl

noncomputable example (s : FluidState) : PositivePressure := ⟨s.R * s.T / s.V, s.idealPressure_pos⟩

example (s : SolutionState) :
    0 < toUnits siScale (⟨s.c⟩ : Quantity Concentration) :=
  toUnits_pos siScale s.c_pos

example (u : UnitScale) (T : Quantity (base .temperature)) (h : 0 < T.value) :
    thermalStateOfUnits u (toUnits u T) (toUnits_pos u h) = thermalStateOfQuantity T h :=
  thermalStateOfUnits_toUnits u T h

example : planckQuantity planckConstantOfUnits = planckConstant ∧
    faradayQuantity faradayConstantOfUnits = faradayConstant :=
  ⟨planckQuantity_ofUnits, faradayQuantity_ofUnits⟩

end ChemlibTest.UnitsAndPremises
