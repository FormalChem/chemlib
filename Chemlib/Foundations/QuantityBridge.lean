/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.UnitSystems

/-!
# Coherent readings and dimensionless ratios

## Physical scope

A reading uses positive multiplicative base scales. Absolute temperatures must already
use a scale with absolute zero as its origin. Ratios use Lean's total division, so callers
modeling a physical quotient must separately justify a nonzero denominator.
-/

@[expose] public section

namespace Chemlib.Foundations.QuantityBridge

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- A numerical input tagged with its coherent unit system and dimension. -/
structure Reading (u : UnitScale) (d : Dimension) where
  /-- Numerical magnitude in the specified units. -/
  raw : ℝ

variable {u : UnitScale} {d : Dimension}

/-- Convert a tagged reading to canonical SI coordinates. -/
def Reading.si (r : Reading u d) : Quantity d := ofUnits u d r.raw

/-- Reading back in the input units recovers the original number. -/
@[chemlib_simp] theorem Reading.toUnits_si (r : Reading u d) :
    toUnits u r.si = r.raw := toUnits_ofUnits u d r.raw

/-- The SI coordinate is the raw reading times its scale. -/
@[chemlib_simp] theorem Reading.si_value (r : Reading u d) :
    r.si.value = r.raw * dimScale u d := rfl

/-- Conversion preserves and reflects strict positivity. -/
theorem Reading.si_pos_iff (r : Reading u d) : 0 < r.si.value ↔ 0 < r.raw := by
  rw [Reading.si_value, mul_pos_iff_of_pos_right (dimScale_pos u d)]

/-- Compare two quantities in the same dimension. -/
def sameDimRatio (x y : Quantity d) : Quantity Dimensionless := ⟨x.value / y.value⟩

/-- The coordinate of a ratio is the quotient of the coordinates. -/
@[chemlib_simp] theorem sameDimRatio_value (x y : Quantity d) :
    (sameDimRatio x y).value = x.value / y.value := rfl

/-- The common scale cancels in the ratio. -/
theorem sameDimRatio_in_units (u : UnitScale) (x y : Quantity d) :
    (sameDimRatio x y).value = toUnits u x / toUnits u y :=
  (dimensionless_ratio_unit_invariant u x y).symm

/-- Subtraction commutes with conversion to coherent units. -/
@[chemlib_simp] theorem toUnits_sub (u : UnitScale) (x y : Quantity d) :
    toUnits u (x - y) = toUnits u x - toUnits u y := sub_div _ _ _

/-- A dimensionless quantity has the same reading in every coherent system. -/
@[chemlib_simp] theorem toUnits_dimensionless (u : UnitScale) (q : Quantity Dimensionless) :
    toUnits u q = q.value := by
  change q.value / dimScale u 0 = q.value
  rw [dimScale_zero, div_one]

/-- Pressure times molar volume has units of molar energy. -/
theorem pressure_add_molarVolume : Pressure + MolarVolume = MolarEnergy := by dim_eq

/-- Dividing molar energy by molar volume yields a pressure. -/
theorem molarEnergy_sub_molarVolume : MolarEnergy - MolarVolume = Pressure :=
  sub_eq_iff_eq_add.mpr pressure_add_molarVolume.symm

/-- The scale of pressure times molar volume is the molar energy scale. -/
theorem pressure_mul_molarVolume_eq_molarEnergy (u : UnitScale) :
    dimScale u Pressure * dimScale u MolarVolume = dimScale u MolarEnergy := by
  rw [← dimScale_add, pressure_add_molarVolume]

/-- Prove an equality of quantities from a proof of equality of their SI coordinates. -/
macro "quantity_bridge " h:term : tactic =>
  `(tactic| (apply Quantity.value_injective; exact $h))

end

end Chemlib.Foundations.QuantityBridge
