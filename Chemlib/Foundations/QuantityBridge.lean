/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.UnitSystems

/-!
# Coherent readings and dimensionless ratios

## Physical Scope

A reading uses positive multiplicative base scales. Absolute temperatures must already
use a scale with absolute zero as its origin. Ratios use Lean's total division, so callers
modeling a physical quotient must separately justify a nonzero denominator.
-/

@[expose] public section

namespace Chemlib.Foundations.QuantityBridge

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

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

theorem sameDimRatio_ne_zero {d : Dimension} (x y : Quantity d) (hy : y.value ≠ 0) :
    (sameDimRatio x y).value * y.value = x.value := by
  rw [sameDimRatio_value]
  exact div_mul_cancel₀ x.value hy

/-- A ratio whose inputs are known to be positive. -/
@[nolint unusedArguments]
def posRatio {d : Dimension} (x y : Quantity d) (_hx : 0 < x.value) (_hy : 0 < y.value) :
    Quantity Dimensionless :=
  sameDimRatio x y

@[simp, chemlib_simp] theorem posRatio_value {d : Dimension} (x y : Quantity d)
    (hx : 0 < x.value) (hy : 0 < y.value) :
    (posRatio x y hx hy).value = x.value / y.value := rfl

theorem posRatio_pos {d : Dimension} (x y : Quantity d) (hx : 0 < x.value) (hy : 0 < y.value) :
    0 < (posRatio x y hx hy).value := div_pos hx hy

/-- Convert a positive temperature premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PositiveTemperature.toQuantity
    (t : PositiveTemperature) :
    Quantity (base .temperature) := ⟨t.T⟩

theorem _root_.Chemlib.Foundations.Premises.PositiveTemperature.toQuantity_pos
    (t : PositiveTemperature) :
    0 < t.toQuantity.value := t.T_pos

/-- Convert a gas constant premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.GasConstant.toQuantity
    (r : GasConstant) : Quantity MolarEntropy := ⟨r.R⟩

theorem _root_.Chemlib.Foundations.Premises.GasConstant.toQuantity_pos
    (r : GasConstant) : 0 < r.toQuantity.value := r.R_pos

/-- Convert a Boltzmann constant premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.BoltzmannConstant.toQuantity
    (k : BoltzmannConstant) : Quantity Entropy := ⟨k.kB⟩

theorem _root_.Chemlib.Foundations.Premises.BoltzmannConstant.toQuantity_pos
    (k : BoltzmannConstant) : 0 < k.toQuantity.value := k.kB_pos

/-- Convert a Faraday constant premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.FaradayConstant.toQuantity
    (f : FaradayConstant) : Quantity MolarCharge := ⟨f.F⟩

theorem _root_.Chemlib.Foundations.Premises.FaradayConstant.toQuantity_pos
    (f : FaradayConstant) : 0 < f.toQuantity.value := f.F_pos

/-- Convert a Planck constant premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PlanckConstant.toQuantity
    (p : PlanckConstant) : Quantity Action := ⟨p.h⟩

theorem _root_.Chemlib.Foundations.Premises.PlanckConstant.toQuantity_pos
    (p : PlanckConstant) : 0 < p.toQuantity.value := p.h_pos

/-- Convert a positive volume premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PositiveVolume.toQuantity
    (v : PositiveVolume) : Quantity Volume := ⟨v.V⟩

theorem _root_.Chemlib.Foundations.Premises.PositiveVolume.toQuantity_pos
    (v : PositiveVolume) : 0 < v.toQuantity.value := v.V_pos

/-- Convert a positive pressure premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PositivePressure.toQuantity
    (p : PositivePressure) : Quantity Pressure := ⟨p.P⟩

theorem _root_.Chemlib.Foundations.Premises.PositivePressure.toQuantity_pos
    (p : PositivePressure) : 0 < p.toQuantity.value := p.P_pos

/-- Convert a positive amount premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PositiveAmount.toQuantity
    (n : PositiveAmount) : Quantity (base .amount) := ⟨n.n⟩

theorem _root_.Chemlib.Foundations.Premises.PositiveAmount.toQuantity_pos
    (n : PositiveAmount) : 0 < n.toQuantity.value := n.n_pos

/-- Convert a positive concentration premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PositiveConcentration.toQuantity
    (c : PositiveConcentration) : Quantity Concentration := ⟨c.c⟩

theorem _root_.Chemlib.Foundations.Premises.PositiveConcentration.toQuantity_pos
    (c : PositiveConcentration) :
    0 < c.toQuantity.value := c.c_pos

/-- Convert a positive activity premise to a typed quantity. -/
def _root_.Chemlib.Foundations.Premises.PositiveActivity.toQuantity
    (a : PositiveActivity) : Quantity Dimensionless := ⟨a.a⟩

theorem _root_.Chemlib.Foundations.Premises.PositiveActivity.toQuantity_pos
    (a : PositiveActivity) : 0 < a.toQuantity.value := a.a_pos

theorem dimScale_exp (u : UnitScale) (q : Quantity Dimensionless) :
    toUnits u (Quantity.exp q) = (Quantity.exp q).value := by
  exact toUnits_dimensionless u _

theorem dimScale_log (u : UnitScale) (q : Quantity Dimensionless) :
    toUnits u (Quantity.log q) = (Quantity.log q).value := by
  exact toUnits_dimensionless u _

theorem dimScale_rpow (u : UnitScale) (q : Quantity Dimensionless) (r : ℝ) :
    toUnits u (q.rpow r) = (q.rpow r).value := by
  exact toUnits_dimensionless u _

theorem dimScale_sameDimRatio (u : UnitScale) {d : Dimension} (x y : Quantity d) :
    toUnits u (sameDimRatio x y) = (sameDimRatio x y).value := by
  exact toUnits_dimensionless u _

theorem dimScale_reactionQuotient {ι : Type*} [Fintype ι] (u : UnitScale)
    (a : ι → Quantity Dimensionless) (ν : ι → ℝ) :
    toUnits u (reactionQuotient a ν) = (reactionQuotient a ν).value := by
  exact toUnits_dimensionless u _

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
