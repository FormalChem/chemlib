/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib.Meta.UnitConvertTactics

namespace ChemlibTest.UnitsInteropV36

open Chemlib.Foundations.Premises
open Chemlib.Foundations.Units
open Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge

example (x : Quantity Energy) (hx : 0 < x.value) :
    0 < (x.qpow (1 / 2 : ℚ)).value := by
  exact Quantity.qpow_pos x _ hx

example (x : Quantity Dimensionless) (hx : 0 < x.value) :
    0 < (x.rpow (1 / 2 : ℝ)).value := by
  exact Quantity.rpow_pos x _ hx

example (x : Quantity Dimensionless) :
    HasQuantityDerivAt (fun q : Quantity Dimensionless => q)
      (Quantity.cast (by simp [Dimensionless]) (⟨1⟩ : Quantity Dimensionless)) x := by
  change HasDerivAt (fun t : ℝ => t) 1 x.value
  simpa using hasDerivAt_id' x.value

example (t : PositiveTemperature) : 0 < t.toQuantity.value :=
  t.toQuantity_pos

example (r : GasConstant) : 0 < r.toQuantity.value := r.toQuantity_pos
example (k : BoltzmannConstant) : 0 < k.toQuantity.value := k.toQuantity_pos
example (f : FaradayConstant) : 0 < f.toQuantity.value := f.toQuantity_pos
example (p : PlanckConstant) : 0 < p.toQuantity.value := p.toQuantity_pos
example (v : PositiveVolume) : 0 < v.toQuantity.value := v.toQuantity_pos
example (p : PositivePressure) : 0 < p.toQuantity.value := p.toQuantity_pos
example (n : PositiveAmount) : 0 < n.toQuantity.value := n.toQuantity_pos
example (c : PositiveConcentration) : 0 < c.toQuantity.value := c.toQuantity_pos
example (a : PositiveActivity) : 0 < a.toQuantity.value := a.toQuantity_pos

example : Pressure + Volume = Energy := by
  dim_check

example (u : UnitScale) (x : ℝ) :
    toUnits u (ofUnits u Energy x) = x := by
  unit_convert

example (h : Pressure = Volume) : Pressure = Volume := by
  fail_if_success dim_check
  exact h

example (x : Quantity Dimensionless) (hx : x.value = 0) :
    x.value / x.value = 0 := by
  fail_if_success unit_convert
  simp [hx]

example : (Quantity.zpow (⟨0⟩ : Quantity Dimensionless) (-1)).value = 0 := by
  fail_if_success exact Quantity.zpow_pos (⟨0⟩ : Quantity Dimensionless) (-1) (by norm_num)
  norm_num [Quantity.zpow_value]

example (x : Quantity Dimensionless) (hx : x.value ≤ 0)
    (hbad : Quantity.exp (Quantity.log x) = x) : False := by
  fail_if_success exact Quantity.exp_log x (by positivity)
  have hp : 0 < (Quantity.exp (Quantity.log x)).value := Quantity.exp_pos _
  rw [hbad] at hp
  exact (not_lt_of_ge hx) hp

example (u : UnitScale) (x : ℝ) (h : x + 273.15 = x) :
    toUnits u (ofUnits u (base .temperature) (x + 273.15)) = x := by
  fail_if_success unit_convert
  rw [toUnits_ofUnits, h]

end ChemlibTest.UnitsInteropV36
