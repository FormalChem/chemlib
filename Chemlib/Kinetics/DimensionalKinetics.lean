/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.Positivity

/-!
# Dimensional kinetics

## Physical scope

Positive rate constants describe irreversible first-order decay and a quadratic rate law. The
Eyring frequency excludes the transmission factor. The squared speed is a single Cartesian thermal
variance. The Arrhenius ratio is the magnitude of the exponent for positive molar activation
energy. Mass and absolute temperature are positive.
-/

@[expose] public section

namespace Chemlib.Kinetics.DimensionalKinetics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Rate coefficient for a quadratic concentration law. -/
@[chemlib_dim] def SecondOrder : Dimension := Frequency - Concentration

section

variable (k : Quantity Frequency)

/-- First-order half-life. -/
def firstOrderHalfLife (k : Quantity Frequency) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) ((Real.log 2 • Quantity.one) / k)

/-- Positivity of the first-order half-life. -/
theorem firstOrderHalfLife_pos (hk : 0 < k.value) :
    0 < (firstOrderHalfLife k).value :=
  div_pos (mul_pos (Real.log_pos one_lt_two) one_pos) hk

/-- Coherent unit conversion for the first-order half-life. -/
theorem firstOrderHalfLife_toUnits (u : UnitScale)
    (_hk : 0 < k.value) :
    toUnits u (firstOrderHalfLife k) =
      Real.log 2 / toUnits u k := by
  have hOne : toUnits u Quantity.one = 1 := by
    change 1 / dimScale u 0 = 1
    rw [dimScale_zero, div_one]
  rw [firstOrderHalfLife, toUnits_cast, toUnits_div, toUnits_smul, hOne, mul_one]

/-- SI reading of the first-order half-life. -/
theorem firstOrderHalfLife_si (hk : 0 < k.value) :
    (firstOrderHalfLife k).value =
      Real.log 2 / k.value := by
  simpa only [toUnits_si] using firstOrderHalfLife_toUnits k siScale hk

end

section

variable (b : Quantity SecondOrder) (c : Quantity Concentration)

/-- Quadratic initial rate. -/
def secondOrderRate (b : Quantity SecondOrder) (c : Quantity Concentration) :
    Quantity ReactionRate :=
  Quantity.cast (by dim_eq) ((b * c) * c)

/-- Positivity of the quadratic initial rate. -/
theorem secondOrderRate_pos (hb : 0 < b.value) (hc : 0 < c.value) :
    0 < (secondOrderRate b c).value :=
  mul_pos (mul_pos hb hc) hc

/-- Coherent unit conversion for the quadratic initial rate. -/
theorem secondOrderRate_toUnits (u : UnitScale)
    (_hb : 0 < b.value) (_hc : 0 < c.value) :
    toUnits u (secondOrderRate b c) =
      toUnits u b * toUnits u c ^ 2 := by
  simp only [secondOrderRate, toUnits_cast, toUnits_mul, sq, mul_assoc]

/-- SI reading of the quadratic initial rate. -/
theorem secondOrderRate_si (hb : 0 < b.value) (hc : 0 < c.value) :
    (secondOrderRate b c).value =
      b.value * c.value ^ 2 := by
  simpa only [toUnits_si] using secondOrderRate_toUnits b c siScale hb hc

end

section

variable (T : Quantity (base .temperature))

/-- Eyring frequency. -/
def eyringPrefactor (T : Quantity (base .temperature)) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) ((boltzmannConstant * T) / planckConstant)

/-- Positivity of the Eyring frequency. -/
theorem eyringPrefactor_pos (hT : 0 < T.value) :
    0 < (eyringPrefactor T).value :=
  div_pos (mul_pos boltzmannConstant_pos hT) planckConstant_pos

/-- Coherent unit conversion for the Eyring frequency. -/
theorem eyringPrefactor_toUnits (u : UnitScale)
    (_hT : 0 < T.value) :
    toUnits u (eyringPrefactor T) =
      (toUnits u boltzmannConstant * toUnits u T) / toUnits u planckConstant := by
  simp only [eyringPrefactor, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the Eyring frequency. -/
theorem eyringPrefactor_si (hT : 0 < T.value) :
    (eyringPrefactor T).value =
      (boltzmannConstantOfUnits.kB * T.value) / planckConstantOfUnits.h := by
  rw [boltzmannConstantOfUnits_kB, planckConstantOfUnits_h]
  simpa only [toUnits_si] using eyringPrefactor_toUnits T siScale hT

end

section

variable (T : Quantity (base .temperature)) (m : Quantity (base .mass))

/-- Squared thermal speed scale. -/
def thermalSpeedSquared (T : Quantity (base .temperature)) (m : Quantity (base .mass)) :
    Quantity (Velocity + Velocity) :=
  Quantity.cast (by dim_eq) ((boltzmannConstant * T) / m)

/-- Positivity of the squared thermal speed scale. -/
theorem thermalSpeedSquared_pos (hT : 0 < T.value) (hm : 0 < m.value) :
    0 < (thermalSpeedSquared T m).value :=
  div_pos (mul_pos boltzmannConstant_pos hT) hm

/-- Coherent unit conversion for the squared thermal speed scale. -/
theorem thermalSpeedSquared_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hm : 0 < m.value) :
    toUnits u (thermalSpeedSquared T m) =
      (toUnits u boltzmannConstant * toUnits u T) / toUnits u m := by
  simp only [thermalSpeedSquared, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the squared thermal speed scale. -/
theorem thermalSpeedSquared_si (hT : 0 < T.value) (hm : 0 < m.value) :
    (thermalSpeedSquared T m).value =
      (boltzmannConstantOfUnits.kB * T.value) / m.value := by
  rw [boltzmannConstantOfUnits_kB]
  simpa only [toUnits_si] using thermalSpeedSquared_toUnits T m siScale hT hm

end

section

variable (E : Quantity MolarEnergy) (T : Quantity (base .temperature))

/-- Reduced activation energy. -/
def arrheniusRatio (E : Quantity MolarEnergy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (E / (gasConstant * T))

/-- Positivity of the reduced activation energy. -/
theorem arrheniusRatio_pos (hE : 0 < E.value) (hT : 0 < T.value) :
    0 < (arrheniusRatio E T).value :=
  div_pos hE (mul_pos gasConstant_pos hT)

/-- Coherent unit conversion for the reduced activation energy. -/
theorem arrheniusRatio_toUnits (u : UnitScale)
    (_hE : 0 < E.value) (_hT : 0 < T.value) :
    toUnits u (arrheniusRatio E T) =
      toUnits u E / (toUnits u gasConstant * toUnits u T) := by
  simp only [arrheniusRatio, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the reduced activation energy. -/
theorem arrheniusRatio_si (hE : 0 < E.value) (hT : 0 < T.value) :
    (arrheniusRatio E T).value =
      E.value / (gasConstantOfUnits.R * T.value) := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using arrheniusRatio_toUnits E T siScale hE hT

end

end

end Chemlib.Kinetics.DimensionalKinetics
