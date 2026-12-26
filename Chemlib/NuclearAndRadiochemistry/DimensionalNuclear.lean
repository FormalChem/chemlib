/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum

/-!
# Dimensional laws for nuclear systems

## Physical scope

A constant decay rate describes independent nuclei with positive population. Rest energy uses the
vacuum speed of light c. Optical depth assumes a homogeneous absorber and a narrow beam with no
buildup.
-/

@[expose] public section

namespace Chemlib.NuclearAndRadiochemistry.DimensionalNuclear

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (k : Quantity Frequency) (N : Quantity Dimensionless)

/-- Expected decays per unit time. -/
def activity (k : Quantity Frequency) (N : Quantity Dimensionless) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) (k * N)

/-- Positivity of expected decays per unit time in the stated regime. -/
theorem activity_pos (hk : 0 < k.value) (hN : 0 < N.value) :
    0 < (activity k N).value :=
  mul_pos hk hN

/-- Coherent unit conversion for expected decays per unit time. -/
theorem activity_toUnits (u : UnitScale)
    (_hk : 0 < k.value) (_hN : 0 < N.value) :
    toUnits u (activity k N) =
      toUnits u k * toUnits u N := by
  simp only [activity, toUnits_cast, toUnits_mul]

/-- SI reading of expected decays per unit time. -/
theorem activity_si (hk : 0 < k.value) (hN : 0 < N.value) :
    (activity k N).value =
      k.value * N.value := by
  simpa only [toUnits_si] using activity_toUnits k N siScale hk hN

end

section

variable (k : Quantity Frequency)

/-- Mean lifetime. -/
def meanLifetime (k : Quantity Frequency) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (Quantity.one / k)

/-- Positivity of mean lifetime in the stated regime. -/
theorem meanLifetime_pos (hk : 0 < k.value) :
    0 < (meanLifetime k).value :=
  div_pos one_pos hk

/-- Coherent unit conversion for mean lifetime. -/
theorem meanLifetime_toUnits (u : UnitScale)
    (_hk : 0 < k.value) :
    toUnits u (meanLifetime k) =
      1 / toUnits u k := by
  have h : toUnits u Quantity.one = 1 := by
    change (1 : ℝ) / dimScale u 0 = 1
    rw [dimScale_zero, div_one]
  simp only [meanLifetime, toUnits_cast, toUnits_div, h]

/-- SI reading of mean lifetime. -/
theorem meanLifetime_si (hk : 0 < k.value) :
    (meanLifetime k).value =
      1 / k.value := by
  simpa only [toUnits_si] using meanLifetime_toUnits k siScale hk

end

section

variable (k : Quantity Frequency)

/-- Radioactive half-life. -/
def halfLife (k : Quantity Frequency) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) ((Real.log 2) • Quantity.one / k)

/-- Positivity of radioactive half-life in the stated regime. -/
theorem halfLife_pos (hk : 0 < k.value) :
    0 < (halfLife k).value :=
  div_pos (mul_pos (Real.log_pos (by norm_num)) one_pos) hk

/-- Coherent unit conversion for radioactive half-life. -/
theorem halfLife_toUnits (u : UnitScale)
    (_hk : 0 < k.value) :
    toUnits u (halfLife k) =
      Real.log 2 / toUnits u k := by
  have h : toUnits u Quantity.one = 1 := by
    change (1 : ℝ) / dimScale u 0 = 1
    rw [dimScale_zero, div_one]
  simp only [halfLife, toUnits_cast, toUnits_div, toUnits_smul, h, mul_one]

/-- SI reading of radioactive half-life. -/
theorem halfLife_si (hk : 0 < k.value) :
    (halfLife k).value =
      Real.log 2 / k.value := by
  simpa only [toUnits_si] using halfLife_toUnits k siScale hk

end

section

variable (m : Quantity (base .mass)) (c : Quantity Velocity)

/-- Rest energy. -/
def restEnergy (m : Quantity (base .mass)) (c : Quantity Velocity) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (m * (c * c))

/-- Positivity of rest energy in the stated regime. -/
theorem restEnergy_pos (hm : 0 < m.value) (hc : 0 < c.value) :
    0 < (restEnergy m c).value :=
  mul_pos hm (mul_pos hc hc)

/-- Coherent unit conversion for rest energy. -/
theorem restEnergy_toUnits (u : UnitScale)
    (_hm : 0 < m.value) (_hc : 0 < c.value) :
    toUnits u (restEnergy m c) =
      toUnits u m * (toUnits u c * toUnits u c) := by
  simp only [restEnergy, toUnits_cast, toUnits_mul]

/-- SI reading of rest energy. -/
theorem restEnergy_si (hm : 0 < m.value) (hc : 0 < c.value) :
    (restEnergy m c).value =
      m.value * (c.value * c.value) := by
  simpa only [toUnits_si] using restEnergy_toUnits m c siScale hm hc

end

section

variable (μ : Quantity (-base .length)) (x : Quantity (base .length))

/-- Linear attenuation optical depth. -/
def opticalDepth (μ : Quantity (-base .length)) (x : Quantity (base .length)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (μ * x)

/-- Positivity of linear attenuation optical depth in the stated regime. -/
theorem opticalDepth_pos (hμ : 0 < μ.value) (hx : 0 < x.value) :
    0 < (opticalDepth μ x).value :=
  mul_pos hμ hx

/-- Coherent unit conversion for linear attenuation optical depth. -/
theorem opticalDepth_toUnits (u : UnitScale)
    (_hμ : 0 < μ.value) (_hx : 0 < x.value) :
    toUnits u (opticalDepth μ x) =
      toUnits u μ * toUnits u x := by
  simp only [opticalDepth, toUnits_cast, toUnits_mul]

/-- SI reading of linear attenuation optical depth. -/
theorem opticalDepth_si (hμ : 0 < μ.value) (hx : 0 < x.value) :
    (opticalDepth μ x).value =
      μ.value * x.value := by
  simpa only [toUnits_si] using opticalDepth_toUnits μ x siScale hμ hx

end

end

open Chemlib.Foundations.LinearTransportLaw

/-- First-order source with activity proportional to the surviving population. -/
structure RadioactiveSource where
  /-- Decay constant. -/
  k : Quantity Frequency
  /-- Positive decay constant. -/
  hk : 0 < k.value

/-- Scalar response in SI coordinates, with fixed material parameters. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw RadioactiveSource where
  L m := m.k.value
  J m x := (activity m.k ⟨x⟩).value
  nonneg m := m.hk.le
  linear _ _ := rfl

/-- A depleted sample has no remaining activity. -/
@[chemlib_simp] theorem RadioactiveSource.empty (m : RadioactiveSource) :
    activity m.k 0 = 0 := Quantity.ext (flux_zero m)

/-- Combining two samples of the same nuclide adds their activities. -/
@[chemlib_simp] theorem RadioactiveSource.combine (m : RadioactiveSource)
    (x y : Quantity Dimensionless) :
    activity m.k (x + y) = activity m.k x + activity m.k y :=
  Quantity.ext (flux_add m x.value y.value)

/-- Integrating the initial activity over one mean lifetime recovers the population
when the rate is held fixed at its initial value. -/
theorem RadioactiveSource.population (m : RadioactiveSource) (n : Quantity Dimensionless) :
    (Quantity.cast (by dim_eq) (activity m.k n * meanLifetime m.k) : Quantity Dimensionless) =
      n := by
  have hk := m.hk
  unfold activity meanLifetime
  chemlib_units

end Chemlib.NuclearAndRadiochemistry.DimensionalNuclear
