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
public import Mathlib.Tactic.NormNum

/-!
# Dimensional laws for surface catalysis

## Physical scope

Turnover uses a molar rate and the amount of active sites. Langmuir exposure assumes a single gas.
BET capacity is the amount covering the accessible area at a fixed molar footprint. The ideal gas
factor P/(k_B T) in Hertz–Knudsen impingement is a number density. A one-sided normal velocity
factor is still needed for flux.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (r : Quantity (base .amount - base .time)) (n : Quantity (base .amount))

/-- Site turnover frequency. -/
def turnoverFrequency (r : Quantity (base .amount - base .time)) (n : Quantity (base .amount)) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) (r / n)

/-- Positivity of site turnover frequency in the stated regime. -/
theorem turnoverFrequency_pos (hr : 0 < r.value) (hn : 0 < n.value) :
    0 < (turnoverFrequency r n).value :=
  div_pos hr hn

/-- Coherent unit conversion for site turnover frequency. -/
theorem turnoverFrequency_toUnits (u : UnitScale)
    (_hr : 0 < r.value) (_hn : 0 < n.value) :
    toUnits u (turnoverFrequency r n) =
      toUnits u r / toUnits u n := by
  simp only [turnoverFrequency, toUnits_cast, toUnits_div]

/-- SI reading of site turnover frequency. -/
theorem turnoverFrequency_si (hr : 0 < r.value) (hn : 0 < n.value) :
    (turnoverFrequency r n).value =
      r.value / n.value := by
  simpa only [toUnits_si] using turnoverFrequency_toUnits r n siScale hr hn

end

section

variable (K : Quantity InversePressure) (P : Quantity Pressure)

/-- Langmuir exposure. -/
def langmuirExposure (K : Quantity InversePressure) (P : Quantity Pressure) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (K * P)

/-- Positivity of Langmuir exposure in the stated regime. -/
theorem langmuirExposure_pos (hK : 0 < K.value) (hP : 0 < P.value) :
    0 < (langmuirExposure K P).value :=
  mul_pos hK hP

/-- Coherent unit conversion for Langmuir exposure. -/
theorem langmuirExposure_toUnits (u : UnitScale)
    (_hK : 0 < K.value) (_hP : 0 < P.value) :
    toUnits u (langmuirExposure K P) =
      toUnits u K * toUnits u P := by
  simp only [langmuirExposure, toUnits_cast, toUnits_mul]

/-- SI reading of Langmuir exposure. -/
theorem langmuirExposure_si (hK : 0 < K.value) (hP : 0 < P.value) :
    (langmuirExposure K P).value =
      K.value * P.value := by
  simpa only [toUnits_si] using langmuirExposure_toUnits K P siScale hK hP

end

section

variable (γ : Quantity (Energy - Area)) (A : Quantity Area)

/-- Surface formation energy. -/
def surfaceEnergy (γ : Quantity (Energy - Area)) (A : Quantity Area) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (γ * A)

/-- Positivity of surface formation energy in the stated regime. -/
theorem surfaceEnergy_pos (hγ : 0 < γ.value) (hA : 0 < A.value) :
    0 < (surfaceEnergy γ A).value :=
  mul_pos hγ hA

/-- Coherent unit conversion for surface formation energy. -/
theorem surfaceEnergy_toUnits (u : UnitScale)
    (_hγ : 0 < γ.value) (_hA : 0 < A.value) :
    toUnits u (surfaceEnergy γ A) =
      toUnits u γ * toUnits u A := by
  simp only [surfaceEnergy, toUnits_cast, toUnits_mul]

/-- SI reading of surface formation energy. -/
theorem surfaceEnergy_si (hγ : 0 < γ.value) (hA : 0 < A.value) :
    (surfaceEnergy γ A).value =
      γ.value * A.value := by
  simpa only [toUnits_si] using surfaceEnergy_toUnits γ A siScale hγ hA

end

section

variable (A : Quantity Area) (a : Quantity (Area - base .amount))

/-- BET monolayer amount. -/
def betCapacity (A : Quantity Area) (a : Quantity (Area - base .amount)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (A / a)

/-- Positivity of BET monolayer amount in the stated regime. -/
theorem betCapacity_pos (hA : 0 < A.value) (ha : 0 < a.value) :
    0 < (betCapacity A a).value :=
  div_pos hA ha

/-- Coherent unit conversion for BET monolayer amount. -/
theorem betCapacity_toUnits (u : UnitScale)
    (_hA : 0 < A.value) (_ha : 0 < a.value) :
    toUnits u (betCapacity A a) =
      toUnits u A / toUnits u a := by
  simp only [betCapacity, toUnits_cast, toUnits_div]

/-- SI reading of BET monolayer amount. -/
theorem betCapacity_si (hA : 0 < A.value) (ha : 0 < a.value) :
    (betCapacity A a).value =
      A.value / a.value := by
  simpa only [toUnits_si] using betCapacity_toUnits A a siScale hA ha

end

section

variable (P : Quantity Pressure) (T : Quantity (base .temperature))

/-- Hertz–Knudsen number density factor. -/
def impingementDensity (P : Quantity Pressure) (T : Quantity (base .temperature)) :
    Quantity (-Volume) :=
  Quantity.cast (by dim_eq) (P / (boltzmannConstant * T))

/-- Positivity of Hertz–Knudsen number density factor in the stated regime. -/
theorem impingementDensity_pos (hP : 0 < P.value) (hT : 0 < T.value) :
    0 < (impingementDensity P T).value :=
  div_pos hP (mul_pos boltzmannConstant_pos hT)

/-- Coherent unit conversion for Hertz–Knudsen number density factor. -/
theorem impingementDensity_toUnits (u : UnitScale)
    (_hP : 0 < P.value) (_hT : 0 < T.value) :
    toUnits u (impingementDensity P T) =
      toUnits u P / (toUnits u boltzmannConstant * toUnits u T) := by
  simp only [impingementDensity, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of Hertz–Knudsen number density factor. -/
theorem impingementDensity_si (hP : 0 < P.value) (hT : 0 < T.value) :
    (impingementDensity P T).value =
      P.value / (boltzmannConstant.value * T.value) := by
  simpa only [toUnits_si] using impingementDensity_toUnits P T siScale hP hT

end

end

end Chemlib.SurfaceAndCatalysis.DimensionalCatalysis
