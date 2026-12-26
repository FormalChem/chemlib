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
public import Mathlib.Tactic.NormNum

/-!
# Dimensional laws for polymer systems

## Physical scope

Gaussian chains have N statistical segments of length b. The free-draining Rouse scale omits
numerical mode factors and uses segment friction. Osmosis is dilute and ideal. The pressure jump
is for a spherical interface and the shear stress is Newtonian.
-/

@[expose] public section

namespace Chemlib.PolymerAndSoftMatter.DimensionalPolymer

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (T : Quantity (base .temperature)) (N : Quantity Dimensionless)
    (b : Quantity (base .length))

/-- Gaussian chain spring constant. -/
def springConstant (T : Quantity (base .temperature)) (N : Quantity Dimensionless)
    (b : Quantity (base .length)) :
    Quantity (Force - base .length) :=
  Quantity.cast (by dim_eq) ((3 : ℝ) • boltzmannConstant * T / (N * (b * b)))

/-- Positivity of Gaussian chain spring constant in the stated regime. -/
theorem springConstant_pos (hT : 0 < T.value) (hN : 0 < N.value) (hb : 0 < b.value) :
    0 < (springConstant T N b).value :=
  div_pos (mul_pos (mul_pos (by norm_num) boltzmannConstant_pos) hT) (mul_pos hN (mul_pos hb hb))

/-- Coherent unit conversion for Gaussian chain spring constant. -/
theorem springConstant_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hN : 0 < N.value) (_hb : 0 < b.value) :
    toUnits u (springConstant T N b) =
      3 * toUnits u boltzmannConstant * toUnits u T /
        (toUnits u N * (toUnits u b * toUnits u b)) := by
  simp only [springConstant, toUnits_cast, toUnits_mul, toUnits_div, toUnits_smul]

/-- SI reading of Gaussian chain spring constant. -/
theorem springConstant_si (hT : 0 < T.value) (hN : 0 < N.value) (hb : 0 < b.value) :
    (springConstant T N b).value =
      3 * boltzmannConstant.value * T.value / (N.value * (b.value * b.value)) := by
  simpa only [toUnits_si] using springConstant_toUnits T N b siScale hT hN hb

end

section

variable (c : Quantity Concentration) (T : Quantity (base .temperature))

/-- Ideal dilute osmotic pressure. -/
def osmoticPressure (c : Quantity Concentration) (T : Quantity (base .temperature)) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) (c * gasConstant * T)

/-- Positivity of ideal dilute osmotic pressure in the stated regime. -/
theorem osmoticPressure_pos (hc : 0 < c.value) (hT : 0 < T.value) :
    0 < (osmoticPressure c T).value :=
  mul_pos (mul_pos hc gasConstant_pos) hT

/-- Coherent unit conversion for ideal dilute osmotic pressure. -/
theorem osmoticPressure_toUnits (u : UnitScale)
    (_hc : 0 < c.value) (_hT : 0 < T.value) :
    toUnits u (osmoticPressure c T) =
      toUnits u c * toUnits u gasConstant * toUnits u T := by
  simp only [osmoticPressure, toUnits_cast, toUnits_mul]

/-- SI reading of ideal dilute osmotic pressure. -/
theorem osmoticPressure_si (hc : 0 < c.value) (hT : 0 < T.value) :
    (osmoticPressure c T).value =
      c.value * gasConstant.value * T.value := by
  simpa only [toUnits_si] using osmoticPressure_toUnits c T siScale hc hT

end

section

variable (γ : Quantity (Energy - Area)) (r : Quantity (base .length))

/-- Spherical capillary pressure. -/
def capillaryPressure (γ : Quantity (Energy - Area)) (r : Quantity (base .length)) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) ((2 : ℝ) • γ / r)

/-- Positivity of spherical capillary pressure in the stated regime. -/
theorem capillaryPressure_pos (hγ : 0 < γ.value) (hr : 0 < r.value) :
    0 < (capillaryPressure γ r).value :=
  div_pos (mul_pos (by norm_num) hγ) hr

/-- Coherent unit conversion for spherical capillary pressure. -/
theorem capillaryPressure_toUnits (u : UnitScale)
    (_hγ : 0 < γ.value) (_hr : 0 < r.value) :
    toUnits u (capillaryPressure γ r) =
      2 * toUnits u γ / toUnits u r := by
  simp only [capillaryPressure, toUnits_cast, toUnits_div, toUnits_smul]

/-- SI reading of spherical capillary pressure. -/
theorem capillaryPressure_si (hγ : 0 < γ.value) (hr : 0 < r.value) :
    (capillaryPressure γ r).value =
      2 * γ.value / r.value := by
  simpa only [toUnits_si] using capillaryPressure_toUnits γ r siScale hγ hr

end

section

variable (ζ : Quantity (Force - Velocity)) (N : Quantity Dimensionless)
    (b : Quantity (base .length)) (T : Quantity (base .temperature))

/-- Rouse relaxation time scale. -/
def rouseTime (ζ : Quantity (Force - Velocity)) (N : Quantity Dimensionless)
    (b : Quantity (base .length)) (T : Quantity (base .temperature)) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (ζ * (N * N) * (b * b) / (boltzmannConstant * T))

/-- Positivity of Rouse relaxation time scale in the stated regime. -/
theorem rouseTime_pos (hζ : 0 < ζ.value) (hN : 0 < N.value) (hb : 0 < b.value) (hT : 0 < T.value) :
    0 < (rouseTime ζ N b T).value :=
  div_pos (mul_pos (mul_pos hζ (mul_pos hN hN)) (mul_pos hb hb))
    (mul_pos boltzmannConstant_pos hT)

/-- Coherent unit conversion for Rouse relaxation time scale. -/
theorem rouseTime_toUnits (u : UnitScale)
    (_hζ : 0 < ζ.value) (_hN : 0 < N.value) (_hb : 0 < b.value) (_hT : 0 < T.value) :
    toUnits u (rouseTime ζ N b T) =
      toUnits u ζ * (toUnits u N * toUnits u N) * (toUnits u b * toUnits u b) /
        (toUnits u boltzmannConstant * toUnits u T) := by
  simp only [rouseTime, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of Rouse relaxation time scale. -/
theorem rouseTime_si (hζ : 0 < ζ.value) (hN : 0 < N.value) (hb : 0 < b.value) (hT : 0 < T.value) :
    (rouseTime ζ N b T).value =
      ζ.value * (N.value * N.value) * (b.value * b.value) /
        (boltzmannConstant.value * T.value) := by
  simpa only [toUnits_si] using rouseTime_toUnits ζ N b T siScale hζ hN hb hT

end

section

variable (η : Quantity (Pressure + base .time)) (rate : Quantity Frequency)

/-- Shear stress magnitude. -/
def viscousStress (η : Quantity (Pressure + base .time)) (rate : Quantity Frequency) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) (η * rate)

/-- Positivity of shear stress magnitude in the stated regime. -/
theorem viscousStress_pos (hη : 0 < η.value) (hrate : 0 < rate.value) :
    0 < (viscousStress η rate).value :=
  mul_pos hη hrate

/-- Coherent unit conversion for shear stress magnitude. -/
theorem viscousStress_toUnits (u : UnitScale)
    (_hη : 0 < η.value) (_hrate : 0 < rate.value) :
    toUnits u (viscousStress η rate) =
      toUnits u η * toUnits u rate := by
  simp only [viscousStress, toUnits_cast, toUnits_mul]

/-- SI reading of shear stress magnitude. -/
theorem viscousStress_si (hη : 0 < η.value) (hrate : 0 < rate.value) :
    (viscousStress η rate).value =
      η.value * rate.value := by
  simpa only [toUnits_si] using viscousStress_toUnits η rate siScale hη hrate

end

end

open Chemlib.Foundations.LinearTransportLaw

/-- Newtonian melt in the low shear regime. -/
structure NewtonianMelt where
  /-- Dynamic viscosity. -/
  η : Quantity (Pressure + base .time)
  /-- Passivity. -/
  hη : 0 ≤ η.value

/-- Scalar response in SI coordinates, with fixed material parameters. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw NewtonianMelt where
  L m := m.η.value
  J m x := (viscousStress m.η ⟨x⟩).value
  nonneg m := m.hη
  linear _ _ := rfl

/-- A stationary melt has zero viscous shear stress. -/
@[chemlib_simp] theorem NewtonianMelt.rest (m : NewtonianMelt) :
    viscousStress m.η 0 = 0 := Quantity.ext (flux_zero m)

/-- Reversing the shear rate changes the sign of the stress. -/
@[chemlib_simp] theorem NewtonianMelt.reverse (m : NewtonianMelt) (x : Quantity Frequency) :
    viscousStress m.η (-x) = -viscousStress m.η x := Quantity.ext (flux_neg m x.value)

/-- Shear work dissipated per unit time in a uniform sample. -/
theorem NewtonianMelt.power_nonneg (m : NewtonianMelt) (rate : Quantity Frequency)
    (v : Quantity Volume) (hv : 0 ≤ v.value) :
    0 ≤ (Quantity.cast (by dim_eq) (rate * viscousStress m.η rate * v) : Quantity Power).value := by
  have h : 0 ≤ rate.value * (viscousStress m.η rate).value := dissipation_nonneg m rate.value
  rw [Quantity.cast_value, Quantity.mul_value, Quantity.mul_value]
  exact mul_nonneg h hv

/-- Combining shear rates adds the stresses. -/
theorem NewtonianMelt.superpose (m : NewtonianMelt) (x y : Quantity Frequency) :
    viscousStress m.η (x + y) = viscousStress m.η x + viscousStress m.η y := by
  unfold viscousStress
  chemlib_units

end Chemlib.PolymerAndSoftMatter.DimensionalPolymer
