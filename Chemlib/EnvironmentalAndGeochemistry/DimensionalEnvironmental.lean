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
public import Mathlib.Tactic.Positivity

/-!
# Groundwater transport and atmospheric columns

## Physical scope

Steady saturated flow follows a positive head drop in a homogeneous column. The effective
porosity is a positive pore fraction. Linear equilibrium sorption delays advective travel
by a constant retardation factor. Optical depth uses a constant mass extinction coefficient
and column mass per area. Scale height assumes an isothermal ideal gas, uniform molar mass
and constant gravity. All inputs are positive magnitudes.
-/

@[expose] public section

namespace Chemlib.EnvironmentalAndGeochemistry.DimensionalEnvironmental

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

section

variable (K : Quantity Velocity) (Δh : Quantity (base .length)) (L : Quantity (base .length))

/-- Darcy flux along a falling head. -/
def darcyFlux (K : Quantity Velocity) (Δh : Quantity (base .length)) (L : Quantity (base .length)) :
    Quantity Velocity :=
  Quantity.cast (by dim_eq) (K * Δh / L)

/-- Strict positivity of the Darcy flux along a falling head. -/
theorem darcyFlux_pos (hK : 0 < K.value) (hΔh : 0 < Δh.value) (hL : 0 < L.value) :
    0 < (darcyFlux K Δh L).value := by
  change 0 < K.value * Δh.value / L.value
  positivity

/-- Coherent unit conversion for the Darcy flux along a falling head. -/
theorem darcyFlux_toUnits (u : UnitScale)
    (_hK : 0 < K.value) (_hΔh : 0 < Δh.value) (_hL : 0 < L.value) :
    toUnits u (darcyFlux K Δh L) =
      toUnits u K * toUnits u Δh / toUnits u L := by
  simp only [darcyFlux, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the Darcy flux along a falling head. -/
theorem darcyFlux_si (hK : 0 < K.value) (hΔh : 0 < Δh.value) (hL : 0 < L.value) :
    (darcyFlux K Δh L).value =
      K.value * Δh.value / L.value := by
  simpa only [toUnits_si] using darcyFlux_toUnits K Δh L siScale hK hΔh hL

end

section

variable (q : Quantity Velocity) (θ : Quantity Dimensionless)

/-- Mean pore velocity. -/
def seepageVelocity (q : Quantity Velocity) (θ : Quantity Dimensionless) :
    Quantity Velocity :=
  Quantity.cast (by dim_eq) (q / θ)

/-- Strict positivity of the mean pore velocity. -/
theorem seepageVelocity_pos (hq : 0 < q.value) (hθ : 0 < θ.value) :
    0 < (seepageVelocity q θ).value := by
  change 0 < q.value / θ.value
  positivity

/-- Coherent unit conversion for the mean pore velocity. -/
theorem seepageVelocity_toUnits (u : UnitScale)
    (_hq : 0 < q.value) (_hθ : 0 < θ.value) :
    toUnits u (seepageVelocity q θ) =
      toUnits u q / toUnits u θ := by
  simp only [seepageVelocity, toUnits_cast, toUnits_div]

/-- SI reading of the mean pore velocity. -/
theorem seepageVelocity_si (hq : 0 < q.value) (hθ : 0 < θ.value) :
    (seepageVelocity q θ).value =
      q.value / θ.value := by
  simpa only [toUnits_si] using seepageVelocity_toUnits q θ siScale hq hθ

end

section

variable (R : Quantity Dimensionless) (L : Quantity (base .length)) (v : Quantity Velocity)

/-- Retarded tracer travel time. -/
def retardedArrivalTime (R : Quantity Dimensionless) (L : Quantity (base .length))
    (v : Quantity Velocity) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (R * L / v)

/-- Strict positivity of the retarded tracer travel time. -/
theorem retardedArrivalTime_pos (hR : 0 < R.value) (hL : 0 < L.value) (hv : 0 < v.value) :
    0 < (retardedArrivalTime R L v).value := by
  change 0 < R.value * L.value / v.value
  positivity

/-- Coherent unit conversion for the retarded tracer travel time. -/
theorem retardedArrivalTime_toUnits (u : UnitScale)
    (_hR : 0 < R.value) (_hL : 0 < L.value) (_hv : 0 < v.value) :
    toUnits u (retardedArrivalTime R L v) =
      toUnits u R * toUnits u L / toUnits u v := by
  simp only [retardedArrivalTime, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the retarded tracer travel time. -/
theorem retardedArrivalTime_si (hR : 0 < R.value) (hL : 0 < L.value) (hv : 0 < v.value) :
    (retardedArrivalTime R L v).value =
      R.value * L.value / v.value := by
  simpa only [toUnits_si] using retardedArrivalTime_toUnits R L v siScale hR hL hv

end

section

variable (κ : Quantity (Area - base .mass)) (m : Quantity (base .mass - Area))

/-- Optical depth of a mass column. -/
def opticalDepth (κ : Quantity (Area - base .mass)) (m : Quantity (base .mass - Area)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (κ * m)

/-- Strict positivity of the optical depth of a mass column. -/
theorem opticalDepth_pos (hκ : 0 < κ.value) (hm : 0 < m.value) :
    0 < (opticalDepth κ m).value := by
  change 0 < κ.value * m.value
  positivity

/-- Coherent unit conversion for the optical depth of a mass column. -/
theorem opticalDepth_toUnits (u : UnitScale)
    (_hκ : 0 < κ.value) (_hm : 0 < m.value) :
    toUnits u (opticalDepth κ m) =
      toUnits u κ * toUnits u m := by
  simp only [opticalDepth, toUnits_cast, toUnits_mul]

/-- SI reading of the optical depth of a mass column. -/
theorem opticalDepth_si (hκ : 0 < κ.value) (hm : 0 < m.value) :
    (opticalDepth κ m).value =
      κ.value * m.value := by
  simpa only [toUnits_si] using opticalDepth_toUnits κ m siScale hκ hm

end

section

variable (T : Quantity (base .temperature))
    (M : Quantity MolarMass) (g : Quantity (Velocity - base .time))

/-- Barometric scale height. -/
def barometricScaleHeight (T : Quantity (base .temperature))
    (M : Quantity MolarMass) (g : Quantity (Velocity - base .time)) :
    Quantity (base .length) :=
  Quantity.cast (by dim_eq) (gasConstant * T / (M * g))

/-- Strict positivity of the barometric scale height. -/
theorem barometricScaleHeight_pos (hT : 0 < T.value) (hM : 0 < M.value) (hg : 0 < g.value) :
    0 < (barometricScaleHeight T M g).value := by
  let state : ThermalState := thermalStateOfQuantity T hT
  have hR : 0 < gasConstant.value := state.R_pos
  change 0 < gasConstant.value * T.value / (M.value * g.value)
  positivity

/-- Coherent unit conversion for the barometric scale height. -/
theorem barometricScaleHeight_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hM : 0 < M.value) (_hg : 0 < g.value) :
    toUnits u (barometricScaleHeight T M g) =
      toUnits u gasConstant * toUnits u T / (toUnits u M * toUnits u g) := by
  simp only [barometricScaleHeight, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the barometric scale height. -/
theorem barometricScaleHeight_si (hT : 0 < T.value) (hM : 0 < M.value) (hg : 0 < g.value) :
    (barometricScaleHeight T M g).value =
      gasConstantOfUnits.R * T.value / (M.value * g.value) := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using barometricScaleHeight_toUnits T M g siScale hT hM hg

end

end

open Chemlib.Foundations.LinearTransportLaw

/-- Saturated homogeneous column with a signed hydraulic head drop. -/
structure AquiferColumn where
  /-- Hydraulic conductivity. -/
  K : Quantity Velocity
  /-- Column length. -/
  length : Quantity (base .length)
  /-- Nonnegative conductivity. -/
  hK : 0 ≤ K.value
  /-- Positive length. -/
  hl : 0 < length.value

/-- Scalar response in SI coordinates, with fixed material parameters. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw AquiferColumn where
  L m := m.K.value / m.length.value
  J m x := (darcyFlux m.K ⟨x⟩ m.length).value
  nonneg m := div_nonneg m.hK m.hl.le
  linear m x := by
    change m.K.value * x / m.length.value = _
    rw [div_mul_eq_mul_div]

/-- A level water table gives zero Darcy discharge. -/
@[chemlib_simp] theorem AquiferColumn.level (m : AquiferColumn) :
    darcyFlux m.K 0 m.length = 0 := Quantity.ext (flux_zero m)

/-- Interchanging inlet and outlet heads reverses the discharge. -/
@[chemlib_simp] theorem AquiferColumn.reverse (m : AquiferColumn) (h : Quantity (base .length)) :
    darcyFlux m.K (-h) m.length = -darcyFlux m.K h m.length := Quantity.ext (flux_neg m h.value)

/-- Integrated discharge through a cross section in a steady interval. -/
theorem AquiferColumn.discharge (m : AquiferColumn) (h : Quantity (base .length))
    (a : Quantity Area) (dt : Quantity (base .time)) :
    (Quantity.cast (by dim_eq) (darcyFlux m.K h m.length * a * dt) : Quantity Volume).value =
      J m h.value * (a.value * dt.value) := by
  change _ = (darcyFlux m.K h m.length).value * (a.value * dt.value)
  chemlib_units

end Chemlib.EnvironmentalAndGeochemistry.DimensionalEnvironmental
