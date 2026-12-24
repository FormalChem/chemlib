/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Pure-fluid equation of state

## ModelAssumptions

The carrier supplies a positive molar gas constant, a nonnegative excluded volume and
a pressure law. The interface assumes neither differentiability nor mechanical stability.

## Physical scope

Temperature is in K, pressure in Pa and molar volume in m³/mol. Physical states have
positive temperature and volume above the excluded volume. The derivative identities
require the indicated derivatives. Positive response coefficients use a decreasing isotherm.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.EquationOfStateClass

noncomputable section

/-- A pure-fluid equation-of-state carrier. -/
class EquationOfState (α : Type*) where
  /-- Excluded molar volume `b` in `m³·mol⁻¹`. -/
  minVolume : α → ℝ
  /-- The excluded molar volume is nonnegative. -/
  minVolume_nonneg : ∀ m, 0 ≤ minVolume m
  /-- Molar gas constant `R` in `J·mol⁻¹·K⁻¹`. -/
  gasConstant : α → ℝ
  /-- The molar gas constant is positive. -/
  gasConstant_pos : ∀ m, 0 < gasConstant m
  /-- Pressure `p(T, V)` in `Pa` at temperature `T` and molar volume `V`. -/
  pressure : α → ℝ → ℝ → ℝ

variable {α : Type*} [EquationOfState α]

/-- Compressibility factor `Z = p V / (R T)`. -/
def compressibilityFactor (m : α) (T V : ℝ) : ℝ :=
  EquationOfState.pressure m T V * V / (EquationOfState.gasConstant m * T)

/-- Isothermal pressure slope `(∂p/∂V)_T`. -/
def isothermalSlope (m : α) (T V : ℝ) : ℝ := deriv (fun v => EquationOfState.pressure m T v) V

/-- Isochoric pressure slope `(∂p/∂T)_V`. -/
def isochoricSlope (m : α) (T V : ℝ) : ℝ := deriv (fun t => EquationOfState.pressure m t V) T

/-- Thermodynamic internal pressure `(∂U/∂V)_T = T (∂p/∂T)_V - p`. -/
def internalPressure (m : α) (T V : ℝ) : ℝ :=
  T * isochoricSlope m T V - EquationOfState.pressure m T V

/-- The compressibility factor is one exactly when `p V = R T`. -/
theorem compressibilityFactor_eq_one_iff (m : α) {T V : ℝ} (hT : 0 < T)
    (_hV : EquationOfState.minVolume m < V) :
    compressibilityFactor m T V = 1 ↔
      EquationOfState.pressure m T V * V = EquationOfState.gasConstant m * T := by
  unfold compressibilityFactor
  have hRT : EquationOfState.gasConstant m * T ≠ 0 :=
    (mul_pos (EquationOfState.gasConstant_pos m) hT).ne'
  rw [div_eq_one_iff_eq hRT]

/-- A fluid with unit compressibility factor obeys the ideal-gas pressure law. -/
theorem pressure_eq_ideal_of_compressibility_eq_one (m : α) {T V : ℝ} (hT : 0 < T)
    (hV : EquationOfState.minVolume m < V) (hZ : compressibilityFactor m T V = 1) :
    EquationOfState.pressure m T V = EquationOfState.gasConstant m * T / V := by
  have hVpos : 0 < V := lt_of_le_of_lt (EquationOfState.minVolume_nonneg m) hV
  have h := (compressibilityFactor_eq_one_iff m hT hV).mp hZ
  rw [eq_div_iff_mul_eq hVpos.ne']
  exact h

/-- Positive pressure on the physical domain gives a positive compressibility factor. -/
theorem compressibilityFactor_pos_of_pressure_pos (m : α) {T V : ℝ} (hT : 0 < T)
    (hV : EquationOfState.minVolume m < V) (hp : 0 < EquationOfState.pressure m T V) :
    0 < compressibilityFactor m T V := by
  have hVpos : 0 < V := lt_of_le_of_lt (EquationOfState.minVolume_nonneg m) hV
  unfold compressibilityFactor
  exact div_pos (mul_pos hp hVpos) (mul_pos (EquationOfState.gasConstant_pos m) hT)

/-- On a differentiable isochore the internal pressure equals `T (∂p/∂T)_V - p`. -/
theorem internalPressure_eq_of_hasDerivAt (m : α) {T V slope : ℝ}
    (_hT : 0 < T) (_hV : EquationOfState.minVolume m < V)
    (h : HasDerivAt (fun t => EquationOfState.pressure m t V) slope T) :
    internalPressure m T V = T * slope - EquationOfState.pressure m T V := by
  unfold internalPressure isochoricSlope
  rw [h.deriv]

/-- A pressure law linear in temperature through the origin has zero internal pressure. -/
theorem internalPressure_eq_zero_of_linear_in_temp (m : α) {T V slope : ℝ}
    (hT : 0 < T) (hV : EquationOfState.minVolume m < V)
    (h : HasDerivAt (fun t => EquationOfState.pressure m t V) slope T)
    (hlin : EquationOfState.pressure m T V = slope * T) :
    internalPressure m T V = 0 := by
  rw [internalPressure_eq_of_hasDerivAt m hT hV h, hlin]
  ring

/-- On a differentiable isotherm the isothermal slope equals the derivative. -/
theorem isothermalSlope_eq_of_hasDerivAt (m : α) {T V slope : ℝ}
    (_hT : 0 < T) (_hV : EquationOfState.minVolume m < V)
    (h : HasDerivAt (fun v => EquationOfState.pressure m T v) slope V) :
    isothermalSlope m T V = slope := by
  unfold isothermalSlope
  exact h.deriv

open EquationOfState

/-- The reciprocal volume response to isothermal compression, in Pa. -/
def isothermalBulkModulus (m : α) (T V : ℝ) : ℝ := -V * isothermalSlope m T V

/-- Fractional volume response per unit pressure on a regular isotherm. -/
def isothermalCompressibility (m : α) (T V : ℝ) : ℝ := -1 / (V * isothermalSlope m T V)

/-- A decreasing isotherm has positive bulk modulus. -/
theorem isothermalBulkModulus_pos (m : α) {T V : ℝ} (_hT : 0 < T)
    (hV : minVolume m < V) (hs : isothermalSlope m T V < 0) :
    0 < isothermalBulkModulus m T V :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos ((minVolume_nonneg m).trans_lt hV)) hs

/-- Mechanical stability gives positive compressibility. -/
theorem isothermalCompressibility_pos (m : α) {T V : ℝ} (_hT : 0 < T)
    (hV : minVolume m < V) (hs : isothermalSlope m T V < 0) :
    0 < isothermalCompressibility m T V :=
  div_pos_of_neg_of_neg neg_one_lt_zero
    (mul_neg_of_pos_of_neg ((minVolume_nonneg m).trans_lt hV) hs)

/-- Compressibility and bulk modulus are reciprocal on a stable branch. -/
theorem isothermalCompressibility_mul_bulkModulus (m : α) {T V : ℝ} (hT : 0 < T)
    (hV : minVolume m < V) (hs : isothermalSlope m T V < 0) :
    isothermalCompressibility m T V * isothermalBulkModulus m T V = 1 := by
  have hn := (isothermalBulkModulus_pos m hT hV hs).ne'
  rw [isothermalCompressibility, neg_div, ← div_neg, ← neg_mul]
  exact one_div_mul_cancel hn

/-- Dimensionless departure from the ideal pressure at the same temperature and volume. -/
def compressibilityDeparture (m : α) (T V : ℝ) : ℝ := compressibilityFactor m T V - 1

/-- Recover pressure by scaling the ideal pressure by the compressibility factor. -/
theorem pressure_eq_compressibility_mul_ideal (m : α) {T V : ℝ} (hT : 0 < T)
    (hV : minVolume m < V) :
    pressure m T V = compressibilityFactor m T V * (gasConstant m * T / V) := by
  have hv := (minVolume_nonneg m).trans_lt hV
  unfold compressibilityFactor
  field_simp [(gasConstant_pos m).ne']

/-- The molar pressure-volume work scale is the thermal scale multiplied by Z. -/
theorem pressure_mul_volume (m : α) {T V : ℝ} (hT : 0 < T) (_hV : minVolume m < V) :
    pressure m T V * V = compressibilityFactor m T V * (gasConstant m * T) :=
  (div_mul_cancel₀ _ (mul_pos (gasConstant_pos m) hT).ne').symm

/-- At a Boyle point the pressure agrees with the ideal law at that state. -/
theorem boyle_condition_iff (m : α) {T V : ℝ} (hT : 0 < T) (hV : minVolume m < V) :
    compressibilityDeparture m T V = 0 ↔ pressure m T V = gasConstant m * T / V := by
  rw [compressibilityDeparture, sub_eq_zero, compressibilityFactor_eq_one_iff m hT hV,
    eq_div_iff ((minVolume_nonneg m).trans_lt hV).ne']

/-- Positive departure means that the pressure-volume product exceeds the thermal scale. -/
theorem compressibilityDeparture_pos_iff (m : α) {T V : ℝ} (hT : 0 < T)
    (_hV : minVolume m < V) :
    0 < compressibilityDeparture m T V ↔ gasConstant m * T < pressure m T V * V := by
  rw [compressibilityDeparture, sub_pos, compressibilityFactor,
    lt_div_iff₀ (mul_pos (gasConstant_pos m) hT), one_mul]

/-- Negative departure means that the pressure-volume product is below the thermal scale. -/
theorem compressibilityDeparture_neg_iff (m : α) {T V : ℝ} (hT : 0 < T)
    (_hV : minVolume m < V) :
    compressibilityDeparture m T V < 0 ↔ pressure m T V * V < gasConstant m * T := by
  rw [compressibilityDeparture, sub_neg, compressibilityFactor,
    div_lt_iff₀ (mul_pos (gasConstant_pos m) hT), one_mul]

/-- Internal pressure vanishes exactly when the isochoric tangent passes through the origin. -/
theorem internalPressure_eq_ideal_zero_iff (m : α) {T V : ℝ} (hT : 0 < T)
    (_hV : minVolume m < V) :
    internalPressure m T V = 0 ↔ isochoricSlope m T V = pressure m T V / T := by
  rw [internalPressure, sub_eq_zero, eq_div_iff hT.ne', mul_comm]

/-- With no internal pressure, pressure divided by temperature gives the thermal slope. -/
theorem isochoricSlope_eq_of_internalPressure_zero (m : α) {T V : ℝ} (hT : 0 < T)
    (hV : minVolume m < V) (hi : internalPressure m T V = 0) :
    isochoricSlope m T V = pressure m T V / T :=
  (internalPressure_eq_ideal_zero_iff m hT hV).mp hi

open Chemlib.Foundations.Premises

/-- A positive pressure gives positive compressibility factor at admissible molar volume. -/
theorem compressibilityFactor_pos_of_positivePressure (m : α) (t : PositiveTemperature)
    (v : PositiveVolume) (hv : minVolume m < v.V) (hp : 0 < pressure m t.T v.V) :
    0 < compressibilityFactor m t.T v.V :=
  compressibilityFactor_pos_of_pressure_pos m t.T_pos hv hp

/-- The pressure-volume product equals the thermal scale multiplied by Z. -/
theorem pressure_mul_volume_of_thermalState (m : α) (s : ThermalState) (v : PositiveVolume)
    (hR : gasConstant m = s.R) (hv : minVolume m < v.V) :
    pressure m s.T v.V * v.V = compressibilityFactor m s.T v.V * (s.R * s.T) := by
  rw [pressure_mul_volume m s.T_pos hv, hR]

/-- Unit compressibility factor characterizes the ideal law for a matching fluid state. -/
theorem compressibilityFactor_eq_one_iff_of_fluidState (m : α) (s : FluidState)
    (hR : gasConstant m = s.R) (hv : minVolume m < s.V) :
    compressibilityFactor m s.T s.V = 1 ↔ pressure m s.T s.V * s.V = s.R * s.T := by
  rw [compressibilityFactor_eq_one_iff m s.T_pos hv, hR]

/-- Unit compressibility factor gives the ideal pressure at the supplied fluid state. -/
theorem pressure_eq_ideal_of_fluidState_unit_compressibility (m : α) (s : FluidState)
    (hR : gasConstant m = s.R) (hv : minVolume m < s.V)
    (hZ : compressibilityFactor m s.T s.V = 1) :
    pressure m s.T s.V = s.R * s.T / s.V := by
  rw [pressure_eq_ideal_of_compressibility_eq_one m s.T_pos hv hZ, hR]

/-- An isochoric tangent through the origin gives zero internal pressure. -/
theorem internalPressure_eq_zero_of_fluidState_linear (m : α) (s : FluidState)
    {slope : ℝ} (hv : minVolume m < s.V)
    (h : HasDerivAt (fun t => pressure m t s.V) slope s.T)
    (hlin : pressure m s.T s.V = slope * s.T) :
    internalPressure m s.T s.V = 0 :=
  internalPressure_eq_zero_of_linear_in_temp m s.T_pos hv h hlin

open Chemlib.Foundations.Units in
/-- Recover pressure from dimensioned temperature and molar volume at unit Z. -/
theorem pressure_eq_ideal_of_quantities (m : α) (t : Quantity (base .temperature))
    (v : Quantity MolarVolume) (ht : 0 < t.value) (hv : minVolume m < v.value)
    (hZ : compressibilityFactor m t.value v.value = 1) :
    pressure m t.value v.value = EquationOfState.gasConstant m * t.value / v.value :=
  pressure_eq_ideal_of_compressibility_eq_one m ht hv hZ

end

end Chemlib.Thermodynamics.EquationOfStateClass
