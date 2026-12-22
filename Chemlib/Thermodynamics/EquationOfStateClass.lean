/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.Premises
import Chemlib.Meta.SimpSets
import Chemlib.Thermodynamics.VanDerWaals
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equation-of-state carrier class

This module introduces a carrier-parameterized `EquationOfState` typeclass that
records the minimal data of a pure-fluid equation of state: an excluded molar
volume, a positive molar gas constant, and a pressure function of temperature
and molar volume. Generic observables (compressibility factor, isothermal and
isochoric slopes, and internal pressure) are derived from the class, with ideal, van der
Waals, Noble–Abel and second virial pressure laws.

## ModelAssumptions

- **Premise structure**: `class EquationOfState (α : Type*)` requires a nonnegative excluded molar
  volume `minVolume : α → ℝ` in `m³·mol⁻¹`, a strictly positive molar gas constant `gasConstant :
  α → ℝ` in `J·mol⁻¹·K⁻¹`, and a pressure `pressure : α → ℝ → ℝ → ℝ` in `Pa` evaluated at
  temperature `T` in `K` and molar volume `V` in `m³·mol⁻¹`; the concrete carriers `IdealGasEOS`,
  `VanDerWaalsEOS`, `NobleAbelEOS`, and `SecondVirialEOS` add positive `R`,
  `VanDerWaals.ModelAssumptions a b R`, positive excluded volume `b`, and a temperature-dependent
  second virial coefficient `B` respectively.
- **Physical idealizations**: A single homogeneous pure-fluid phase is described by one pressure
  law `p(T, V)`; the compressibility factor `Z = p V / (R T)`, the slopes `(∂p/∂V)_T` and
  `(∂p/∂T)_V`, and the thermodynamic internal pressure `(∂U/∂V)_T = T (∂p/∂T)_V - p` are derived
  without phase coexistence, critical fluctuations, or caloric data.
- **Validity regime**: The generic statements use the physical domain `0 < T` and
  `minVolume m < V` (strictly positive molar volume above the excluded volume); derivative
  statements additionally assume the relevant `HasDerivAt` hypothesis, and both covolume laws
  require `b < V`. The second virial approximation is intended for dilute gases. Its algebraic
  domain `V > 0` alone does not guarantee positive pressure.
- **Failure modes**: Outside `0 < T` or `minVolume m < V` the volume and gas-constant factors in
  `compressibilityFactor` may vanish or change sign, so `compressibilityFactor_pos_of_pressure_pos`,
  `compressibilityFactor_eq_one_iff`, and `pressure_eq_ideal_of_compressibility_eq_one` no longer
  apply; omitting `HasDerivAt` leaves `isothermalSlope` and `isochoricSlope` as unconstrained
  `deriv` values; and a pressure law with an affine temperature offset does not satisfy the
  linear-in-temperature hypothesis of `internalPressure_eq_zero_of_linear_in_temp`.
- **Regime-independent results**: `internalPressure_eq_of_hasDerivAt`,
  `internalPressure_eq_zero_of_linear_in_temp`, and `isothermalSlope_eq_of_hasDerivAt` hold for all
  real `T` and `V` on the stated physical domain as soon as the corresponding `HasDerivAt`
  hypothesis is supplied; the concrete carrier theorems (`idealGas_*`, `vdw_*`, `NobleAbelEOS.*`,
  `SecondVirialEOS.*`, `VanDerWaalsEOS.pressure_sub_secondVirial`) hold on their stated
  positivity, excluded-volume (`b < V`), or criticality hypotheses.
-/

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

/-- Carrier for the ideal-gas equation of state `p = R T / V`. -/
structure IdealGasEOS where
  /-- Molar gas constant `R` in `J·mol⁻¹·K⁻¹`. -/
  R : ℝ
  /-- The gas constant is positive. -/
  R_pos : 0 < R

/-- The ideal-gas carrier realizes an equation of state with zero excluded volume. -/
instance : EquationOfState IdealGasEOS where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / V

/-- The ideal-gas compressibility factor is one away from zero volume. -/
theorem idealGas_compressibility_eq_one (m : IdealGasEOS) {T V : ℝ} (hT : 0 < T)
    (hV : 0 < V) : compressibilityFactor m T V = 1 := by
  have hRT : m.R * T ≠ 0 := (mul_pos m.R_pos hT).ne'
  change (m.R * T / V) * V / (m.R * T) = 1
  field_simp [hV.ne', hRT, m.R_pos.ne']

/-- The internal pressure of an ideal gas vanishes at every positive volume. -/
theorem idealGas_internalPressure_eq_zero (m : IdealGasEOS) (T : ℝ) {V : ℝ} (hT : 0 < T)
    (hV : 0 < V) : internalPressure m T V = 0 := by
  have hd : HasDerivAt (fun t : ℝ => EquationOfState.pressure m t V) (m.R / V) T :=
    show HasDerivAt (fun t : ℝ => m.R * t / V) (m.R / V) T from by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id T).const_mul m.R).div_const V
  have hlin : EquationOfState.pressure m T V = (m.R / V) * T := by
    change m.R * T / V = (m.R / V) * T
    ring
  exact internalPressure_eq_zero_of_linear_in_temp m hT hV hd hlin

/-- Carrier for the van der Waals equation of state with excluded volume `b`. -/
structure VanDerWaalsEOS where
  /-- Attraction parameter `a` in `Pa·m⁶·mol⁻²`. -/
  a : ℝ
  /-- Excluded molar volume `b` in `m³·mol⁻¹`. -/
  b : ℝ
  /-- Molar gas constant `R` in `J·mol⁻¹·K⁻¹`. -/
  R : ℝ
  /-- Positivity assumptions on the three parameters. -/
  assumptions : VanDerWaals.ModelAssumptions a b R

/-- The van der Waals carrier realizes an equation of state with excluded volume `b`. -/
instance : EquationOfState VanDerWaalsEOS where
  minVolume m := m.b
  minVolume_nonneg m := m.assumptions.excludedVolume_pos.le
  gasConstant m := m.R
  gasConstant_pos m := m.assumptions.gasConstant_pos
  pressure m T V := VanDerWaals.pressure m.a m.b m.R T V

/-- The van der Waals internal pressure equals the attraction term `a / V ^ 2`. -/
theorem vdw_internalPressure_eq (m : VanDerWaalsEOS) {T V : ℝ} (_hT : 0 < T)
    (hV : m.b < V) : internalPressure m T V = m.a / V ^ 2 := by
  unfold internalPressure isochoricSlope
  exact VanDerWaals.thermodynamic_internal_pressure (a := m.a) (b := m.b) (R := m.R)
    (T := T) (V := V) m.assumptions.excludedVolume_pos hV

/-- At a van der Waals critical point the compressibility factor is three eighths. -/
theorem vdw_critical_compressibility (m : VanDerWaalsEOS) {T V : ℝ}
    (hc : VanDerWaals.IsCritical m.a m.b m.R T V) :
    compressibilityFactor m T V = 3 / 8 := by
  unfold compressibilityFactor
  exact VanDerWaals.critical_compressibility m.assumptions hc

open Chemlib.Foundations.Premises

/-- Reuse the positive molar gas constant supplied by a thermal state. -/
def IdealGasEOS.ofGasConstant (r : GasConstant) : IdealGasEOS := ⟨r.R, r.R_pos⟩

@[chemlib_simp] theorem idealGas_pressure_ofGasConstant (r : GasConstant) (T V : ℝ) :
    EquationOfState.pressure (IdealGasEOS.ofGasConstant r) T V = r.R * T / V := rfl

/-- The Noble–Abel gas retains the excluded volume and neglects attraction. -/
structure NobleAbelEOS extends GasConstant where
  /-- Molar covolume. -/
  b : ℝ
  b_pos : 0 < b

theorem nobleAbelEOS_nonempty : Nonempty NobleAbelEOS := ⟨⟨⟨1, one_pos⟩, 1, one_pos⟩⟩

instance : EquationOfState NobleAbelEOS where
  minVolume m := m.b
  minVolume_nonneg m := m.b_pos.le
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / (V - m.b)

/-- Setting the attraction coefficient to zero gives the covolume law. -/
theorem NobleAbelEOS.pressure_eq_vdw (m : NobleAbelEOS) (T V : ℝ) :
    EquationOfState.pressure m T V = VanDerWaals.pressure 0 m.b m.R T V := by
  simp only [VanDerWaals.pressure, zero_div, sub_zero]
  rfl

/-- Excluding volume raises the pressure above the ideal value. -/
theorem NobleAbelEOS.ideal_lt_pressure (m : NobleAbelEOS) {T V : ℝ}
    (hT : 0 < T) (hV : m.b < V) :
    EquationOfState.pressure (IdealGasEOS.ofGasConstant m.toGasConstant) T V <
      EquationOfState.pressure m T V :=
  div_lt_div_of_pos_left (mul_pos m.R_pos hT) (sub_pos.mpr hV) (sub_lt_self V m.b_pos)

/-- The density virial expansion truncated after the second coefficient. -/
structure SecondVirialEOS extends GasConstant where
  /-- Temperature-dependent second virial coefficient in molar volume units. -/
  B : ℝ → ℝ

theorem secondVirialEOS_nonempty : Nonempty SecondVirialEOS := ⟨⟨⟨1, one_pos⟩, fun _ => 1⟩⟩

instance : EquationOfState SecondVirialEOS where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / V * (1 + m.B T / V)

/-- The compressibility factor retains the term linear in molar density. -/
theorem SecondVirialEOS.compressibility_eq (m : SecondVirialEOS) {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) : compressibilityFactor m T V = 1 + m.B T / V := by
  change m.R * T / V * (1 + m.B T / V) * V / (m.R * T) = _
  field_simp [m.R_pos.ne']

/-- The second virial coefficient predicted by the van der Waals model. -/
def VanDerWaalsEOS.secondVirial (m : VanDerWaalsEOS) : SecondVirialEOS :=
  ⟨⟨m.R, m.assumptions.gasConstant_pos⟩, fun T => m.b - m.a / (m.R * T)⟩

/-- The exact pressure remainder quantifies the error of the density truncation. -/
theorem VanDerWaalsEOS.pressure_sub_secondVirial (m : VanDerWaalsEOS) {T V : ℝ}
    (hT : 0 < T) (hV : m.b < V) :
    VanDerWaals.pressure m.a m.b m.R T V - EquationOfState.pressure m.secondVirial T V =
      m.R * T * m.b ^ 2 / (V ^ 2 * (V - m.b)) := by
  change m.R * T / (V - m.b) - m.a / V ^ 2 -
    m.R * T / V * (1 + (m.b - m.a / (m.R * T)) / V) = _
  have hv := m.assumptions.excludedVolume_pos.trans hV
  field_simp [m.assumptions.gasConstant_pos.ne', (sub_pos.mpr hV).ne']
  ring

end

end Chemlib.Thermodynamics.EquationOfStateClass
