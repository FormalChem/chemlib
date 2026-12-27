/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Thermodynamics.VanDerWaals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Equation-of-state carrier class

The six carriers implement the common pressure law and specialize its observables.

## Physical scope

The models describe homogeneous fluids with model-specific volume and dilution bounds.

## ModelAssumptions

- **Premise structure**: `class EquationOfState (α : Type*)` requires a nonnegative excluded molar
  volume `minVolume : α → ℝ` in `m³·mol⁻¹`, a strictly positive molar gas constant `gasConstant :
  α → ℝ` in `J·mol⁻¹·K⁻¹`, and a pressure `pressure : α → ℝ → ℝ → ℝ` in `Pa` evaluated at
  temperature `T` in `K` and molar volume `V` in `m³·mol⁻¹`; the concrete carriers `IdealGasEOS`,
  `VanDerWaalsEOS`, `NobleAbelEOS`, and `SecondVirialEOS` add positive `R`,
  `VanDerWaals.ModelAssumptions a b R`, positive excluded volume `b`, and a temperature-dependent
  second virial coefficient `B` respectively. Redlich–Kwong and Berthelot extend Noble–Abel
  with positive attraction parameters in Pa·m⁶·mol⁻² times K^(1/2) and K respectively.
- **Physical idealizations**: A single homogeneous pure-fluid phase is described by one pressure
  law `p(T, V)`; the compressibility factor `Z = p V / (R T)`, the slopes `(∂p/∂V)_T` and
  `(∂p/∂T)_V`, and the thermodynamic internal pressure `(∂U/∂V)_T = T (∂p/∂T)_V - p` are derived
  without phase coexistence, critical fluctuations, or caloric data.
- **Validity regime**: The generic statements use the physical domain `0 < T` and
  `minVolume m < V` (strictly positive molar volume above the excluded volume); derivative
  statements additionally assume the relevant `HasDerivAt` hypothesis, and all covolume laws
  require `b < V`. The second virial approximation is intended for dilute gases. Its algebraic
  domain `V > 0` alone does not guarantee positive pressure. The two attractive cubic models
  have positive pressure under the stated sufficient dilution bounds at fixed positive T.
  Their compressibility factors tend to one as V tends to infinity. A negative isothermal
  slope selects the mechanically stable branch and excludes singular inverse responses.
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

@[expose] public section

namespace Chemlib.Thermodynamics.EquationOfStateClass

noncomputable section

open Chemlib.Foundations.Premises

/-- Ideal gas with the positive molar gas constant as its sole premise. -/
structure IdealGasEOS extends GasConstant

/-- The ideal-gas carrier realizes an equation of state with zero excluded volume. -/
instance instEquationOfStateIdealGasEOS : EquationOfState IdealGasEOS where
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
    compressibilityFactor m T V = 3 / 8 :=
  VanDerWaals.critical_compressibility_of_eos m m.assumptions hc rfl rfl

/-- Reuse the positive molar gas constant supplied by a thermal state. -/
def IdealGasEOS.ofGasConstant (r : GasConstant) : IdealGasEOS := ⟨r⟩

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

open EquationOfState Filter
open scoped Topology

private theorem dilute_limit {r b a c : ℝ} (hr : 0 < r) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun V => (r / (V - b) - a / (V * (V + c))) * V / r) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun V : ℝ => b / (V - b)) atTop (𝓝 0) := by
    simp only [sub_eq_add_neg]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h₂ : Tendsto (fun V : ℝ => (a / r) / (V + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h := (h₁.const_add 1).sub h₂
  rw [add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop b] with V hV
  have hv := hb.trans hV
  field_simp [(sub_pos.mpr hV).ne', (add_pos_of_pos_of_nonneg hv hc).ne']
  ring

private theorem cubic_pressure_pos {r b a c V : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hc : 0 ≤ c) (hv : b < V) (ha : a < r * (V + c)) :
    0 < r / (V - b) - a / (V * (V + c)) := by
  have h := hb.trans hv
  apply sub_pos.mpr
  refine lt_trans ?_ (div_lt_div_of_pos_left hr (sub_pos.mpr hv) (sub_lt_self V hb))
  rw [div_lt_div_iff₀ (by positivity) h]
  exact (mul_lt_mul_of_pos_right ha h).trans_eq (by ring)

/-- Redlich–Kwong attraction scales as the inverse square root of temperature. -/
structure RedlichKwongEOS extends NobleAbelEOS where
  /-- Attraction parameter. -/
  a : ℝ
  a_pos : 0 < a

/-- Unit parameters satisfy the positivity requirements. -/
theorem redlichKwongEOS_nonempty : Nonempty RedlichKwongEOS :=
  ⟨⟨⟨⟨1, one_pos⟩, 1, one_pos⟩, 1, one_pos⟩⟩

instance : EquationOfState RedlichKwongEOS where
  minVolume m := m.b
  minVolume_nonneg m := m.b_pos.le
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / (V - m.b) - (m.a / Real.sqrt T) / (V * (V + m.b))

/-- A sufficient dilution bound keeps attraction below the ideal pressure. -/
theorem RedlichKwongEOS.pressure_pos (m : RedlichKwongEOS) {T V : ℝ} (hT : 0 < T)
    (hv : m.b < V) (ha : m.a / Real.sqrt T < m.R * T * (V + m.b)) :
    0 < pressure m T V :=
  cubic_pressure_pos (mul_pos m.R_pos hT) m.b_pos m.b_pos.le hv ha

/-- At fixed positive temperature the dilute gas approaches ideal compressibility. -/
theorem RedlichKwongEOS.compressibility_tendsto_one (m : RedlichKwongEOS) {T : ℝ}
    (hT : 0 < T) : Tendsto (compressibilityFactor m T) atTop (𝓝 1) :=
  dilute_limit (a := m.a / Real.sqrt T) (c := m.b) (mul_pos m.R_pos hT) m.b_pos m.b_pos.le

/-- The Berthelot attraction strength is inversely proportional to the temperature. -/
structure BerthelotEOS extends NobleAbelEOS where
  /-- Attraction parameter. -/
  a : ℝ
  a_pos : 0 < a

/-- Unit parameters satisfy the positivity requirements. -/
theorem berthelotEOS_nonempty : Nonempty BerthelotEOS :=
  ⟨⟨⟨⟨1, one_pos⟩, 1, one_pos⟩, 1, one_pos⟩⟩

instance : EquationOfState BerthelotEOS where
  minVolume m := m.b
  minVolume_nonneg m := m.b_pos.le
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / (V - m.b) - (m.a / T) / (V ^ 2)

/-- A sufficient dilution bound keeps attraction below the ideal pressure. -/
theorem BerthelotEOS.pressure_pos (m : BerthelotEOS) {T V : ℝ} (hT : 0 < T)
    (hv : m.b < V) (ha : m.a / T < m.R * T * V) :
    0 < pressure m T V := by
    change 0 < m.R * T / (V - m.b) - m.a / T / V ^ 2
    simpa only [add_zero, sq] using
      cubic_pressure_pos (c := 0) (a := m.a / T) (mul_pos m.R_pos hT) m.b_pos le_rfl hv
        (by simpa only [add_zero] using ha)

/-- At fixed positive temperature the dilute gas approaches ideal compressibility. -/
theorem BerthelotEOS.compressibility_tendsto_one (m : BerthelotEOS) {T : ℝ}
    (hT : 0 < T) : Tendsto (compressibilityFactor m T) atTop (𝓝 1) := by
    change Tendsto (fun V => (m.R * T / (V - m.b) - m.a / T / V ^ 2) * V / (m.R * T))
      atTop (𝓝 1)
    simpa only [add_zero, ← sq] using
      dilute_limit (a := m.a / T) (c := 0) (mul_pos m.R_pos hT) m.b_pos le_rfl

end

end Chemlib.Thermodynamics.EquationOfStateClass

noncomputable section

namespace Chemlib.Thermodynamics.EquationOfStateClass

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- Molar pressure work of a second-virial gas, including the density correction. -/
def SecondVirialEOS.work (m : SecondVirialEOS) (t : Quantity (base .temperature))
    (v : Quantity MolarVolume) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq)
    ((⟨EquationOfState.pressure m t.value v.value⟩ : Quantity Pressure) * v)

/-- The measured work relative to RT determines the second virial coefficient. -/
@[chemlib_simp] theorem SecondVirialEOS.reduced_work (u : UnitScale) (m : SecondVirialEOS)
    (t : PositiveTemperature) (v : Quantity MolarVolume) (hv : 0 < v.value) :
    toUnits u (m.work (temperatureQuantity t) v) /
        toUnits u (molarThermalEnergyQuantity ⟨t, m.toGasConstant⟩) =
      1 + toUnits u (⟨m.B t.T⟩ : Quantity MolarVolume) / toUnits u v := by
  rw [dimensionless_ratio_unit_invariant, dimensionless_ratio_unit_invariant,
    molarThermalEnergyQuantity_value]
  exact m.compressibility_eq t.T_pos hv

/-- The virial correction is evaluated at the SI temperature before rescaling. -/
@[chemlib_simp] theorem SecondVirialEOS.work_value (m : SecondVirialEOS)
    (t : Quantity (base .temperature)) (v : Quantity MolarVolume) :
    (m.work t v).value = EquationOfState.pressure m t.value v.value * v.value := by
  unfold work
  chemlib_units

end Chemlib.Thermodynamics.EquationOfStateClass

end
