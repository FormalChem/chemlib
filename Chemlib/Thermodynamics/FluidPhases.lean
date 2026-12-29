/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateClass

/-!
# Single-component phases on stable EOS branches

The Gibbs reference and entropy are point data. For nonideal gases the caloric
increment is supplied independently, without assuming a differentiable caloric EOS.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Thermodynamics

open Chemlib.Foundations Premises EquationOfStateClass ThermodynamicPhase

/-- Thermochemical data of a mole of pure substance. -/
structure PurePhasePoint where
  /-- Temperature and molar gas constant. -/
  thermal : ThermalState
  /-- Gibbs energy of the pure reference state. -/
  g : ℝ
  /-- Molar entropy. -/
  s : ℝ

/-- Positive local responses and the excess of isobaric over isochoric capacity. -/
structure PurePhaseResponse where
  /-- Absolute pressure. -/
  press : PositivePressure
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  /-- Isothermal compressibility. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- Heat capacity increment. -/
  increment : ℝ
  increment_nonneg : 0 ≤ increment

variable {A : Type}

/-- Pull back the one-component reference state along a projection. -/
@[instance_reducible] def PurePhasePoint.mixture (f : A → PurePhasePoint) :
    ChemicalMixture A Unit where
  moles _ _ := 1
  moles_nonneg _ _ := zero_le_one
  totalMoles_pos _ := by simp
  chemPot p _ := (f p).g
  stdChemPot p _ := (f p).g
  activity _ _ := 1
  activity_pos _ _ := one_pos
  thermalState p := (f p).thermal

/-- Recover the other potentials by Legendre transforms at the given point. -/
@[instance_reducible] def PurePhasePoint.phase (f : A → PurePhasePoint)
    (r : A → PurePhaseResponse) :
    letI := mixture f
    ThermodynamicPhase A Unit :=
  letI := mixture f
  let h := fun p => (f p).g + (f p).thermal.T * (f p).s
  let u := fun p => h p - (r p).press.P * (r p).v
  { temperature := fun p => (f p).thermal.toPositiveTemperature
    temperature_eq := fun _ => rfl
    pressure := fun p => (r p).press
    molarVolume := fun p => (r p).v
    volume_pos := fun p => (r p).v_pos
    molarInternalEnergy := u
    molarEntropy := fun p => (f p).s
    molarHelmholtz := fun p => u p - (f p).thermal.T * (f p).s
    molarEnthalpy := h
    molarGibbs := fun p => (f p).g
    mixture_eq := fun p => by
      change (f p).g = (∑ _ : Unit, 1 * (f p).g) / ∑ _ : Unit, (1 : ℝ)
      simp
    isothermalCompressibility := fun p => (r p).κ
    heatCapacityP := fun p => (r p).cv + (r p).increment
    heatCapacityV := fun p => (r p).cv
    helmholtz_eq := fun _ => rfl
    enthalpy_eq := fun _ => (sub_add_cancel _ _).symm
    gibbs_eq := fun _ => (add_sub_cancel_right _ _).symm
    kappa_nonneg := fun p => (r p).κ_pos.le
    cv_nonneg := fun p => (r p).cv_pos.le
    cp_ge_cv := fun p => le_add_of_nonneg_right (r p).increment_nonneg }

/-- Ideal gas. -/
structure IdealGasPhaseState extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : IdealGasEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv

/-- One mole at unit activity. -/
instance : ChemicalMixture IdealGasPhaseState Unit :=
  PurePhasePoint.mixture IdealGasPhaseState.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase IdealGasPhaseState Unit :=
  PurePhasePoint.phase IdealGasPhaseState.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      div_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.v_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      1 / P.P,
      one_div_pos.mpr P.P_pos,
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem IdealGasPhaseState.pressure_eq (p : IdealGasPhaseState) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem IdealGasPhaseState.kappa_pos (p : IdealGasPhaseState) :
    0 < isothermalCompressibility p :=
  one_div_pos.mpr (pressure p).P_pos

/-- Explicit isothermal compressibility in pressure variables. -/
theorem IdealGasPhaseState.kappa_eq (p : IdealGasPhaseState) :
    isothermalCompressibility p = 1 / (pressure p).P := rfl

/-- The molar heat capacity difference is the gas constant. -/
theorem IdealGasPhaseState.cp_eq (p : IdealGasPhaseState) :
    heatCapacityP p = heatCapacityV p + p.thermal.R := rfl

/-- Gas with excluded volume. -/
structure NobleAbelPhaseState extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : NobleAbelEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  free_volume : eos.b < v

/-- One mole at unit activity. -/
instance : ChemicalMixture NobleAbelPhaseState Unit :=
  PurePhasePoint.mixture NobleAbelPhaseState.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase NobleAbelPhaseState Unit :=
  PurePhasePoint.phase NobleAbelPhaseState.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      div_pos (mul_pos p.eos.R_pos p.thermal.T_pos) (sub_pos.mpr p.free_volume)⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      (p.v - p.eos.b) / (p.v * P.P),
      div_pos (sub_pos.mpr p.free_volume) (mul_pos p.v_pos P.P_pos),
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem NobleAbelPhaseState.pressure_eq (p : NobleAbelPhaseState) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem NobleAbelPhaseState.kappa_pos (p : NobleAbelPhaseState) :
    0 < isothermalCompressibility p :=
  div_pos (sub_pos.mpr p.free_volume) (mul_pos p.v_pos (pressure p).P_pos)

/-- Explicit isothermal compressibility in pressure variables. -/
theorem NobleAbelPhaseState.kappa_eq (p : NobleAbelPhaseState) :
    isothermalCompressibility p = (p.v - p.eos.b) / (p.v * (pressure p).P) := rfl

/-- The molar heat capacity difference is the gas constant. -/
theorem NobleAbelPhaseState.cp_eq (p : NobleAbelPhaseState) :
    heatCapacityP p = heatCapacityV p + p.thermal.R := rfl

/-- Van der Waals gas strictly outside the spinodal. -/
structure VanDerWaalsStablePhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : VanDerWaalsEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  free_volume : eos.b < v
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  pressure_pos : 0 < EquationOfState.pressure eos thermal.T v
  stable : 2 * eos.a * (v - eos.b) ^ 2 < eos.R * thermal.T * v ^ 3

/-- One mole at unit activity. -/
instance : ChemicalMixture VanDerWaalsStablePhase Unit :=
  PurePhasePoint.mixture VanDerWaalsStablePhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase VanDerWaalsStablePhase Unit :=
  PurePhasePoint.phase VanDerWaalsStablePhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      p.pressure_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      p.v ^ 2 * (p.v - p.eos.b) ^ 2 /
        (p.eos.R * p.thermal.T * p.v ^ 3 - 2 * p.eos.a * (p.v - p.eos.b) ^ 2),
      div_pos (mul_pos (pow_pos p.v_pos _) (pow_pos (sub_pos.mpr p.free_volume) _))
        (sub_pos.mpr p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem VanDerWaalsStablePhase.pressure_eq (p : VanDerWaalsStablePhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem VanDerWaalsStablePhase.kappa_pos (p : VanDerWaalsStablePhase) :
    0 < isothermalCompressibility p :=
  div_pos (mul_pos (pow_pos p.v_pos _) (pow_pos (sub_pos.mpr p.free_volume) _))
        (sub_pos.mpr p.stable)

/-- Mechanically stable second virial gas. -/
structure SecondVirialStablePhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : SecondVirialEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  factor_pos : 0 < 1 + eos.B thermal.T / v
  stable : 0 < 1 + 2 * eos.B thermal.T / v

/-- One mole at unit activity. -/
instance : ChemicalMixture SecondVirialStablePhase Unit :=
  PurePhasePoint.mixture SecondVirialStablePhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase SecondVirialStablePhase Unit :=
  PurePhasePoint.phase SecondVirialStablePhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      mul_pos (div_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.v_pos) p.factor_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      p.v / (p.eos.R * p.thermal.T * (1 + 2 * p.eos.B p.thermal.T / p.v)),
      div_pos p.v_pos (mul_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem SecondVirialStablePhase.pressure_eq (p : SecondVirialStablePhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem SecondVirialStablePhase.kappa_pos (p : SecondVirialStablePhase) :
    0 < isothermalCompressibility p :=
  div_pos p.v_pos (mul_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.stable)

/-- Stable Redlich–Kwong gas. -/
structure RedlichKwongStablePhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : RedlichKwongEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  free_volume : eos.b < v
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  pressure_pos : 0 < EquationOfState.pressure eos thermal.T v
  stable : 0 < eos.R * thermal.T / (v - eos.b) ^ 2 -
        eos.a / Real.sqrt thermal.T * (2 * v + eos.b) / (v * (v + eos.b)) ^ 2

/-- One mole at unit activity. -/
instance : ChemicalMixture RedlichKwongStablePhase Unit :=
  PurePhasePoint.mixture RedlichKwongStablePhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase RedlichKwongStablePhase Unit :=
  PurePhasePoint.phase RedlichKwongStablePhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      p.pressure_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      1 / (p.v * (p.eos.R * p.thermal.T / (p.v - p.eos.b) ^ 2 -
        p.eos.a / Real.sqrt p.thermal.T * (2 * p.v + p.eos.b) / (p.v * (p.v + p.eos.b)) ^ 2)),
      one_div_pos.mpr (mul_pos p.v_pos p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem RedlichKwongStablePhase.pressure_eq (p : RedlichKwongStablePhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem RedlichKwongStablePhase.kappa_pos (p : RedlichKwongStablePhase) :
    0 < isothermalCompressibility p :=
  one_div_pos.mpr (mul_pos p.v_pos p.stable)

/-- Stable Berthelot gas. -/
structure BerthelotStablePhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : BerthelotEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  free_volume : eos.b < v
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  pressure_pos : 0 < EquationOfState.pressure eos thermal.T v
  stable : 0 < eos.R * thermal.T / (v - eos.b) ^ 2 -
        2 * (eos.a / thermal.T) / v ^ 3

/-- One mole at unit activity. -/
instance : ChemicalMixture BerthelotStablePhase Unit :=
  PurePhasePoint.mixture BerthelotStablePhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase BerthelotStablePhase Unit :=
  PurePhasePoint.phase BerthelotStablePhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      p.pressure_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      1 / (p.v * (p.eos.R * p.thermal.T / (p.v - p.eos.b) ^ 2 -
        2 * (p.eos.a / p.thermal.T) / p.v ^ 3)),
      one_div_pos.mpr (mul_pos p.v_pos p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem BerthelotStablePhase.pressure_eq (p : BerthelotStablePhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem BerthelotStablePhase.kappa_pos (p : BerthelotStablePhase) :
    0 < isothermalCompressibility p :=
  one_div_pos.mpr (mul_pos p.v_pos p.stable)

/-- Ideal vapor in the Clapeyron model. -/
structure IdealVaporPhaseState extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : IdealGasEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv

/-- One mole at unit activity. -/
instance : ChemicalMixture IdealVaporPhaseState Unit :=
  PurePhasePoint.mixture IdealVaporPhaseState.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase IdealVaporPhaseState Unit :=
  PurePhasePoint.phase IdealVaporPhaseState.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      div_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.v_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      1 / P.P,
      one_div_pos.mpr P.P_pos,
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem IdealVaporPhaseState.pressure_eq (p : IdealVaporPhaseState) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The stable branch has strictly positive compressibility. -/
theorem IdealVaporPhaseState.kappa_pos (p : IdealVaporPhaseState) :
    0 < isothermalCompressibility p :=
  one_div_pos.mpr (pressure p).P_pos

/-- The molar heat capacity difference is the gas constant. -/
theorem IdealVaporPhaseState.cp_eq (p : IdealVaporPhaseState) :
    heatCapacityP p = heatCapacityV p + p.thermal.R := rfl

namespace ThermodynamicPhase

variable {P S : Type*} [Fintype S] [ChemicalMixture P S]

/-- Pressure can be recovered from the free energies. -/
theorem pressure_of_free_energies [ThermodynamicPhase P S] (p : P) :
    (pressure p).P = (molarGibbs p - molarHelmholtz p) / molarVolume p := by
  rw [gibbs_eq_helmholtz_add_pv, add_sub_cancel_left, mul_div_cancel_right₀ _ (volume_pos p).ne']

/-- Enthalpy determines the molar volume at known pressure. -/
theorem volume_of_enthalpy [ThermodynamicPhase P S] (p : P) :
    molarVolume p = (molarEnthalpy p - molarInternalEnergy p) / (pressure p).P := by
  rw [enthalpy_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ (pressure p).P_pos.ne']

/-- The entropy follows from the Gibbs correction. -/
theorem entropy_of_gibbs [ThermodynamicPhase P S] (p : P) :
    molarEntropy p = (molarEnthalpy p - molarGibbs p) / (temperature p).T := by
  rw [gibbs_eq, sub_sub_cancel, mul_div_cancel_left₀ _ (temperature p).T_pos.ne']

/-- Isobaric heating is strictly positive if isochoric heating is. -/
theorem cp_pos_of_cv_pos [ThermodynamicPhase P S] (p : P) (h : 0 < heatCapacityV p) :
    0 < heatCapacityP p := h.trans_le (cp_ge_cv p)

/-- The heat capacity ratio is at least unity for positive isochoric capacity. -/
theorem one_le_capacity_ratio [ThermodynamicPhase P S] (p : P) (h : 0 < heatCapacityV p) :
    1 ≤ heatCapacityP p / heatCapacityV p := (one_le_div h).mpr (cp_ge_cv p)

end ThermodynamicPhase

end Chemlib.Thermodynamics

noncomputable section

namespace Chemlib.Thermodynamics.ThermodynamicPhase

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

variable {P S : Type*} [Fintype S] [ChemicalMixture P S] [ThermodynamicPhase P S]

/-- Recover the molar entropy from the heat term H − G. -/
def entropyFromHeat (p : P) : Quantity MolarEntropy :=
  Quantity.cast (by dim_eq)
    ((⟨molarEnthalpy p - molarGibbs p⟩ : Quantity MolarEnergy) /
      temperatureQuantity (temperature p))

/-- Calorimetric and phase entropies agree. -/
@[chemlib_simp] theorem entropyFromHeat_value (p : P) :
    (entropyFromHeat p).value = molarEntropy p := by
  rw [entropy_of_gibbs p]
  unfold entropyFromHeat temperatureQuantity
  chemlib_units

/-- The calorimetric entropy formula holds for coherent readings. -/
@[chemlib_simp] theorem toUnits_phase_entropy (u : UnitScale) (p : P) :
    toUnits u (⟨molarEntropy p⟩ : Quantity MolarEntropy) =
      toUnits u (⟨molarEnthalpy p - molarGibbs p⟩ : Quantity MolarEnergy) /
        toUnits u (temperatureQuantity (temperature p)) := by
  have h : (⟨molarEntropy p⟩ : Quantity MolarEntropy) = entropyFromHeat p :=
    Quantity.ext (entropyFromHeat_value p).symm
  rw [h, entropyFromHeat, toUnits_cast, toUnits_div]

end Chemlib.Thermodynamics.ThermodynamicPhase

end

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises Chemlib.Thermodynamics ThermodynamicPhase
open EquationOfStateClass

variable {P S : Type*} [Fintype S] [ChemicalMixture P S]

/-- Positive excess pressure corresponds to a bath below the phase pressure. -/
theorem excess_pressure_pos [ThermodynamicPhase P S] (p : P) (bath : ℝ) :
    0 < (pressure p).P - bath ↔ bath < (pressure p).P := sub_pos

/-- Bath subtraction removes exactly the solvent work from the Gibbs transform. -/
theorem excess_work [ThermodynamicPhase P S] (p : P) (bath : ℝ) :
    ((pressure p).P - bath) * molarVolume p =
      molarGibbs p - molarHelmholtz p - bath * molarVolume p := by
  rw [gibbs_eq_helmholtz_add_pv, add_sub_cancel_left, sub_mul]

/-- Coexisting phases have identical bath-relative pressures. -/
theorem coexistence_excess [ThermodynamicPhase P S] (p q : P) (h : InPhaseCoexistence p q)
    (bath : ℝ) : (pressure p).P - bath = (pressure q).P - bath := by rw [h.2.1]

/-- At coexistence, the work gap measures the jump in molar volume. -/
theorem coexistence_work_gap [ThermodynamicPhase P S] (p q : P) (h : InPhaseCoexistence p q) :
    (molarGibbs p - molarHelmholtz p) - (molarGibbs q - molarHelmholtz q) =
      (pressure p).P * (molarVolume p - molarVolume q) := by
  rw [gibbs_eq_helmholtz_add_pv, gibbs_eq_helmholtz_add_pv q, h.2.1,
    add_sub_cancel_left, add_sub_cancel_left, mul_sub]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Bath-relative pressure work per mole. -/
def excessWorkQuantity [ThermodynamicPhase P S] (p : P) (bath : Quantity Pressure) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((pressureQuantity p - bath) * molarVolumeQuantity p)

/-- The bath correction to Gibbs minus Helmholtz energy in coherent units. -/
@[chemlib_simp] theorem excessWork_units [ThermodynamicPhase P S] (u : UnitScale) (p : P)
    (bath : Quantity Pressure) :
    toUnits u (excessWorkQuantity p bath) =
      (toUnits u (pressureQuantity p) - toUnits u bath) * toUnits u (molarVolumeQuantity p) := by
  rw [excessWorkQuantity, toUnits_cast, toUnits_mul]
  chemlib_units

/-- The excess work as a fraction of the thermal scale is independent of units. -/
theorem reduced_excessWork [ThermodynamicPhase P S] (u : UnitScale) (p : P)
    (bath : Quantity Pressure) (s : ThermalState) :
    toUnits u (excessWorkQuantity p bath) / toUnits u (molarThermalEnergyQuantity s) =
      (molarGibbs p - molarHelmholtz p - bath.value * molarVolume p) / (s.R * s.T) := by
  rw [dimensionless_ratio_unit_invariant, ← excess_work]
  unfold excessWorkQuantity pressureQuantity molarVolumeQuantity
  chemlib_units

end Chemlib.Bridges

end
