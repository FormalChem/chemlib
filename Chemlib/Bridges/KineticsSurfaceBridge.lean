/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.SurfaceAndCatalysis.ArrheniusLaw
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm

/-!
# Apparent activation energy from a surface turnover measurement

The elementary rate has units of inverse time. The adsorption prefactor instead has
units of inverse pressure. Both follow the same activation law, with signed adsorption
enthalpy. At fixed positive pressure the ratio of turnover to the elementary rate gives
the occupied fraction. Its complement controls the shift of the apparent barrier.

The calculation assumes a single population of Langmuir sites in adsorption equilibrium
and a unimolecular surface step. The temperature derivative holds the pressure,
prefactors and energies fixed.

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

namespace Chemlib.Bridges.KineticsSurfaceBridge

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Kinetics.ArrheniusLaw
open Chemlib.SurfaceAndCatalysis.ArrheniusLaw Chemlib.SurfaceAndCatalysis.LangmuirIsotherm

noncomputable section

/-- Dimensionless loading, formed with the adsorption constant at the working temperature. -/
def loading (θ : ThermalState) (B : Quantity InversePressure) (H : Quantity MolarEnergy)
    (p : Quantity Pressure) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (activatedQuantity θ B H * p)

/-- The adsorption enthalpy enters the equilibrium constant with its sign intact. -/
@[chemlib_simp] theorem loading_value (θ : ThermalState) (B : Quantity InversePressure)
    (H : Quantity MolarEnergy) (p : Quantity Pressure) :
    (loading θ B H p).value = adsorptionConstant B.value H.value θ.R θ.T * p.value := rfl

/-- Turnover per site equals elementary frequency times the occupied fraction. -/
def turnover (θ : ThermalState) (A : Quantity Frequency) (E : Quantity MolarEnergy)
    (B : Quantity InversePressure) (H : Quantity MolarEnergy) (p : Quantity Pressure) :
    Quantity Frequency :=
  let x := loading θ B H p
  Quantity.cast (by dim_eq) (activatedQuantity θ A E * (x / (Quantity.one + x)))

/-- The dimensioned turnover reproduces the scalar surface rate. -/
@[chemlib_simp] theorem turnover_value (θ : ThermalState) (A : Quantity Frequency)
    (E : Quantity MolarEnergy) (B : Quantity InversePressure) (H : Quantity MolarEnergy)
    (p : Quantity Pressure) :
    (turnover θ A E B H p).value = surfaceRate A.value E.value B.value H.value θ.R p.value θ.T :=
  rfl

variable (θ : ThermalState) {A : Quantity Frequency} (E : Quantity MolarEnergy)
  {B : Quantity InversePressure} (H : Quantity MolarEnergy) {p : Quantity Pressure}

/-- For positive pressure the measured turnover strictly undershoots the elementary rate. -/
theorem turnover_bounds (hA : 0 < A.value) (hB : 0 < B.value) (hp : 0 < p.value) :
    0 < turnover θ A E B H p ∧ turnover θ A E B H p < activatedQuantity θ A E := by
  have hk : 0 < adsorptionConstant B.value H.value θ.R θ.T := arrhenius_pos hB
  have hr : 0 < arrhenius A.value E.value θ.R θ.T := arrhenius_pos hA
  rw [Quantity.pos_iff, Quantity.lt_iff, turnover_value, activatedQuantity_value, surfaceRate]
  exact ⟨mul_pos hr (coverage_pos hk hp), mul_lt_of_lt_one_right hr (coverage_lt_one hk hp)⟩

/-- A calibrated elementary frequency and one turnover measurement determine the
vacancy correction to the apparent activation energy. -/
theorem apparentEnergy_from_turnover (hA : 0 < A.value) (hB : 0 < B.value) (hp : 0 < p.value) :
    apparentEnergy (surfaceRate A.value E.value B.value H.value θ.R p.value) θ.R θ.T =
      E.value + (1 - (turnover θ A E B H p).value / (activatedQuantity θ A E).value) * H.value := by
  rw [apparentEnergy_eq hA hB θ.R_pos hp θ.T_pos, turnover_value, surfaceRate,
    activatedQuantity_value, mul_div_cancel_left₀ _ (arrhenius_pos hA).ne']

/-- The apparent barrier is negative exactly when the negative adsorption enthalpy
exceeds the elementary barrier multiplied by one plus the loading. -/
theorem negative_apparentEnergy_iff (hA : 0 < A.value) (hB : 0 < B.value) (hp : 0 < p.value) :
    apparentEnergy (surfaceRate A.value E.value B.value H.value θ.R p.value) θ.R θ.T < 0 ↔
      E.value * (1 + (loading θ B H p).value) < -H.value := by
  have hk : 0 < adsorptionConstant B.value H.value θ.R θ.T := arrhenius_pos hB
  have hd := add_pos zero_lt_one (mul_pos hk hp)
  rw [apparentEnergy_eq hA hB θ.R_pos hp θ.T_pos, loading_value, coverage,
    ← mul_lt_mul_iff_left₀ hd, zero_mul]
  field_simp
  constructor <;> intro h <;> linarith

end

end Chemlib.Bridges.KineticsSurfaceBridge
