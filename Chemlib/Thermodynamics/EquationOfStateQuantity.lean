/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Thermodynamics.EquationOfStateInterface

/-!
# Molar equations of state in coherent units

## ModelAssumptions

The model takes SI temperature and molar volume, returns pressure in pascals and supplies
a molar gas constant. Temperature is positive and volume exceeds the model's excluded
volume. The derivative law requires a local SI derivative at the chosen state.

## Physical scope

Use this carrier for molar models only. The numerical interface alone cannot distinguish
molar volume and the molar gas constant from total volume and a particle count times
Boltzmann's constant. Particle-scale ensembles require separate normalization.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.EquationOfStateQuantity

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge Chemlib.Foundations.Premises
open Chemlib.Thermodynamics.EquationOfStateClass

noncomputable section

/-- A molar state in the physical domain of the specified equation of state. -/
structure MolarState {M : Type*} [EquationOfState M] (m : M) where
  /-- Absolute temperature. -/
  t : Quantity (base .temperature)
  /-- Molar volume. -/
  v : Quantity MolarVolume
  /-- Temperature is above absolute zero. -/
  ht : 0 < t.value
  /-- Volume exceeds the excluded molar volume. -/
  hv : EquationOfState.minVolume m < v.value

namespace MolarState

variable {M : Type*} [EquationOfState M] {m : M}

/-- One kelvin and a molar volume one SI unit above the lower bound suffice. -/
theorem nonempty (m : M) : Nonempty (MolarState m) :=
  ⟨⟨⟨1⟩, ⟨EquationOfState.minVolume m + 1⟩, one_pos, lt_add_one _⟩⟩

/-- Construct a state from readings in a common unit system. -/
def ofReadings (m : M) {u : UnitScale} (t : Reading u (base .temperature))
    (v : Reading u MolarVolume) (ht : 0 < t.raw)
    (hv : EquationOfState.minVolume m < v.si.value) : MolarState m :=
  ⟨t.si, v.si, t.si_pos_iff.mpr ht, hv⟩

variable (s : MolarState m)

/-- Forget dimensions while retaining positivity and the model's gas constant. -/
def toFluid : FluidState :=
  ⟨⟨⟨s.t.value, s.ht⟩, ⟨EquationOfState.gasConstant m, EquationOfState.gasConstant_pos m⟩⟩,
    ⟨s.v.value, lt_of_le_of_lt (EquationOfState.minVolume_nonneg m) s.hv⟩⟩

/-- Pressure evaluated by the numerical equation of state in SI. -/
def pressureQ : Quantity Pressure := ⟨EquationOfState.pressure m s.t.value s.v.value⟩

/-- The gas constant of this molar model. -/
def gasConstantQ (_s : MolarState m) : Quantity MolarEntropy := ⟨EquationOfState.gasConstant m⟩

/-- Compressibility compares the molar energies pV and RT. -/
def zQ : Quantity Dimensionless :=
  sameDimRatio (Quantity.cast pressure_add_molarVolume (s.pressureQ * s.v))
    (Quantity.cast molarEntropy_add_temperature (s.gasConstantQ * s.t))

/-- The numerical interface computes the same compressibility. -/
@[chemlib_simp] theorem zQ_value :
    s.zQ.value = compressibilityFactor m s.t.value s.v.value := rfl

/-- Ideal reference pressure at the same temperature and molar volume. -/
def ideal : Quantity Pressure :=
  Quantity.cast molarEnergy_sub_molarVolume
    (Quantity.cast molarEntropy_add_temperature (s.gasConstantQ * s.t) / s.v)

/-- Unit compressibility makes the model pressure equal the ideal reference. -/
theorem pressure_eq_ideal (hz : s.zQ.value = 1) : s.pressureQ = s.ideal := by
  quantity_bridge (pressure_eq_ideal_of_quantities m s.t s.v s.ht s.hv hz)

/-- The ideal gas formula holds directly on coherent readings at unit compressibility. -/
theorem ideal_reading (u : UnitScale) (hz : s.zQ.value = 1) :
    toUnits u s.pressureQ = toUnits u s.gasConstantQ * toUnits u s.t / toUnits u s.v := by
  rw [s.pressure_eq_ideal hz, ideal, toUnits_cast, toUnits_div, toUnits_cast, toUnits_mul]

/-- Convert inputs to SI before evaluating an arbitrary model and rescale its output. -/
theorem pressure_reading_from_units (m : M) {u : UnitScale}
    (t : Reading u (base .temperature)) (v : Reading u MolarVolume)
    (ht : 0 < t.raw) (hv : EquationOfState.minVolume m < v.si.value) :
    toUnits u (ofReadings m t v ht hv).pressureQ =
      EquationOfState.pressure m (t.raw * dimScale u (base .temperature))
        (v.raw * dimScale u MolarVolume) / dimScale u Pressure := rfl

/-- The isothermal pressure derivative scales by the volume scale over the pressure scale. -/
theorem hasDerivAt_pressure_reading (u : UnitScale) {slope : ℝ}
    (h : HasDerivAt (EquationOfState.pressure m s.t.value) slope s.v.value) :
    HasDerivAt (fun v => EquationOfState.pressure m s.t.value (v * dimScale u MolarVolume) /
      dimScale u Pressure) (slope * dimScale u (MolarVolume - Pressure)) (toUnits u s.v) := by
  apply hasDerivAt_toUnits
  rw [show toUnits u s.v * dimScale u MolarVolume = s.v.value from
    div_mul_cancel₀ _ (dimScale_pos u MolarVolume).ne']
  exact h

end MolarState

end

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Pressure contribution to the molar enthalpy at an EOS state. -/
noncomputable def molarWork
    (pressure : Quantity Pressure) (volume : Quantity MolarVolume) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (pressure * volume)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem molarWork_value
    (pressure : Quantity Pressure) (volume : Quantity MolarVolume) :
    (molarWork pressure volume).value = pressure.value * volume.value := by
  unfold molarWork
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_molarWork (u : UnitScale)
    (pressure : Quantity Pressure) (volume : Quantity MolarVolume) :
    toUnits u (molarWork pressure volume) = toUnits u pressure * toUnits u volume := by
  unfold molarWork
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem molarWork_recover
    (pressure : Quantity Pressure) (volume : Quantity MolarVolume)
    (h : 0 < volume.value) :
    (molarWork pressure volume).value / volume.value = pressure.value := by
  rw [molarWork_value]
  have hn : volume.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- The pressure work is the numerator of the compressibility factor. -/
theorem compressibility {M : Type*} [EquationOfState M] {m : M} (s : MolarState m) :
    s.zQ.value = (molarWork s.pressureQ s.v).value / (s.gasConstantQ.value * s.t.value) := rfl
end ThermoUnits

end Chemlib.Thermodynamics.EquationOfStateQuantity
