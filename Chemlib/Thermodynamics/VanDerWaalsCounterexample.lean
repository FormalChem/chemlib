module

public import Chemlib.Thermodynamics.EquationOfStateQuantity
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.VanDerWaals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Finite-volume comparisons with ideal-gas pressure

## Physical scope

At positive temperature and molar volume above the excluded volume, attraction
lowers the pressure and excluded volume raises it. Setting one coefficient to
zero isolates the other correction at fixed finite volume. These boundary
cases use the pressure law outside the strictly positive parameter assumptions
of the critical-point model. With both coefficients positive, cancellation at
one state gives unit compressibility without identifying an ideal gas.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.VanDerWaalsCounterexample

open Chemlib.Thermodynamics.VanDerWaals

/-- Removing both corrections recovers the ideal pressure. -/
theorem pressure_zero_zero (R T V : ℝ) : pressure 0 0 R T V = R * T / V := by
  simp [pressure]

/-- Attraction alone halves the pressure at the indicated state. -/
theorem attraction_below_ideal :
    pressure 1 0 1 1 2 = 1 / 4 ∧ pressure 1 0 1 1 2 < 1 / 2 := by
  norm_num [pressure]

/-- Excluding half of the volume doubles the pressure in the absence of attraction. -/
theorem excluded_volume_above_ideal :
    pressure 0 1 1 1 2 = 1 ∧ 1 / 2 < pressure 0 1 1 1 2 := by
  norm_num [pressure]

/-- The Boyle compensation locus at finite volume is exactly the set where
the attraction term equals the excess pressure due to excluded volume. -/
theorem compressibility_eq_one_iff {a b R T V : ℝ}
    (hb : 0 ≤ b) (hV : b < V) (hR : 0 < R) (hT : 0 < T) :
    pressure a b R T V * V / (R * T) = 1 ↔
      a / V ^ 2 = R * T * b / (V * (V - b)) := by
  have hv := (hb.trans_lt hV).ne'
  have hd := (sub_pos.mpr hV).ne'
  have diff : R * T / (V - b) - R * T / V = R * T * b / (V * (V - b)) := by
    field_simp
    ring
  rw [div_eq_iff (mul_pos hR hT).ne', one_mul, ← eq_div_iff hv, pressure, ← diff]
  constructor <;> intro h <;> linear_combination -h

/-- At volume two, the positive coefficients two and one cancel exactly.
Thus unit compressibility does not force both coefficients to vanish. -/
theorem exists_compensating_parameters :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < 2 ∧
      pressure a b 1 1 2 * 2 / (1 * 1) = 1 ∧ ¬ (a = 0 ∧ b = 0) := by
  refine ⟨2, 1, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [compressibility_eq_one_iff (by norm_num) (by norm_num) one_pos one_pos]
  norm_num

/-- Above the excluded volume, unit compressibility means exact cancellation. -/
theorem compressibility_eq_one_iff_of_fluidState (s : Chemlib.Foundations.Premises.FluidState)
    {a b : ℝ} (hb : 0 ≤ b) (hV : b < s.V) :
    pressure a b s.R s.T s.V * s.V / (s.R * s.T) = 1 ↔
      a / s.V ^ 2 = s.R * s.T * b / (s.V * (s.V - b)) :=
  compressibility_eq_one_iff hb hV s.R_pos s.T_pos

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Pressure deficit from the magnitude of the molar attraction energy a/V. -/
noncomputable def attractionDrop
    (attraction : Quantity (Pressure + MolarVolume)) (volume : Quantity MolarVolume) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) (attraction / volume)

/-- Evaluate the ratio in SI coordinates. -/
@[chemlib_simp] theorem attractionDrop_value
    (attraction : Quantity (Pressure + MolarVolume)) (volume : Quantity MolarVolume) :
    (attractionDrop attraction volume).value = attraction.value / volume.value := by
  unfold attractionDrop
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_attractionDrop (u : UnitScale)
    (attraction : Quantity (Pressure + MolarVolume)) (volume : Quantity MolarVolume) :
    toUnits u (attractionDrop attraction volume) = toUnits u attraction / toUnits u volume := by
  unfold attractionDrop
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem attractionDrop_recover
    (attraction : Quantity (Pressure + MolarVolume)) (volume : Quantity MolarVolume)
    (h : 0 < volume.value) :
    (attractionDrop attraction volume).value * volume.value = attraction.value := by
  rw [attractionDrop_value]
  have hn : volume.value ≠ 0 := by chemlib_pos
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hn).2
  chemlib_thermo

end ThermoUnits

end Chemlib.Thermodynamics.VanDerWaalsCounterexample

noncomputable section

namespace Chemlib.Thermodynamics.VanDerWaalsCounterexample

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open EquationOfStateClass EquationOfStateQuantity

/-- Unit compressibility in a van der Waals fluid means exact cancellation of pressure terms. -/
theorem compensation_iff {m : VanDerWaalsEOS} (s : MolarState m) :
    s.zQ.value = 1 ↔
      m.a / s.v.value ^ 2 = m.R * s.t.value * m.b / (s.v.value * (s.v.value - m.b)) := by
  rw [MolarState.zQ_value]
  exact compressibility_eq_one_iff m.assumptions.excludedVolume_pos.le s.hv
    m.assumptions.gasConstant_pos s.ht

/-- A pressure measurement can agree with the ideal law even on the compensated isotherm. -/
theorem compensated_reading {m : VanDerWaalsEOS} (s : MolarState m) (u : UnitScale)
    (h : m.a / s.v.value ^ 2 = m.R * s.t.value * m.b / (s.v.value * (s.v.value - m.b))) :
    toUnits u s.pressureQ = toUnits u s.gasConstantQ * toUnits u s.t / toUnits u s.v :=
  s.ideal_reading u ((compensation_iff s).mpr h)

/-- Any equation of state matching the compensated pressure has unit compressibility. -/
theorem matching_compressibility {A : Type*} [EquationOfState A] (a : A)
    {m : VanDerWaalsEOS} (s : MolarState m) (hv : EquationOfState.minVolume a < s.v.value)
    (hr : EquationOfState.gasConstant a = m.R)
    (hp : EquationOfState.pressure a s.t.value s.v.value = s.pressureQ.value)
    (h : s.zQ.value = 1) : compressibilityFactor a s.t.value s.v.value = 1 := by
  apply (compressibilityFactor_eq_one_iff a s.ht hv).mpr
  rw [hp, hr]
  exact (compressibilityFactor_eq_one_iff m s.ht s.hv).mp h


/-- Despite ideal pressure readings, the attraction still produces internal pressure. -/
theorem compensated_internal_pressure {m : VanDerWaalsEOS} (s : MolarState m)
    (h : s.zQ.value = 1) :
    internalPressure m s.t.value s.v.value =
      m.R * s.t.value * m.b / (s.v.value * (s.v.value - m.b)) := by
  rw [vdw_internalPressure_eq m s.ht s.hv]
  exact (compensation_iff s).mp h

end Chemlib.Thermodynamics.VanDerWaalsCounterexample

end
