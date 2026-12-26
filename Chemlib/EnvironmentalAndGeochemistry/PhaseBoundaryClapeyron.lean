/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.PhaseCoexistence
/-!
# Pressure along a phase boundary

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` adds `temperature_pos` and `volume_jump_ne`
  to `PhaseCoexistence.CoexistenceAt`, inheriting `first_diff`, `second_diff`,
  `pressure_diff` and `equilibrium`. These are local slope hypotheses.
  `clausiusClapeyron_two_temperatures` takes its interval hypotheses explicitly.
  In that regime the volume jump is positive by the ideal gas law and zero liquid volume.
- **Physical idealizations**: Two pure phases coexist along a differentiable pressure
  graph. The finite-volume correction assumes an ideal vapour above a liquid.
- **Validity regime**: The slope sign criterion assumes positive temperature and a
  nonzero volume jump. The two-temperature law requires a convex set `I` containing
  both `a` and `b`, and a constant `0 < R`. At every `t ∈ I` it requires
  `CoexistenceAt ph P t`, positive absolute temperature `0 < t`, positive pressure
  `0 < P t`, ideal vapour `P t * molarVolume ph.second (t, P t) = R * t`,
  zero liquid volume `molarVolume ph.first (t, P t) = 0` and constant latent heat
  `jump molarEnthalpy ph (t, P t) = L`.
- **Failure modes**: A vanishing volume jump prevents division in the slope criterion.
  A finite liquid volume changes the denominator of the logarithmic slope.
- **Regime-independent results**: The monotonicity criterion requires no ideal gas law
  and allows either sign of the volume jump.
-/
@[expose] public section
namespace Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron

open Chemlib.Thermodynamics.PhaseCoexistence
open Set

noncomputable section

/-- Local assumptions for the slope and monotonicity criteria. The integrated law uses
coexistence throughout a convex interval at positive temperatures and pressures, a positive
gas constant, ideal vapour, zero liquid volume and constant latent heat. -/
structure ModelAssumptions (ph : Phases) (P : ℝ → ℝ) (T : ℝ) : Prop
    extends CoexistenceAt ph P T where
  /-- Positive absolute temperature at the coexistence point. -/
  temperature_pos : 0 < T
  /-- The two molar volumes differ, so the Clapeyron slope is defined. -/
  volume_jump_ne : jump molarVolume ph (T, P T) ≠ 0

variable {ph : Phases} {P : ℝ → ℝ} {T R : ℝ}

theorem pressure_slope_pos_iff (h : ModelAssumptions ph P T) :
    0 < deriv P T ↔ 0 < jump molarEnthalpy ph (T, P T) * jump molarVolume ph (T, P T) := by
  rw [clapeyron_enthalpy_slope h.toCoexistenceAt h.temperature_pos.ne' h.volume_jump_ne,
    div_pos_iff, mul_pos_iff_of_pos_left h.temperature_pos,
    mul_neg_iff, mul_pos_iff]
  simp [h.temperature_pos, not_lt_of_gt h.temperature_pos]

/-- Endpoint continuity suffices; sign and coexistence are only needed in the interior. -/
theorem coexistence_pressure_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) (hc : ContinuousOn P I)
    (h : ∀ t ∈ interior I, ModelAssumptions ph P t)
    (hs : ∀ t ∈ interior I, 0 < jump molarEnthalpy ph (t, P t) * jump molarVolume ph (t, P t)) :
    StrictMonoOn P I :=
  strictMonoOn_of_deriv_pos hI hc fun t ht => (pressure_slope_pos_iff (h t ht)).2 (hs t ht)

/-- Exact logarithmic slope retaining the finite liquid molar volume. -/
theorem idealVapour_log_slope_finiteLiquid (h : ModelAssumptions ph P T) (hp : 0 < P T)
    (hgas : P T * molarVolume ph.second (T, P T) = R * T) :
    HasDerivAt (fun t => Real.log (P t))
      (jump molarEnthalpy ph (T, P T) / (T * (R * T - P T * molarVolume ph.first (T, P T)))) T := by
  apply (h.pressure_diff.hasDerivAt.log hp.ne').congr_deriv
  rw [clapeyron_enthalpy_slope h.toCoexistenceAt h.temperature_pos.ne' h.volume_jump_ne,
    ← idealVapour_volume_jump hgas, div_div]
  ring

/-- Integrated law between any two points of a convex temperature interval. With `R > 0`,
each point must have differentiable coexistence at positive temperature and pressure,
ideal vapour (`P V = R t`), zero liquid volume and the same enthalpy jump `L`. -/
theorem clausiusClapeyron_two_temperatures {I : Set ℝ} {a b L : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) (hR : 0 < R)
    (h : ∀ t ∈ I, CoexistenceAt ph P t) (hT : ∀ t ∈ I, 0 < t) (hp : ∀ t ∈ I, 0 < P t)
    (hgas : ∀ t ∈ I, P t * molarVolume ph.second (t, P t) = R * t)
    (hliquid : ∀ t ∈ I, molarVolume ph.first (t, P t) = 0)
    (hL : ∀ t ∈ I, jump molarEnthalpy ph (t, P t) = L) :
    Real.log (P b / P a) = L / R * (1 / a - 1 / b) := by
  let F := fun t => Real.log (P t) + L / R / t
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt F 0 I t := by
    have hl := clausiusClapeyron_log_hasDerivAt (h t ht) (hT t ht) (hp t ht) hR
      (hgas t ht) (hliquid t ht)
    rw [hL t ht] at hl
    apply (hl.fun_add ((hasDerivAt_const t (L / R)).fun_div (hasDerivAt_id' t)
      (hT t ht).ne')).hasDerivWithinAt.congr_deriv
    field_simp [(hT t ht).ne']
    ring
  have hbnd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (by simp) ha hb
  have heq : F b = F a := sub_eq_zero.mp (by simpa using hbnd)
  rw [Real.log_div (hp b hb).ne' (hp a ha).ne']
  dsimp [F] at heq
  linear_combination heq

/-- The potentials `-1` and `T log P` coexist along `P(T) = exp(-1/T)`. They realize
the two-temperature hypotheses on the whole positive half-line with `R = L = 1`. -/
theorem clausiusClapeyron_two_temperatures_witness :
    ∃ (ph : Phases) (P : ℝ → ℝ), ∀ t : ℝ, 0 < t →
      CoexistenceAt ph P t ∧ 0 < P t ∧ P t * molarVolume ph.second (t, P t) = 1 * t ∧
        molarVolume ph.first (t, P t) = 0 ∧ jump molarEnthalpy ph (t, P t) = 1 := by
  let P : ℝ → ℝ := fun t => Real.exp (-1 / t)
  let ph : Phases := ⟨fun _ => -1, fun z => z.1 * Real.log z.2⟩
  refine ⟨ph, P, ?_⟩
  intro t ht
  have hp : 0 < P t := Real.exp_pos _
  have h₁ := hasFDerivAt_const (𝕜 := ℝ) (-1 : ℝ) (t, P t)
  have h₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.log (x := (t, P t)) hp.ne')
  change HasFDerivAt ph.second _ (t, P t) at h₂
  change HasFDerivAt ph.first _ (t, P t) at h₁
  have hc : CoexistenceAt ph P t := by
    refine ⟨h₁.differentiableAt, h₂.differentiableAt, ?_, ?_⟩
    · exact (differentiableAt_const _ |>.div differentiableAt_id ht.ne').exp
    · filter_upwards [lt_mem_nhds ht] with s hs
      simp [ph, P]
      field_simp
  refine ⟨hc, hp, ?_, ?_, ?_⟩
  · unfold molarVolume
    rw [h₂.fderiv]
    simp [P]
    field_simp
  · simp [molarVolume, ph]
  · rw [coexistence_enthalpy_jump hc.equilibrium.eq_of_nhds]
    unfold jump molarEntropy
    rw [h₂.fderiv, h₁.fderiv]
    simp [P]
    field_simp

/-- Local slope witness with two positive molar volumes and coexistence pressure `P(T) = T`.
Its enthalpy jump varies with temperature. -/
theorem modelAssumptions_realizable :
    ∃ (ph : Phases) (P : ℝ → ℝ), ∀ T : ℝ, 0 < T →
      ModelAssumptions ph P T ∧ jump molarVolume ph (T, P T) = 1 ∧
        jump molarEnthalpy ph (T, P T) = T := by
  let A := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := A + A - ContinuousLinearMap.fst ℝ ℝ ℝ
  let pair : Phases := ⟨A, B⟩
  refine ⟨pair, id, ?_⟩
  intro t ht
  have hc : CoexistenceAt pair id t := by
    refine ⟨A.differentiableAt, B.differentiableAt, differentiableAt_id, ?_⟩
    exact Filter.Eventually.of_forall fun x => by simp [pair, B, A]
  have hv : jump molarVolume pair (t, id t) = 1 := by
    change fderiv ℝ (⇑B) (t, t) (0, 1) - fderiv ℝ (⇑A) (t, t) (0, 1) = 1
    rw [A.fderiv, B.fderiv]
    simp [A, B]
  refine ⟨⟨hc, ht, hv ▸ one_ne_zero⟩, hv, ?_⟩
  rw [coexistence_enthalpy_jump hc.equilibrium.eq_of_nhds, ← coexistence_tangent hc, hv]
  simp

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions
    ⟨Prod.snd, fun z => z.2 + z.2 - z.1⟩ id 1) := by
  let A := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := A + A - ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨⟨coexistenceAt_witness, zero_lt_one, ?_⟩⟩
  change fderiv ℝ (⇑B) (1, 1) (0, 1) - fderiv ℝ (⇑A) (1, 1) (0, 1) ≠ 0
  rw [A.fderiv, B.fderiv]
  norm_num [A, B]

/-- At positive absolute temperature the coexistence slope is the latent heat over TΔV. -/
theorem pressure_slope_of_temperature (t : Chemlib.Foundations.Premises.PositiveTemperature)
    {ph : Phases} {P : ℝ → ℝ} (h : CoexistenceAt ph P t.T)
    (hv : jump molarVolume ph (t.T, P t.T) ≠ 0) :
    deriv P t.T = jump molarEnthalpy ph (t.T, P t.T) /
      (t.T * jump molarVolume ph (t.T, P t.T)) :=
  clapeyron_enthalpy_slope h t.T_pos.ne' hv

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Coexistence pressure slope from molar enthalpy and volume jumps. -/
noncomputable def clapeyronSlope
    (dh : Quantity MolarEnergy)
    (temp : Quantity (base .temperature))
    (dv : Quantity MolarVolume) :
    Quantity (Pressure - base .temperature) :=
  Quantity.cast (by dim_eq) (dh / (temp * dv))

/-- SI reading of coexistence pressure slope from molar enthalpy and volume jumps. -/
@[chemlib_simp] theorem clapeyronSlope_value
    (dh : Quantity MolarEnergy)
    (temp : Quantity (base .temperature))
    (dv : Quantity MolarVolume) :
    (clapeyronSlope dh temp dv).value =
      dh.value / (temp.value * dv.value) := by
  unfold clapeyronSlope
  chemlib_units

/-- Coherent unit conversion for coexistence pressure slope from molar enthalpy and volume jumps. -/
@[chemlib_simp] theorem clapeyronSlope_toUnits (u : UnitScale)
    (dh : Quantity MolarEnergy)
    (temp : Quantity (base .temperature))
    (dv : Quantity MolarVolume) :
    toUnits u (clapeyronSlope dh temp dv) =
      toUnits u dh / (toUnits u temp * toUnits u dv) := by
  simp only [clapeyronSlope, toUnits_cast, toUnits_mul, toUnits_div]

/-- The measured slope agrees with the derivative along the coexistence curve. -/
theorem clapeyronSlope_deriv {ph : Phases} {P : ℝ → ℝ} {T : ℝ}
    (h : ModelAssumptions ph P T) :
    (clapeyronSlope ⟨jump molarEnthalpy ph (T, P T)⟩ ⟨T⟩
      ⟨jump molarVolume ph (T, P T)⟩).value = deriv P T :=
  (clapeyron_enthalpy_slope h.toCoexistenceAt h.temperature_pos.ne' h.volume_jump_ne).symm

/-- Recover the enthalpy jump when temperature and volume jump are nonzero. -/
theorem clapeyronSlope_enthalpy (dh : Quantity MolarEnergy) (temp : Quantity (base .temperature))
    (dv : Quantity MolarVolume) (ht : 0 < temp.value) (hv : dv.value ≠ 0) :
    (clapeyronSlope dh temp dv).value * (temp.value * dv.value) = dh.value := by
  rw [clapeyronSlope_value]
  chemlib_thermo

open Chemlib.Foundations

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Molar thermal energy at 298.15 K in kJ/mol. -/
theorem thermal_energy_ambient :
    gasConstant.value * 298.15 / kilojoulePerMole.value =
      2.478957029602388506 := by
  chemlib_convert

/-- Strict bounds for molar thermal energy at 298.15 K in kJ/mol. -/
theorem thermal_energy_ambient_bounds :
    gasConstant.value * 298.15 / kilojoulePerMole.value ∈
      Set.Ioo 2.478 2.479 := by
  chemlib_interval

/-- Molar thermal energy at 273.15 K in kJ/mol. -/
theorem thermal_energy_ice :
    gasConstant.value * 273.15 / kilojoulePerMole.value =
      2.271095464148557506 := by
  chemlib_convert

/-- Strict bounds for molar thermal energy at 273.15 K in kJ/mol. -/
theorem thermal_energy_ice_bounds :
    gasConstant.value * 273.15 / kilojoulePerMole.value ∈
      Set.Ioo 2.271 2.272 := by
  chemlib_interval

open Chemlib.Thermodynamics.PhaseCoexistence

/-- Positive climate sensitivity and coexistence slope give a positive first-order
pressure shift under a doubling of the absorbing gas. -/
theorem doubling_pressure_shift {A : Type*} [LinearTransportLaw A] (a : A)
    (ha : 0 < LinearTransportLaw.L a) (s : RadiativeForcing.ModelAssumptions)
    {b : ℝ} (hb : 0 < b) {ph : Phases} {P : ℝ → ℝ} {T : ℝ}
    (h : ModelAssumptions ph P T)
    (hj : 0 < jump molarEnthalpy ph (T, P T) * jump molarVolume ph (T, P T)) :
    0 < deriv P T * LinearTransportLaw.J a (RadiativeForcing.forcing s b (2 * b)) := by
  rw [LinearTransportLaw.linear, RadiativeForcing.doubling_forcing s hb]
  exact mul_pos ((pressure_slope_pos_iff h).mpr hj) (mul_pos ha
    (mul_pos (div_pos s.contrast_pos s.decay_pos) (Real.log_pos (by norm_num))))

end Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron
