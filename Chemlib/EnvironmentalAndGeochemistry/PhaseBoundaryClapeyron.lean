/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Thermodynamics.PhaseCoexistence

/-!
# Pressure along a phase boundary

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` adds `temperature_pos` and `volume_jump_ne`
  to `PhaseCoexistence.CoexistenceAt`, inheriting `first_diff`, `second_diff`,
  `pressure_diff` and `equilibrium`.
- **Physical idealizations**: Two pure phases coexist along a differentiable pressure
  graph. The finite-volume correction assumes an ideal vapour above a liquid.
- **Validity regime**: The slope sign criterion assumes positive temperature and a
  nonzero volume jump. The two-temperature law assumes positive pressure, constant
  latent heat and negligible liquid volume throughout the interval.
- **Failure modes**: A vanishing volume jump prevents division in the slope criterion.
  A finite liquid volume changes the denominator of the logarithmic slope.
- **Regime-independent results**: The monotonicity criterion requires no ideal gas law
  and allows either sign of the volume jump.
-/

namespace Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron

open Chemlib.Thermodynamics.PhaseCoexistence
open Set

noncomputable section

/-- Differentiable coexistence with positive temperature and a nonzero molar volume jump. -/
structure ModelAssumptions (ph : Phases) (P : ℝ → ℝ) (T : ℝ) : Prop
    extends CoexistenceAt ph P T where
  temperature_pos : 0 < T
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

/-- The two-temperature formula requires a constant enthalpy jump on the interval. -/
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

/-- Explicit positive-volume phases with coexistence pressure P(T) = T. -/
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

end Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron
