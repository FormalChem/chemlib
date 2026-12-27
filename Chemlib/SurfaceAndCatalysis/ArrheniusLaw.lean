/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm

/-!
# Temperature sensitivity of a unimolecular surface step

At fixed pressure the rate is the elementary rate constant times the occupied
site fraction. Differentiating the Langmuir isotherm gives a vacancy factor in
its logarithmic sensitivity. The adsorption constant follows the integrated
van 't Hoff law with signed adsorption enthalpy and constant prefactor.

## Physical scope

- **Dimensions and positivity:** `R` (J·mol⁻¹·K⁻¹) and `T` (K) are positive.
  `A` (s⁻¹), `Ea` (J·mol⁻¹), `B` (Pa⁻¹), and `p` (Pa) are strictly positive, while adsorption
  enthalpy `Hads` (J·mol⁻¹) is signed.
- **Model choices:** Unimolecular surface rate given by `arrhenius A Ea R T` times Langmuir
  coverage, with integrated van 't Hoff adsorption constant `arrhenius B Hads R T` and constant
  Ea and Hads.
- **Validity window:** Ideal single-site Langmuir adsorption at positive pressure and
  temperature. The dimensionless loading K p interpolates between bare (K p ≪ 1) and saturated
  (K p ≫ 1) limits.
- **Failure modes:** Dropping Ea > 0 removes a hypothesis of `tenDegreeRatio_strictAntiOn`. The
  identity `logRate_affine_inverseTemperature` still holds under A > 0 alone.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.ArrheniusLaw

noncomputable section
open Filter Topology
open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos arrhenius_hasDerivAt)
open LangmuirIsotherm (coverage coverage_pos)

/-- The adsorption equilibrium constant with temperature-independent enthalpy. -/
def adsorptionConstant (B Hads R : ℝ) : ℝ → ℝ := arrhenius B Hads R

/-- Turnover rate per site, at fixed pressure p. -/
def surfaceRate (A Ea B Hads R p T : ℝ) : ℝ :=
  arrhenius A Ea R T * coverage (adsorptionConstant B Hads R T) p

/-- Apparent energy measured from the logarithmic temperature derivative. -/
def apparentEnergy (r : ℝ → ℝ) (R T : ℝ) : ℝ :=
  R * T ^ 2 * deriv (fun t => Real.log (r t)) T

/-- The logarithmic rate is affine in reciprocal temperature. -/
theorem logRate_affine_inverseTemperature {A Ea R x : ℝ} (hA : 0 < A) :
    Real.log (arrhenius A Ea R (1 / x)) = Real.log A - (Ea / R) * x := by
  rw [Kinetics.ArrheniusLaw.log_arrhenius hA]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- A positive barrier makes the logarithmic rate decrease with reciprocal temperature. -/
theorem logRate_strictAnti_inverseTemperature {A Ea R : ℝ}
    (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictAntiOn (fun x => Real.log (arrhenius A Ea R (1 / x))) (Set.Ioi 0) := by
  intro x _ y _ hxy
  simp only [logRate_affine_inverseTemperature hA]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hxy (div_pos hEa hR)) _

/-- The logarithmic ratio of two rate measurements recovers the activation energy. -/
theorem energy_from_two_measurements {A Ea R T₁ T₂ k₁ k₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂)
    (hk₁ : arrhenius A Ea R T₁ = k₁) (hk₂ : arrhenius A Ea R T₂ = k₂) :
    Ea = R * Real.log (k₂ / k₁) / (1 / T₁ - 1 / T₂) := by
  rw [← hk₁, ← hk₂]
  exact Kinetics.ArrheniusLaw.activationEnergy_recovered hA hR (h₁.trans h₁₂) h₁ h₁₂.ne'

/-- Two rates at distinct positive temperatures determine a unique activation energy. -/
theorem energy_unique_of_two_measurements {A Ea R T₁ T₂ k₁ k₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂)
    (hk₁ : arrhenius A Ea R T₁ = k₁) (hk₂ : arrhenius A Ea R T₂ = k₂) :
    ∃! E : ℝ, ∃ a > 0, arrhenius a E R T₁ = k₁ ∧ arrhenius a E R T₂ = k₂ := by
  refine ⟨Ea, ⟨A, hA, hk₁, hk₂⟩, ?_⟩
  rintro E ⟨a, ha, he₁, he₂⟩
  exact (energy_from_two_measurements ha hR h₁ h₁₂ he₁ he₂).trans
    (energy_from_two_measurements hA hR h₁ h₁₂ hk₁ hk₂).symm

/-- An increase in the measured rate gives a positive recovered barrier. -/
theorem recoveredEnergy_pos {R T₁ T₂ k₁ k₂ : ℝ}
    (hR : 0 < R) (h₁ : 0 < T₁) (h₁₂ : T₁ < T₂) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) :
    0 < R * Real.log (k₂ / k₁) / (1 / T₁ - 1 / T₂) :=
  div_pos (mul_pos hR (Real.log_pos ((one_lt_div hk₁).2 hk₁₂)))
    (sub_pos.2 (one_div_lt_one_div_of_lt h₁ h₁₂))

/-- The rate ratio for ten degrees of heating depends on the initial temperature. -/
theorem tenDegreeRatio_eq {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R) (hT : 0 < T) :
    arrhenius A Ea R (T + 10) / arrhenius A Ea R T =
      Real.exp ((10 * Ea / R) / (T * (T + 10))) := by
  have hplus : 0 < T + 10 := by linarith
  rw [← Real.exp_log (div_pos (arrhenius_pos hA) (arrhenius_pos hA)),
    Kinetics.ArrheniusLaw.arrhenius_two_temperatures hA hR hT hplus]
  congr 1
  field_simp
  ring

/-- The effect of ten degrees of heating weakens as the initial temperature rises. -/
theorem tenDegreeRatio_strictAntiOn {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictAntiOn (fun t => arrhenius A Ea R (t + 10) / arrhenius A Ea R t) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  dsimp only
  rw [tenDegreeRatio_eq hA hR hx, tenDegreeRatio_eq hA hR hy, Real.exp_lt_exp]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_left (by linarith : x + 10 < y + 10) hx |>.trans
    (mul_lt_mul_of_pos_right hxy (by positivity))

/-- The temperature derivative of log rate measures the elementary activation barrier. -/
theorem logElementaryRate_hasDerivAt {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (arrhenius A Ea R t)) (Ea / (R * T ^ 2)) T := by
  simpa [mul_div_cancel_left₀, (arrhenius_pos hA).ne'] using
    (arrhenius_hasDerivAt (Ea := Ea) hA hR hT).log (arrhenius_pos hA).ne'

/-- Temperature response of the occupied fraction at fixed pressure. -/
theorem coverage_hasDerivAt {K : ℝ → ℝ} {v p T : ℝ} (hK : 0 < K T) (hp : 0 < p)
    (hd : HasDerivAt K v T) :
    HasDerivAt (fun t => coverage (K t) p)
      (coverage (K T) p * (1 - coverage (K T) p) * (v / K T)) T := by
  have h := hd.mul_const p
  apply (h.div (h.const_add 1) (by dsimp; positivity)).congr_deriv
  dsimp [coverage]
  field_simp

/-- The temperature derivative of log coverage includes the vacant site fraction. -/
theorem logCoverage_hasDerivAt {B Hads R p T : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (coverage (adsorptionConstant B Hads R t) p))
      ((1 - coverage (adsorptionConstant B Hads R T) p) * (Hads / (R * T ^ 2))) T := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  have hd := coverage_hasDerivAt hK hp (arrhenius_hasDerivAt hB hR hT)
  apply (hd.log (coverage_pos hK hp).ne').congr_deriv
  change coverage (adsorptionConstant B Hads R T) p * _ *
    (adsorptionConstant B Hads R T * _ / adsorptionConstant B Hads R T) /
    coverage (adsorptionConstant B Hads R T) p = _
  rw [mul_div_cancel_left₀ _ hK.ne', mul_assoc, mul_div_cancel_left₀ _ (coverage_pos hK hp).ne']

/-- Logarithmic sensitivities add for a product of positive rate factors. -/
theorem logProduct_hasDerivAt {f g : ℝ → ℝ} {u v T : ℝ} (hf : 0 < f T) (hg : 0 < g T)
    (hfc : ContinuousAt f T) (hgc : ContinuousAt g T)
    (hdF : HasDerivAt (fun t => Real.log (f t)) u T)
    (hdG : HasDerivAt (fun t => Real.log (g t)) v T) :
    HasDerivAt (fun t => Real.log (f t * g t)) (u + v) T := by
  apply (hdF.add hdG).congr_of_eventuallyEq
  filter_upwards [hfc.eventually (lt_mem_nhds hf), hgc.eventually (lt_mem_nhds hg)] with t ht hs
  exact Real.log_mul ht.ne' hs.ne'

/-- The log surface rate derivative combines the intrinsic and adsorption contributions. -/
theorem logSurfaceRate_hasDerivAt {A Ea B Hads R p T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (surfaceRate A Ea B Hads R p t))
      ((Ea + (1 - coverage (adsorptionConstant B Hads R T) p) * Hads) / (R * T ^ 2)) T := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  apply (logProduct_hasDerivAt (f := arrhenius A Ea R)
    (g := fun t => coverage (adsorptionConstant B Hads R t) p)
    (arrhenius_pos hA) (coverage_pos hK hp)
    (arrhenius_hasDerivAt hA hR hT).continuousAt
    (coverage_hasDerivAt hK hp (arrhenius_hasDerivAt hB hR hT)).continuousAt
    (logElementaryRate_hasDerivAt hA hR hT) (logCoverage_hasDerivAt hB hR hp hT)).congr_deriv
  ring

/-- The apparent barrier adds the vacancy-weighted adsorption enthalpy to the intrinsic one. -/
theorem apparentEnergy_eq {A Ea B Hads R p T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    apparentEnergy (surfaceRate A Ea B Hads R p) R T =
      Ea + (1 - coverage (adsorptionConstant B Hads R T) p) * Hads := by
  rw [apparentEnergy, (logSurfaceRate_hasDerivAt hA hB hR hp hT).deriv]
  field_simp

/-- At vanishing pressure the full adsorption enthalpy contributes to the apparent barrier. -/
theorem apparentEnergy_lowCoverage {A Ea B Hads R T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun p => apparentEnergy (surfaceRate A Ea B Hads R p) R T)
      (𝓝[>] 0) (𝓝 (Ea + Hads)) := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  have h := (((LangmuirIsotherm.coverage_tendsto_zero hK).const_sub 1).mul_const Hads).const_add Ea
  simp only [sub_zero, one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (apparentEnergy_eq hA hB hR hp hT).symm

/-- At saturation the apparent barrier approaches the intrinsic activation energy. -/
theorem apparentEnergy_saturation {A Ea B Hads R T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun p => apparentEnergy (surfaceRate A Ea B Hads R p) R T) atTop (𝓝 Ea) := by
  have hK : 0 < adsorptionConstant B Hads R T := arrhenius_pos hB
  have h := (((LangmuirIsotherm.coverage_tendsto_one hK).const_sub 1).mul_const Hads).const_add Ea
  simp only [sub_self, zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  exact (apparentEnergy_eq hA hB hR hp hT).symm

open Chemlib.Kinetics.ActivatedRateClass Chemlib.Foundations.Premises

/-- The observed rate weights the activated step by the occupied fraction. -/
theorem surfaceRate_eq (m : ArrheniusProcess) (gas : GasConstant)
    (t : PositiveTemperature) (B H p : ℝ) :
    surfaceRate m.A m.Ea B H gas.R p t.T =
      molarRate m gas t * coverage (adsorptionConstant B H gas.R t.T) p := by
  unfold surfaceRate
  rw [← molarRate_eq_arrhenius m]

/-- The intrinsic step accelerates on heating for positive activation energy. -/
theorem strictMonoOn (m : ArrheniusProcess) (h : 0 < m.Ea) :
    StrictMonoOn (ActivatedRateLaw.rate m) (Set.Ioi 0) :=
  rate_strictMonoOn_of_barrier_pos m h

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Apparent activation energy at fixed surface coverage. -/
def apparentBarrier (E H : Quantity MolarEnergy) (θ : ℝ) :
    Quantity MolarEnergy :=
  E + Quantity.cast (by dim_eq) ((⟨1 - θ⟩ : Quantity Dimensionless) * H)

/-- SI formula for apparent activation energy at fixed surface coverage. -/
@[chemlib_simp] theorem apparentBarrier_value (E H : Quantity MolarEnergy) (θ : ℝ) :
    (apparentBarrier E H θ).value =
      E.value + (1 - θ) * H.value := by
  unfold apparentBarrier
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_apparentBarrier (u : UnitScale)
    (E H : Quantity MolarEnergy) (θ : ℝ) :
    toUnits u (apparentBarrier E H θ) =
      toUnits u E + (1 - θ) * toUnits u H := by
  unfold apparentBarrier
  chemlib_units

/-- Identification with the logarithmic derivative at the measured temperature. -/
theorem apparentBarrier_eq (A B R : ℝ) (E H : Quantity MolarEnergy) (p : Quantity Pressure)
    (T : Quantity (base .temperature)) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R)
    (hp : 0 < p.value) (hT : 0 < T.value) :
    (apparentBarrier E H (LangmuirIsotherm.coverage
      (adsorptionConstant B H.value R T.value) p.value)).value =
      apparentEnergy (surfaceRate A E.value B H.value R p.value) R T.value := by
  rw [apparentBarrier_value]
  symm
  apply apparentEnergy_eq <;> chemlib_pos

end

end Chemlib.SurfaceAndCatalysis.ArrheniusLaw
