/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Kinetics.TransitionStateTheory

/-!
# Activation volume and pressure dependence of rate constants

## Physical scope

At fixed absolute temperature the activation volume is the pressure derivative of
the molar activation Gibbs energy. The temperature, gas constant and Eyring
prefactor are positive. The transmission factor is pressure-independent. Where
partition sums are used they are positive at the pressure of interest and share
the standard state of the upstream TST model. Finite pressure changes refer to a single
interval on which the postulated volume law holds. In the compressibility model
Δβ is the negative pressure slope of the activation volume (volume per pressure).

Reference: Evans and Polanyi, *Some Applications of the Transition State Method*,
Transactions of the Faraday Society 31 (1935), 875–894.

## ModelAssumptions

- **Premise structure**: `Isotherm` fixes the Eyring constants and temperature.
- **Physical idealizations**: Transmission does not vary with pressure.
- **Validity regime**: The prefactor, gas constant and temperature are positive.
- **Failure modes**: Pressure-dependent transmission adds a term to the log-rate derivative.
- **Regime-independent results**: Local derivatives require no constant-volume law.
-/

@[expose] public section

namespace Chemlib.Kinetics.ActivationVolume

noncomputable section

open Chemlib.Kinetics.TransitionStateTheory

/-- Fixed Eyring parameters. A positive transmission gives a positive rate. -/
structure Isotherm where
  /-- Transmission coefficient. -/
  trans : ℝ
  /-- Boltzmann constant. -/
  kB : ℝ
  /-- Planck constant. -/
  planck : ℝ
  /-- Molar gas constant. -/
  R : ℝ
  /-- Fixed absolute temperature. -/
  T : ℝ
  /-- The temperature-independent rate prefactor is positive. -/
  prefactor_pos : 0 < trans * kB / planck
  /-- The gas constant is positive. -/
  R_pos : 0 < R
  /-- The absolute temperature is positive. -/
  T_pos : 0 < T

variable (I : Isotherm) {G V : ℝ → ℝ} {p p₀ v : ℝ} {s : Set ℝ}

/-- The upstream Eyring rate evaluated along the isothermal Gibbs barrier. -/
def rate (G : ℝ → ℝ) (p : ℝ) : ℝ := eyringRate I.trans I.kB I.planck I.R I.T (G p)

private theorem rate_pos : 0 < rate I G p :=
  mul_pos (mul_pos I.prefactor_pos I.T_pos) (Real.exp_pos _)

/-- For the canonical TST barrier, the activation volume is RT times the
reactant-minus-surface difference of logarithmic partition-sum slopes. -/
theorem partitionBarrier_hasDerivAt {surface reactant : ℝ → ℝ} {ds dr : ℝ}
    (hs : HasDerivAt surface ds p) (hr : HasDerivAt reactant dr p)
    (hsp : 0 < surface p) (hrp : 0 < reactant p) :
    HasDerivAt (fun q => activationGibbs I.R I.T (surface q) (reactant q))
      (I.R * I.T * (dr / reactant p - ds / surface p)) p := by
  have hd := ((hs.fun_div hr hrp.ne').log (div_pos hsp hrp).ne').const_mul (-(I.R * I.T))
  apply hd.congr_deriv
  field_simp [hsp.ne', hrp.ne']
  ring

/-- Isothermal derivative of the rate itself for a local activation volume v. -/
theorem rate_hasDerivAt (hG : HasDerivAt G v p) :
    HasDerivAt (rate I G) (rate I G p * (-v / (I.R * I.T))) p := by
  apply (((hG.div_const (I.R * I.T)).fun_neg.exp).const_mul
    (I.trans * I.kB / I.planck * I.T)).congr_deriv
  unfold rate eyringRate
  ring

/-- Evans–Polanyi relation at one pressure; the volume may vary with pressure. -/
theorem logRate_hasDerivAt (hG : HasDerivAt G v p) :
    HasDerivAt (fun q => Real.log (rate I G q)) (-v / (I.R * I.T)) p := by
  apply ((rate_hasDerivAt I hG).log (rate_pos I).ne').congr_deriv
  field_simp [(rate_pos I (G := G) (p := p)).ne']

/-- Each possible sign of the measured pressure slope determines the volume sign. -/
theorem rate_deriv_sign (hG : HasDerivAt G v p) :
    (0 < deriv (rate I G) p ↔ v < 0) ∧
    (deriv (rate I G) p < 0 ↔ 0 < v) ∧
    (deriv (rate I G) p = 0 ↔ v = 0) := by
  have hk := rate_pos I (G := G) (p := p)
  have hRT := mul_pos I.R_pos I.T_pos
  rw [(rate_hasDerivAt I hG).deriv]
  constructor
  · rw [mul_pos_iff_of_pos_left hk, div_pos_iff_of_pos_right hRT, neg_pos]
  constructor
  · rw [← neg_pos, ← mul_neg, ← neg_div, neg_neg, mul_pos_iff_of_pos_left hk,
      div_pos_iff_of_pos_right hRT]
  · simp [hk.ne', div_eq_zero_iff, hRT.ne']

/-- Negative activation volume throughout a pressure interval accelerates the step. -/
theorem rate_strictMonoOn (hs : Convex ℝ s) (hG : ∀ q ∈ s, HasDerivAt G (V q) q)
    (hV : ∀ q ∈ s, V q < 0) : StrictMonoOn (rate I G) s := by
  apply strictMonoOn_of_deriv_pos hs
  · exact fun q hq => (rate_hasDerivAt I (hG q hq)).continuousAt.continuousWithinAt
  · exact fun q hq => (rate_deriv_sign I (hG q (interior_subset hq))).1.mpr
      (hV q (interior_subset hq))

/-- Positive activation volume throughout a pressure interval slows the step. -/
theorem rate_strictAntiOn (hs : Convex ℝ s) (hG : ∀ q ∈ s, HasDerivAt G (V q) q)
    (hV : ∀ q ∈ s, 0 < V q) : StrictAntiOn (rate I G) s := by
  apply strictAntiOn_of_deriv_neg hs
  · exact fun q hq => (rate_hasDerivAt I (hG q hq)).continuousAt.continuousWithinAt
  · exact fun q hq => (rate_deriv_sign I (hG q (interior_subset hq))).2.1.mpr
      (hV q (interior_subset hq))

/-- A primitive of the activation volume measures the Gibbs barrier increment. -/
private theorem barrier_increment {F : ℝ → ℝ} (hs : Convex ℝ s)
    (hG : ∀ q ∈ s, HasDerivAt G (V q) q) (hF : ∀ q ∈ s, HasDerivAt F (V q) q)
    (hp₀ : p₀ ∈ s) (hp : p ∈ s) : G p - G p₀ = F p - F p₀ := by
  have hd (q) (hq : q ∈ s) : HasDerivWithinAt (fun t => G t - F t) 0 s q := by
    simpa only [sub_self] using ((hG q hq).fun_sub (hF q hq)).hasDerivWithinAt
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ => le_of_eq (norm_zero)) hs hp₀ hp
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  linarith

private theorem rate_eq_mul_exp_increment :
    rate I G p = rate I G p₀ * Real.exp (-(G p - G p₀) / (I.R * I.T)) := by
  unfold rate eyringRate
  rw [mul_assoc (_ * I.T), ← Real.exp_add]
  congr 2
  ring

/-- Integrated constant-volume law between any two pressures in the interval. -/
theorem rate_eq_of_constant_volume (hs : Convex ℝ s) (hG : ∀ q ∈ s, HasDerivAt G v q)
    (hp₀ : p₀ ∈ s) (hp : p ∈ s) :
    rate I G p = rate I G p₀ * Real.exp (-(v * (p - p₀)) / (I.R * I.T)) := by
  have hF (q : ℝ) : HasDerivAt (fun t => v * t) v q := by
    simpa using (hasDerivAt_id q).const_mul v
  have h := barrier_increment hs hG (fun q _ => hF q) hp₀ hp
  rw [rate_eq_mul_exp_increment (p₀ := p₀), h, mul_sub]

/-- A barrier with zero activation volume gives the same rate throughout the interval. -/
theorem rate_eq_of_zero_volume (hs : Convex ℝ s) (hG : ∀ q ∈ s, HasDerivAt G 0 q)
    (hp₀ : p₀ ∈ s) (hp : p ∈ s) : rate I G p = rate I G p₀ := by
  simpa using rate_eq_of_constant_volume I hs hG hp₀ hp

/-- An affine volume profile gives an exact quadratic pressure correction. -/
theorem logRateRatio_of_affine_volume {v₀ β : ℝ} (hs : Convex ℝ s)
    (hG : ∀ q ∈ s, HasDerivAt G (v₀ - β * (q - p₀)) q) (hp₀ : p₀ ∈ s) (hp : p ∈ s) :
    Real.log (rate I G p / rate I G p₀) =
      -(v₀ * (p - p₀) - (β / 2) * (p - p₀) ^ 2) / (I.R * I.T) := by
  let F (t : ℝ) := v₀ * (t - p₀) - (β / 2) * (t - p₀) ^ 2
  have hF (q : ℝ) : HasDerivAt F (v₀ - β * (q - p₀)) q := by
    have hd := (hasDerivAt_id q).sub_const p₀
    apply ((hd.const_mul v₀).fun_sub ((hd.pow 2).const_mul (β / 2))).congr_deriv
    dsimp
    ring
  have h := barrier_increment hs hG (fun q _ => hF q) hp₀ hp
  simp only [F, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  rw [rate_eq_mul_exp_increment (p₀ := p₀), mul_div_cancel_left₀ _ (rate_pos I).ne',
    Real.log_exp, h]

/-- Derivative of the elementary-step barrier from partial molar volumes and
pressure-independent stoichiometric coefficients. -/
theorem elementaryBarrier_hasDerivAt {ι : Type*} (reactants : Finset ι) (ν : ι → ℝ)
    {μ : ι → ℝ → ℝ} {vol : ι → ℝ} {saddle : ℝ → ℝ} {vS : ℝ}
    (hS : HasDerivAt saddle vS p) (hμ : ∀ i ∈ reactants, HasDerivAt (μ i) (vol i) p) :
    HasDerivAt (fun q => saddle q - ∑ i ∈ reactants, ν i * μ i q)
      (vS - ∑ i ∈ reactants, ν i * vol i) p :=
  hS.fun_sub (HasDerivAt.fun_sum fun i hi => (hμ i hi).const_mul (ν i))

/-- Forward and reverse barriers share the saddle. Their pressure slopes differ
by the product-minus-reactant volume, independently of the saddle volume. -/
theorem reversible_activationVolumes {saddle a b : ℝ → ℝ} {vS vA vB : ℝ}
    (hS : HasDerivAt saddle vS p) (ha : HasDerivAt a vA p) (hb : HasDerivAt b vB p) :
    deriv (fun q => saddle q - a q) p - deriv (fun q => saddle q - b q) p = vB - vA := by
  rw [(hS.fun_sub ha).deriv, (hS.fun_sub hb).deriv]
  ring

/-- Planck's equilibrium pressure law for an equilibrium constant equal to the
forward/reverse Eyring rate ratio through the same transition state. -/
theorem logEquilibrium_hasDerivAt {K saddle a b : ℝ → ℝ} {vA vB : ℝ}
    (hK : ∀ q, K q = rate I (fun x => saddle x - a x) q / rate I (fun x => saddle x - b x) q)
    (ha : HasDerivAt a vA p) (hb : HasDerivAt b vB p) :
    HasDerivAt (fun q => Real.log (K q)) (-(vB - vA) / (I.R * I.T)) p := by
  have hlog (q : ℝ) : Real.log (K q) = -((b q - a q) / (I.R * I.T)) := by
    rw [hK, rate, rate, microscopicReversibility I.prefactor_pos I.T_pos, Real.log_exp]
  simp_rw [hlog]
  simpa only [neg_div] using (((hb.fun_sub ha).div_const (I.R * I.T)).fun_neg)

end

end Chemlib.Kinetics.ActivationVolume

namespace Chemlib.Kinetics.ActivationVolume

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Integrated first-order exposure at fixed pressure. -/
noncomputable def pressureExposure (J : Isotherm) (G : ℝ → ℝ) (p : Quantity Pressure)
    (dt : Quantity (base .time)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((⟨rate J G p.value⟩ : Quantity Frequency) * dt)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem pressureExposure_value (J : Isotherm) (G : ℝ → ℝ) (p : Quantity Pressure)
    (dt : Quantity (base .time)) :
    (pressureExposure J G p dt).value =
      rate J G p.value * dt.value := by
  unfold pressureExposure
  chemlib_units

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_pressureExposure (u : UnitScale)
    (J : Isotherm) (G : ℝ → ℝ) (p : Quantity Pressure)
    (dt : Quantity (base .time)) :
    toUnits u (pressureExposure J G p dt) =
      toUnits u (⟨rate J G p.value⟩ : Quantity Frequency) * toUnits u dt := by
  unfold pressureExposure
  rw [toUnits_cast, toUnits_mul]

end Chemlib.Kinetics.ActivationVolume

noncomputable section

namespace Chemlib.Kinetics.ActivationVolume

open Chemlib.Kinetics.ActivatedRateClass

/-- Local activation parameters frozen at one pressure on an isotherm. -/
structure PressureSample where
  /-- Fixed temperature and prefactor data. -/
  bath : Isotherm
  /-- Molar Gibbs barrier as a function of pressure. -/
  G : ℝ → ℝ
  /-- Sampling pressure. -/
  p : ℝ

/-- Vary the exponential thermal scale while holding the sampled prefactor fixed. -/
instance sampledBarrier : ActivatedRateLaw PressureSample where
  prefactor m := m.bath.trans * m.bath.kB / m.bath.planck * m.bath.T
  barrier m := m.G m.p
  prefactor_pos m := mul_pos m.bath.prefactor_pos m.bath.T_pos
  rate m rt := m.bath.trans * m.bath.kB / m.bath.planck * m.bath.T *
    Real.exp (-(m.G m.p / rt))
  rate_eq _ _ _ := by rw [neg_div]

/-- At the physical thermal scale the sampled law recovers the pressure-dependent rate. -/
@[chemlib_simp] theorem sampled_rate (m : PressureSample) :
    ActivatedRateLaw.rate m (m.bath.R * m.bath.T) = rate m.bath m.G m.p := rfl

/-- A nonnegative pressure-dependent barrier bounds the rate by the Eyring prefactor. -/
theorem rate_upper (m : PressureSample) (h : 0 ≤ m.G m.p) :
    rate m.bath m.G m.p ≤ ActivatedRateLaw.prefactor m :=
  rate_le_prefactor_of_barrier_nonneg m h (mul_pos m.bath.R_pos m.bath.T_pos)

end Chemlib.Kinetics.ActivationVolume

end
