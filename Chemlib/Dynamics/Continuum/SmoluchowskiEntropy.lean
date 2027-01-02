/-
Copyright (c) 2027 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.DissipativeChannel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Smoluchowski entropy estimates

## Physical Scope

This module defines relative entropy and Fisher information on an interval and proves their
basic positivity, an integration-by-parts dissipation identity, and a logarithmic Sobolev
estimate. The exponential bound gives decay when the rate satisfies `0 < α`.
-/

@[expose] public section
noncomputable section

namespace Chemlib.Dynamics.Continuum

open MeasureTheory Set
open Chemlib.Foundations
open scoped Interval

/-- Relative entropy of two scalar densities on an interval. -/
def relEntropy (ρ ρ_eq : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, ρ x * Real.log (ρ x / ρ_eq x)

/-- Fisher information associated with a scalar flux force on an interval. -/
def fisherInformation (ρ fluxForce : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, ρ x * (fluxForce x) ^ 2

theorem pointwise_gibbs_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hmul := mul_le_mul_of_nonneg_left hlog hp.le
  have hlogdiv : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
    rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    ring
  have hbound : p * (1 - q / p) ≤ p * (-Real.log (q / p)) := by
    nlinarith [hmul]
  calc
    p - q = p * (1 - q / p) := by field_simp [ne_of_gt hp]
    _ ≤ p * (-Real.log (q / p)) := hbound
    _ = p * Real.log (p / q) := by simp [hlogdiv]

theorem relEntropy_nonneg {ρ ρ_eq : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hρ_cont : ContinuousOn ρ (uIcc a b))
    (hρeq_cont : ContinuousOn ρ_eq (uIcc a b))
    (hρ_pos : ∀ x ∈ uIcc a b, 0 < ρ x)
    (hρeq_pos : ∀ x ∈ uIcc a b, 0 < ρ_eq x)
    (hmass : (∫ x in a..b, ρ x) = ∫ x in a..b, ρ_eq x) :
    0 ≤ relEntropy ρ ρ_eq a b := by
  have hρI : ContinuousOn ρ (Icc a b) := by
    simpa [uIcc_of_le hab] using hρ_cont
  have hρeqI : ContinuousOn ρ_eq (Icc a b) := by
    simpa [uIcc_of_le hab] using hρeq_cont
  have hpI : ∀ x ∈ Icc a b, 0 < ρ x := by
    simpa [uIcc_of_le hab] using hρ_pos
  have hqI : ∀ x ∈ Icc a b, 0 < ρ_eq x := by
    simpa [uIcc_of_le hab] using hρeq_pos
  have hratio : ContinuousOn (fun x => ρ x / ρ_eq x) (Icc a b) :=
    hρI.div hρeqI (fun x hx => ne_of_gt (hqI x hx))
  have hlog : ContinuousOn (fun x => Real.log (ρ x / ρ_eq x)) (Icc a b) :=
    hratio.log (fun x hx => ne_of_gt (div_pos (hpI x hx) (hqI x hx)))
  have hprod : ContinuousOn (fun x => ρ x * Real.log (ρ x / ρ_eq x)) (Icc a b) :=
    hρI.mul hlog
  have hsub : ContinuousOn (fun x => ρ x - ρ_eq x) (Icc a b) :=
    hρI.sub hρeqI
  have hprod_u : ContinuousOn
      (fun x => ρ x * Real.log (ρ x / ρ_eq x)) (uIcc a b) := by
    simpa [uIcc_of_le hab] using hprod
  have hsub_u : ContinuousOn (fun x => ρ x - ρ_eq x) (uIcc a b) := by
    simpa [uIcc_of_le hab] using hsub
  have hρ_u : ContinuousOn ρ (uIcc a b) := by
    simpa [uIcc_of_le hab] using hρI
  have hρeq_u : ContinuousOn ρ_eq (uIcc a b) := by
    simpa [uIcc_of_le hab] using hρeqI
  have hprod_int : IntervalIntegrable
      (fun x => ρ x * Real.log (ρ x / ρ_eq x)) volume a b :=
    hprod_u.intervalIntegrable
  have hsub_int : IntervalIntegrable (fun x => ρ x - ρ_eq x) volume a b :=
    hsub_u.intervalIntegrable
  have hρ_int : IntervalIntegrable ρ volume a b := hρ_u.intervalIntegrable
  have hρeq_int : IntervalIntegrable ρ_eq volume a b := hρeq_u.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hsub_int hprod_int (by
    intro x hx
    exact pointwise_gibbs_bound (hpI x hx) (hqI x hx))
  rw [intervalIntegral.integral_sub hρ_int hρeq_int, hmass] at hmono
  simpa [relEntropy] using hmono

theorem fisherInformation_nonneg {ρ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hρ_nonneg : ∀ x ∈ uIcc a b, 0 ≤ ρ x) :
    0 ≤ fisherInformation ρ g a b := by
  apply intervalIntegral.integral_nonneg hab
  intro x hx
  have hρ : 0 ≤ ρ x := hρ_nonneg x (by simpa [uIcc_of_le hab] using hx)
  exact mul_nonneg hρ (sq_nonneg _)

theorem localEntropyProduction_nonneg {ρ g : ℝ} (hρ : 0 < ρ) :
    0 ≤ (LinearChannel ρ hρ).dissipation g ∧
      (LinearChannel ρ hρ).dissipation g = ρ * g ^ 2 := by
  refine ⟨MonotoneChannel.dissipation_nonneg (LinearChannel ρ hρ) g, ?_⟩
  exact linearChannel_dissipation ρ hρ g

theorem smoluchowski_ibp_dissipation {ρ J J' g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hJ : ∀ x ∈ uIcc a b, HasDerivAt J (J' x) x)
    (hJ'_cont : ContinuousOn J' (uIcc a b))
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (uIcc a b))
    (hJa : J a = 0) (hJb : J b = 0)
    (hflux : ∀ x ∈ uIcc a b, J x = ρ x * g' x) :
    (∫ x in a..b, J' x * (g x + 1)) = -fisherInformation ρ g' a b := by
  have hJ_cont : ContinuousOn J (uIcc a b) := by
    intro x hx
    exact (hJ x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (uIcc a b) := by
    intro x hx
    exact (hg x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y => J y * (g y + 1))
      (J' x * (g x + 1) + J x * g' x) x := by
    intro x hx
    convert (hJ x hx).mul ((hg x hx).add_const 1) using 1
  have hderiv_cont : ContinuousOn
      (fun x => J' x * (g x + 1) + J x * g' x) (uIcc a b) := by
    exact (hJ'_cont.mul (hg_cont.add_const 1)).add (hJ_cont.mul hg'_cont)
  have hderiv_I : ContinuousOn
      (fun x => J' x * (g x + 1) + J x * g' x) (Icc a b) := by
    simpa [uIcc_of_le hab] using hderiv_cont
  have hderiv_u : ContinuousOn
      (fun x => J' x * (g x + 1) + J x * g' x) (uIcc a b) := by
    simpa [uIcc_of_le hab] using hderiv_I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hderiv_u.intervalIntegrable
  have hfirst_cont : ContinuousOn (fun x => J' x * (g x + 1)) (uIcc a b) :=
    hJ'_cont.mul (hg_cont.add_const 1)
  have hsecond_cont : ContinuousOn (fun x => J x * g' x) (uIcc a b) :=
    hJ_cont.mul hg'_cont
  have hfirst_int : IntervalIntegrable (fun x => J' x * (g x + 1)) volume a b :=
    hfirst_cont.intervalIntegrable
  have hsecond_int : IntervalIntegrable (fun x => J x * g' x) volume a b :=
    hsecond_cont.intervalIntegrable
  have hsplit := intervalIntegral.integral_add hfirst_int hsecond_int
  have hcurrent : (∫ x in a..b, J x * g' x) =
      fisherInformation ρ g' a b := by
    apply intervalIntegral.integral_congr
    intro x hx
    change J x * g' x = ρ x * (g' x) ^ 2
    rw [hflux x hx]
    ring
  rw [hsplit, hcurrent] at hftc
  simp [hJa, hJb] at hftc
  linarith

theorem smoluchowski_ibp_dissipation_nonpos {ρ J J' g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hρ_nonneg : ∀ x ∈ uIcc a b, 0 ≤ ρ x)
    (hJ : ∀ x ∈ uIcc a b, HasDerivAt J (J' x) x)
    (hJ'_cont : ContinuousOn J' (uIcc a b))
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (uIcc a b))
    (hJa : J a = 0) (hJb : J b = 0)
    (hflux : ∀ x ∈ uIcc a b, J x = ρ x * g' x) :
    (∫ x in a..b, J' x * (g x + 1)) ≤ 0 := by
  rw [smoluchowski_ibp_dissipation hab hJ hJ'_cont hg hg'_cont hJa hJb hflux]
  exact neg_nonpos.mpr (fisherInformation_nonneg (g := g') hab hρ_nonneg)

theorem logSobolev_exponential_entropy_decay {α : ℝ} {H I : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt H (-I t) t)
    (hlsi : ∀ t ≥ 0, 2 * α * H t ≤ I t) :
    ∀ t ≥ 0, H t ≤ Real.exp (-2 * α * t) * H 0 := by
  let energy : ℝ → ℝ := fun s => Real.exp (2 * α * s) * H s
  have henergy : ∀ s ≥ 0, HasDerivAt energy
      (Real.exp (2 * α * s) * (2 * α * H s - I s)) s := by
    intro s hs
    have hscale : HasDerivAt (fun z : ℝ => 2 * α * z) (2 * α) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * α)
    have he0 := (Real.hasDerivAt_exp (2 * α * s)).comp s hscale
    have he : HasDerivAt (fun z : ℝ => Real.exp (2 * α * z))
        (Real.exp (2 * α * s) * (2 * α)) s := by
      simpa [Function.comp_def] using he0
    have hh := hderiv s hs
    convert he.mul hh using 1
    ring
  have hnonpos : ∀ s ≥ 0, 2 * α * H s - I s ≤ 0 := by
    intro s hs
    linarith [hlsi s hs]
  have hcont : ContinuousOn energy (Ici 0) := by
    intro s hs
    exact (henergy s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ energy (interior (Ici 0)) := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    exact (henergy s hs').differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ s ∈ interior (Ici 0), deriv energy s ≤ 0 := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    rw [(henergy s hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hnonpos s hs')
  have hanti : AntitoneOn energy (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hderiv_nonpos
  intro t ht
  have hle : Real.exp (2 * α * t) * H t ≤ H 0 := by
    have h := hanti (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
    simpa [energy] using h
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * α * t)).le
  calc
    H t = Real.exp (-2 * α * t) * (Real.exp (2 * α * t) * H t) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-2 * α * t) * H 0 := hmul

theorem cosine_density_relEntropy_witness :
    let ρ : ℝ → ℝ := fun x => 1 + (1 / 2 : ℝ) * Real.cos (Real.pi * x)
    let ρ_eq : ℝ → ℝ := fun _ => 1
    (∀ x ∈ uIcc (0 : ℝ) 1, 0 < ρ x) ∧
      (∫ x in (0 : ℝ)..1, ρ x) = ∫ x in (0 : ℝ)..1, ρ_eq x ∧
      0 ≤ relEntropy ρ ρ_eq 0 1 := by
  dsimp
  let ρ : ℝ → ℝ := fun x => 1 + (1 / 2 : ℝ) * Real.cos (Real.pi * x)
  let ρ_eq : ℝ → ℝ := fun _ => 1
  have hpos : ∀ x ∈ uIcc (0 : ℝ) 1, 0 < ρ x := by
    intro x _hx
    have hc := Real.neg_one_le_cos (Real.pi * x)
    dsimp [ρ]
    nlinarith
  have hmass : (∫ x in (0 : ℝ)..1, ρ x) = ∫ x in (0 : ℝ)..1, ρ_eq x := by
    let F : ℝ → ℝ := fun x => x + (1 / (2 * Real.pi)) * Real.sin (Real.pi * x)
    have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (ρ x) x := by
      intro x _hx
      have hsin := ((hasDerivAt_id x).const_mul Real.pi).sin
      have hterm := hsin.const_mul (1 / (2 * Real.pi))
      have hsum := (hasDerivAt_id x).add hterm
      convert hsum using 1
      · funext y
        simp [F]
      · simp [ρ]
        field_simp [Real.pi_ne_zero]
    have hint : IntervalIntegrable ρ volume 0 1 := by
      have hc : ContinuousOn ρ (uIcc (0 : ℝ) 1) := by fun_prop
      exact hc.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    have hρ : (∫ x in (0 : ℝ)..1, ρ x) = F 1 - F 0 := hftc
    rw [hρ]
    simp [F, ρ_eq, Real.sin_pi, Real.sin_zero]
  have hcont : ContinuousOn ρ (uIcc (0 : ℝ) 1) := by fun_prop
  have heq_cont : ContinuousOn ρ_eq (uIcc (0 : ℝ) 1) := by fun_prop
  have heq_pos : ∀ x ∈ uIcc (0 : ℝ) 1, 0 < ρ_eq x := by simp [ρ_eq]
  exact ⟨hpos, hmass, relEntropy_nonneg (by norm_num) hcont heq_cont hpos heq_pos hmass⟩

end Chemlib.Dynamics.Continuum
