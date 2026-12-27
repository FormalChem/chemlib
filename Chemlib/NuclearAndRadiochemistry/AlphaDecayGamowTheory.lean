/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Alpha decay through a Coulomb barrier

## Physical scope

Outside the nuclear radius the potential is `k / r`, with Coulomb coupling `k`
(the electrostatic constant times the fragment charges). We use the leading
one-dimensional WKB probability and a constant product of assault frequency and
preformation probability. The reduced mass is `μ`. In units with `c = 1`, MeV
and fm are consistent when `ℏ` is expressed in MeV fm. The point-radius case is
included by integration of the locally integrable singularity.

## ModelAssumptions

- **Premise structure**: Positive attempt rate, coupling, reduced
  mass, reduced Planck constant, radius and energy, with R < k/E.
- **Physical idealizations**: The barrier is purely Coulombic outside the nucleus.
- **Validity regime**: The forbidden interval has positive length.
- **Failure modes**: At the turning radius the action vanishes and strict suppression ceases.
- **Regime-independent results**: The action integral also admits the point-radius limit.
-/
@[expose] public section
noncomputable section
namespace Chemlib.NuclearAndRadiochemistry.AlphaDecayGamowTheory

open Real Set Filter
open scoped Topology Interval

/-- Radius at which the exterior Coulomb potential equals the emission energy. -/
def turningRadius (k E : ℝ) := k / E

/-- The amount subtracted from the point-radius action, in dimensionless coordinates. -/
def radiusCorrection (x : ℝ) := arcsin (√x) + √x * √(1 - x)

/-- Twice the forbidden-region momentum integral divided by ℏ. -/
def gamowExponent (k μ ℏ R E : ℝ) :=
  2 * √(2 * μ) / ℏ * ∫ r in R..turningRadius k E, √(k / r - E)

/-- Barrier transmission probability in the Gamow approximation. -/
def transmission (k μ ℏ R E : ℝ) := exp (-gamowExponent k μ ℏ R E)

/-- `ν` includes the constant preformation probability. -/
def decayConstant (ν k μ ℏ R E : ℝ) := ν * transmission k μ ℏ R E

/-- Half-life computed from the alpha decay constant. -/
def halfLife (ν k μ ℏ R E : ℝ) := log 2 / decayConstant ν k μ ℏ R E

/-- Coefficient before the dimensionless barrier integral and inverse square-root energy. -/
def actionScale (k μ ℏ : ℝ) := 2 * √(2 * μ) * k / ℏ

private theorem correction_continuous : Continuous radiusCorrection :=
  (continuous_arcsin.comp continuous_sqrt).add
    (continuous_sqrt.mul (continuous_sqrt.comp (continuous_const.sub continuous_id)))

private theorem correction_deriv {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt radiusCorrection (√(1 / x - 1)) x := by
  have hs := Real.sqrt_pos.2 hx
  have ht := Real.sqrt_pos.2 (sub_pos.2 hx')
  have hs2 := Real.sq_sqrt hx.le
  have ht2 := Real.sq_sqrt (sub_nonneg.2 hx'.le)
  have hroot := Real.hasDerivAt_sqrt hx.ne'
  have ha := (Real.hasDerivAt_arcsin (by linarith : √x ≠ -1)
    (by intro he; rw [he] at hs2; linarith : √x ≠ 1)).comp x hroot
  have hb := ((hasDerivAt_id x).const_sub 1).sqrt (sub_pos.2 hx').ne'
  have hratio : √(1 / x - 1) = √(1 - x) / √x := by
    rw [← Real.sqrt_div (sub_nonneg.2 hx'.le)]
    congr 1
    field_simp
  convert ha.add (hroot.mul hb) using 1
  · rfl
  rw [hratio, hs2]
  simp only [id_eq]
  field_simp [ht.ne']
  linarith

/-- Exact barrier integral, including the integrable singular endpoint R = 0. -/
theorem coulomb_barrier_integral {R c : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hRc : R ≤ c) :
    (∫ r in R..c, √(c / r - 1)) =
      c * (π / 2 - arcsin (√(R / c)) - √((R / c) * (1 - R / c))) := by
  let f (x : ℝ) := √(1 / x - 1)
  have h0 := div_nonneg hR hc.le
  have h1 : R / c ≤ 1 := (div_le_one hc).2 hRc
  have hd (x : ℝ) (hx : x ∈ Ioo (R / c) 1) :
      HasDerivAt radiusCorrection (f x) x := correction_deriv (h0.trans_lt hx.1) hx.2
  have hi : IntervalIntegrable f MeasureTheory.volume (R / c) 1 :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg correction_continuous.continuousOn
      (by simpa only [min_eq_left h1, max_eq_right h1] using hd) (fun _ _ => Real.sqrt_nonneg _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1
    correction_continuous.continuousOn hd hi
  have hscale := intervalIntegral.integral_comp_div (a := R) (b := c) f hc.ne'
  simp only [div_self hc.ne', smul_eq_mul, hFTC] at hscale
  simp only [f, one_div, inv_div] at hscale
  rw [hscale, Real.sqrt_mul h0]
  simp only [radiusCorrection, Real.sqrt_one, Real.arcsin_one, sub_self, Real.sqrt_zero,
    mul_zero, add_zero]
  ring

private theorem integral_closed {R c : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (hRc : R ≤ c) :
    (∫ r in R..c, √(c / r - 1)) = c * (π / 2 - radiusCorrection (R / c)) := by
  rw [coulomb_barrier_integral hc hR hRc, Real.sqrt_mul (div_nonneg hR hc.le)]
  unfold radiusCorrection
  ring

/-- The Coulomb potential at the outer turning radius equals the emission energy. -/
theorem turningRadius_potential {k E : ℝ} (hk : 0 < k) (hE : 0 < E) :
    k / turningRadius k E = E := by
  unfold turningRadius
  field_simp

/-- Factor out the energy in the physical WKB momentum integral. -/
theorem gamowExponent_closed {k E R : ℝ} (μ ℏ : ℝ) (hk : 0 < k)
    (_hm : 0 < μ) (hh : 0 < ℏ) (hE : 0 < E)
    (hR : 0 ≤ R) (hRc : R ≤ turningRadius k E) :
    gamowExponent k μ ℏ R E = actionScale k μ ℏ / √E *
      (π / 2 - radiusCorrection (R / turningRadius k E)) := by
  have hfun : (fun r : ℝ => √(k / r - E)) =
      fun r => √E * √(turningRadius k E / r - 1) := by
    funext r
    rw [← Real.sqrt_mul hE.le]
    congr 1
    unfold turningRadius
    simp only [div_eq_mul_inv]
    calc k * r⁻¹ - E = (E * E⁻¹) * k * r⁻¹ - E := by rw [mul_inv_cancel₀ hE.ne', one_mul]
      _ = _ := by ring
  rw [gamowExponent, hfun, intervalIntegral.integral_const_mul,
    integral_closed (c := turningRadius k E) (div_pos hk hE) hR hRc]
  have hs := Real.sqrt_pos.2 hE
  generalize π / 2 - radiusCorrection (R / turningRadius k E) = B
  unfold actionScale turningRadius
  field_simp [hs.ne', hh.ne']
  ring_nf
  rw [Real.sq_sqrt hE.le]
  ring

/-- Evaluating the barrier integral gives the finite-radius transmission formula. -/
theorem transmission_closed {k E R : ℝ} (μ ℏ : ℝ) (hk : 0 < k)
    (hm : 0 < μ) (hh : 0 < ℏ) (hE : 0 < E)
    (hR : 0 ≤ R) (hRc : R ≤ turningRadius k E) :
    transmission k μ ℏ R E = exp (-(actionScale k μ ℏ / √E *
      (π / 2 - radiusCorrection (R / turningRadius k E)))) := by
  rw [transmission, gamowExponent_closed μ ℏ hk hm hh hE hR hRc]

/-- For the point nucleus the exponent is 2πk/(ℏv), with v = √(2E/μ). -/
theorem gamowExponent_point_velocity {k μ ℏ E : ℝ} (hk : 0 < k) (hm : 0 < μ)
    (hh : 0 < ℏ) (hE : 0 < E) :
    gamowExponent k μ ℏ 0 E = 2 * π * k / (ℏ * √(2 * E / μ)) := by
  rw [gamowExponent_closed μ ℏ hk hm hh hE le_rfl (div_pos hk hE).le]
  simp [radiusCorrection, actionScale, Real.sqrt_div (by positivity : 0 ≤ 2 * E),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem correction_strictMono : StrictMonoOn radiusCorrection (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) correction_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(correction_deriv hx.1 hx.2).deriv]
  exact Real.sqrt_pos.2 (sub_pos.2 ((one_lt_div hx.1).2 hx.2))

/-- A nonempty forbidden region gives transmission strictly between zero and one. -/
theorem transmission_between_zero_and_one {k μ ℏ R E : ℝ} (hk : 0 < k) (hm : 0 < μ)
    (hh : 0 < ℏ) (hE : 0 < E) (hR : 0 ≤ R) (hRc : R < turningRadius k E) :
    0 < transmission k μ ℏ R E ∧ transmission k μ ℏ R E < 1 := by
  have hc : 0 < turningRadius k E := div_pos hk hE
  have hx := (div_lt_one hc).2 hRc
  have hshape := correction_strictMono ⟨div_nonneg hR hc.le, hx.le⟩ (right_mem_Icc.2 zero_le_one) hx
  simp only [radiusCorrection, sqrt_one, arcsin_one, sub_self, sqrt_zero, mul_zero,
    add_zero] at hshape
  rw [transmission_closed μ ℏ hk hm hh hE hR hRc.le]
  refine ⟨exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ?_ ?_))⟩
  · unfold actionScale
    positivity
  · exact sub_pos.2 hshape

/-- Half the initial population survives one half-life. -/
theorem survival_at_halfLife {ν : ℝ} (k μ ℏ R E : ℝ) (hν : 0 < ν)
    (_hk : 0 < k) (_hm : 0 < μ) (_hh : 0 < ℏ) (_hE : 0 < E)
    (_hR : 0 ≤ R) (_hRc : R ≤ turningRadius k E) :
    exp (-(decayConstant ν k μ ℏ R E * halfLife ν k μ ℏ R E)) = 1 / 2 := by
  have hl : 0 < decayConstant ν k μ ℏ R E := mul_pos hν (exp_pos _)
  have ht : decayConstant ν k μ ℏ R E * halfLife ν k μ ℏ R E = log 2 := by
    unfold halfLife
    field_simp
  rw [ht, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private theorem log_halfLife_action {ν : ℝ} (k μ ℏ R E : ℝ) (hν : 0 < ν) :
    log (halfLife ν k μ ℏ R E) = log (log 2 / ν) + gamowExponent k μ ℏ R E := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [halfLife, decayConstant, transmission, Real.log_div hl.ne' (mul_pos hν (exp_pos _)).ne',
    Real.log_mul hν.ne' (exp_pos _).ne', Real.log_exp, Real.log_div hl.ne' hν.ne']
  ring

/-- The finite-radius logarithmic half-life includes the barrier correction. -/
theorem geigerNuttall_finiteRadius {ν k R E : ℝ} (μ ℏ : ℝ) (hν : 0 < ν) (hk : 0 < k)
    (hm : 0 < μ) (hh : 0 < ℏ) (hE : 0 < E) (hR : 0 ≤ R) (hRc : R ≤ turningRadius k E) :
    log (halfLife ν k μ ℏ R E) = log (log 2 / ν) +
      actionScale k μ ℏ / √E * (π / 2 - radiusCorrection (R / turningRadius k E)) := by
  rw [log_halfLife_action _ _ _ _ _ hν, gamowExponent_closed μ ℏ hk hm hh hE hR hRc]

/-- The point-radius logarithmic half-life is affine in inverse square-root energy. -/
theorem geigerNuttall_point {ν k E : ℝ} (μ ℏ : ℝ) (hν : 0 < ν) (hk : 0 < k)
    (hm : 0 < μ) (hh : 0 < ℏ) (hE : 0 < E) :
    log (halfLife ν k μ ℏ 0 E) = log (log 2 / ν) + (π / 2 * actionScale k μ ℏ) * (1 / √E) := by
  rw [geigerNuttall_finiteRadius μ ℏ hν hk hm hh hE le_rfl (div_pos hk hE).le]
  simp [radiusCorrection]
  ring

/-- The finite-radius law approaches the point-radius law as the radius vanishes. -/
theorem geigerNuttall_radius_limit {ν k E : ℝ} (μ ℏ : ℝ) (hν : 0 < ν) (hk : 0 < k)
    (hm : 0 < μ) (hh : 0 < ℏ) (hE : 0 < E) :
    Tendsto (fun R => log (halfLife ν k μ ℏ R E)) (𝓝[>] 0)
      (𝓝 (log (log 2 / ν) + (π / 2 * actionScale k μ ℏ) * (1 / √E))) := by
  have hc : 0 < turningRadius k E := div_pos hk hE
  let f (R : ℝ) := log (log 2 / ν) + actionScale k μ ℏ / √E *
    (π / 2 - radiusCorrection (R / turningRadius k E))
  have hcont : Continuous f := continuous_const.add (continuous_const.mul
    (continuous_const.sub (correction_continuous.comp (continuous_id.div_const _))))
  have hlim := hcont.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
  have heq : (fun R => log (halfLife ν k μ ℏ R E)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)] with R hR hRc
    exact geigerNuttall_finiteRadius μ ℏ hν hk hm hh hE (le_of_lt hR) (le_of_lt hRc)
  have hz : f 0 = log (log 2 / ν) + (π / 2 * actionScale k μ ℏ) * (1 / √E) := by
    simp [f, radiusCorrection]
    ring
  rw [← hz]
  exact hlim.tendsto.congr' heq.symm

/-- A positive nuclear radius shortens the half-life relative to the point model. -/
theorem finiteRadius_shortens_halfLife {ν k μ ℏ R E : ℝ}
    (hν : 0 < ν) (hk : 0 < k) (hm : 0 < μ) (hh : 0 < ℏ)
    (hR : 0 < R) (hE : 0 < E) (hc : R < turningRadius k E) :
    halfLife ν k μ ℏ R E < halfLife ν k μ ℏ 0 E := by
  have hp (r : ℝ) : 0 < halfLife ν k μ ℏ r E :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos hν (exp_pos _))
  apply (Real.log_lt_log_iff (hp R) (hp 0)).mp
  rw [geigerNuttall_finiteRadius μ ℏ hν hk hm hh
      hE hR.le hc.le,
    geigerNuttall_finiteRadius μ ℏ hν hk hm hh
      hE le_rfl (div_pos hk hE).le]
  have hx := div_pos hR (div_pos hk hE)
  have hscale : 0 < actionScale k μ ℏ / √E := by
    unfold actionScale
    exact div_pos (div_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2
      (mul_pos (by norm_num) hm))) hk) hh)
        (Real.sqrt_pos.2 hE)
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ hscale
  simp only [zero_div, radiusCorrection, Real.sqrt_zero, Real.arcsin_zero, zero_mul,
    add_zero, sub_zero]
  exact sub_lt_self _ (add_pos_of_pos_of_nonneg (Real.arcsin_pos.2 (Real.sqrt_pos.2 hx))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- At a fixed positive radius even allowing the fitted intercept and slope to vary cannot
make the law exactly affine throughout the open energy interval below the barrier. -/
theorem finiteRadius_nonaffine :
    ¬ ∃ a b : ℝ, ∀ E ∈ Ioo (0 : ℝ) 1,
      log (halfLife (log 2) 1 (1 / 2) 2 1 E) = a / √E + b := by
  rintro ⟨a, b, hab⟩
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have eqn (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      radiusCorrection (t ^ 2) = π / 2 - a - b * t := by
    have he : 0 < t ^ 2 := pow_pos ht.1 _
    have he' : t ^ 2 < 1 := by nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]
    have heq := hab (t ^ 2) ⟨he, he'⟩
    rw [geigerNuttall_finiteRadius (1 / 2) 2 hl (by norm_num) (by norm_num) (by norm_num)
      he (by norm_num)
      (by exact (le_div_iff₀ he).2 (by linarith))] at heq
    norm_num [actionScale, turningRadius, Real.sqrt_sq ht.1.le, hl.ne'] at heq
    field_simp [ht.1.ne'] at heq
    linarith
  have slope (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 2 * √(1 - t ^ 2) = -b := by
    have he := pow_pos ht.1 2
    have he' : t ^ 2 < 1 := by nlinarith [mul_pos ht.1 (sub_pos.2 ht.2)]
    have hd := (correction_deriv he he').comp t (h := fun x => x ^ 2) (hasDerivAt_pow 2 t)
    have hd' := (((hasDerivAt_id t).const_mul b).const_sub (π / 2 - a))
    have hsame : (fun z => radiusCorrection (z ^ 2)) =ᶠ[𝓝 t] (fun z => π / 2 - a - b * z) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz using eqn z hz
    have hd'' : HasDerivAt (fun z => radiusCorrection (z ^ 2)) (-b) t := by
      simpa using hd'.congr_of_eventuallyEq hsame
    have h := hd.unique hd''
    have hroot : √(1 / t ^ 2 - 1) = √(1 - t ^ 2) / t := by
      calc √(1 / t ^ 2 - 1) = √((1 - t ^ 2) / t ^ 2) := by
             congr 1
             field_simp [ht.1.ne']
           _ = _ := by rw [Real.sqrt_div (sub_nonneg.2 he'.le), Real.sqrt_sq ht.1.le]
    rw [hroot] at h
    norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
    calc 2 * √(1 - t ^ 2) = √(1 - t ^ 2) / t * (2 * t) := by field_simp [ht.1.ne']
         _ = -b := h
  have h₁ := slope (1 / 2) (by constructor <;> norm_num)
  have h₂ := slope (1 / 3) (by constructor <;> norm_num)
  have hlt : √(1 - (1 / 2 : ℝ) ^ 2) < √(1 - (1 / 3 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- An exponent difference of n log 10 is exactly the threshold for n decades. -/
theorem halfLife_decades_iff {ν : ℝ} (k μ ℏ R E₁ E₂ : ℝ) (n : ℕ) (hν : 0 < ν)
    (_hk : 0 < k) (_hm : 0 < μ) (_hh : 0 < ℏ) (_hR : 0 ≤ R)
    (_hE₁ : 0 < E₁) (_hE₂ : 0 < E₂)
    (_h₁ : R ≤ turningRadius k E₁) (_h₂ : R ≤ turningRadius k E₂) :
    (10 : ℝ) ^ n ≤ halfLife ν k μ ℏ R E₁ / halfLife ν k μ ℏ R E₂ ↔
      n * log 10 ≤ gamowExponent k μ ℏ R E₁ - gamowExponent k μ ℏ R E₂ := by
  have hp (e : ℝ) : 0 < halfLife ν k μ ℏ R e :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos hν (exp_pos _))
  rw [← Real.log_le_log_iff (pow_pos (by norm_num) n) (div_pos (hp _) (hp _)),
    Real.log_pow, Real.log_div (hp _).ne' (hp _).ne', log_halfLife_action _ _ _ _ _ hν,
    log_halfLife_action _ _ _ _ _ hν, add_sub_add_left_eq_sub]

/-- A 3 MeV energy increase (1 to 4 MeV) at fixed finite radius shortens the
predicted half-life by at least twenty decades. The example uses MeV and fm. -/
theorem three_MeV_twenty_decades {ν : ℝ} (hν : 0 < ν) :
    (10 : ℝ) ^ 20 ≤ halfLife ν 256 3698 197 10 1 / halfLife ν 256 3698 197 10 4 := by
  have hk : (0 : ℝ) < 256 := by norm_num
  have hm : (0 : ℝ) < 3698 := by norm_num
  have hh : (0 : ℝ) < 197 := by norm_num
  have hR : (0 : ℝ) ≤ 10 := by norm_num
  have h₁ : 10 ≤ turningRadius 256 1 := by norm_num [turningRadius]
  have h₂ : 10 ≤ turningRadius 256 4 := by norm_num [turningRadius]
  apply (halfLife_decades_iff _ _ _ _ _ _ _ hν hk hm hh hR one_pos (by norm_num) h₁ h₂).2
  rw [gamowExponent_closed _ _ hk hm hh one_pos hR h₁,
    gamowExponent_closed _ _ hk hm hh (by norm_num) hR h₂]
  have h₁ := correction_strictMono.monotoneOn (a := (10 : ℝ) / 256) (b := 10 / 64)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have h₂ := correction_strictMono.monotoneOn (a := (10 : ℝ) / 64) (b := 1 / 4)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have ha : arcsin (1 / 2) = π / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six (by constructor <;> linarith [Real.pi_pos])
  have ht := Real.sq_sqrt (by norm_num : 0 ≤ (3 / 4 : ℝ))
  have hu : √(3 / 4 : ℝ) ≤ 9 / 10 := by nlinarith [Real.sqrt_nonneg (3 / 4)]
  have hc : radiusCorrection (1 / 4) ≤ π / 6 + 9 / 20 := by
    rw [radiusCorrection, show √(1 / 4 : ℝ) = 1 / 2 by norm_num, ha,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    linarith
  have hl : log 10 < 3 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) < 2 ^ 4)
    rw [Real.log_pow] at h
    have h₂log := Real.log_two_lt_d9
    norm_num at h h₂log
    linarith
  norm_num [actionScale, turningRadius] at h₁ h₂ ⊢
  linarith [Real.pi_gt_three]

/-- Both emission energies lie below the barrier for one common set of parameters. -/
theorem model_exists : ∃ ν k μ ℏ R : ℝ,
    0 < ν ∧ 0 < k ∧ 0 < μ ∧ 0 < ℏ ∧ 0 < R ∧
    R < turningRadius k 1 ∧ R < turningRadius k 4 ∧
      (10 : ℝ) ^ 20 ≤ halfLife ν k μ ℏ R 1 / halfLife ν k μ ℏ R 4 := by
  refine ⟨1, 256, 3698, 197, 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    three_MeV_twenty_decades (by norm_num)⟩ <;> norm_num [turningRadius]

/-- Sub-barrier decay is slower than the attempt rate and obeys the corrected half-life law. -/
theorem modelAssumptions_bridge {ν k μ ℏ R E : ℝ}
    (hν : 0 < ν) (hk : 0 < k) (hm : 0 < μ) (hh : 0 < ℏ)
    (hR : 0 < R) (hE : 0 < E) (hc : R < turningRadius k E) :
    0 < decayConstant ν k μ ℏ R E ∧ decayConstant ν k μ ℏ R E < ν ∧
      log (halfLife ν k μ ℏ R E) = log (log 2 / ν) +
        actionScale k μ ℏ / √E * (π / 2 - radiusCorrection (R / turningRadius k E)) := by
  obtain ⟨hp, hlt⟩ := transmission_between_zero_and_one hk hm hh
    hE hR.le hc
  exact ⟨mul_pos hν hp, mul_lt_of_lt_one_right hν hlt,
    geigerNuttall_finiteRadius _ _ hν hk hm hh
      hE hR.le hc.le⟩

/-- With reduced Planck constant h/(2π), sub-barrier transmission lies in (0, 1). -/
theorem transmission_bounds_of_planckConstant (p : Chemlib.Foundations.Premises.PlanckConstant)
    {k μ R E : ℝ} (hk : 0 < k) (hm : 0 < μ) (hE : 0 < E)
    (hR : 0 ≤ R) (hRc : R < turningRadius k E) :
    0 < transmission k μ (p.h / (2 * π)) R E ∧ transmission k μ (p.h / (2 * π)) R E < 1 :=
  transmission_between_zero_and_one hk hm (div_pos p.h_pos (by positivity)) hE hR hRc

/-- The finite-radius correction vanishes in the point limit. -/
@[chemlib_simp]
theorem radiusCorrection_zero : radiusCorrection 0 = 0 := by
  simp [radiusCorrection]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Classical turning point for a Coulomb coefficient and alpha energy. -/
def outerRadius (k : Quantity (Energy + base .length)) (e : Quantity Energy) :
    Quantity (base .length) :=
  Quantity.cast (by dim_eq) (k / e)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem outerRadius_value
    (k : Quantity (Energy + base .length)) (e : Quantity Energy) :
    (outerRadius k e).value = turningRadius k.value e.value := by
  unfold outerRadius turningRadius
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_outerRadius (u : UnitScale)
    (k : Quantity (Energy + base .length)) (e : Quantity Energy) :
    toUnits u (outerRadius k e) =
      toUnits u k / toUnits u e := by
  rw [outerRadius, toUnits_cast, toUnits_div]

open Chemlib.Foundations

/-- A count-rate detector preserves the Gamow transmission factor. -/
theorem detected_decay {M : Type*} [LinearTransportLaw M] (m : M) (ν k μ ℏ R E : ℝ) :
    LinearTransportLaw.J m (decayConstant ν k μ ℏ R E) =
      transmission k μ ℏ R E * LinearTransportLaw.J m ν := by
  rw [decayConstant, mul_comm ν, LinearTransportLaw.flux_smul]

end Chemlib.NuclearAndRadiochemistry.AlphaDecayGamowTheory
