/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportInterface
public import Chemlib.Foundations.Premises
public import Chemlib.EnvironmentalAndGeochemistry.DarcyFlow
public import Chemlib.ChemicalEngineering.FickDiffusion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Retardation of contaminants in advective-dispersive transport

Linear equilibrium sorption stores solute in both the pore water and the solid phase.
Only aqueous solute contributes to the advective and dispersive flux. The model has
constant coefficients and uses the whole real line with an initial concentration jump.
Arrival means arrival of the midpoint of this front at a positive distance.

## Physical scope

- **Dimensions and positivity**: Porosity `θ` (dimensionless) and dispersion `D` (m²/s)
  are positive. Dry bulk density `ρ` (kg/m³) and distribution coefficient `K` (m³/kg)
  are nonnegative. Discharge `q` and pore velocity `v` (m/s) are positive.
  The step has positive amplitude `C₀` and positive retardation `R`. Stations lie downstream
  at positive `x` or `L`, with the initial trace also covering the upstream side of the jump.
- **Model choices**: Instantaneous linear equilibrium gives `S x t = K * C x t`. The mass
  balance counts aqueous and sorbed solute, with only the aqueous phase carrying flux.
- **Validity window**: The medium is saturated and homogeneous with constant coefficients.
  For positive time, `C` has one time derivative and two spatial derivatives. The step
  solution uses the whole line and specifies the initial jump separately at time zero.
- **Failure modes**: At zero porosity the mass balance cannot be divided by `θ`. At zero
  dispersion the similarity width vanishes. Rate-limited sorption and biodegradation
  would require different storage or source terms.
- **Flux**: The flux uses `DarcyFlow.seepageVelocity` and `FickDiffusion.slabFlux`.

Reference: C. W. Fetter, *Contaminant Hydrogeology*, 2nd ed., Prentice Hall, 1999, Ch. 5.
-/

@[expose] public section

namespace Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport

open Chemlib.EnvironmentalAndGeochemistry.DarcyFlow (seepageVelocity)
open Chemlib.ChemicalEngineering.FickDiffusion
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Total equilibrium storage per unit aqueous storage. -/
def retardation (θ ρ K : ℝ) : ℝ := 1 + ρ / θ * K

/-- Retardation is at least one for positive porosity and nonnegative sorption parameters. -/
theorem one_le_retardation {θ ρ K : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    1 ≤ retardation θ ρ K :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hρ hθ.le) hK)

/-- For the local gradient of the transient profile, the tangent affine profile on a
unit slab has drop minus that gradient. Its Fick flux supplies the dispersive flux. -/
def aqueousFlux (θ q D : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  θ * (seepageVelocity q θ * c x + slabFlux D 1 (-deriv c x))

/-- The negative divergence of aqueous flux gives the dispersion and advection terms. -/
theorem neg_flux_deriv {θ q D x g h : ℝ} {c : ℝ → ℝ} (hD : 0 < D)
    (_hθ : 0 < θ) (_hq : 0 < q) (_hx : 0 < x)
    (hc : HasDerivAt c g x) (hg : HasDerivAt (deriv c) h x) :
    -deriv (aqueousFlux θ q D c) x = θ * D * h - θ * seepageVelocity q θ * g := by
  have hflux (y : ℝ) : slabFlux D 1 (-deriv c y) = -D * deriv c y := by
    have hs := steadyFlux_eq
      (affineSolution (a := -deriv c y) (b := 0) hD (by norm_num : (0 : ℝ) < 1))
      (x := 0) (by simp)
    simpa using hs
  rw [show aqueousFlux θ q D c = fun y => θ * (seepageVelocity q θ * c y + -D * deriv c y)
    from funext fun y => by rw [aqueousFlux, hflux]]
  have hd : HasDerivAt (fun y => θ * (seepageVelocity q θ * c y + -D * deriv c y))
      (θ * (seepageVelocity q θ * g + -D * h)) x :=
    ((hc.const_mul (seepageVelocity q θ)).add (hg.const_mul (-D))).const_mul θ
  rw [hd.deriv]
  ring

/-- Differentiate the equilibrium isotherm in time and divide the saturated mass
balance by porosity. Concentration fields take position first and time second. -/
theorem retardedADE_of_massBalance {θ ρ K q D x t ct : ℝ} {C S : ℝ → ℝ → ℝ}
    (hθ : 0 < θ) (_hρ : 0 ≤ ρ) (_hK : 0 ≤ K) (_hq : 0 < q)
    (_hD : 0 < D) (_hx : 0 < x) (_ht : 0 < t) (hc : HasDerivAt (C x) ct t)
    (hs : ∀ s, S x s = K * C x s)
    (hbalance : θ * deriv (C x) t + ρ * deriv (S x) t =
      θ * D * deriv (deriv (fun y => C y t)) x -
        θ * seepageVelocity q θ * deriv (fun y => C y t) x) :
    retardation θ ρ K * ct = D * deriv (deriv (fun y => C y t)) x -
      seepageVelocity q θ * deriv (fun y => C y t) x := by
  rw [show S x = fun s => K * C x s from funext hs, (hc.const_mul K).deriv, hc.deriv] at hbalance
  unfold retardation
  field_simp [hθ.ne']
  linear_combination hbalance

/-- Speed of the advected front for pore-water velocity v. -/
def frontVelocity (v R : ℝ) : ℝ := v / R

/-- Travel time to distance L at the front speed. -/
def arrivalTime (L v θ ρ K : ℝ) : ℝ := L / frontVelocity v (retardation θ ρ K)

/-- The retarded front moves forward but no faster than the pore-water velocity. -/
theorem frontVelocity_bounds {v θ ρ K : ℝ} (hv : 0 < v) (hθ : 0 < θ)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    0 < frontVelocity v (retardation θ ρ K) ∧ frontVelocity v (retardation θ ρ K) ≤ v := by
  have hR := one_le_retardation hθ hρ hK
  exact ⟨div_pos hv (lt_of_lt_of_le zero_lt_one hR), div_le_self hv.le hR⟩

/-- Arrival time equals the advective travel time multiplied by the retardation factor. -/
theorem arrivalTime_eq {L v θ ρ K : ℝ} (_hL : 0 < L) (_hv : 0 < v) (_hθ : 0 < θ)
    (_hρ : 0 ≤ ρ) (_hK : 0 ≤ K) :
    arrivalTime L v θ ρ K = L / v * retardation θ ρ K := by
  simp [arrivalTime, frontVelocity, div_div_eq_mul_div]
  ring

/-- Arrival time increases strictly with the distribution coefficient. -/
theorem arrivalTime_strictMono_distribution {L v θ ρ : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hθ : 0 < θ) (hρ : 0 < ρ) :
    StrictMonoOn (arrivalTime L v θ ρ) (Ici 0) := by
  intro a ha b hb hab
  rw [arrivalTime_eq hL hv hθ hρ.le ha, arrivalTime_eq hL hv hθ hρ.le hb]
  unfold retardation
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left hab (div_pos hρ hθ)) 1) (div_pos hL hv)

/-- Arrival time increases strictly with the dry bulk density. -/
theorem arrivalTime_strictMono_density {L v θ K : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hθ : 0 < θ) (hK : 0 < K) :
    StrictMonoOn (fun ρ => arrivalTime L v θ ρ K) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [arrivalTime_eq hL hv hθ ha hK.le, arrivalTime_eq hL hv hθ hb hK.le]
  unfold retardation
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hab hθ) hK) 1) (div_pos hL hv)

/-- Partial dependence on porosity at fixed pore-water velocity, with positive sorption. -/
theorem arrivalTime_strictAntiOn_porosity {L v ρ K : ℝ} (hL : 0 < L) (hv : 0 < v)
    (hρ : 0 < ρ) (hK : 0 < K) :
    StrictAntiOn (fun θ => arrivalTime L v θ ρ K) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [arrivalTime_eq hL hv ha hρ.le hK.le, arrivalTime_eq hL hv hb hρ.le hK.le]
  unfold retardation
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hρ ha hab) hK) 1) (div_pos hL hv)

/-- With fixed Darcy discharge the pore-water velocity itself varies with porosity. -/
theorem arrivalTime_fixed_discharge {θ L q ρ K : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hq : 0 < q) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    arrivalTime L (seepageVelocity q θ) θ ρ K = L / q * (θ + ρ * K) := by
  rw [seepageVelocity, arrivalTime_eq hL (div_pos hq hθ) hθ hρ hK, retardation,
    div_div_eq_mul_div]
  field_simp [hθ.ne']

private def gaussian (s : ℝ) : ℝ := exp (-(s ^ 2))

private theorem gaussian_integrable : Integrable gaussian := by
  unfold gaussian
  simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one

private theorem gaussian_continuous : Continuous gaussian := by unfold gaussian; fun_prop

/-- Complementary error function, normalized using the whole-line Gaussian integral. -/
@[no_expose] def erfc (u : ℝ) : ℝ := (2 / √π) * ∫ s in Ioi u, gaussian s

/-- The complementary error function equals one at zero. -/
theorem erfc_zero : erfc 0 = 1 := by
  have hi : ∫ s in Ioi (0 : ℝ), gaussian s = √π / 2 := by
    simpa [gaussian] using integral_gaussian_Ioi 1
  rw [erfc, hi]
  field_simp [(Real.sqrt_pos.2 pi_pos).ne']

/-- The derivative of the complementary error function is the negative normalized
Gaussian kernel. -/
theorem erfc_hasDerivAt (u : ℝ) :
    HasDerivAt erfc (-(2 / √π) * exp (-(u ^ 2))) u := by
  have heq : erfc = fun y => (2 / √π) *
      ((∫ s in Ioi 0, gaussian s) - ∫ s in (0 : ℝ)..y, gaussian s) := by
    funext y
    unfold erfc
    congr 1
    linarith only [intervalIntegral.integral_interval_add_Ioi
      (a := 0) (b := y) gaussian_integrable.integrableOn gaussian_integrable.integrableOn]
  have hi := intervalIntegral.integral_hasDerivAt_right
    (gaussian_continuous.intervalIntegrable 0 u)
    gaussian_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    gaussian_continuous.continuousAt
  rw [heq]
  convert (hi.const_sub (∫ s in Ioi 0, gaussian s)).const_mul (2 / √π) using 1
  simp [gaussian]

/-- The complementary error function vanishes at positive infinity. -/
theorem erfc_tendsto_atTop : Tendsto erfc atTop (𝓝 0) := by
  unfold erfc
  simpa using (tendsto_integral_Ioi_zero (f := gaussian) (μ := volume)
    (tendsto_id (α := ℝ) (x := atTop))).const_mul (2 / √π)

/-- The complementary error function approaches two at negative infinity. -/
theorem erfc_tendsto_atBot : Tendsto erfc atBot (𝓝 2) := by
  have hi : ∫ s, gaussian s = √π := by simpa [gaussian] using integral_gaussian 1
  have hmass (u : ℝ) : (∫ s in Iic u, gaussian s) + (∫ s in Ioi u, gaussian s) = √π :=
    (intervalIntegral.integral_Iic_add_Ioi gaussian_integrable.integrableOn
      gaussian_integrable.integrableOn).trans hi
  have h := ((tendsto_integral_Iic_zero (f := gaussian) (μ := volume)
    (tendsto_id (α := ℝ) (x := atBot))).const_sub (√π)).const_mul (2 / √π)
  have hnorm : (2 / √π) * (√π - 0) = 2 := by
    rw [sub_zero]
    field_simp [(Real.sqrt_pos.2 pi_pos).ne']
  rw [hnorm] at h
  apply h.congr
  intro u
  change 2 / √π * (√π - ∫ s in Iic u, gaussian s) = 2 / √π * ∫ s in Ioi u, gaussian s
  rw [← hmass u]
  ring

/-- Initial concentration jump, with the midpoint convention at the discontinuity. -/
def stepDatum (C₀ x : ℝ) : ℝ := if x < 0 then C₀ else if x = 0 then C₀ / 2 else 0

private def width (b t : ℝ) : ℝ := 2 * √(b * t)

private def profile (C₀ a b x t : ℝ) : ℝ :=
  C₀ / 2 * erfc ((x - a * t) / width b t)

/-- Whole-line solution with speed v/R and dispersion D/R. Time zero is specified
separately because the similarity coordinate is singular there. -/
@[no_expose] def stepSolution (C₀ v D R x t : ℝ) : ℝ :=
  if t = 0 then stepDatum C₀ x else profile C₀ (frontVelocity v R) (D / R) x t

/-- At time zero the step solution is the prescribed initial step datum. -/
theorem stepSolution_at_zero (C₀ v D R x : ℝ) (_hC : 0 < C₀) (_hv : 0 < v)
    (_hD : 0 < D) (_hR : 0 < R) (_hx : 0 < x) :
    stepSolution C₀ v D R x 0 = stepDatum C₀ x := by simp [stepSolution]

/-- At positive time the step solution is the error-function similarity profile. -/
theorem stepSolution_of_pos {C₀ v D R x t : ℝ} (_hC : 0 < C₀) (_hv : 0 < v)
    (_hD : 0 < D) (_hR : 0 < R) (_hx : 0 < x) (ht : 0 < t) :
    stepSolution C₀ v D R x t =
      C₀ / 2 * erfc ((x - v * t / R) / (2 * √(D * t / R))) := by
  simp only [stepSolution, ite_eq_right ht.ne', profile, width, frontVelocity]
  ring_nf

private theorem width_hasDerivAt {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (width b) (2 * (b / width b t)) t := by
  have h : HasDerivAt (fun s => b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
  exact (h.sqrt (mul_pos hb ht).ne').const_mul 2

/-- Chain rules for the similarity profile. The width satisfies w' = 2b/w,
which cancels the Gaussian-gradient term against the dispersion term. -/
private theorem profile_ade (C₀ a x : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    deriv (profile C₀ a b x) t = b * deriv (deriv (fun y => profile C₀ a b y t)) x -
      a * deriv (fun y => profile C₀ a b y t) x := by
  let w := width b t
  let u := fun y => (y - a * t) / w
  let p := -(2 / √π)
  let A := C₀ / 2
  have hw : w ≠ 0 := by dsimp [w, width]; positivity
  have hu (y : ℝ) : HasDerivAt u (1 / w) y :=
    ((hasDerivAt_id y).sub_const (a * t)).div_const w
  have hx (y : ℝ) : HasDerivAt (fun z => profile C₀ a b z t)
      (A * ((p * exp (-(u y ^ 2))) * (1 / w))) y :=
    ((erfc_hasDerivAt (u y)).comp y (hu y)).const_mul A
  have hxx : HasDerivAt (fun y => A * ((p * exp (-(u y ^ 2))) * (1 / w)))
      (A * ((p * (exp (-(u x ^ 2)) * (-(2 * u x * (1 / w))))) * (1 / w))) x := by
    have hsq : HasDerivAt (fun y => -(u y ^ 2)) (-(2 * u x * (1 / w))) x := by
      exact ((hu x).pow 2).neg.congr_deriv (by simp)
    exact (((hsq.exp.const_mul p).mul_const (1 / w)).const_mul A)
  have hnum : HasDerivAt (fun s => x - a * s) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub x
  have hut : HasDerivAt (fun s => (x - a * s) / width b s)
      ((-a * w - (x - a * t) * (2 * (b / w))) / w ^ 2) t :=
    hnum.div (width_hasDerivAt hb ht) hw
  have htime : HasDerivAt (profile C₀ a b x)
      (A * ((p * exp (-(u x ^ 2))) *
        ((-a * w - (x - a * t) * (2 * (b / w))) / w ^ 2))) t :=
    by
      have hd := ((erfc_hasDerivAt ((x - a * t) / width b t)).comp t hut).const_mul A
      unfold profile
      simpa only [Function.comp_apply, u, p, w, A] using hd
  rw [htime.deriv, show deriv (fun y => profile C₀ a b y t) =
    fun y => A * ((p * exp (-(u y ^ 2))) * (1 / w)) from funext fun y => (hx y).deriv,
    hxx.deriv]
  dsimp only [u]
  field_simp [hw]
  ring

/-- The normalized step profile solves the retarded advection-dispersion equation
classically at downstream stations for positive time. -/
theorem stepSolution_retardedADE (C₀ v x : ℝ) {D R t : ℝ}
    (_hC : 0 < C₀) (_hv : 0 < v) (_hx : 0 < x) (hD : 0 < D) (hR : 0 < R) (ht : 0 < t) :
    R * deriv (stepSolution C₀ v D R x) t =
      D * deriv (deriv (fun y => stepSolution C₀ v D R y t)) x -
      v * deriv (fun y => stepSolution C₀ v D R y t) x := by
  have he : stepSolution C₀ v D R x =ᶠ[𝓝 t] profile C₀ (frontVelocity v R) (D / R) x := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [stepSolution, hs.ne']
  have hx : (fun y => stepSolution C₀ v D R y t) =
      fun y => profile C₀ (frontVelocity v R) (D / R) y t := by
    simp [stepSolution, ht.ne']
  rw [he.deriv_eq, hx, profile_ade C₀ _ x (div_pos hD hR) ht]
  unfold frontVelocity
  field_simp [hR.ne']

private theorem inv_width_tendsto {ι : Type*} {l : Filter ι} {z : ι → ℝ}
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => (2 * √(z i))⁻¹) l atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (hz.sqrt.const_mul 2)
  · filter_upwards [hp] with i hi
    exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hi)

private theorem scaled_erfc_left {ι : Type*} {l : Filter ι} {n z : ι → ℝ} {c : ℝ}
    (C₀ : ℝ) (hc : c < 0) (hn : Tendsto n l (𝓝 c))
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => C₀ / 2 * erfc (n i / (2 * √(z i)))) l (𝓝 C₀) := by
  have h := erfc_tendsto_atBot.comp (hn.neg_mul_atTop hc (inv_width_tendsto hz hp))
  simpa [div_eq_mul_inv, Function.comp_def] using h.const_mul (C₀ / 2)

private theorem scaled_erfc_right {ι : Type*} {l : Filter ι} {n z : ι → ℝ} {c : ℝ}
    (C₀ : ℝ) (hc : 0 < c) (hn : Tendsto n l (𝓝 c))
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => C₀ / 2 * erfc (n i / (2 * √(z i)))) l (𝓝 0) := by
  have h := erfc_tendsto_atTop.comp (hn.pos_mul_atTop hc (inv_width_tendsto hz hp))
  simpa [div_eq_mul_inv, Function.comp_def] using h.const_mul (C₀ / 2)

/-- Positive-time solutions attain the initial data as a right-hand limit at
every continuity point of the initial step. -/
theorem stepSolution_initial_trace (C₀ v : ℝ) {D R x : ℝ} (_hC : 0 < C₀) (_hv : 0 < v)
    (hD : 0 < D) (hR : 0 < R) (hx : x ≠ 0) :
    Tendsto (stepSolution C₀ v D R x) (𝓝[>] 0) (𝓝 (stepDatum C₀ x)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hn : Tendsto (fun t => x - (v / R) * t) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.const_mul (v / R)).const_sub x
  have hz : Tendsto (fun t => (D / R) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (D / R)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < D / R * t :=
    by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      exact mul_pos (div_pos hD hR) ht
  have he : stepSolution C₀ v D R x =ᶠ[𝓝[>] 0] profile C₀ (v / R) (D / R) x := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    simp [stepSolution, (mem_Ioi.mp ht).ne', frontVelocity]
  apply (tendsto_congr' he).mpr
  unfold profile width
  rcases hx.lt_or_gt with h | h
  · simpa [stepDatum, h] using scaled_erfc_left C₀ h hn hz hp
  · simpa [stepDatum, h.not_gt, hx] using scaled_erfc_right C₀ h hn hz hp

/-- The moving midpoint has concentration C₀/2 for every positive time with positive
dispersion and retardation. -/
theorem stepSolution_midpoint (C₀ v D R : ℝ) (hC : 0 < C₀) (hv : 0 < v)
    (hD : 0 < D) (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    stepSolution C₀ v D R (v * t / R) t = C₀ / 2 := by
  rw [stepSolution_of_pos hC hv hD hR (div_pos (mul_pos hv ht) hR) ht]
  simp [erfc_zero]

/-- At the predicted arrival time a station at L measures half the input concentration. -/
theorem stepSolution_at_arrival {L v θ ρ K : ℝ} (C₀ D : ℝ) (hC : 0 < C₀)
    (hD : 0 < D) (hL : 0 < L) (hv : 0 < v)
    (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    stepSolution C₀ v D (retardation θ ρ K) L (arrivalTime L v θ ρ K) = C₀ / 2 := by
  have hR : 0 < retardation θ ρ K := zero_lt_one.trans_le (one_le_retardation hθ hρ hK)
  have ht : 0 < arrivalTime L v θ ρ K := div_pos hL (div_pos hv hR)
  have hx : v * arrivalTime L v θ ρ K / retardation θ ρ K = L := by
    rw [arrivalTime_eq hL hv hθ hρ hK]
    field_simp [hv.ne', hR.ne']
  simpa only [hx] using stepSolution_midpoint C₀ v D (retardation θ ρ K) hC hv hD hR ht

/-- The trajectory of the half-concentration level has derivative v/R. -/
theorem midpoint_hasDerivAt (v R t : ℝ) (_hv : 0 < v) (_hR : 0 < R) (_ht : 0 < t) :
    HasDerivAt (fun s => v * s / R) (frontVelocity v R) t := by
  simpa [frontVelocity] using ((hasDerivAt_id t).const_mul v).div_const R

/-- At fixed positive time, the vanishing-dispersion limit is the transported step,
including the half-concentration value exactly on the front. -/
theorem stepSolution_sharp_front (C₀ v x : ℝ) {R t : ℝ} (hC : 0 < C₀) (hv : 0 < v)
    (hx : 0 < x) (hR : 0 < R) (ht : 0 < t) :
    Tendsto (fun D => stepSolution C₀ v D R x t) (𝓝[>] 0)
      (𝓝 (stepDatum C₀ (x - v * t / R))) := by
  have hlim : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun D => D * t / R) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim.mul_const t).div_const R
  have hp : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D * t / R :=
    by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with D hD
      exact div_pos (mul_pos hD ht) hR
  have he : (fun D => stepSolution C₀ v D R x t) =ᶠ[𝓝[>] 0]
      fun D => C₀ / 2 * erfc ((x - v * t / R) / (2 * √(D * t / R))) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with D hD
    exact stepSolution_of_pos hC hv hD hR hx ht
  apply (tendsto_congr' he).mpr
  rcases lt_trichotomy x (v * t / R) with h | rfl | h
  · have hn := sub_neg.mpr h
    simpa [stepDatum, hn] using scaled_erfc_left C₀ hn tendsto_const_nhds hz hp
  · simp [stepDatum, erfc_zero]
  · have hn := sub_pos.mpr h
    simpa [stepDatum, hn.not_gt, hn.ne'] using scaled_erfc_right C₀ hn tendsto_const_nhds hz hp

open Chemlib.Foundations.Premises

/-- The concentration at the retarded arrival time is half the positive inlet value. -/
theorem stepSolution_half_at_arrival (inlet : PositiveConcentration) {D L v θ ρ K : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hv : 0 < v) (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    stepSolution inlet.c v D (retardation θ ρ K) L (arrivalTime L v θ ρ K) = inlet.c / 2 :=
  stepSolution_at_arrival inlet.c D inlet.c_pos hD hL hv hθ hρ hK

open Chemlib.Foundations.LinearTransportLaw Chemlib.Foundations.Units

/-- The sorption delay is dimensionless when the partition coefficient is volume per mass. -/
def storageFactor (θ : Quantity Dimensionless) (ρ : Quantity Density)
    (K : Quantity (Volume - base .mass)) : Quantity Dimensionless :=
  Quantity.one + Quantity.cast (by dim_eq) (ρ / θ * K)

/-- The storage ratio is the retardation multiplying the time derivative. -/
@[chemlib_simp] theorem storageFactor_value (θ : Quantity Dimensionless) (ρ : Quantity Density)
    (K : Quantity (Volume - base .mass)) :
    (storageFactor θ ρ K).value = retardation θ.value ρ.value K.value := rfl

/-- At fixed concentration profile, changing only the hydraulic head affects advection. -/
theorem aqueousFlux_head_increment (a : DarcyColumn) {θ : ℝ} (hθ : 0 < θ)
    (D h Δh : ℝ) (c : ℝ → ℝ) (x : ℝ) :
    aqueousFlux θ (J a (h + Δh)) D c x - aqueousFlux θ (J a h) D c x =
      J a Δh * c x := by
  rw [flux_add, aqueousFlux, aqueousFlux, seepageVelocity, seepageVelocity]
  field_simp
  ring

/-- Head increases cannot reduce solute flux at a point of nonnegative concentration. -/
theorem aqueousFlux_mono_head (a : DarcyColumn) {θ : ℝ} (hθ : 0 < θ)
    (D : ℝ) (c : ℝ → ℝ) (x : ℝ) (hc : 0 ≤ c x) :
    Monotone (fun h => aqueousFlux θ (J a h) D c x) := by
  intro h h' hh
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (flux_mono a hh) hθ.le) hc) _) hθ.le

end

end Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
