/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.ChemicalEngineering.DimensionalTransport
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Internal effectiveness factors for porous catalysts

## ModelAssumptions

- **Premise structure**: `IsSlabReactionDiffusion` describes `D c″ = k c` from the symmetry
  plane to the surface at half-thickness `L`. `IsSphereReactionDiffusion` uses `u(r) = r c(r)`
  for positive radii, with `D u″ = k u`, `u(0) = 0` and `u(R) = R cs` at radius `R`.
  `sphereReactionDiffusion_iff_radial` derives the reduced balance from the three-dimensional
  radial divergence and conversely for a regular concentration with prescribed surface value.
- **Physical idealizations**: Isothermal first-order irreversible reaction with constant rate
  constant and effective diffusivity, Fickian quasi-steady diffusion, undiminished activity and
  negligible external mass-transfer resistance.
- **Validity regime**: Diffusivity `D`, rate constant `k`, surface concentration `cs` and length
  scale are positive. The slab concentration and the reduced spherical profile have continuous
  first derivatives up to the boundary. The Thiele modulus tends to zero from the right.
- **Failure modes**: At a vanishing modulus both expressions are ratios of vanishing quantities and
  need their limits; non-isothermal operation or strong external resistance invalidates the
  single-parameter reduction. The reduced spherical equation leaves `c(0)` unspecified.
- **Regime-independent results**: `etaSphere_eq_frac` together with `etaSlab_pos`, `etaSlab_lt_one`,
  `etaSphere_pos` and `etaSphere_lt_one` follow from the hyperbolic definitions for every positive
  modulus. For each boundary value problem the unique profile (in the sphere, the reduced
  profile) gives the corresponding effectiveness factor by volume averaging.
-/
@[expose] public section
namespace Chemlib.ChemicalEngineering.Transport
open Filter Set Topology
noncomputable section

/-- Internal effectiveness factor for a slab with Thiele modulus `φ`. -/
def etaSlab (φ : ℝ) : ℝ := Real.tanh φ / φ

/-- Internal effectiveness factor for a sphere with Thiele modulus `φ`. -/
def etaSphere (φ : ℝ) : ℝ := (3 / φ) * (Real.cosh φ / Real.sinh φ - 1 / φ)

/-- Single-fraction form of the spherical effectiveness factor. -/
def etaSphereFrac (φ : ℝ) : ℝ :=
  3 * (φ * Real.cosh φ - Real.sinh φ) / (φ ^ 2 * Real.sinh φ)

/-- The numerator common to the slab bound and the spherical effectiveness factor. -/
def sinhHelper (φ : ℝ) : ℝ := φ * Real.cosh φ - Real.sinh φ

private theorem hasDerivAt_sinhHelper (x : ℝ) :
    HasDerivAt sinhHelper (x * Real.sinh x) x := by
  exact (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
    (Real.hasDerivAt_sinh x)).congr_deriv (by simp)

/-- The mean value theorem on the closed ray includes the value at its endpoint. -/
private theorem pos_of_pos_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hzero : f 0 = 0) (hd : ∀ x > 0, 0 < d x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (f := f) (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(hf u).deriv]
      exact hd u (by simpa using hu))
  simpa only [hzero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) hx.le hx

private theorem neg_of_neg_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hzero : f 0 = 0) (hd : ∀ x > 0, d x < 0) {x : ℝ} (hx : 0 < x) : f x < 0 := by
  have hm := strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
    (f := f) (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(hf u).deriv]
      exact hd u (by simpa using hu))
  simpa only [hzero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) hx.le hx

private theorem sinhHelper_pos {x : ℝ} (hx : 0 < x) : 0 < sinhHelper x :=
  pos_of_pos_deriv hasDerivAt_sinhHelper (by simp [sinhHelper])
    (fun _ hu => mul_pos hu (Real.sinh_pos_iff.mpr hu)) hx

private theorem lt_sinh_mul_cosh {x : ℝ} (hx : 0 < x) : x < Real.sinh x * Real.cosh x := by
  apply sub_pos.mp
  apply pos_of_pos_deriv (f := fun u => Real.sinh u * Real.cosh u - u)
    (d := fun u => 2 * Real.sinh u ^ 2) _ (by simp) _ hx
  · intro u
    apply (((Real.hasDerivAt_sinh u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
      (hasDerivAt_id u)).congr_deriv
    nlinarith only [Real.cosh_sq_sub_sinh_sq u]
  · intro u hu
    exact mul_pos (by norm_num) (pow_pos (Real.sinh_pos_iff.mpr hu) 2)

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from
    funext Real.tanh_eq_sinh_div_cosh]
  apply ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

theorem etaSlab_pos {φ : ℝ} (hφ : 0 < φ) : 0 < etaSlab φ := by
  rw [etaSlab, Real.tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (Real.sinh_pos_iff.mpr hφ) (Real.cosh_pos φ)) hφ

theorem etaSlab_lt_one {φ : ℝ} (hφ : 0 < φ) : etaSlab φ < 1 := by
  rw [etaSlab, Real.tanh_eq_sinh_div_cosh, div_lt_one hφ, div_lt_iff₀ (Real.cosh_pos φ)]
  exact sub_pos.mp (sinhHelper_pos hφ)

theorem etaSlab_strictAntiOn : StrictAntiOn etaSlab (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := (hasDerivAt_tanh x).fun_div (hasDerivAt_id x) hx.ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hpos : 0 < x := interior_subset hx
  rw [(hd x hpos).deriv]
  simp only [id_eq, mul_one]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hpos)
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos x
  field_simp
  nlinarith only [lt_sinh_mul_cosh hpos]

theorem tendsto_etaSlab_nhdsGT_zero : Tendsto etaSlab (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (fun x => Real.tanh x / x) _ _
  simpa [div_eq_inv_mul] using (hasDerivAt_tanh 0).tendsto_slope_zero_right

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_add
      tendsto_const_nhds
  have hi := tendsto_inv_atTop_zero.comp he
  have hl := (hi.const_mul 2).const_sub 1
  simp only [mul_zero, sub_zero] at hl
  apply hl.congr (fun x => ?_)
  change 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ = Real.tanh x
  rw [Real.tanh_eq, two_mul x, Real.exp_add, Real.exp_neg]
  have hp := Real.exp_pos x
  field_simp [hp.ne']
  ring

theorem tendsto_phi_mul_etaSlab_atTop :
    Tendsto (fun φ => φ * etaSlab φ) atTop (𝓝 1) := by
  apply tendsto_tanh_atTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with φ hφ
  unfold etaSlab
  field_simp

theorem etaSphere_eq_frac {φ : ℝ} (hs : Real.sinh φ ≠ 0) : etaSphere φ = etaSphereFrac φ := by
  unfold etaSphere etaSphereFrac
  field_simp [Real.sinh_ne_zero.mp hs]

theorem etaSphere_pos {φ : ℝ} (hφ : 0 < φ) : 0 < etaSphere φ := by
  have hs := Real.sinh_pos_iff.mpr hφ
  rw [etaSphere_eq_frac hs.ne']
  exact div_pos (mul_pos (by norm_num) (sinhHelper_pos hφ)) (mul_pos (sq_pos_of_pos hφ) hs)

theorem etaSphere_lt_one {φ : ℝ} (hφ : 0 < φ) : etaSphere φ < 1 := by
  let g (u : ℝ) := (3 + u ^ 2) * Real.sinh u - 3 * u * Real.cosh u
  have hd (u : ℝ) : HasDerivAt g (u * sinhHelper u) u := by
    apply (((((hasDerivAt_id u).fun_pow 2).const_add 3).fun_mul (Real.hasDerivAt_sinh u)).fun_sub
      (((hasDerivAt_id u).const_mul 3).fun_mul (Real.hasDerivAt_cosh u))).congr_deriv
    dsimp [sinhHelper]
    ring
  have hg := pos_of_pos_deriv hd (by simp [g]) (fun _ hu => mul_pos hu (sinhHelper_pos hu)) hφ
  have hs := Real.sinh_pos_iff.mpr hφ
  rw [etaSphere_eq_frac hs.ne', etaSphereFrac, div_lt_one (mul_pos (sq_pos_of_pos hφ) hs)]
  dsimp [g] at hg
  linarith only [hg]

/-- Every derivative through order three vanishes at the origin. Integrating the sign
of the fourth derivative along the positive ray gives the sign of the original function. -/
private theorem sphere_deriv_numerator_neg {u : ℝ} (hu : 0 < u) :
    4 * Real.cosh u - 4 - u ^ 2 - u * Real.sinh u < 0 := by
  let f (t : ℝ) := 4 * Real.cosh t - 4 - t ^ 2 - t * Real.sinh t
  let d₁ (t : ℝ) := 3 * Real.sinh t - 2 * t - t * Real.cosh t
  let d₂ (t : ℝ) := 2 * Real.cosh t - 2 - t * Real.sinh t
  let d₃ (t : ℝ) := Real.sinh t - t * Real.cosh t
  have h₁ (t : ℝ) : HasDerivAt f (d₁ t) t := by
    apply (((((Real.hasDerivAt_cosh t).const_mul 4).sub_const 4).fun_sub
      ((hasDerivAt_id t).fun_pow 2)).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t))).congr_deriv
    dsimp [d₁]
    ring
  have h₂ (t : ℝ) : HasDerivAt d₁ (d₂ t) t := by
    apply ((((Real.hasDerivAt_sinh t).const_mul 3).fun_sub ((hasDerivAt_id t).const_mul 2)).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv
    dsimp [d₂]
    ring
  have h₃ (t : ℝ) : HasDerivAt d₂ (d₃ t) t := by
    apply ((((Real.hasDerivAt_cosh t).const_mul 2).sub_const 2).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_sinh t))).congr_deriv
    dsimp [d₃]
    ring
  have h₄ (t : ℝ) : HasDerivAt d₃ (-t * Real.sinh t) t := by
    apply ((Real.hasDerivAt_sinh t).fun_sub
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv
    dsimp
    ring
  apply neg_of_neg_deriv h₁ (by simp [f]) _ hu
  intro x hx
  apply neg_of_neg_deriv h₂ (by simp [d₁]) _ hx
  intro y hy
  apply neg_of_neg_deriv h₃ (by simp [d₂]) _ hy
  intro z hz
  exact neg_of_neg_deriv h₄ (by simp [d₃])
    (fun _ ht => mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (Real.sinh_pos_iff.mpr ht)) hz

theorem etaSphere_strictAntiOn : StrictAntiOn etaSphere (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt etaSphere
      (3 * (2 * Real.sinh x ^ 2 - x ^ 2 - x * Real.sinh x * Real.cosh x) /
        (x ^ 3 * Real.sinh x ^ 2)) x := by
    have hs := (Real.sinh_pos_iff.mpr hx).ne'
    have hcoth : HasDerivAt (fun u => Real.cosh u / Real.sinh u) (-1 / Real.sinh x ^ 2) x := by
      apply ((Real.hasDerivAt_cosh x).fun_div (Real.hasDerivAt_sinh x) hs).congr_deriv
      congr 1
      nlinarith only [Real.cosh_sq_sub_sinh_sq x]
    have hdiv (c : ℝ) := (hasDerivAt_const x c).fun_div (hasDerivAt_id x) hx.ne'
    apply ((hdiv 3).fun_mul (hcoth.fun_sub (hdiv 1))).congr_deriv
    dsimp
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hd x hp).deriv]
  apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) _) (by
    exact mul_pos (pow_pos hp 3) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hp)))
  have hf := sphere_deriv_numerator_neg (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
  rw [Real.cosh_two_mul, Real.sinh_two_mul] at hf
  nlinarith only [hf, Real.cosh_sq_sub_sinh_sq x]

theorem etaSphere_eq_helper_div {φ : ℝ} (hφ : φ ≠ 0) (hs : Real.sinh φ ≠ 0) :
    etaSphere φ = 3 * ((sinhHelper φ / φ ^ 3) / (Real.sinh φ / φ)) := by
  rw [etaSphere_eq_frac hs, etaSphereFrac, sinhHelper]
  field_simp

theorem tendsto_etaSphere_nhdsGT_zero : Tendsto etaSphere (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hH : Tendsto (fun x => sinhHelper x / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => x * Real.sinh x)
      (g' := fun x => 3 * x ^ 2) (Eventually.of_forall hasDerivAt_sinhHelper)
    · exact Eventually.of_forall fun x => by simpa using (hasDerivAt_id x).fun_pow 3
    · filter_upwards [hpos] with x hx
      positivity
    · simpa [sinhHelper] using (hasDerivAt_sinhHelper 0).continuousAt.continuousWithinAt
        (s := Ioi 0) |>.tendsto
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 3
    · apply (hs.div_const 3).congr'
      filter_upwards [hpos] with x hx
      field_simp
  have hl := (hH.div hs one_ne_zero).const_mul 3
  norm_num at hl
  apply hl.congr'
  filter_upwards [hpos] with x hx
  exact (etaSphere_eq_helper_div hx.ne' (Real.sinh_pos_iff.mpr hx).ne').symm

theorem tendsto_phi_mul_etaSphere_atTop :
    Tendsto (fun φ => φ * etaSphere φ) atTop (𝓝 3) := by
  have hc : Tendsto (fun x => Real.cosh x / Real.sinh x) atTop (𝓝 1) := by
    simpa [Real.tanh_eq_sinh_div_cosh, inv_div] using tendsto_tanh_atTop.inv₀ one_ne_zero
  have hl := (hc.sub tendsto_inv_atTop_zero).const_mul 3
  simp only [sub_zero, mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [etaSphere]
  field_simp

/-- Planar diffusion from the symmetry plane to a surface at half-thickness `L`. -/
structure IsSlabReactionDiffusion (D k L cs : ℝ) (c : ℝ → ℝ) : Prop where
  D_pos : 0 < D
  k_pos : 0 < k
  L_pos : 0 < L
  cs_pos : 0 < cs
  continuous_c : ContinuousOn c (Icc 0 L)
  continuous_deriv : ContinuousOn (deriv c) (Icc 0 L)
  hasDerivAt_c : ∀ x ∈ Icc 0 L, HasDerivAt c (deriv c x) x
  ode : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv c) ((k / D) * c x) x
  symmetry_zero : deriv c 0 = 0
  surface_value : c L = cs

/-- The symmetric concentration profile in the half-slab. -/
def slabConcentrationProfile (D k L cs x : ℝ) : ℝ :=
  cs * Real.cosh (Real.sqrt (k / D) * x) / Real.cosh (Real.sqrt (k / D) * L)

/-- The radial balance in a sphere of radius `R`, reduced by setting `u(r) = r c(r)`. -/
structure IsSphereReactionDiffusion (D k R cs : ℝ) (c u : ℝ → ℝ) : Prop where
  D_pos : 0 < D
  k_pos : 0 < k
  R_pos : 0 < R
  cs_pos : 0 < cs
  u_eq : ∀ r ∈ Ioc 0 R, u r = r * c r
  u_zero : u 0 = 0
  u_surface : u R = R * cs
  continuous_u : ContinuousOn u (Icc 0 R)
  continuous_deriv_u : ContinuousOn (deriv u) (Icc 0 R)
  hasDerivAt_u : ∀ r ∈ Icc 0 R, HasDerivAt u (deriv u r) r
  ode : ∀ r ∈ Ioo 0 R, HasDerivAt (deriv u) ((k / D) * u r) r

private theorem radial_product_deriv {c : ℝ → ℝ} {r : ℝ} (hc : DifferentiableAt ℝ c r) :
    HasDerivAt (fun t => t * c t) (c r + r * deriv c r) r := by
  simpa using (hasDerivAt_id r).fun_mul hc.hasDerivAt

/-- At any positive radius (including a regular surface point), the product rule
gives `(r c)″ = r Δc` for the three-dimensional radial divergence. -/
theorem radial_laplacian_reduction {c : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ c t) (hc' : DifferentiableAt ℝ (deriv c) r) :
    HasDerivAt (deriv (fun t => t * c t))
      (r * (deriv (fun t => t ^ 2 * deriv c t) r / r ^ 2)) r := by
  have hu : deriv (fun t => t * c t) =ᶠ[𝓝 r] fun t => c t + t * deriv c t := by
    filter_upwards [hc] with t ht using (radial_product_deriv ht).deriv
  have hd := hc.self_of_nhds.hasDerivAt.fun_add ((hasDerivAt_id r).fun_mul hc'.hasDerivAt)
  apply (hd.congr_of_eventuallyEq hu).congr_deriv
  rw [((hasDerivAt_pow 2 r).fun_mul hc'.hasDerivAt).deriv]
  norm_num
  field_simp
  ring

/-- The radial divergence equation and `D u″ = k u` are equivalent at every
positive radius where the concentration is twice differentiable. -/
theorem radial_reaction_diffusion_iff {D k r : ℝ} {c : ℝ → ℝ} (hr : 0 < r)
    (hc : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ c t) (hc' : DifferentiableAt ℝ (deriv c) r) :
    D * (deriv (fun t => t ^ 2 * deriv c t) r / r ^ 2) = k * c r ↔
      D * deriv (deriv (fun t => t * c t)) r = k * (r * c r) := by
  rw [(radial_laplacian_reduction hr hc hc').deriv, mul_left_comm D r,
    mul_left_comm k r, mul_right_inj' hr.ne']

/-- For a C¹ profile on the closed radius interval, only interior second derivatives
are needed. Multiplication by the radius supplies the center boundary condition. -/
theorem sphereReactionDiffusion_iff_radial {D k R cs : ℝ} {c : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hR : 0 < R) (hcs : 0 < cs)
    (hc : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ c r)
    (hc' : ContinuousOn (deriv c) (Icc 0 R))
    (hc'' : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv c) r) (hs : c R = cs) :
    IsSphereReactionDiffusion D k R cs c (fun t => t * c t) ↔
      ∀ r ∈ Ioo 0 R, D * (deriv (fun t => t ^ 2 * deriv c t) r / r ^ 2) = k * c r := by
  have hnear (r) (hr : r ∈ Ioo 0 R) : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ c t :=
    by filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using hc t (mem_Icc_of_Ioo ht)
  have hd (r) (hr : r ∈ Icc 0 R) := radial_product_deriv (hc r hr)
  constructor
  · intro h r hr
    rw [radial_reaction_diffusion_iff hr.1 (hnear r hr) (hc'' r hr), (h.ode r hr).deriv]
    field_simp
  · intro h
    refine ⟨hD, hk, hR, hcs, fun _ _ => rfl, zero_mul _, by rw [hs],
      fun r hr => (hd r hr).continuousAt.continuousWithinAt, ?_,
      fun r hr => (hd r hr).differentiableAt.hasDerivAt, ?_⟩
    · have hcont : ContinuousOn c (Icc 0 R) :=
        fun r hr => (hc r hr).continuousAt.continuousWithinAt
      exact (hcont.add (continuousOn_id.mul hc')).congr fun r hr => (hd r hr).deriv
    · intro r hr
      apply (radial_laplacian_reduction hr.1 (hnear r hr) (hc'' r hr)).congr_deriv
      rw [mul_left_comm (k / D) r, div_mul_eq_mul_div, ← h r hr]
      field_simp

/-- The spherical volume element gives the same average as the reduced profile.
Endpoint values of the integrands do not affect the integral. -/
theorem sphere_volume_average_eq_reduced {D k R cs : ℝ} {c u : ℝ → ℝ}
    (h : IsSphereReactionDiffusion D k R cs c u) :
    (3 / R ^ 3) * (∫ r in (0 : ℝ)..R, r ^ 2 * (k * c r)) =
      (3 / R ^ 3) * ∫ r in (0 : ℝ)..R, r * (k * u r) := by
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le h.R_pos.le
  intro r hr
  dsimp
  rw [h.u_eq r (Ioo_subset_Ioc_self hr)]
  ring

/-- Reduced concentration in the sphere, including its zero value at the center. -/
def sphereReducedProfile (D k R cs r : ℝ) : ℝ :=
  R * cs * Real.sinh (Real.sqrt (k / D) * r) / Real.sinh (Real.sqrt (k / D) * R)

private theorem scaled_cosh_deriv (a b d x : ℝ) :
    HasDerivAt (fun t => b * Real.cosh (a * t) / d)
      (b * a * Real.sinh (a * x) / d) x := by
  apply ((((hasDerivAt_id x).const_mul a).cosh.const_mul b).div_const d).congr_deriv
  dsimp
  ring

private theorem scaled_sinh_deriv (a b d x : ℝ) :
    HasDerivAt (fun t => b * Real.sinh (a * t) / d)
      (b * a * Real.cosh (a * x) / d) x := by
  apply ((((hasDerivAt_id x).const_mul a).sinh.const_mul b).div_const d).congr_deriv
  dsimp
  ring

/-- For the difference `w` of two profiles, `p` is the difference of their derivatives.
Both boundary conditions at the origin give `w 0 * p 0 = 0`. Thus `w p` and then `w²`
are nondecreasing, while `w²` vanishes at the surface. -/
private theorem zero_of_homogeneous_balance {q L : ℝ} {w p : ℝ → ℝ}
    (hq : 0 < q) (hw : ContinuousOn w (Icc 0 L)) (hp : ContinuousOn p (Icc 0 L))
    (hd : ∀ x ∈ Icc 0 L, HasDerivAt w (p x) x)
    (hdd : ∀ x ∈ Ioo 0 L, HasDerivAt p (q * w x) x)
    (hzero : w 0 * p 0 = 0) (hL : w L = 0) (x : ℝ) (hx : x ∈ Icc 0 L) : w x = 0 := by
  have hg : MonotoneOn (fun t => w t * p t) (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hw.mul hp)
      (f' := fun t => p t ^ 2 + q * w t ^ 2)
    · intro t ht
      rw [interior_Icc] at ht
      exact (((hd t (mem_Icc_of_Ioo ht)).fun_mul (hdd t ht)).congr_deriv
        (by ring)).hasDerivWithinAt
    · intro t _
      exact add_nonneg (sq_nonneg _) (mul_nonneg hq.le (sq_nonneg _))
  have hs : MonotoneOn (fun t => w t ^ 2) (Icc 0 L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hw.pow 2)
      (f' := fun t => 2 * (w t * p t))
    · intro t ht
      exact (((hd t (interior_subset ht)).fun_pow 2).congr_deriv
        (by norm_num; ring)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 L := interior_subset ht
      exact mul_nonneg (by norm_num)
        (hzero.ge.trans (hg (left_mem_Icc.mpr (hx.1.trans hx.2)) ht' ht'.1))
  have hle := hs hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2
  exact sq_eq_zero_iff.mp (le_antisymm (by simpa only [hL, sq, zero_mul] using hle)
    (sq_nonneg _))

/-- The hyperbolic cosine solves the slab equation and both boundary conditions. -/
theorem slabConcentrationProfile_isSolution {D k L cs : ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) (hcs : 0 < cs) :
    IsSlabReactionDiffusion D k L cs (slabConcentrationProfile D k L cs) := by
  let a := Real.sqrt (k / D)
  let d := Real.cosh (a * L)
  have ha : a ^ 2 = k / D := Real.sq_sqrt (div_pos hk hD).le
  have hd : deriv (slabConcentrationProfile D k L cs) =
      fun x => cs * a * Real.sinh (a * x) / d :=
    funext fun x => (scaled_cosh_deriv a cs d x).deriv
  refine ⟨hD, hk, hL, hcs,
    fun x _ => (scaled_cosh_deriv a cs d x).continuousAt.continuousWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact fun x _ => (scaled_sinh_deriv a (cs * a) d x).continuousAt.continuousWithinAt
  · intro x _
    rw [hd]
    exact scaled_cosh_deriv a cs d x
  · intro x _
    rw [hd]
    apply (scaled_sinh_deriv a (cs * a) d x).congr_deriv
    change _ = k / D * (cs * Real.cosh (a * x) / d)
    rw [← ha]
    ring
  · simp [hd]
  · exact mul_div_cancel_right₀ cs (Real.cosh_pos (a * L)).ne'

/-- Every slab solution agrees with the symmetric profile throughout the half-slab. -/
theorem slabReactionDiffusion_unique {D k L cs : ℝ} {c : ℝ → ℝ}
    (h : IsSlabReactionDiffusion D k L cs c) (x : ℝ) (hx : x ∈ Icc 0 L) :
    c x = slabConcentrationProfile D k L cs x := by
  have s := slabConcentrationProfile_isSolution h.D_pos h.k_pos h.L_pos h.cs_pos
  apply sub_eq_zero.mp
  refine zero_of_homogeneous_balance (div_pos h.k_pos h.D_pos)
    (h.continuous_c.sub s.continuous_c) (h.continuous_deriv.sub s.continuous_deriv)
    (fun t ht => (h.hasDerivAt_c t ht).fun_sub (s.hasDerivAt_c t ht)) ?_ ?_ ?_ x hx
  · intro t ht
    exact ((h.ode t ht).fun_sub (s.ode t ht)).congr_deriv (mul_sub _ _ _).symm
  · simp [h.symmetry_zero, s.symmetry_zero]
  · simp [h.surface_value, s.surface_value]

/-- The average consumption rate over a half-slab, normalized by the surface rate. -/
theorem slabEffectiveness_eq_etaSlab {D k L cs : ℝ} {c : ℝ → ℝ}
    (h : IsSlabReactionDiffusion D k L cs c) :
    ((1 / L) * ∫ x in (0 : ℝ)..L, k * c x) / (k * cs) = etaSlab (L * Real.sqrt (k / D)) := by
  let a := Real.sqrt (k / D)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos h.k_pos h.D_pos)
  let F (x : ℝ) := k * cs * Real.sinh (a * x) / (a * Real.cosh (a * L))
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt F (k * c x) x := by
    rw [slabReactionDiffusion_unique h x hx]
    apply (scaled_sinh_deriv a (k * cs) (a * Real.cosh (a * L)) x).congr_deriv
    change _ = k * (cs * Real.cosh (a * x) / Real.cosh (a * L))
    field_simp [(Real.cosh_pos (a * L)).ne']
  have hint : IntervalIntegrable (fun x => k * c x) MeasureTheory.volume 0 L :=
    (continuousOn_const.mul h.continuous_c).intervalIntegrable_of_Icc h.L_pos.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun x hx => hd x (by rwa [uIcc_of_le h.L_pos.le] at hx)) hint]
  change _ = etaSlab (L * a)
  rw [etaSlab, Real.tanh_eq_sinh_div_cosh, mul_comm L a]
  simp only [F, mul_zero, Real.sinh_zero, zero_div, sub_zero]
  field_simp [h.L_pos.ne', h.k_pos.ne', h.cs_pos.ne', (Real.cosh_pos (a * L)).ne']

/-- Unit positive parameters give a slab solution. -/
theorem isSlabReactionDiffusion_witness :
    ∃ D k L cs c, IsSlabReactionDiffusion D k L cs c :=
  ⟨1, 1, 1, 1, _, slabConcentrationProfile_isSolution one_pos one_pos one_pos one_pos⟩

/-- The reduced hyperbolic sine profile solves the spherical balance. The concentration
at the center is assigned its limiting value. -/
theorem sphereReducedProfile_isSolution {D k R cs : ℝ}
    (hD : 0 < D) (hk : 0 < k) (hR : 0 < R) (hcs : 0 < cs) :
    IsSphereReactionDiffusion D k R cs
      (fun r => if r = 0 then cs * (R * Real.sqrt (k / D)) / Real.sinh (R * Real.sqrt (k / D))
        else sphereReducedProfile D k R cs r / r)
      (sphereReducedProfile D k R cs) := by
  let a := Real.sqrt (k / D)
  let d := Real.sinh (a * R)
  have ha : a ^ 2 = k / D := Real.sq_sqrt (div_pos hk hD).le
  have hs : 0 < d := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (div_pos hk hD)) hR)
  have hd : deriv (sphereReducedProfile D k R cs) =
      fun r => R * cs * a * Real.cosh (a * r) / d :=
    funext fun r => (scaled_sinh_deriv a (R * cs) d r).deriv
  refine ⟨hD, hk, hR, hcs, ?_, ?_, ?_,
    fun r _ => (scaled_sinh_deriv a (R * cs) d r).continuousAt.continuousWithinAt, ?_, ?_, ?_⟩
  · intro r hr
    rw [ite_eq_right hr.1.ne', mul_div_cancel₀ _ hr.1.ne']
  · simp [sphereReducedProfile]
  · exact mul_div_cancel_right₀ (R * cs) hs.ne'
  · rw [hd]
    exact fun r _ => (scaled_cosh_deriv a (R * cs * a) d r).continuousAt.continuousWithinAt
  · intro r _
    rw [hd]
    exact scaled_sinh_deriv a (R * cs) d r
  · intro r _
    rw [hd]
    apply (scaled_cosh_deriv a (R * cs * a) d r).congr_deriv
    change _ = k / D * (R * cs * Real.sinh (a * r) / d)
    rw [← ha]
    ring

/-- The reduced profile is unique on the closed radius interval. The relation `u = r c`
determines the concentration at every positive radius. -/
theorem sphereReactionDiffusion_unique {D k R cs : ℝ} {c u : ℝ → ℝ}
    (h : IsSphereReactionDiffusion D k R cs c u) :
    (∀ r ∈ Icc 0 R, u r = sphereReducedProfile D k R cs r) ∧
    (∀ r ∈ Ioc 0 R, c r = sphereReducedProfile D k R cs r / r) := by
  have s := sphereReducedProfile_isSolution h.D_pos h.k_pos h.R_pos h.cs_pos
  have hu (r : ℝ) (hr : r ∈ Icc 0 R) : u r = sphereReducedProfile D k R cs r := by
    apply sub_eq_zero.mp
    refine zero_of_homogeneous_balance (div_pos h.k_pos h.D_pos)
      (h.continuous_u.sub s.continuous_u) (h.continuous_deriv_u.sub s.continuous_deriv_u)
      (fun t ht => (h.hasDerivAt_u t ht).fun_sub (s.hasDerivAt_u t ht)) ?_ ?_ ?_ r hr
    · intro t ht
      exact ((h.ode t ht).fun_sub (s.ode t ht)).congr_deriv (mul_sub _ _ _).symm
    · simp [h.u_zero, s.u_zero]
    · simp [h.u_surface, s.u_surface]
  refine ⟨hu, fun r hr => ?_⟩
  rw [← hu r ⟨hr.1.le, hr.2⟩, h.u_eq r hr, mul_comm r, mul_div_cancel_right₀ _ hr.1.ne']

/-- Radial volume averaging uses `r * (k * u r)`, which vanishes at the center without
dividing by the radius. The angular factor cancels against the volume of the sphere. -/
theorem sphereEffectiveness_eq_etaSphere {D k R cs : ℝ} {c u : ℝ → ℝ}
    (h : IsSphereReactionDiffusion D k R cs c u) :
    ((3 / R ^ 3) * ∫ r in (0 : ℝ)..R, r * (k * u r)) / (k * cs) =
      etaSphere (R * Real.sqrt (k / D)) := by
  let a := Real.sqrt (k / D)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos h.k_pos h.D_pos)
  have hs := (Real.sinh_pos_iff.mpr (mul_pos ha h.R_pos)).ne'
  let F (r : ℝ) := k * R * cs * sinhHelper (a * r) / (a ^ 2 * Real.sinh (a * R))
  have hd (r : ℝ) (hr : r ∈ Icc 0 R) : HasDerivAt F (r * (k * u r)) r := by
    rw [(sphereReactionDiffusion_unique h).1 r hr]
    have hlin : HasDerivAt (fun t => a * t) a r := by simpa using (hasDerivAt_id r).const_mul a
    apply ((((hasDerivAt_sinhHelper (a * r)).comp r hlin).const_mul (k * R * cs)).div_const
      (a ^ 2 * Real.sinh (a * R))).congr_deriv
    change _ = r * (k * (R * cs * Real.sinh (a * r) / Real.sinh (a * R)))
    field_simp
  have hint : IntervalIntegrable (fun r => r * (k * u r)) MeasureTheory.volume 0 R :=
    (continuousOn_id.mul (continuousOn_const.mul h.continuous_u)).intervalIntegrable_of_Icc
      h.R_pos.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun r hr => hd r (by rwa [uIcc_of_le h.R_pos.le] at hr)) hint]
  change _ = etaSphere (R * a)
  rw [mul_comm R a, etaSphere_eq_frac hs, etaSphereFrac]
  simp only [F, sinhHelper, mul_zero, zero_mul, Real.sinh_zero, sub_zero, zero_div]
  field_simp [h.R_pos.ne', h.k_pos.ne', h.cs_pos.ne']

/-- Unit positive parameters give a spherical solution. -/
theorem isSphereReactionDiffusion_witness :
    ∃ D k R cs c u, IsSphereReactionDiffusion D k R cs c u :=
  ⟨1, 1, 1, 1, _, _, sphereReducedProfile_isSolution one_pos one_pos one_pos one_pos⟩

end
/-- The reduced spherical concentration vanishes at the centre by radial symmetry. -/
@[chemlib_simp] theorem sphereReducedProfile_center (D k R cs : ℝ) :
    sphereReducedProfile D k R cs 0 = 0 := by
  simp [sphereReducedProfile]

/-- An Arrhenius rate with positive prefactor gives positive slab effectiveness. -/
theorem etaSlab_arrhenius_pos (state : Chemlib.Foundations.Premises.ThermalState)
    {A D L : ℝ} (Ea : ℝ) (hA : 0 < A) (hD : 0 < D) (hL : 0 < L) :
    0 < etaSlab (L * Real.sqrt (A * Real.exp (-Ea / (state.R * state.T)) / D)) :=
  etaSlab_pos (mul_pos hL (Real.sqrt_pos.mpr (div_pos (mul_pos hA (Real.exp_pos _)) hD)))

open Chemlib.Foundations.Units DimensionalTransport

/-- Slab consumption per exposed area, corrected for internal diffusion. -/
noncomputable def slabUptake (D : Quantity Diffusivity) (k : Quantity Frequency)
    (L : Quantity (base .length)) (cs : Quantity Concentration) : Quantity MolarFlux :=
  etaSlab (L.value * Real.sqrt (k.value / D.value)) •
    Quantity.cast (by dim_eq) (L * (k * cs))

/-- The effectiveness theorem identifies the uptake with the integrated reaction rate. -/
theorem slabUptake_eq_integral {D : Quantity Diffusivity} {k : Quantity Frequency}
    {L : Quantity (base .length)} {cs : Quantity Concentration} {c : ℝ → ℝ}
    (h : IsSlabReactionDiffusion D.value k.value L.value cs.value c) :
    (slabUptake D k L cs).value = ∫ x in (0 : ℝ)..L.value, k.value * c x := by
  rw [slabUptake, Quantity.smul_value, Quantity.cast_value, Quantity.mul_value,
    Quantity.mul_value, ← slabEffectiveness_eq_etaSlab h]
  have := h.L_pos
  have := h.k_pos
  have := h.cs_pos
  field_simp

open Chemlib.Foundations

/-- Slab uptake per area vanishes in the absence of surface reactant. -/
@[chemlib_simp] theorem slabUptake_zero (D : Quantity Diffusivity) (k : Quantity Frequency)
    (L : Quantity (base .length)) : (slabUptake D k L 0).value = 0 := by
  rw [slabUptake, Quantity.smul_value, Quantity.cast_value, Quantity.mul_value,
    Quantity.mul_value, Quantity.zero_value, mul_zero, mul_zero, mul_zero]

/-- At the slab face the imposed concentration is recovered exactly. -/
@[chemlib_simp] theorem slabConcentrationProfile_face (D k L cs : ℝ) :
    slabConcentrationProfile D k L cs L = cs := by
  exact mul_div_cancel_right₀ _ (Real.cosh_pos _).ne'

/-- Balancing a linear external film against internal uptake determines the surface level. -/
theorem film_slab_balance {M : Type*} [LinearTransportLaw M] (m : M)
    (D : Quantity Diffusivity) (k : Quantity Frequency) (L : Quantity (base .length))
    (cb cs : Quantity Concentration)
    (h : LinearTransportLaw.J m (cb.value - cs.value) = (slabUptake D k L cs).value) :
    LinearTransportLaw.J m cb.value =
      (LinearTransportLaw.L m + etaSlab (L.value * Real.sqrt (k.value / D.value)) *
        L.value * k.value) * cs.value := by
  rw [sub_eq_add_neg, LinearTransportLaw.flux_add, LinearTransportLaw.flux_neg,
    LinearTransportLaw.linear m cs.value, slabUptake, Quantity.smul_value,
    Quantity.cast_value, Quantity.mul_value, Quantity.mul_value] at h
  linear_combination h

end Chemlib.ChemicalEngineering.Transport
