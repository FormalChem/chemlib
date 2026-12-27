/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.SpectroscopyAndPhotochemistry.ExcitonCoupling

public import Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units

/-!
# Förster resonance energy transfer

## Physical scope

Weak coupling, point transition dipoles and independent exponential decay channels.
The golden-rule prefactor collects the density of final states and unit conversions.
In the spectroscopic parametrization, donor emission is normalized per wavelength.
The isotropic mean uses independent uniform solid angles for the two dipoles.

Reference: J. R. Lakowicz, *Principles of Fluorescence Spectroscopy*, 3rd ed., Ch. 13.

## ModelAssumptions

- **Domain**: Only positive wavelengths contribute to the spectral integrals.
- **Emission**: The donor emission density is nonnegative on this domain.
- **Absorption**: The acceptor absorption is nonnegative there.
- **Normalization**: The donor emission density integrates to one.
- **Overlap**: The product weighted by the fourth power of wavelength is integrable.
-/

@[expose] public section

namespace Chemlib.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer

noncomputable section

open Real Set Filter MeasureTheory Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy
open scoped RealInnerProductSpace Topology

/-- Euclidean space of real dipole and separation vectors. -/
abbrev Vector3 := EuclideanSpace ℝ (Fin 3)

/-- Signed orientation factor for donor, acceptor and separation directions. -/
def kappa (d a r : Vector3) : ℝ := ⟪d, a⟫ - 3 * ⟪d, r⟫ * ⟪a, r⟫

/-- The squared orientation factor of unit vectors lies between zero and four. -/
theorem kappa_sq_bounds {d a r : Vector3} (hd : ‖d‖ = 1) (ha : ‖a‖ = 1) (hr : ‖r‖ = 1) :
    0 ≤ kappa d a r ^ 2 ∧ kappa d a r ^ 2 ≤ 4 := by
  let v := d - (3 * ⟪d, r⟫) • r
  have hk : kappa d a r = ⟪v, a⟫ := by
    simp [kappa, v, inner_sub_left, real_inner_smul_left, real_inner_comm r a]
  have hproj := abs_real_inner_le_norm d r
  rw [hd, hr, mul_one] at hproj
  have hv : ‖v‖ ^ 2 = 1 + 3 * ⟪d, r⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show v = d - (3 * ⟪d, r⟫) • r from rfl,
      inner_sub_left]
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm r d, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      hd, hr, mul_one, sq_abs]
    ring
  have hp := sq_le_sq' (abs_le.mp hproj).1 (abs_le.mp hproj).2
  have h := abs_real_inner_le_norm v a
  rw [ha, mul_one] at h
  exact ⟨sq_nonneg _, by rw [hk]; nlinarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]⟩

/-- Unit spherical direction with polar angle θ and azimuth φ. -/
def direction (θ φ : ℝ) : Vector3 :=
  WithLp.toLp 2 ![sin θ * cos φ, sin θ * sin φ, cos θ]

private theorem direction_inner (θ φ β ψ : ℝ) :
    ⟪direction θ φ, direction β ψ⟫ =
      sin θ * sin β * cos (φ - ψ) + cos θ * cos β := by
  simp [direction, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three, Real.cos_sub]
  ring

/-- Spherical angles parametrize unit directions. -/
theorem direction_unit (θ φ : ℝ) : ‖direction θ φ‖ = 1 := by
  have h := direction_inner θ φ θ φ
  rw [real_inner_self_eq_norm_sq] at h
  simp only [sub_self, Real.cos_zero, mul_one] at h
  nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg (direction θ φ)]

/-- The separation is the polar axis; φ is the relative azimuth. -/
theorem kappa_spherical (θ β φ : ℝ) :
    kappa (direction θ 0) (direction β φ) (direction 0 0) =
      -2 * cos θ * cos β + sin θ * sin β * cos φ := by
  simp [kappa, direction_inner]
  ring

/-- Three mutually perpendicular directions give zero orientation factor. -/
theorem kappa_sq_orthogonal :
    kappa (direction (π / 2) 0) (direction (π / 2) (π / 2)) (direction 0 0) ^ 2 = 0 := by
  simp [kappa_spherical]

/-- Collinear dipoles along the separation axis attain the upper bound of four. -/
theorem kappa_sq_collinear :
    kappa (direction 0 0) (direction 0 0) (direction 0 0) ^ 2 = 4 := by
  norm_num [kappa_spherical]

private theorem polar_mean (a b : ℝ) :
    (∫ θ in 0..π, sin θ * (a * cos θ ^ 2 + b * sin θ ^ 2)) / 2 = a / 3 + 2 * b / 3 := by
  have h (θ : ℝ) : sin θ * (a * cos θ ^ 2 + b * sin θ ^ 2) =
      a * (sin θ * cos θ ^ 2) + b * sin θ ^ 3 := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Conditional mean over the acceptor solid angle for a fixed donor polar angle. -/
theorem acceptor_mean (θ : ℝ) :
    (∫ β in 0..π, sin β * ((∫ φ in 0..2 * π,
      kappa (direction θ 0) (direction β φ) (direction 0 0) ^ 2) / (2 * π))) / 2 =
      (1 + 3 * cos θ ^ 2) / 3 := by
  simp_rw [kappa_spherical, azimuth_projection_mean]
  have h (β : ℝ) : (-2 * cos θ * cos β) ^ 2 + (sin θ * sin β) ^ 2 / 2 =
      (4 * cos θ ^ 2) * cos β ^ 2 + (sin θ ^ 2 / 2) * sin β ^ 2 := by ring
  simp_rw [h, polar_mean]
  linarith [Real.sin_sq_add_cos_sq θ]

/-- The conditional orientation dependence has the same second Legendre harmonic
as the upstream limiting fluorescence anisotropy. -/
theorem acceptor_mean_anisotropy (θ : ℝ) :
    (∫ β in 0..π, sin β * ((∫ φ in 0..2 * π,
      kappa (direction θ 0) (direction β φ) (direction 0 0) ^ 2) / (2 * π))) / 2 =
      (2 + 5 * limitingAnisotropy θ) / 3 := by
  rw [acceptor_mean, soleillet_perrin]
  ring

/-- The common azimuth integrates to one by axial symmetry. The remaining three
integrals use the two normalized polar measures and the uniform relative azimuth. -/
theorem isotropic_kappa_sq_mean :
    (∫ θ in 0..π, sin θ * ((∫ β in 0..π, sin β * ((∫ φ in 0..2 * π,
      kappa (direction θ 0) (direction β φ) (direction 0 0) ^ 2) / (2 * π))) / 2)) / 2 =
      2 / 3 := by
  simp_rw [acceptor_mean]
  have h (θ : ℝ) : (1 + 3 * cos θ ^ 2) / 3 =
      4 / 3 * cos θ ^ 2 + 1 / 3 * sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [h, polar_mean]
  norm_num

/-- Point-dipole interaction energy with the electrostatic constant absorbed in c. -/
def coupling (c κ μD μA n R : ℝ) := c * κ * μD * μA / (n ^ 2 * R ^ 3)

/-- Weak-coupling golden-rule rate for a real interaction matrix element. -/
def goldenRate (g V : ℝ) := g * |V| ^ 2

/-- Dipole coupling gives an inverse sixth power in the golden-rule rate. -/
theorem goldenRate_coupling (g c κ μD μA n R : ℝ) :
    goldenRate g (coupling c κ μD μA n R) =
      (g * (c * κ * μD * μA) ^ 2 / n ^ 4) / R ^ 6 := by
  simp only [goldenRate, coupling, sq_abs, div_pow, mul_pow, ← pow_mul]
  ring

/-- Förster transfer rate at separation `R`. -/
def transferRate (τ R₀ R : ℝ) := (1 / τ) * (R₀ / R) ^ 6

/-- Calibrating the radius reconciles the golden-rule and Förster rates. -/
theorem goldenRate_eq_transferRate {τ R₀ g c κ μD μA n : ℝ} (hτ : 0 < τ)
    (hcal : R₀ ^ 6 = τ * (g * (c * κ * μD * μA) ^ 2 / n ^ 4)) (R : ℝ) :
    goldenRate g (coupling c κ μD μA n R) = transferRate τ R₀ R := by
  rw [goldenRate_coupling, transferRate, div_pow, hcal]
  field_simp [hτ.ne']

/-- Scaling distance divides the rate by the sixth power of the scale factor. -/
theorem transferRate_scale (τ R₀ R s : ℝ) :
    transferRate τ R₀ (s * R) = transferRate τ R₀ R / s ^ 6 := by
  simp [transferRate, mul_pow, div_eq_mul_inv]
  ring

/-- The transfer rate decreases strictly with positive separation. -/
theorem transferRate_strictAntiOn {τ R₀ : ℝ} (hτ : 0 < τ) (h₀ : 0 < R₀) :
    StrictAntiOn (transferRate τ R₀) (Ioi 0) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_left _ (one_div_pos.mpr hτ)
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_left h₀ hx hxy) (div_nonneg h₀.le hy.le) (by decide)

/-- Donor fluorescence quantum yield is the integrated radiative emission per
initial excitation, with intrinsic lifetime τ and radiative rate kr. -/
def donorYield (kr τ : ℝ) := ∫ t in Ioi 0, decay kr τ t

/-- The donor yield equals the radiative rate times the lifetime. -/
theorem donorYield_eq (kr : ℝ) {τ : ℝ} (hτ : 0 < τ) : donorYield kr τ = kr * τ :=
  intensity_integral kr hτ

/-- Donor emission and acceptor absorption with finite weighted overlap. -/
structure Spectrum where
  /-- Donor emission density per unit wavelength. -/
  emission : ℝ → ℝ
  /-- Acceptor absorption as a function of wavelength. -/
  absorption : ℝ → ℝ
  /-- Emission is nonnegative at positive wavelengths. -/
  emission_nonneg : ∀ x ∈ Ioi 0, 0 ≤ emission x
  /-- Absorption is nonnegative at positive wavelengths. -/
  absorption_nonneg : ∀ x ∈ Ioi 0, 0 ≤ absorption x
  /-- Total emission has unit mass. -/
  normalized : (∫ x in Ioi 0, emission x) = 1
  /-- The weighted spectral overlap has a finite integral. -/
  overlap_integrable : IntegrableOn (fun x => emission x * absorption x * x ^ 4) (Ioi 0)

/-- Spectral overlap weighted by the fourth power of wavelength. -/
def overlap (s : Spectrum) : ℝ := ∫ x in Ioi 0, s.emission x * s.absorption x * x ^ 4

/-- The weighted spectral overlap is nonnegative. -/
theorem overlap_nonneg (s : Spectrum) : 0 ≤ overlap s :=
  setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (mul_nonneg (s.emission_nonneg x hx) (s.absorption_nonneg x hx)) (by positivity)

/-- Positive overlap requires simultaneous emission and absorption on a set of
positive wavelength measure. Contact at a single wavelength contributes zero. -/
theorem overlap_pos_iff (s : Spectrum) :
    0 < overlap s ↔
      0 < volume ((Function.support s.emission ∩ Function.support s.absorption) ∩ Ioi 0) := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => s.emission x * s.absorption x * x ^ 4 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (s.emission_nonneg x hx) (s.absorption_nonneg x hx))
      (by positivity)
  rw [overlap, setIntegral_pos_iff_support_of_nonneg_ae h s.overlap_integrable]
  have he : (Function.support (fun x => s.emission x * s.absorption x * x ^ 4) ∩ Ioi 0) =
      (Function.support s.emission ∩ Function.support s.absorption) ∩ Ioi 0 := by
    ext x
    by_cases hx : 0 < x
    · simp [Set.mem_Ioi, Function.mem_support, hx, hx.ne']
    · simp [Set.mem_Ioi, hx]
  rw [he]

/-- Disjoint emission and absorption supports give zero overlap. -/
theorem overlap_zero_of_disjoint (s : Spectrum)
    (h : Disjoint (Function.support s.emission) (Function.support s.absorption))
      : overlap s = 0 := by
  have he (x : ℝ) : s.emission x * s.absorption x * x ^ 4 = 0 := by
    by_cases hx : s.emission x = 0
    · simp [hx]
    · have ha : s.absorption x = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp h hx hn
      simp [ha]
  simp [overlap, he]

/-- Spectroscopic sixth power of the Förster radius; k is the squared orientation factor. -/
def radiusSixth (C k Φ J n : ℝ) := C * k * Φ * J / n ^ 4

/-- Positive spectral and orientational factors give a positive sixth power of the radius. -/
theorem radiusSixth_pos {C k Φ J n : ℝ} (hC : 0 < C) (hk : 0 < k) (hΦ : 0 < Φ)
    (hJ : 0 < J) (hn : 0 < n) : 0 < radiusSixth C k Φ J n := by unfold radiusSixth; positivity

/-- The sixth power of the radius increases with the squared orientation factor. -/
theorem radiusSixth_orientation_strictMono {C Φ J n : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hJ : 0 < J) (hn : 0 < n) : StrictMono (fun k => radiusSixth C k Φ J n) := by
  intro x y h
  dsimp [radiusSixth]
  gcongr

/-- The sixth power of the radius increases with the donor yield. -/
theorem radiusSixth_yield_strictMono {C k J n : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hJ : 0 < J) (hn : 0 < n) : StrictMono (fun Φ => radiusSixth C k Φ J n) := by
  intro x y h
  dsimp [radiusSixth]
  gcongr

/-- The sixth power of the radius increases with spectral overlap. -/
theorem radiusSixth_overlap_strictMono {C k Φ n : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hΦ : 0 < Φ) (hn : 0 < n) : StrictMono (fun J => radiusSixth C k Φ J n) := by
  intro x y h
  dsimp [radiusSixth]
  gcongr

/-- The sixth power of the radius decreases with positive refractive index. -/
theorem radiusSixth_index_strictAntiOn {C k Φ J : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hΦ : 0 < Φ) (hJ : 0 < J) : StrictAntiOn (radiusSixth C k Φ J) (Ioi 0) := by
  intro x hx y _ hxy
  apply div_lt_div_of_pos_left (by positivity) (pow_pos hx 4)
  exact pow_lt_pow_left₀ hxy hx.le (by decide)

/-- Nonnegative sixth root of the spectroscopic expression. -/
def foersterRadius (C : ℝ) (d a r : Vector3) (kr τ : ℝ) (s : Spectrum) (n : ℝ) :=
  (radiusSixth C (kappa d a r ^ 2) (donorYield kr τ) (overlap s) n) ^ (1 / 6 : ℝ)

/-- Taking the sixth power recovers the spectral formula for the Förster radius. -/
theorem foersterRadius_sixth {C kr τ : ℝ} (hC : 0 ≤ C) (hkr : 0 ≤ kr) (hτ : 0 < τ)
    (d a r : Vector3) (s : Spectrum) (n : ℝ) :
    foersterRadius C d a r kr τ s n ^ 6 =
      C * kappa d a r ^ 2 * donorYield kr τ * overlap s / n ^ 4 := by
  unfold foersterRadius radiusSixth
  have hy : 0 ≤ donorYield kr τ := by rw [donorYield_eq kr hτ]; positivity
  have hJ := overlap_nonneg s
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (by positivity) (by decide : 6 ≠ 0)

/-- Sum the golden-rule contributions of the emission and absorption spectra
in the wavelength representation. -/
def spectralRate (s : Spectrum) (g V : ℝ) :=
  ∫ x in Ioi 0, goldenRate (g * (s.emission x * s.absorption x * x ^ 4)) V

/-- Spectral overlap multiplies the golden-rule prefactor. -/
theorem spectralRate_factor (s : Spectrum) (g V : ℝ) :
    spectralRate s g V = goldenRate (g * overlap s) V := by
  have he (x : ℝ) : goldenRate (g * (s.emission x * s.absorption x * x ^ 4)) V =
      (g * |V| ^ 2) * (s.emission x * s.absorption x * x ^ 4) := by unfold goldenRate; ring
  unfold spectralRate
  simp_rw [he]
  rw [integral_const_mul, goldenRate, overlap]
  ring

/-- The microscopic prefactors and radiative rate fix the convention for C.
The overlap comes from the spectral integral and the sixth power from coupling. -/
theorem spectroscopic_transferRate {C kr τ g c μD μA : ℝ} (hC : 0 ≤ C) (hkr : 0 ≤ kr)
    (hτ : 0 < τ) (d a r : Vector3) (s : Spectrum) (n R : ℝ)
    (hstrength : g * (c * μD * μA) ^ 2 = C * kr) :
    spectralRate s g (coupling c (kappa d a r) μD μA n R) =
      transferRate τ (foersterRadius C d a r kr τ s n) R := by
  rw [spectralRate_factor]
  apply goldenRate_eq_transferRate hτ
  rw [foersterRadius_sixth hC hkr hτ, donorYield_eq kr hτ]
  calc
    _ = τ * (kappa d a r ^ 2 * ((C * kr) * overlap s) / n ^ 4) := by ring
    _ = _ := by rw [← hstrength]; ring

/-- Fraction of excitations transferred to the acceptor. -/
def efficiency (R₀ R : ℝ) := R₀ ^ 6 / (R₀ ^ 6 + R ^ 6)

/-- Total decay rate is the sum of the intrinsic donor rate and transfer rate. -/
def quenchedLifetime (τ k : ℝ) := 1 / (1 / τ + k)

/-- Integrating the transfer flux gives the fraction of decays due to transfer. -/
theorem integrated_transfer_probability {τ k : ℝ} (hτ : 0 < τ) (hk : 0 ≤ k) :
    (∫ t in Ioi 0, decay k (quenchedLifetime τ k) t) = k / (1 / τ + k) := by
  have h : 0 < 1 / τ + k := add_pos_of_pos_of_nonneg (by positivity) hk
  rw [quenchedLifetime, intensity_integral _ (one_div_pos.mpr h)]
  ring

/-- The transfer share of the total decay rate equals the efficiency. -/
theorem efficiency_from_rates {τ R₀ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) :
    transferRate τ R₀ R / (1 / τ + transferRate τ R₀ R) = efficiency R₀ R := by
  unfold transferRate efficiency
  rw [div_pow]
  field_simp [hτ.ne', hR.ne']
  ring

/-- Efficiency equals the fractional shortening of the donor lifetime. -/
theorem efficiency_from_lifetime {τ R₀ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) :
    efficiency R₀ R = 1 - quenchedLifetime τ (transferRate τ R₀ R) / τ := by
  rw [← efficiency_from_rates hτ hR, quenchedLifetime]
  have hk : 0 ≤ transferRate τ R₀ R := by unfold transferRate; positivity
  have hd : 0 < 1 / τ + transferRate τ R₀ R := add_pos_of_pos_of_nonneg (by positivity) hk
  field_simp [hd.ne', hτ.ne']
  ring

/-- For positive distances and radii the efficiency lies strictly between zero and one. -/
theorem efficiency_bounds {R₀ R : ℝ} (h₀ : 0 < R₀) (hR : 0 < R) :
    0 < efficiency R₀ R ∧ efficiency R₀ R < 1 := by
  unfold efficiency
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (pow_pos hR _))⟩

/-- At the Förster radius exactly half the excitations transfer. -/
theorem efficiency_half {R₀ : ℝ} (h₀ : 0 < R₀) : efficiency R₀ R₀ = 1 / 2 := by
  unfold efficiency
  field_simp [h₀.ne']
  ring

/-- Transfer efficiency decreases strictly with positive separation. -/
theorem efficiency_strictAntiOn {R₀ : ℝ} (h₀ : 0 < R₀) :
    StrictAntiOn (efficiency R₀) (Ioi 0) := by
  intro x hx y _ hxy
  apply div_lt_div_of_pos_left (pow_pos h₀ _) (add_pos (pow_pos h₀ _) (pow_pos hx _))
  exact add_lt_add_right (pow_lt_pow_left₀ hxy hx.le (by decide)) _

/-- Transfer efficiency approaches one as separation decreases to zero. -/
theorem efficiency_zero_limit {R₀ : ℝ} (h₀ : 0 < R₀) :
    Tendsto (efficiency R₀) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (efficiency R₀) 0 := by
    unfold efficiency
    fun_prop (disch := positivity)
  simpa [efficiency, h₀.ne'] using (hc.continuousWithinAt (s := Ioi 0)).tendsto

/-- Transfer efficiency approaches zero at large separation. -/
theorem efficiency_infinity_limit (R₀ : ℝ) :
    Tendsto (efficiency R₀) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 6 ≠ 0))

private theorem denom_pos {R₀ : ℝ} (h₀ : 0 < R₀) (x : ℝ) : 0 < R₀ ^ 6 + x ^ 6 := by positivity

/-- Differentiating the efficiency gives its sensitivity to distance. -/
theorem efficiency_hasDerivAt {R₀ : ℝ} (h₀ : 0 < R₀) (x : ℝ) :
    HasDerivAt (efficiency R₀) (-6 * R₀ ^ 6 * x ^ 5 / (R₀ ^ 6 + x ^ 6) ^ 2) x := by
  have h := (hasDerivAt_const x (R₀ ^ 6)).div
    (((hasDerivAt_id x).pow 6).const_add (R₀ ^ 6)) (denom_pos h₀ x).ne'
  convert h using 1
  · rfl
  · dsimp
    ring

/-- The second derivative gives the curvature of the efficiency profile. -/
theorem efficiency_second_deriv {R₀ : ℝ} (h₀ : 0 < R₀) (x : ℝ) :
    deriv (deriv (efficiency R₀)) x =
      6 * R₀ ^ 6 * x ^ 4 * (7 * x ^ 6 - 5 * R₀ ^ 6) / (R₀ ^ 6 + x ^ 6) ^ 3 := by
  rw [show deriv (efficiency R₀) = _ from funext (fun y => (efficiency_hasDerivAt h₀ y).deriv)]
  have h := ((((hasDerivAt_id x).pow 5).const_mul (-6 * R₀ ^ 6)).div
    ((((hasDerivAt_id x).pow 6).const_add (R₀ ^ 6)).pow 2) (pow_ne_zero 2 (denom_pos h₀ x).ne'))
  convert h.deriv using 1
  · rfl
  · dsimp
    field_simp [(denom_pos h₀ x).ne']
    ring

/-- Separation where the efficiency curve changes concavity. -/
def inflectionRadius (R₀ : ℝ) := (5 / 7 : ℝ) ^ (1 / 6 : ℝ) * R₀

private theorem inflectionRadius_pos {R₀ : ℝ} (h₀ : 0 < R₀) : 0 < inflectionRadius R₀ := by
  unfold inflectionRadius
  positivity

private theorem inflectionRadius_pow (R₀ : ℝ) :
    inflectionRadius R₀ ^ 6 = 5 / 7 * R₀ ^ 6 := by
  rw [inflectionRadius, mul_pow, one_div (6 : ℝ)]
  congr 1
  exact Real.rpow_inv_natCast_pow (by norm_num) (by decide : 6 ≠ 0)

/-- Signed curvature on both sides and the unique zero on the physical half-line. -/
theorem efficiency_inflection {R₀ x : ℝ} (h₀ : 0 < R₀) (hx : 0 < x) :
    (deriv (deriv (efficiency R₀)) x < 0 ↔ x < inflectionRadius R₀) ∧
    (deriv (deriv (efficiency R₀)) x = 0 ↔ x = inflectionRadius R₀) ∧
    (0 < deriv (deriv (efficiency R₀)) x ↔ inflectionRadius R₀ < x) := by
  rw [efficiency_second_deriv h₀]
  have hi := inflectionRadius_pos h₀
  have hd := pow_pos (denom_pos h₀ x) 3
  have hp : 0 < 6 * R₀ ^ 6 * x ^ 4 := by positivity
  rw [← pow_lt_pow_iff_left₀ hx.le hi.le (by decide : 6 ≠ 0),
      ← pow_left_inj₀ hx.le hi.le (by decide : 6 ≠ 0),
      ← pow_lt_pow_iff_left₀ hi.le hx.le (by decide : 6 ≠ 0), inflectionRadius_pow]
  have hneg (b : ℝ) : 6 * R₀ ^ 6 * x ^ 4 * b < 0 ↔ b < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hp (b := b) (c := 0))
  simp only [div_lt_iff₀ hd, zero_mul, div_eq_zero_iff, hd.ne', or_false,
    div_pos_iff_of_pos_right hd, hneg, mul_eq_zero, hp.ne', false_or,
    mul_pos_iff_of_pos_left hp]
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

/-- Unique maximum of the absolute slope in the ordinary distance coordinate. -/
theorem efficiency_distance_sensitivity_max {R₀ x : ℝ} (h₀ : 0 < R₀) (hx : 0 < x)
    (hne : x ≠ inflectionRadius R₀) :
    |deriv (efficiency R₀) x| < |deriv (efficiency R₀) (inflectionRadius R₀)| := by
  have hi := inflectionRadius_pos h₀
  have hs (z : ℝ) (hz : 0 < z) : deriv (efficiency R₀) z ≤ 0 := by
    rw [(efficiency_hasDerivAt h₀ z).deriv]
    simp only [neg_mul, neg_div, neg_nonpos]
    positivity
  rw [abs_of_nonpos (hs x hx), abs_of_nonpos (hs _ hi), neg_lt_neg_iff]
  have hc : Continuous (deriv (efficiency R₀)) := by
    rw [show deriv (efficiency R₀) = _ from funext (fun y => (efficiency_hasDerivAt h₀ y).deriv)]
    fun_prop (disch := intro x; exact pow_ne_zero _ (denom_pos h₀ x).ne')
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictAntiOn (deriv (efficiency R₀)) (Ioc 0 (inflectionRadius R₀)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) hc.continuousOn
      rw [interior_Ioc]
      exact fun z hz => (efficiency_inflection h₀ hz.1).1.mpr hz.2
    exact hm ⟨hx, h.le⟩ ⟨hi, le_rfl⟩ h
  · have hm : StrictMonoOn (deriv (efficiency R₀)) (Ici (inflectionRadius R₀)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      rw [interior_Ici]
      exact fun z hz => (efficiency_inflection h₀ (hi.trans hz)).2.2.mpr hz
    exact hm self_mem_Ici (mem_Ici.mpr h.le) h

/-- Logarithmic distance coordinate u = ln R. -/
theorem efficiency_log_deriv {R₀ R : ℝ} (h₀ : 0 < R₀) (hR : 0 < R) :
    |deriv (fun u => efficiency R₀ (exp u)) (log R)| =
      6 * R₀ ^ 6 * R ^ 6 / (R₀ ^ 6 + R ^ 6) ^ 2 := by
  change |deriv (efficiency R₀ ∘ exp) (log R)| = _
  rw [((efficiency_hasDerivAt h₀ _).comp (log R) (Real.hasDerivAt_exp _)).deriv, Real.exp_log hR]
  simp only [neg_mul, neg_div, abs_neg]
  rw [abs_of_nonneg (by positivity)]
  ring

/-- Log-distance sensitivity attains its maximum of three halves at the Förster radius. -/
theorem efficiency_log_sensitivity_max {R₀ R : ℝ} (h₀ : 0 < R₀) (hR : 0 < R) :
    |deriv (fun u => efficiency R₀ (exp u)) (log R)| ≤ 3 / 2 ∧
    (|deriv (fun u => efficiency R₀ (exp u)) (log R)| = 3 / 2 ↔ R = R₀) := by
  rw [efficiency_log_deriv h₀ hR]
  have hd := sq_pos_of_pos (denom_pos h₀ R)
  rw [div_le_iff₀ hd, div_eq_iff hd.ne']
  constructor
  · nlinarith [sq_nonneg (R ^ 6 - R₀ ^ 6)]
  constructor
  · intro h
    apply (pow_left_inj₀ hR.le h₀.le (by decide : 6 ≠ 0)).mp
    nlinarith [sq_nonneg (R ^ 6 - R₀ ^ 6)]
  · rintro rfl
    ring

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Golden-rule rate for a density of final states per unit energy, using h rather than ℏ. -/
def goldenFrequency (p : PlanckConstant) (ρ : Quantity (-Energy)) (V : Quantity Energy) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq)
    (((4 * π ^ 2 : ℝ) • ρ / (⟨p.h⟩ : Quantity Action)) * V.abs.pow 2)

/-- Under this convention the golden-rule prefactor is 4π² times the state density over h. -/
@[chemlib_simp] theorem goldenFrequency_value (p : PlanckConstant) (ρ : Quantity (-Energy))
    (V : Quantity Energy) :
    (goldenFrequency p ρ V).value = goldenRate (4 * π ^ 2 * ρ.value / p.h) V.value := rfl

/-- At positive density the golden-rule transfer channel closes exactly at zero coupling. -/
theorem goldenFrequency_eq_zero_iff (p : PlanckConstant) {ρ : Quantity (-Energy)}
    (hρ : 0 < ρ.value) (V : Quantity Energy) : goldenFrequency p ρ V = 0 ↔ V = 0 := by
  have hg : 0 < 4 * π ^ 2 * ρ.value / p.h := div_pos (by positivity) p.h_pos
  rw [← Quantity.value_injective.eq_iff, goldenFrequency_value, Quantity.zero_value,
    ← Quantity.value_injective.eq_iff (a := V)]
  simp [goldenRate, hg.ne']

/-- The square of a resonant dimer splitting determines the golden-rule rate. -/
theorem golden_from_splitting (g e j : ℝ) :
    goldenRate g j = g * (ExcitonCoupling.gap e e j / 2) ^ 2 := by
  rw [goldenRate, ExcitonCoupling.resonant_gap]
  ring

end

end Chemlib.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer
