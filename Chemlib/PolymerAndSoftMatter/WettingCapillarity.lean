/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Thermodynamics.LegendreStability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Static wetting and capillarity

The solid is smooth, rigid and chemically homogeneous. The interfacial tensions
are constant. The drop has negligible gravity on its own length scale. Contact
line hysteresis, line tension and roughness are excluded. For a narrow vertical
tube, gravity enters separately through the hydrostatic head of the column.
For positive contact cosine the meniscus is a spherical cap. The outward unit
normal of the sphere fixes the curvature sign for gas minus liquid pressure.
The cap model neglects hydrostatic variation across the meniscus itself.

Reference: de Gennes, Brochard-Wyart and Quere, Capillarity and Wetting
Phenomena (2004), Ch. 2.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (16 local fields — `sv`, `sl`, `lv`, `density`,
  `gravity`, `radius`, `height`, `pressureJump`, `curvature`, `tension_pos`, `density_pos`,
  `gravity_pos`, `radius_pos`, `wall_projection`, `hydrostatic`, `stationary`; no parent).
- **Physical idealizations**: Constant tensions describe a homogeneous rigid wall and a static
  liquid interface.
- **Validity regime**: Use positive liquid–vapor tension, density, gravity and tube radius. A real
  Young angle requires a normalized tension difference in `[-1,1]`.
- **Failure modes**: With zero gravity the hydrostatic equation no longer determines height from
  pressure.
- **Regime-independent results**: The film energy change is minus area times spreading coefficient
  independently of the tube geometry.
-/

namespace Chemlib.PolymerAndSoftMatter.WettingCapillarity

noncomputable section

/-- Excess energy per unit contact-line length. Advancing by x replaces a strip
of solid-vapor area by solid-liquid area. The liquid-vapor area follows a
volume-preserving deformation with area change given by the function a. -/
def contactEnergy (sv sl lv : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  sl * x - sv * x + lv * a x

/-- The tangential projection of the liquid-vapor interface gives the rate
cos(theta) for its area under unit advance of the contact line. -/
theorem contactEnergy_firstVariation {sv sl lv θ : ℝ} {a : ℝ → ℝ}
    (ha : HasDerivAt a (Real.cos θ) 0) :
    HasDerivAt (contactEnergy sv sl lv a) (sl - sv + lv * Real.cos θ) 0 := by
  unfold contactEnergy
  simpa only [Pi.add_def, Pi.sub_def, mul_one, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).const_mul sl).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul sv)).add (ha.const_mul lv)

theorem youngEquation_of_localMin {sv sl lv θ : ℝ} {a : ℝ → ℝ}
    (ha : HasDerivAt a (Real.cos θ) 0) (hm : IsLocalMin (contactEnergy sv sl lv a) 0) :
    sv - sl = lv * Real.cos θ := by
  linarith [hm.hasDerivAt_eq_zero (contactEnergy_firstVariation ha)]

/-- The principal angle, including saturation at either endpoint. -/
def contactAngle (sv sl lv : ℝ) : ℝ := Real.arccos ((sv - sl) / lv)

theorem contactAngle_of_localMin {sv sl lv θ : ℝ} {a : ℝ → ℝ}
    (hlv : 0 < lv) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (ha : HasDerivAt a (Real.cos θ) 0) (hm : IsLocalMin (contactEnergy sv sl lv a) 0) :
    contactAngle sv sl lv = θ := by
  simp [contactAngle, youngEquation_of_localMin ha hm, hlv.ne', Real.arccos_cos hθ.1 hθ.2]

/-- Solid–vapor tension minus the cost of the two film interfaces. -/
def spreadingCoefficient (sv sl lv : ℝ) : ℝ := sv - (sl + lv)

/-- Energy change on covering area A of dry solid with a flat film. -/
def filmEnergyChange (sv sl lv A : ℝ) : ℝ := sl * A + lv * A - sv * A

/-- A film of any strictly positive area has nonpositive energy change. -/
def CompleteWetting (sv sl lv : ℝ) : Prop := ∀ A > 0, filmEnergyChange sv sl lv A ≤ 0

theorem filmEnergyChange_eq (sv sl lv A : ℝ) :
    filmEnergyChange sv sl lv A = -spreadingCoefficient sv sl lv * A := by
  unfold filmEnergyChange spreadingCoefficient
  ring

theorem completeWetting_iff (sv sl lv : ℝ) :
    (CompleteWetting sv sl lv ↔ 0 ≤ spreadingCoefficient sv sl lv) ∧
    (CompleteWetting sv sl lv ↔ sl + lv ≤ sv) := by
  have hc : CompleteWetting sv sl lv ↔ sl + lv ≤ sv := by
    constructor
    · intro h
      simpa [filmEnergyChange] using (sub_nonpos.mp (h 1 one_pos))
    · intro h A hA
      rw [filmEnergyChange_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h)) hA.le
  exact ⟨hc.trans sub_nonneg.symm, hc⟩

theorem completeWetting_iff_angle_zero {sv sl lv : ℝ} (hlv : 0 < lv) :
    CompleteWetting sv sl lv ↔ contactAngle sv sl lv = 0 := by
  rw [(completeWetting_iff sv sl lv).2, contactAngle, Real.arccos_eq_zero, le_div_iff₀ hlv]
  constructor <;> intro h <;> linarith

/-- Partial wetting excludes both a spreading film and complete drying. -/
theorem partialWetting_iff {sv sl lv : ℝ} (hlv : 0 < lv) :
    (0 < contactAngle sv sl lv ∧ contactAngle sv sl lv < Real.pi) ↔
      spreadingCoefficient sv sl lv < 0 ∧ sl < sv + lv := by
  rw [contactAngle, Real.arccos_pos, Real.arccos_lt_pi, div_lt_iff₀ hlv, lt_div_iff₀ hlv]
  unfold spreadingCoefficient
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem youngEquation_of_partialWetting {sv sl lv : ℝ} (hlv : 0 < lv)
    (hS : spreadingCoefficient sv sl lv < 0) (hw : sl < sv + lv) :
    sv - sl = lv * Real.cos (contactAngle sv sl lv) := by
  unfold spreadingCoefficient at hS
  rw [contactAngle, Real.cos_arccos ((le_div_iff₀ hlv).mpr (by linarith))
    ((div_le_iff₀ hlv).mpr (by linarith))]
  field_simp

/-- Area density of a parallel surface per unit original area. A normal
offset t scales the two principal lengths by 1 + k1*t and 1 + k2*t. -/
def parallelArea (k₁ k₂ t : ℝ) : ℝ := (1 + k₁ * t) * (1 + k₂ * t)

/-- Oriented volume swept per unit original area, the primitive of the area
density vanishing at zero displacement. -/
def sweptVolume (k₁ k₂ t : ℝ) : ℝ := t + (k₁ + k₂) * t^2 / 2 + k₁ * k₂ * t^3 / 3

theorem parallelArea_firstVariation (k₁ k₂ : ℝ) :
    HasDerivAt (parallelArea k₁ k₂) (k₁ + k₂) 0 := by
  unfold parallelArea
  have factor (k : ℝ) : HasDerivAt (fun t : ℝ => 1 + k * t) k 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul k).const_add 1)
  simpa [Pi.mul_def] using (factor k₁).mul (factor k₂)

theorem sweptVolume_hasDerivAt (k₁ k₂ t : ℝ) :
    HasDerivAt (sweptVolume k₁ k₂) (parallelArea k₁ k₂ t) t := by
  unfold sweptVolume
  have hd := ((hasDerivAt_id t).add
    (((hasDerivAt_pow 2 t).const_mul (k₁ + k₂)).div_const 2)).add
      (((hasDerivAt_pow 3 t).const_mul (k₁ * k₂)).div_const 3)
  apply hd.congr_deriv
  simp [parallelArea]
  ring

/-- Interfacial energy minus the work of the oriented pressure jump. -/
def normalEnergy (lv dp k₁ k₂ t : ℝ) : ℝ :=
  lv * parallelArea k₁ k₂ t - dp * sweptVolume k₁ k₂ t

theorem normalEnergy_firstVariation (lv dp k₁ k₂ : ℝ) :
    HasDerivAt (normalEnergy lv dp k₁ k₂) (lv * (k₁ + k₂) - dp) 0 := by
  unfold normalEnergy
  simpa [Pi.sub_def, parallelArea] using
    (((parallelArea_firstVariation k₁ k₂).const_mul lv).sub
      ((sweptVolume_hasDerivAt k₁ k₂ 0).const_mul dp))

theorem youngLaplace_iff_stationary (lv dp k₁ k₂ : ℝ) :
    deriv (normalEnergy lv dp k₁ k₂) 0 = 0 ↔ dp = lv * (k₁ + k₂) := by
  rw [(normalEnergy_firstVariation lv dp k₁ k₂).deriv, sub_eq_zero, eq_comm]

/-- Signed finite principal radii give reciprocal principal curvatures. -/
theorem youngLaplace_principalRadii {lv dp R₁ R₂ k₁ k₂ : ℝ}
    (h₁ : R₁ * k₁ = 1) (h₂ : R₂ * k₂ = 1)
    (hs : deriv (normalEnergy lv dp k₁ k₂) 0 = 0) :
    dp = lv * (1 / R₁ + 1 / R₂) := by
  have invRadius (r k : ℝ) (h : r * k = 1) : 1 / r = k := by
    apply (div_eq_iff (left_ne_zero_of_mul_eq_one h)).mpr
    rw [mul_comm, h]
  rw [invRadius _ _ h₁, invRadius _ _ h₂]
  exact (youngLaplace_iff_stationary ..).mp hs

theorem youngLaplace_sphere {lv dp R : ℝ} (hR : 0 < R)
    (hs : deriv (normalEnergy lv dp (1 / R) (1 / R)) 0 = 0) :
    dp = 2 * lv / R := by
  have hk : R * (1 / R) = 1 := by field_simp
  rw [youngLaplace_principalRadii hk hk hs]
  ring

/-- In a narrow circular tube choose the pressure orientation gas minus
liquid. The spherical meniscus has equal signed curvatures k and its wall
projection gives r*k = cos(theta), including the flat meniscus at 90 degrees. -/
theorem jurin_height {lv dp k θ ρ g r h : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hr : 0 < r)
    (hs : deriv (normalEnergy lv dp k k) 0 = 0) (hwall : r * k = Real.cos θ)
    (hhead : dp = ρ * g * h) :
    h = 2 * lv * Real.cos θ / (ρ * g * r) := by
  have hp := (youngLaplace_iff_stationary ..).mp hs
  apply (eq_div_iff (mul_pos (mul_pos hρ hg) hr).ne').mpr
  rw [← hwall]
  linear_combination r * (hp - hhead)

/-- Extension of the outward unit normal of the sphere of radius R centered at zero. -/
def sphereNormal (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  R⁻¹ • x

/-- The wall point in the meridian plane lies on the sphere and its normal projects
onto the radial wall direction with cosine θ. The derivative of the normal extension
scales every vector, hence also both principal tangent directions, by cos θ / r. -/
theorem sphericalMeniscus_geometry {r θ : ℝ} (hr : 0 < r) (hθ : 0 < Real.cos θ) :
    let R := r / Real.cos θ
    let wall : EuclideanSpace ℝ (Fin 3) := !₂[r, 0, -R * Real.sin θ]
    ‖wall‖ = R ∧ sphereNormal R wall 0 = Real.cos θ ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = R →
      ‖sphereNormal R x‖ = 1 ∧ ∀ v, fderiv ℝ (sphereNormal R) x v = (Real.cos θ / r) • v := by
  intro R wall
  have hR : 0 < R := div_pos hr hθ
  have hw : R * Real.cos θ = r := div_mul_cancel₀ _ hθ.ne'
  refine ⟨?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    change Real.sqrt (‖r‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖-R * Real.sin θ‖ ^ 2) = R
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have he : r ^ 2 + (-R * Real.sin θ) ^ 2 = R ^ 2 := by
      calc
        _ = (R * Real.cos θ) ^ 2 + (-R * Real.sin θ) ^ 2 := by rw [hw]
        _ = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [he, Real.sqrt_sq hR.le]
  · change R⁻¹ * r = Real.cos θ
    rw [← hw, inv_mul_cancel_left₀ hR.ne']
  · rw [sphereNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx,
      inv_mul_cancel₀ hR.ne']
  · intro v
    have hd : HasFDerivAt (sphereNormal R)
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    rw [hd.fderiv, smul_apply, ContinuousLinearMap.id_apply, inv_div]

/-- At a point on the spherical cap both principal curvatures (eigenvalues of the
normal differential) are fixed by the tube geometry. Young–Laplace stationarity
then gives the wall projection of mean curvature and Jurin's hydrostatic height. -/
theorem sphericalMeniscus_jurin {r θ ρ g lv dp h k₁ k₂ : ℝ}
    {x v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hθ : 0 < Real.cos θ) (hρ : 0 < ρ) (hg : 0 < g)
    (hx : ‖x‖ = r / Real.cos θ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hk₁ : fderiv ℝ (sphereNormal (r / Real.cos θ)) x v₁ = k₁ • v₁)
    (hk₂ : fderiv ℝ (sphereNormal (r / Real.cos θ)) x v₂ = k₂ • v₂)
    (hs : deriv (normalEnergy lv dp k₁ k₂) 0 = 0) (hhead : dp = ρ * g * h) :
    k₁ = Real.cos θ / r ∧ k₂ = Real.cos θ / r ∧ r * ((k₁ + k₂) / 2) = Real.cos θ ∧
      h = 2 * lv * Real.cos θ / (ρ * g * r) := by
  have hnormal := ((sphericalMeniscus_geometry hr hθ).2.2 x hx).2
  have h₁ : k₁ = Real.cos θ / r := smul_left_injective ℝ hv₁ (hk₁.symm.trans (hnormal v₁))
  have h₂ : k₂ = Real.cos θ / r := smul_left_injective ℝ hv₂ (hk₂.symm.trans (hnormal v₂))
  subst k₁ k₂
  exact ⟨rfl, rfl, by field_simp; norm_num,
    jurin_height hρ hg hr hs (mul_div_cancel₀ _ hr.ne') hhead⟩

/-- Static tube data with the material contact angle and a hydrostatic column. -/
structure ModelAssumptions where
  /-- Solid–vapor interfacial tension. -/
  sv : ℝ
  /-- Solid–liquid interfacial tension. -/
  sl : ℝ
  /-- Liquid–vapor interfacial tension. -/
  lv : ℝ
  /-- Liquid density in the hydrostatic balance. -/
  density : ℝ
  /-- Gravitational acceleration. -/
  gravity : ℝ
  /-- Inner radius of the capillary. -/
  radius : ℝ
  /-- Signed capillary rise. -/
  height : ℝ
  /-- Pressure difference across the interface. -/
  pressureJump : ℝ
  /-- Signed curvature entering the pressure balance. -/
  curvature : ℝ
  tension_pos : 0 < lv
  density_pos : 0 < density
  gravity_pos : 0 < gravity
  radius_pos : 0 < radius
  wall_projection : radius * curvature = Real.cos (contactAngle sv sl lv)
  hydrostatic : pressureJump = density * gravity * height
  stationary : deriv (normalEnergy lv pressureJump curvature curvature) 0 = 0

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    (CompleteWetting m.sv m.sl m.lv ↔ contactAngle m.sv m.sl m.lv = 0) ∧
    m.pressureJump = m.lv * (m.curvature + m.curvature) ∧
    m.height = 2 * m.lv * Real.cos (contactAngle m.sv m.sl m.lv) /
      (m.density * m.gravity * m.radius) :=
  ⟨completeWetting_iff_angle_zero m.tension_pos,
   (youngLaplace_iff_stationary ..).mp m.stationary,
   jurin_height m.density_pos m.gravity_pos m.radius_pos m.stationary
     m.wall_projection m.hydrostatic⟩

end

/-- A partially wetting tube with contact angle π/3 and positive capillary rise. -/
theorem nontrivial_capillary_rise_witness :
    ∃ m : ModelAssumptions, contactAngle m.sv m.sl m.lv = Real.pi / 3 ∧
      Real.cos (contactAngle m.sv m.sl m.lv) = 1 / 2 ∧ 0 < m.height := by
  have ha : contactAngle 2 1 2 = Real.pi / 3 := by
    rw [contactAngle, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  refine ⟨{
    sv := 2
    sl := 1
    lv := 2
    density := 1
    gravity := 1
    radius := 1
    height := 2
    pressureJump := 2
    curvature := 1 / 2
    tension_pos := by norm_num
    density_pos := one_pos
    gravity_pos := one_pos
    radius_pos := one_pos
    wall_projection := by rw [ha, Real.cos_pi_div_three, one_mul]
    hydrostatic := by norm_num
    stationary := (youngLaplace_iff_stationary ..).2 (by norm_num) },
    ha, by rw [ha, Real.cos_pi_div_three], by norm_num⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    sv := 1
    sl := 1
    lv := 1
    density := 1
    gravity := 1
    radius := 1
    height := 0
    pressureJump := 0
    curvature := 0
    tension_pos := zero_lt_one
    density_pos := zero_lt_one
    gravity_pos := zero_lt_one
    radius_pos := zero_lt_one
    wall_projection := by simp [contactAngle]
    hydrostatic := by norm_num
    stationary := (youngLaplace_iff_stationary ..).2 (by norm_num) }⟩

end Chemlib.PolymerAndSoftMatter.WettingCapillarity
