/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.SurfaceAndCatalysis.SiteBlocking
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Foundations.Units
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Metal dispersion and crystallite size

For monodisperse spheres the continuous exposed and total atom counts are area per
surface-atom footprint and volume per atomic volume, respectively. Counts need not be
integers. Catalyst-mass rates use a metal mass fraction, a metal molar mass, and
turnover frequency (events per exposed atom per unit time). Chemisorption assumes
saturation of the accessible metal with a known adsorbate-to-site ratio.

Two qualifications to the continuum estimate matter. At positive diameter the right limit of
dispersion is one exactly at the critical diameter. Equating particle volume to one
atomic volume does not ensure this calibration: a unit-diameter sphere with atomic
volume π/6 and footprint 2π has dispersion 1/2. Also, metal loading divided by molar
mass gives moles per catalyst mass; converting this to atoms requires multiplication
by Avogadro's constant. Division gives a different result whenever exposed loading
is nonzero. The continuum laws apply physically only when the exposed count does
not exceed the total count.

## Physical scope

- **Physical idealizations**: Identical spherical crystallites have continuous volume and surface
  atom counts.
- **Validity regime**: Positive geometric scales and a surface count at most the total keep
  dispersion in `(0,1]`.
- **Failure modes**: Below the critical diameter the continuous formula predicts more exposed
  atoms than total atoms.
- **Regime-independent results**: The area-to-volume ratio is six divided by positive diameter
  independently of atomic packing.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.MetalDispersion

noncomputable section

open Chemlib.Foundations.Units (avogadroConstant avogadroConstant_pos)
open Filter Set
open scoped Topology

/-- Surface area and volume use the sphere diameter as length coordinate. -/
def sphereArea (d : ℝ) : ℝ := Real.pi * d ^ 2
/-- Volume of a sphere of diameter `d`. -/
def sphereVolume (d : ℝ) : ℝ := Real.pi * d ^ 3 / 6

/-- Surface area divided by the footprint of one exposed atom. -/
def surfaceAtoms (a d : ℝ) : ℝ := sphereArea d / a
/-- Particle volume divided by the volume per atom. -/
def totalAtoms (v d : ℝ) : ℝ := sphereVolume d / v
/-- Ratio of exposed to total atom counts. -/
def dispersion (v a d : ℝ) : ℝ := surfaceAtoms a d / totalAtoms v d
/-- Diameter at which the continuous model gives unit dispersion. -/
def criticalDiameter (v a : ℝ) : ℝ := 6 * v / a

/-- Surface area per unit metal mass at metal mass density ρ. -/
def specificSurfaceArea (ρ d : ℝ) : ℝ := sphereArea d / (ρ * sphereVolume d)

/-- Multiply sites per particle by particles per catalyst mass. The mass of one
particle is its atom count times the molar mass divided by Avogadro's constant. -/
def exposedPerMass (v a d loading molarMass : ℝ) : ℝ :=
  surfaceAtoms a d * (loading / (totalAtoms v d * molarMass / avogadroConstant.value))

/-- Saturated uptake in adsorbate molecules per catalyst mass; σ is molecules per site. -/
def uptake (σ v a d loading molarMass : ℝ) : ℝ :=
  σ * exposedPerMass v a d loading molarMass

/-- Events per unit catalyst mass and time for a size-dependent per-site frequency. -/
def massRate (tof : ℝ → ℝ) (v a d loading molarMass : ℝ) : ℝ :=
  tof d * exposedPerMass v a d loading molarMass

theorem sphereArea_div_volume {d : ℝ} (hd : 0 < d) :
    sphereArea d / sphereVolume d = 6 / d := by
  unfold sphereArea sphereVolume
  field_simp [Real.pi_ne_zero, hd.ne']

theorem dispersion_eq {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    dispersion v a d = 6 * v / (a * d) := by
  unfold dispersion surfaceAtoms totalAtoms sphereArea sphereVolume
  field_simp [Real.pi_ne_zero, hv.ne', ha.ne', hd.ne']

private theorem dispersion_eq_critical_div {v a d : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    dispersion v a d = criticalDiameter v a / d := by
  rw [dispersion_eq hv ha hd, criticalDiameter, div_div]

private theorem critical_pos {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    0 < criticalDiameter v a := div_pos (mul_pos (by norm_num) hv) ha

theorem dispersion_strictAntiOn {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    StrictAntiOn (dispersion v a) (Ioi 0) := by
  intro x hx y hy hxy
  rw [dispersion_eq_critical_div hv ha hx, dispersion_eq_critical_div hv ha hy]
  exact div_lt_div_of_pos_left (critical_pos hv ha) hx hxy

theorem dispersion_le_one_iff {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    dispersion v a d ≤ 1 ↔ criticalDiameter v a ≤ d := by
  rw [dispersion_eq_critical_div hv ha hd, div_le_one hd]

/-- Limiting dispersion on approach from larger crystallites singles out exactly
one positive diameter, even if an independently chosen atomic diameter differs. -/
theorem dispersion_tendsto_one_iff {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (dispersion v a) (𝓝[>] b) (𝓝 1) ↔ b = criticalDiameter v a := by
  have hlim : Tendsto (dispersion v a) (𝓝[>] b) (𝓝 (criticalDiameter v a / b)) := by
    apply (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hb.ne').congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (dispersion_eq_critical_div hv ha (hb.trans hx)).symm
  constructor
  · intro h
    have he := (div_eq_iff hb.ne').mp (tendsto_nhds_unique hlim h)
    simpa using he.symm
  · rintro rfl
    simpa [div_self (critical_pos hv ha).ne'] using hlim

theorem dispersion_tendsto_zero {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    Tendsto (dispersion v a) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => criticalDiameter v a / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  exact (dispersion_eq_critical_div hv ha hd).symm

/-- One atom by volume and an admissible surface fraction strictly below unity. -/
theorem singleAtomVolume_counterexample :
    totalAtoms (Real.pi / 6) 1 = 1 ∧ dispersion (Real.pi / 6) (2 * Real.pi) 1 = 1 / 2 := by
  constructor
  · simp [totalAtoms, sphereVolume, Real.pi_ne_zero]
  · rw [dispersion_eq (by positivity) (by positivity) (by norm_num)]
    field_simp [Real.pi_ne_zero]

theorem specificSurfaceArea_eq (ρ : ℝ) {d : ℝ} (hd : 0 < d) :
    specificSurfaceArea ρ d = 6 / (ρ * d) := by
  unfold specificSurfaceArea
  rw [mul_comm ρ, ← div_div, sphereArea_div_volume hd, div_div, mul_comm d ρ]

/-- Counting particles per mass gives the product of the exposed molar amount and
the (dimensioned) Avogadro constant from Foundations.Units. -/
theorem exposedPerMass_eq (v a d loading molarMass : ℝ) :
    exposedPerMass v a d loading molarMass =
      dispersion v a d * loading / molarMass * avogadroConstant.value := by
  simp only [exposedPerMass, dispersion, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- For positive molar mass the catalogue's division formula agrees with the count
exactly at zero exposed loading. In particular any positive exposed loading refutes it. -/
theorem avogadro_division_iff {v a d loading molarMass : ℝ} (hM : 0 < molarMass) :
    exposedPerMass v a d loading molarMass =
      dispersion v a d * loading / molarMass / avogadroConstant.value ↔
      dispersion v a d * loading = 0 := by
  rw [exposedPerMass_eq]
  have hN : 1 < avogadroConstant.value := by norm_num [avogadroConstant]
  let x := dispersion v a d * loading / molarMass
  change x * avogadroConstant.value = x / avogadroConstant.value ↔ _
  rw [eq_div_iff avogadroConstant_pos.ne', mul_assoc]
  constructor
  · intro h
    have hz : x * (avogadroConstant.value * avogadroConstant.value - 1) = 0 := by
      rw [mul_sub, h, mul_one, sub_self]
    have hsq : 1 < avogadroConstant.value * avogadroConstant.value := by nlinarith
    have hx := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hsq.ne')
    exact (div_eq_zero_iff.mp hx).resolve_right hM.ne'
  · intro hz
    simp [x, hz]

/-- The unit-loading, unit-molar-mass normalization gives half a mole of exposed
atoms per catalyst mass in the preceding single-atom-volume example. -/
private theorem avogadro_division_counterexample :
    exposedPerMass (Real.pi / 6) (2 * Real.pi) 1 1 1 ≠
      dispersion (Real.pi / 6) (2 * Real.pi) 1 * 1 / 1 / avogadroConstant.value := by
  rw [ne_eq, avogadro_division_iff (by norm_num), singleAtomVolume_counterexample.2]
  norm_num

/-- Recover dispersion by converting saturated uptake back to exposed sites and
normalizing by total metal atoms per catalyst mass. -/
theorem dispersion_from_chemisorption {σ loading molarMass : ℝ} (v a d : ℝ)
    (hσ : 0 < σ) (hw : 0 < loading) (hM : 0 < molarMass) :
    uptake σ v a d loading molarMass / σ / (loading / molarMass * avogadroConstant.value) =
      dispersion v a d := by
  rw [uptake, exposedPerMass_eq]
  field_simp [hσ.ne', hw.ne', hM.ne', avogadroConstant_pos.ne']

/-- Constant per-site TOF at fixed loading gives an inverse-diameter mass rate. -/
theorem structureInsensitive_rate {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (k loading molarMass : ℝ) :
    massRate (fun _ => k) v a d loading molarMass =
      (k * criticalDiameter v a * loading / molarMass * avogadroConstant.value) / d := by
  rw [massRate, exposedPerMass_eq, dispersion_eq_critical_div hv ha hd]
  simp only [div_eq_mul_inv]
  ring

/-- General structure-sensitive scaling: the size-normalized mass rate changes in
the same proportion as per-site TOF. Cross multiplication also covers zero TOFs. -/
theorem structureSensitive_rate_scaling {v a d₁ d₂ : ℝ}
    (hv : 0 < v) (ha : 0 < a) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (tof : ℝ → ℝ) (loading molarMass : ℝ) :
    massRate tof v a d₂ loading molarMass * d₂ * tof d₁ =
      massRate tof v a d₁ loading molarMass * d₁ * tof d₂ := by
  simp only [massRate, exposedPerMass_eq, dispersion_eq_critical_div hv ha h₁,
    dispersion_eq_critical_div hv ha h₂]
  field_simp [h₁.ne', h₂.ne']

/-- For a per-site law k/dⁿ the mass-rate exponent is n+1. -/
theorem structureSensitive_powerLaw {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (n : ℕ) (k loading molarMass : ℝ) :
    massRate (fun x => k / x ^ n) v a d loading molarMass =
      (k * criticalDiameter v a * loading / molarMass * avogadroConstant.value) /
        d ^ (n + 1) := by
  rw [massRate, exposedPerMass_eq, dispersion_eq_critical_div hv ha hd, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

open Chemlib.Foundations.Premises Chemlib.SurfaceAndCatalysis.IsothermClass

/-- A chemisorption probe with fixed affinity and stoichiometry per exposed atom. -/
structure ProbeIsotherm extends PositiveTemperature, LangmuirSite where
  /-- Adsorbed probe per exposed atom at saturation. -/
  σ : ℝ
  stoich_pos : 0 < σ

/-- Unit stoichiometry describes one probe per exposed atom. -/
theorem probeIsotherm_nonempty : Nonempty ProbeIsotherm :=
  ⟨⟨⟨1, one_pos⟩, ⟨1, one_pos⟩, 1, one_pos⟩⟩

instance : AdsorptionIsotherm ProbeIsotherm :=
  AdsorptionIsotherm.comap ProbeIsotherm.toLangmuirSite

/-- Partial coverage scales saturation uptake by the fraction of occupied exposed sites. -/
theorem ProbeIsotherm.uptake_eq (m : ProbeIsotherm) (p v a d loading molarMass : ℝ) :
    uptake (m.σ * AdsorptionIsotherm.coverage m p) v a d loading molarMass =
      AdsorptionIsotherm.coverage m p * uptake m.σ v a d loading molarMass := by
  unfold uptake
  ring

/-- At reciprocal affinity the probe uptake is half the saturation value. -/
theorem ProbeIsotherm.half_uptake (m : ProbeIsotherm) (v a d loading molarMass : ℝ) :
    uptake (m.σ * AdsorptionIsotherm.coverage m (1 / m.K)) v a d loading molarMass =
      uptake m.σ v a d loading molarMass / 2 := by
  have h : AdsorptionIsotherm.coverage m (1 / m.K) = 1 / 2 :=
    m.toLangmuirSite.halfCoverage_at_inv_K
  rw [m.uptake_eq, h]
  ring

/-- Six square faces enclose a cube of edge length d. -/
theorem cubeArea_div_volume {d : ℝ} (hd : 0 < d) :
    6 * d ^ 2 / d ^ 3 = 6 / d := by
  field_simp

/-- One atomic volume per surface footprint gives the effective monolayer thickness. -/
def layerThickness (v a : ℝ) : ℝ := v / a

/-- The planar monolayer approximation counts a slab of thickness v/a at every surface point. -/
theorem slabFraction_eq_dispersion {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    sphereArea d * layerThickness v a / sphereVolume d = dispersion v a d := by
  rw [mul_comm, mul_div_assoc, sphereArea_div_volume hd, layerThickness, dispersion_eq hv ha hd]
  ring

/-- A cube and a sphere of matching edge and diameter give the same slab fraction. -/
theorem cubeSlabFraction {v a d : ℝ} (hd : 0 < d) :
    6 * d ^ 2 * layerThickness v a / d ^ 3 = 6 * v / (a * d) := by
  rw [mul_comm _ (layerThickness v a), mul_div_assoc, cubeArea_div_volume hd, layerThickness]
  ring

/-- The effective surface slab exhausts the crystallite volume exactly at the model cutoff. -/
theorem slab_eq_volume_iff {v a d : ℝ} (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) :
    sphereArea d * layerThickness v a = sphereVolume d ↔ d = criticalDiameter v a := by
  have hV : 0 < sphereVolume d := by unfold sphereVolume; positivity
  rw [← div_eq_one_iff_eq hV.ne', slabFraction_eq_dispersion hv ha hd,
    dispersion_eq_critical_div hv ha hd, div_eq_one_iff_eq hd.ne', eq_comm]

/-- Subtracting the inner sphere exhibits the curvature corrections to the slab model. -/
theorem sphericalShellFraction {d : ℝ} (hd : 0 < d) (δ : ℝ) :
    (sphereVolume d - sphereVolume (d - 2 * δ)) / sphereVolume d =
      6 * δ / d - 12 * (δ / d) ^ 2 + 8 * (δ / d) ^ 3 := by
  unfold sphereVolume
  field_simp [Real.pi_ne_zero]
  ring

/-- The exact shell fills the sphere when its inner diameter reaches zero. -/
theorem sphericalShell_eq_volume_iff (d δ : ℝ) :
    sphereVolume d - sphereVolume (d - 2 * δ) = sphereVolume d ↔ d = 2 * δ := by
  simp [sphereVolume, Real.pi_ne_zero, sub_eq_zero]

/-- Density converts area per mass to area per volume, hence to monolayer fraction. -/
theorem dispersion_of_specificSurfaceArea {v a d ρ : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hd : 0 < d) (hρ : 0 < ρ) :
    dispersion v a d = layerThickness v a * ρ * specificSurfaceArea ρ d := by
  rw [dispersion_eq hv ha hd, specificSurfaceArea_eq ρ hd, layerThickness]
  field_simp

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Diameter at which all atoms are exposed. -/
def criticalDiameterQ (v : Quantity Volume) (a : Quantity Area) :
    Quantity (base .length) :=
  Quantity.cast (by dim_eq) (((6 : ℝ) • v) / a)

/-- SI formula for diameter at which all atoms are exposed. -/
@[chemlib_simp] theorem criticalDiameterQ_value (v : Quantity Volume) (a : Quantity Area) :
    (criticalDiameterQ v a).value =
      criticalDiameter v.value a.value := by
  unfold criticalDiameterQ
  unfold criticalDiameter
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_criticalDiameterQ (u : UnitScale)
    (v : Quantity Volume) (a : Quantity Area) :
    toUnits u (criticalDiameterQ v a) =
      criticalDiameter (toUnits u v) (toUnits u a) := by
  unfold criticalDiameterQ
  unfold criticalDiameter
  chemlib_units

/-- A particle with positive atomic volume and footprint has positive critical diameter. -/
theorem criticalDiameterQ_pos (v : Quantity Volume) (a : Quantity Area)
    (hv : 0 < v.value) (ha : 0 < a.value) : 0 < (criticalDiameterQ v a).value := by
  rw [criticalDiameterQ_value, criticalDiameter]
  chemlib_pos

end

end Chemlib.SurfaceAndCatalysis.MetalDispersion

noncomputable section

namespace Chemlib.SurfaceAndCatalysis.MetalDispersion

/-- The geometric poisoning penalty factors out of the rate per catalyst mass. -/
@[chemlib_simp] theorem blocked_massRate (tof : ℝ → ℝ) (θ : ℝ) (n : ℕ)
    (v a d loading molarMass : ℝ) :
    massRate (fun x => SiteBlocking.ensembleRate (tof x) θ n) v a d loading molarMass =
      massRate tof v a d loading molarMass * (1 - θ) ^ n := by
  rw [massRate, SiteBlocking.ensembleRate_eq, massRate, mul_right_comm]

/-- Complete blocking eliminates the rate on every nonempty ensemble. -/
@[chemlib_simp] theorem fully_blocked (tof : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    (v a d loading molarMass : ℝ) :
    massRate (fun x => SiteBlocking.ensembleRate (tof x) 1 n) v a d loading molarMass = 0 := by
  rw [blocked_massRate, sub_self, zero_pow hn.ne', mul_zero]

end Chemlib.SurfaceAndCatalysis.MetalDispersion

end
