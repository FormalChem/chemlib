/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.SurfaceAndCatalysis.TemkinIsotherm
public import Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir
public import Mathlib.Analysis.Real.Sqrt

/-!
# Fractional coverage along an adsorption isotherm

## ModelAssumptions

- **Conditions**: Temperature and surface parameters stay fixed as pressure varies.
- **Pressure**: The target species has nonnegative pressure and vanishes at zero pressure.
- **Normalization**: Coverage is the fraction of sites occupied by the target species.
- **Site distribution**: The Temkin surface averages Langmuir sites over uniform heat rank.
- **Dissociation**: A molecule occupies two sites, so the site odds scale as √(K p).
- **Competition**: Background loading stays fixed. Vacancy includes sites occupied by competitors.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.IsothermClass

noncomputable section

open AdsorptionIsotherm

/-- A homogeneous site population with positive adsorption affinity. -/
structure LangmuirSite where
  /-- Adsorption affinity of the site. -/
  K : ℝ
  K_pos : 0 < K

/-- Unit affinity gives an admissible homogeneous surface. -/
theorem langmuir_site_nonempty : Nonempty LangmuirSite := ⟨⟨1, one_pos⟩⟩

instance : AdsorptionIsotherm LangmuirSite where
  coverage m := LangmuirIsotherm.coverage m.K
  coverage_nonneg m p hp := by
    have := m.K_pos
    unfold LangmuirIsotherm.coverage
    positivity
  coverage_le_one m p hp := by
    have := m.K_pos
    unfold LangmuirIsotherm.coverage
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  coverage_monoOn m := (LangmuirIsotherm.coverage_strictMonoOn m.K_pos).monotoneOn
  coverage_zero m := LangmuirIsotherm.coverage_zero_pressure m.K

/-- A uniform distribution of site heats with maximum affinity K and width a in RT units. -/
structure TemkinSurface where
  /-- Maximum site affinity. -/
  K : ℝ
  /-- Spread of adsorption energies in units of RT. -/
  a : ℝ
  K_pos : 0 < K
  a_nonneg : 0 ≤ a

/-- Zero heat spread includes a homogeneous surface of unit affinity. -/
theorem temkin_surface_nonempty : Nonempty TemkinSurface := ⟨⟨1, 0, one_pos, le_rfl⟩⟩

open TemkinIsotherm

/-- Every local site is empty at zero pressure, so the exact mean vanishes. -/
theorem mean_coverage_zero (K a : ℝ) : meanCoverage K a 0 = 0 := by
  simp [meanCoverage, LangmuirIsotherm.coverage_zero_pressure]

/-- Averaging local occupancies preserves their pressure ordering for every heat spread. -/
theorem mean_coverage_monoOn {K : ℝ} (hK : 0 < K) (a : ℝ) :
    MonotoneOn (meanCoverage K a) (Set.Ioi 0) := by
  have cont (p : ℝ) (hp : 0 < p) :
      Continuous (fun s : ℝ => LangmuirIsotherm.coverage (K * Real.exp (-a * s)) p) := by
    have hn : Continuous (fun s : ℝ => K * Real.exp (-a * s) * p) := by fun_prop
    exact hn.div (continuous_const.add hn) (fun s =>
      show 1 + K * Real.exp (-a * s) * p ≠ 0 by positivity)
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  exact intervalIntegral.integral_mono_on zero_le_one
    ((cont x hx).intervalIntegrable ..) ((cont y hy).intervalIntegrable ..)
    (fun s _ => LangmuirIsotherm.coverage_mono_pressure
      (mul_pos hK (Real.exp_pos _)).le hx.le hxy)

instance : AdsorptionIsotherm TemkinSurface where
  coverage m := meanCoverage m.K m.a
  coverage_nonneg m p hp := by
    rcases hp.eq_or_lt with h | h
    · rw [← h, mean_coverage_zero]
    exact (LangmuirIsotherm.coverage_pos (mul_pos m.K_pos (Real.exp_pos _)) h).le.trans
      (meanCoverage_langmuir_bounds m.K_pos m.a_nonneg h).1
  coverage_le_one m p hp := by
    rcases hp.eq_or_lt with h | h
    · rw [← h, mean_coverage_zero]
      exact zero_le_one
    exact (meanCoverage_langmuir_bounds m.K_pos m.a_nonneg h).2.trans
      (LangmuirIsotherm.coverage_lt_one m.K_pos h).le
  coverage_monoOn m := mean_coverage_monoOn m.K_pos m.a
  coverage_zero m := mean_coverage_zero m.K m.a

/-- A target species competing against fixed dimensionless background loading. -/
structure CompetitiveSlice where
  /-- Affinity of the target species. -/
  K : ℝ
  /-- Dimensionless loading of competing species. -/
  bg : ℝ
  K_pos : 0 < K
  bg_nonneg : 0 ≤ bg

/-- Unit affinity with no background loading recovers single-species adsorption. -/
theorem competitive_slice_nonempty : Nonempty CompetitiveSlice :=
  ⟨⟨1, 0, one_pos, le_rfl⟩⟩

open CompetitiveLangmuir

instance : AdsorptionIsotherm CompetitiveSlice where
  coverage m p := coverage1 m.K 1 p m.bg
  coverage_nonneg m p hp := by
    have := m.K_pos
    have := m.bg_nonneg
    unfold coverage1
    positivity
  coverage_le_one m p hp := by
    have := m.K_pos
    have hb := m.bg_nonneg
    unfold coverage1
    apply (div_le_one (by positivity)).2
    linarith
  coverage_monoOn m := by
    rcases m.bg_nonneg.eq_or_lt with h | h
    · simp only [← h, coverage1_eq_langmuir_of_zero_competitor]
      exact (LangmuirIsotherm.coverage_strictMonoOn m.K_pos).monotoneOn
    exact (coverage1_strictMono_pressure m.K_pos one_pos h).monotoneOn
  coverage_zero m := by simp [coverage1]

/-- Dissociative adsorption of a diatomic molecule on two equivalent sites. -/
structure DissociativeLangmuir where
  /-- Equilibrium constant in inverse pressure units. -/
  K : ℝ
  K_pos : 0 < K

theorem dissociativeLangmuir_nonempty : Nonempty DissociativeLangmuir := ⟨⟨1, one_pos⟩⟩

instance : AdsorptionIsotherm DissociativeLangmuir where
  coverage m p := LangmuirIsotherm.coverage 1 (Real.sqrt (m.K * p))
  coverage_nonneg _ _ _ := coverage_nonneg (LangmuirSite.mk 1 one_pos) (Real.sqrt_nonneg _)
  coverage_le_one _ _ _ := coverage_le_one (LangmuirSite.mk 1 one_pos) (Real.sqrt_nonneg _)
  coverage_monoOn m := fun _ _ _ _ h =>
    LangmuirIsotherm.coverage_mono_pressure zero_le_one (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h m.K_pos.le))
  coverage_zero m := by simp [LangmuirIsotherm.coverage_zero_pressure]

@[chemlib_simp] theorem DissociativeLangmuir.coverage_eq (m : DissociativeLangmuir) (p : ℝ) :
    coverage m p = LangmuirIsotherm.coverage 1 (Real.sqrt (m.K * p)) := rfl

/-- The squared ratio of occupied to vacant sites equals the molecular loading. -/
theorem DissociativeLangmuir.equilibrium (m : DissociativeLangmuir) {p : ℝ} (hp : 0 < p) :
    (coverage m p / vacancy m p) ^ 2 = m.K * p := by
  rw [vacancy, m.coverage_eq, LangmuirIsotherm.coverage_over_vacancy one_pos
    (Real.sqrt_pos.mpr (mul_pos m.K_pos hp)), one_mul, Real.sq_sqrt (mul_pos m.K_pos hp).le]

/-- Species two on a binary surface with species one held at fixed positive pressure. -/
structure CompetitiveSpeciesTwo where
  /-- Affinity of the background species. -/
  K₁ : ℝ
  /-- Affinity of the target species. -/
  K₂ : ℝ
  /-- Background partial pressure. -/
  p₁ : ℝ
  K₁_pos : 0 < K₁
  K₂_pos : 0 < K₂
  p₁_pos : 0 < p₁

theorem competitiveSpeciesTwo_nonempty : Nonempty CompetitiveSpeciesTwo :=
  ⟨⟨1, 1, 1, one_pos, one_pos, one_pos⟩⟩

instance : AdsorptionIsotherm CompetitiveSpeciesTwo where
  coverage m := coverage2 m.K₁ m.K₂ m.p₁
  coverage_nonneg m p hp := by
    have := m.K₁_pos
    have := m.K₂_pos
    have := m.p₁_pos
    unfold coverage2
    positivity
  coverage_le_one m p hp := by
    have := m.K₁_pos
    have := m.K₂_pos
    have := m.p₁_pos
    unfold coverage2
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  coverage_monoOn m := (coverage2_strictMono_pressure m.K₁_pos m.K₂_pos m.p₁_pos).monotoneOn
  coverage_zero m := by simp [coverage2]

@[chemlib_simp] theorem CompetitiveSpeciesTwo.coverage_eq (m : CompetitiveSpeciesTwo) (p : ℝ) :
    coverage m p = coverage2 m.K₁ m.K₂ m.p₁ p := rfl

/-- The complement of species two contains both species one and genuinely empty sites. -/
theorem CompetitiveSpeciesTwo.background_lt_vacancy (m : CompetitiveSpeciesTwo) {p : ℝ}
    (hp : 0 < p) : coverage1 m.K₁ m.K₂ m.p₁ p < vacancy m p :=
  lt_sub_iff_add_lt.mpr (coverage_sum_lt_one m.K₁_pos m.K₂_pos m.p₁_pos hp)

/-- Reciprocal affinity is the half-saturation pressure. -/
theorem LangmuirSite.halfCoverage_at_inv_K (m : LangmuirSite) : IsHalfCoverage m (1 / m.K) :=
  (LangmuirIsotherm.coverage_half_saturation_unique m.K_pos).2 rfl

/-- Langmuir odds scale linearly with pressure, including the empty surface. -/
theorem LangmuirSite.occupancyOdds_eq (m : LangmuirSite) {p : ℝ} (hp : 0 ≤ p) :
    occupancyOdds m p = m.K * p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, occupancyOdds, coverage_zero]
  exact LangmuirIsotherm.coverage_over_vacancy m.K_pos h

end

end Chemlib.SurfaceAndCatalysis.IsothermClass

noncomputable section

namespace Chemlib.SurfaceAndCatalysis.IsothermClass

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations AdsorptionIsotherm

/-- The Langmuir odds respond linearly to pressure, with slope equal to affinity. -/
instance siteOddsResponse : LinearTransportLaw LangmuirSite where
  L m := m.K
  J m p := m.K * p
  nonneg m := m.K_pos.le
  linear _ _ := rfl

/-- A pressure increment adds its own contribution to the occupied-to-vacant ratio. -/
theorem LangmuirSite.odds_add (m : LangmuirSite) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    occupancyOdds m (p + q) = occupancyOdds m p + occupancyOdds m q := by
  rw [m.occupancyOdds_eq (add_nonneg hp hq), m.occupancyOdds_eq hp, m.occupancyOdds_eq hq]
  exact LinearTransportLaw.flux_add m p q

/-- Pressure relative to the half-saturation pressure. -/
def reducedPressure (p half : Quantity Pressure) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (p / half)

/-- SI value of the pressure relative to the half-saturation pressure. -/
@[chemlib_simp] theorem reducedPressure_value (p half : Quantity Pressure) :
    (reducedPressure p half).value =
      p.value / half.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_reducedPressure (u : UnitScale) (p half : Quantity Pressure) :
    toUnits u (reducedPressure p half) =
      toUnits u p / toUnits u half := by
  rw [reducedPressure, toUnits_cast, toUnits_div]

/-- Pressure normalized at half saturation gives the Langmuir odds in every unit system. -/
theorem LangmuirSite.odds_units (m : LangmuirSite) (u : UnitScale) (p : Quantity Pressure)
    (hp : 0 ≤ p.value) :
    toUnits u p / toUnits u (⟨1 / m.K⟩ : Quantity Pressure) = occupancyOdds m p.value := by
  rw [dimensionless_ratio_unit_invariant, m.occupancyOdds_eq hp]
  change p.value / (1 / m.K) = _
  have hk := m.K_pos
  have hn : m.K ≠ 0 := by chemlib_pos
  field_simp

end Chemlib.SurfaceAndCatalysis.IsothermClass

end
