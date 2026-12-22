/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.SurfaceAndCatalysis.TemkinIsotherm
import Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir

/-!
# Fractional coverage along an adsorption isotherm

## ModelAssumptions

- **Conditions**: Temperature and surface parameters stay fixed as pressure varies.
- **Pressure**: The target species has nonnegative pressure and vanishes at zero pressure.
- **Normalization**: Coverage is the fraction of sites occupied by the target species.
- **Site distribution**: The Temkin surface averages Langmuir sites over uniform heat rank.
- **Competition**: Background loading stays fixed. Vacancy includes sites occupied by competitors.
-/

namespace Chemlib.SurfaceAndCatalysis.IsothermClass

noncomputable section

/-- Equilibrium coverage of a target species that adsorbs monotonically with pressure. -/
class AdsorptionIsotherm (α : Type*) where
  /-- Fraction of sites occupied by the target species. -/
  coverage : α → ℝ → ℝ
  /-- Occupied fractions are nonnegative at physical pressures. -/
  coverage_nonneg : ∀ (m : α) {p : ℝ}, 0 ≤ p → 0 ≤ coverage m p
  /-- Occupancy cannot exceed the site capacity. -/
  coverage_le_one : ∀ (m : α) {p : ℝ}, 0 ≤ p → coverage m p ≤ 1
  /-- Raising positive pressure cannot lower coverage. -/
  coverage_monoOn : ∀ m, MonotoneOn (coverage m) (Set.Ioi 0)
  /-- The target species is absent at zero pressure. -/
  coverage_zero : ∀ m, coverage m 0 = 0

open AdsorptionIsotherm

section

variable {α : Type*} [AdsorptionIsotherm α] (m : α) {p : ℝ}

/-- Fraction of sites unoccupied by the target species. -/
def vacancy (p : ℝ) : ℝ := 1 - coverage m p

/-- The fraction outside the target population is nonnegative. -/
theorem vacancy_nonneg (hp : 0 ≤ p) : 0 ≤ vacancy m p :=
  sub_nonneg.mpr (coverage_le_one m hp)

/-- Vacancy cannot exceed the total site fraction. -/
theorem vacancy_le_one (hp : 0 ≤ p) : vacancy m p ≤ 1 :=
  sub_le_self _ (coverage_nonneg m hp)

/-- Increasing positive pressure cannot increase vacancy. -/
theorem vacancy_antiOn : AntitoneOn (vacancy m) (Set.Ioi 0) :=
  fun _ hx _ hy hxy => sub_le_sub_left (coverage_monoOn m hx hy hxy) _

/-- Target occupancy and its complement account for all sites. -/
theorem coverage_add_vacancy (p : ℝ) : coverage m p + vacancy m p = 1 := by
  unfold vacancy
  ring

/-- At zero pressure all sites are free of the target species. -/
theorem vacancy_zero : vacancy m 0 = 1 := by
  rw [vacancy, coverage_zero, sub_zero]

/-- At physical pressures coverage lies in the unit interval. -/
theorem coverage_mem_Icc (hp : 0 ≤ p) : coverage m p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨coverage_nonneg m hp, coverage_le_one m hp⟩

/-- At physical pressures vacancy lies in the unit interval. -/
theorem vacancy_mem_Icc (hp : 0 ≤ p) : vacancy m p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨vacancy_nonneg m hp, vacancy_le_one m hp⟩

/-- Comparing two positive pressures orders their equilibrium coverages. -/
theorem coverage_le_of_le {p₁ p₂ : ℝ} (hp : 0 < p₁) (hle : p₁ ≤ p₂) :
    coverage m p₁ ≤ coverage m p₂ :=
  coverage_monoOn m hp (hp.trans_le hle) hle

end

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

end

end Chemlib.SurfaceAndCatalysis.IsothermClass
