/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.Premises
import Chemlib.Meta.SimpSets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional coverage along an adsorption isotherm

## ModelAssumptions

- **Conditions**: Temperature and surface parameters stay fixed as pressure varies.
- **Pressure**: The target species has nonnegative pressure and vanishes at zero pressure.
- **Vacancy**: The complement counts all sites free of the target species.
- **Mixing**: Independent patches contribute in proportion to their site capacities.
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

section

variable {α β : Type*} [AdsorptionIsotherm α] [AdsorptionIsotherm β]

/-- Transport a response curve along a map of model parameters. -/
@[instance_reducible]
def AdsorptionIsotherm.comap {γ : Type*} (f : γ → α) : AdsorptionIsotherm γ where
  coverage m := coverage (f m)
  coverage_nonneg m := coverage_nonneg (f m)
  coverage_le_one m := coverage_le_one (f m)
  coverage_monoOn m := coverage_monoOn (f m)
  coverage_zero m := coverage_zero (f m)

/-- Occupied-to-vacant ratio, physically meaningful below full saturation. -/
def occupancyOdds (m : α) (p : ℝ) : ℝ := coverage m p / vacancy m p

/-- Half of the sites belong to the target population. -/
def IsHalfCoverage (m : α) (p : ℝ) : Prop := coverage m p = 1 / 2

variable (m : α) {p : ℝ}

/-- Physical pressures give nonnegative occupancy odds. -/
theorem occupancyOdds_nonneg (hp : 0 ≤ p) : 0 ≤ occupancyOdds m p :=
  div_nonneg (coverage_nonneg m hp) (vacancy_nonneg m hp)

/-- Below saturation the odds determine the occupied fraction. -/
theorem coverage_eq_odds_div_one_add_odds (hp : 0 ≤ p) (h : coverage m p < 1) :
    coverage m p = occupancyOdds m p / (1 + occupancyOdds m p) := by
  have hd := add_pos_of_pos_of_nonneg one_pos (occupancyOdds_nonneg m hp)
  have _hv : 0 < 1 - coverage m p := sub_pos.mpr h
  apply (eq_div_iff hd.ne').2
  unfold occupancyOdds vacancy
  field_simp
  ring

/-- The complement is equally populated at half saturation. -/
theorem vacancy_eq_half_of_isHalfCoverage (_hp : 0 ≤ p) (h : IsHalfCoverage m p) :
    vacancy m p = 1 / 2 := by
  rw [vacancy, show coverage m p = 1 / 2 from h]
  norm_num

/-- Equal populations give unit odds. -/
theorem occupancyOdds_eq_one_of_isHalfCoverage (hp : 0 ≤ p) (h : IsHalfCoverage m p) :
    occupancyOdds m p = 1 := by
  rw [occupancyOdds, vacancy_eq_half_of_isHalfCoverage m hp h, show coverage m p = 1 / 2 from h]
  norm_num

/-- Dominance on the physical domain orders coverage and reverses vacancy. -/
theorem coverage_le_of_dominates (n : β)
    (h : ∀ x, 0 ≤ x → coverage m x ≤ coverage n x) (hp : 0 ≤ p) :
    coverage m p ≤ coverage n p ∧ vacancy n p ≤ vacancy m p :=
  ⟨h p hp, sub_le_sub_left (h p hp) 1⟩

/-- Two independent patches weighted by their shares of total site capacity. -/
structure PatchMixtureIsotherm (α β : Type*) where
  /-- Local model on the first patch. -/
  left : α
  /-- Local model on the second patch. -/
  right : β
  /-- Fraction of all sites on the first patch. -/
  w : ℝ
  weight : w ∈ Set.Icc (0 : ℝ) 1

/-- Any inhabited pair of site populations admits an equal mixture. -/
theorem patchMixture_nonempty (α β : Type*) [Nonempty α] [Nonempty β] :
    Nonempty (PatchMixtureIsotherm α β) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨b⟩ := ‹Nonempty β›
  exact ⟨⟨a, b, 1 / 2, by constructor <;> norm_num⟩⟩

instance : AdsorptionIsotherm (PatchMixtureIsotherm α β) where
  coverage s x := s.w * coverage s.left x + (1 - s.w) * coverage s.right x
  coverage_nonneg s _ hx := add_nonneg (mul_nonneg s.weight.1 (coverage_nonneg _ hx))
    (mul_nonneg (sub_nonneg.mpr s.weight.2) (coverage_nonneg _ hx))
  coverage_le_one s _ hx := by
    have h := add_le_add (mul_le_mul_of_nonneg_left (coverage_le_one s.left hx) s.weight.1)
      (mul_le_mul_of_nonneg_left (coverage_le_one s.right hx) (sub_nonneg.mpr s.weight.2))
    simpa using h
  coverage_monoOn s := fun _ hx _ hy hxy => add_le_add
    (mul_le_mul_of_nonneg_left (coverage_monoOn _ hx hy hxy) s.weight.1)
    (mul_le_mul_of_nonneg_left (coverage_monoOn _ hx hy hxy) (sub_nonneg.mpr s.weight.2))
  coverage_zero s := by simp [coverage_zero]

/-- Overall coverage averages the two local coverages. -/
theorem coverage_patchMixture_eq (s : PatchMixtureIsotherm α β) (x : ℝ) :
    coverage s x = s.w * coverage s.left x + (1 - s.w) * coverage s.right x := rfl

/-- The same site weights average local vacancies. -/
theorem vacancy_patchMixture_eq (s : PatchMixtureIsotherm α β) (x : ℝ) :
    vacancy s x = s.w * vacancy s.left x + (1 - s.w) * vacancy s.right x := by
  unfold vacancy
  rw [coverage_patchMixture_eq]
  ring

end

end

end Chemlib.SurfaceAndCatalysis.IsothermClass
