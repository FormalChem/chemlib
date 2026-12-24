/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.Meta.SimpSets
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Fractional coverage along an adsorption isotherm

## ModelAssumptions

- **Conditions**: Temperature and surface parameters stay fixed as pressure varies.
- **Pressure**: The target species has nonnegative pressure and vanishes at zero pressure.
- **Vacancy**: The complement counts all sites free of the target species.
- **Mixing**: Independent patches contribute in proportion to their site capacities.
-/

@[expose] public section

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

/-- Extend a positive-pressure response by zero at all nonpositive pressures. -/
def extendZeroPressure (f : ℝ → ℝ) (p : ℝ) : ℝ := if p ≤ 0 then 0 else f p

/-- A nonpositive pressure gives zero response. -/
@[simp]
theorem extendZeroPressure_of_nonpos (f : ℝ → ℝ) {p : ℝ} (hp : p ≤ 0) :
    extendZeroPressure f p = 0 := ite_eq_left hp

/-- The extended response vanishes at zero pressure. -/
theorem extendZeroPressure_zero (f : ℝ → ℝ) : extendZeroPressure f 0 = 0 :=
  extendZeroPressure_of_nonpos f le_rfl

/-- Positive pressure preserves the original response. -/
@[simp]
theorem extendZeroPressure_of_pos (f : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    extendZeroPressure f p = f p := ite_eq_right hp.not_ge

/-- Construct an isotherm from bounds and monotonicity on positive pressures alone. -/
@[instance_reducible]
def AdsorptionIsotherm.ofPositivePressure {α : Type*} (cov : α → ℝ → ℝ)
    (h₀ : ∀ m {p}, 0 < p → 0 ≤ cov m p) (h₁ : ∀ m {p}, 0 < p → cov m p ≤ 1)
    (hmono : ∀ m, MonotoneOn (cov m) (Set.Ioi 0)) : AdsorptionIsotherm α where
  coverage m := extendZeroPressure (cov m)
  coverage_nonneg m p hp := by
    rcases hp.eq_or_lt with h | h
    · simp [← h]
    · rw [extendZeroPressure_of_pos _ h]
      exact h₀ m h
  coverage_le_one m p hp := by
    rcases hp.eq_or_lt with h | h
    · simp [← h]
    · rw [extendZeroPressure_of_pos _ h]
      exact h₁ m h
  coverage_monoOn m := by
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    rw [extendZeroPressure_of_pos _ hx, extendZeroPressure_of_pos _ hy]
    exact hmono m hx hy hxy
  coverage_zero m := extendZeroPressure_zero _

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

open Chemlib.Foundations.Premises

/-- A positive pressure gives an occupied fraction in the unit interval. -/
theorem coverage_mem_Icc_of_positivePressure (q : PositivePressure) :
    coverage m q.P ∈ Set.Icc (0 : ℝ) 1 :=
  coverage_mem_Icc m q.P_pos.le

/-- A positive pressure gives a vacant fraction in the unit interval. -/
theorem vacancy_mem_Icc_of_positivePressure (q : PositivePressure) :
    vacancy m q.P ∈ Set.Icc (0 : ℝ) 1 :=
  vacancy_mem_Icc m q.P_pos.le

/-- Ordering positive pressure records orders the occupied fractions. -/
theorem coverage_le_of_positivePressure_le (q r : PositivePressure) (h : q.P ≤ r.P) :
    coverage m q.P ≤ coverage m r.P :=
  coverage_le_of_le m q.P_pos h

open Chemlib.Foundations.Units in
/-- A nonnegative pressure quantity gives a bounded occupied fraction. -/
theorem coverage_mem_Icc_of_pressureQuantity (q : Quantity Pressure) (hq : 0 ≤ q.value) :
    coverage m q.value ∈ Set.Icc (0 : ℝ) 1 :=
  coverage_mem_Icc m hq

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
