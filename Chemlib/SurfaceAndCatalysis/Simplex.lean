/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Tactic.Ring

/-!
# Site fractions on the coverage simplex

## ModelAssumptions

- **Premise structure**: `ClosedSimplex` and `OpenSimplex` describe normalized vectors.
  `ReducedClosedSimplex` and `ReducedOpenSimplex` omit the vacancy `1 - ∑ i, θ i`.
  The finite type `ι` indexes occupied species. The coordinate `none` in `Option ι` denotes vacancy.
- **Physical idealizations**: Each site is vacant or occupied by a single species. The fractions
  of these mutually exclusive states sum to one.
- **Validity regime**: The closed simplex requires nonnegative coordinates and unit sum.
  The open simplex requires strictly positive coordinates and unit sum. In reduced coordinates
  the occupied fractions sum to at most one in the closed case and less than one in the open
  case, with the same respective sign conditions on every occupied fraction.
- **Failure modes**: Saturation leaves zero vacancy. An absent species has zero coverage.
  Either condition excludes a vector from the open simplex with explicit vacancy.
  If the occupied fractions sum to more than one, the vacancy is negative.
- **Regime-independent results**: Adding vacancy always normalizes the sum. Dropping and
  recomputing vacancy recovers every normalized vector, even with signed entries.
  `closedSimplexEquiv` and `openSimplexEquiv` restrict these maps to the respective simplices.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis

open scoped BigOperators
noncomputable section

/-- Nonnegative fractions with unit sum. -/
def ClosedSimplex (ι : Type*) [Fintype ι] (θ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1

/-- Strictly positive fractions with unit sum. -/
def OpenSimplex (ι : Type*) [Fintype ι] (θ : ι → ℝ) : Prop :=
  (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1

variable {ι : Type*} [Fintype ι]

/-- Unoccupied fraction after accounting for the specified coverages. -/
def vacancy (θ : ι → ℝ) : ℝ := 1 - ∑ i, θ i

/-- Nonnegative coverages leaving a nonnegative vacancy. -/
def ReducedClosedSimplex (θ : ι → ℝ) : Prop := (∀ i, 0 ≤ θ i) ∧ 0 ≤ vacancy θ

/-- Positive coverages leaving a strictly positive vacancy. -/
def ReducedOpenSimplex (θ : ι → ℝ) : Prop := (∀ i, 0 < θ i) ∧ 0 < vacancy θ

/-- Extend a coverage vector with the vacancy at `none`. -/
def withVacancy (θ : ι → ℝ) : Option ι → ℝ := fun i => i.elim (vacancy θ) θ

/-- Restrict an extended coverage vector to occupied species. -/
def dropVacancy (θ : Option ι → ℝ) : ι → ℝ := fun i => θ (some i)

/-- Dropping the computed vacancy recovers all occupied fractions. -/
@[simp] theorem dropVacancy_withVacancy (θ : ι → ℝ) : dropVacancy (withVacancy θ) = θ := rfl

/-- Unit sum determines the omitted vacancy uniquely, without any sign assumption. -/
theorem withVacancy_dropVacancy {θ : Option ι → ℝ} (h : ∑ i, θ i = 1) :
    withVacancy (dropVacancy θ) = θ := by
  rw [Fintype.sum_option] at h
  funext i
  cases i with
  | none => change 1 - ∑ i, θ (some i) = θ none; linarith
  | some => rfl

/-- The extended vector sums to one for arbitrary real entries. -/
theorem sum_withVacancy (θ : ι → ℝ) : ∑ i, withVacancy θ i = 1 := by
  rw [Fintype.sum_option]
  change (1 - ∑ i, θ i) + ∑ i, θ i = 1
  ring

/-- Vacancy plus the sum of the occupied fractions equals one. -/
@[simp] theorem vacancy_add_sum (θ : ι → ℝ) :
    withVacancy θ none + ∑ i, withVacancy θ (some i) = 1 := by
  rw [← Fintype.sum_option, sum_withVacancy]

/-- The extended vector is in the closed simplex exactly when all fractions are nonnegative. -/
theorem withVacancy_closed_iff (θ : ι → ℝ) :
    ClosedSimplex _ (withVacancy θ) ↔ ReducedClosedSimplex θ := by
  simp [ClosedSimplex, ReducedClosedSimplex, Option.forall, withVacancy, Fintype.sum_option,
    vacancy, and_comm]

/-- The extended vector is in the open simplex exactly when all fractions are positive. -/
theorem withVacancy_open_iff (θ : ι → ℝ) :
    OpenSimplex _ (withVacancy θ) ↔ ReducedOpenSimplex θ := by
  simp [OpenSimplex, ReducedOpenSimplex, Option.forall, withVacancy, Fintype.sum_option,
    vacancy, and_comm]

/-- Two species each occupy one quarter of the sites, leaving half the sites vacant. -/
theorem reducedOpenSimplex_witness :
    let θ : Fin 2 → ℝ := fun _ => 1 / 4
    ReducedOpenSimplex θ ∧ vacancy θ = 1 / 2 ∧ OpenSimplex _ (withVacancy θ) := by
  dsimp only
  rw [withVacancy_open_iff]
  norm_num [ReducedOpenSimplex, vacancy, Fin.sum_univ_two]

/-- Equivalence between reduced and explicit-vacancy closed simplices. -/
def closedSimplexEquiv : {θ : ι → ℝ // ReducedClosedSimplex θ} ≃
    {θ : Option ι → ℝ // ClosedSimplex _ θ} where
  toFun θ := ⟨_, (withVacancy_closed_iff _).2 θ.property⟩
  invFun θ := ⟨_, (withVacancy_closed_iff _).1
      ((withVacancy_dropVacancy θ.property.2).symm ▸ θ.property)⟩
  left_inv _ := rfl
  right_inv θ := Subtype.ext (withVacancy_dropVacancy θ.property.2)

/-- Equivalence between reduced and explicit-vacancy open simplices. -/
def openSimplexEquiv : {θ : ι → ℝ // ReducedOpenSimplex θ} ≃
    {θ : Option ι → ℝ // OpenSimplex _ θ} where
  toFun θ := ⟨_, (withVacancy_open_iff _).2 θ.property⟩
  invFun θ := ⟨_, (withVacancy_open_iff _).1
      ((withVacancy_dropVacancy θ.property.2).symm ▸ θ.property)⟩
  left_inv _ := rfl
  right_inv θ := Subtype.ext (withVacancy_dropVacancy θ.property.2)

end
end Chemlib.SurfaceAndCatalysis
