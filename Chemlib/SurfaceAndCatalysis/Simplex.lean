/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Ring

/-!
# Site fractions on the coverage simplex

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; the coverage hypotheses are the
  predicates `ClosedSimplex`, `OpenSimplex`, `ReducedClosedSimplex` and `ReducedOpenSimplex` on
  a finite site type `ι`, together with the vacancy `1 - ∑ i, θ i`.
- **Physical idealizations**: Coverages are site fractions — nonnegative and summing to one — and
  vacant sites enter as one further coordinate through `withVacancy`.
- **Validity regime**: Finite `ι`; `OpenSimplex` requires all listed species strictly positive
  with sum `1`, while strictly positive vacancy corresponds to `ReducedOpenSimplex θ` or
  `OpenSimplex (withVacancy θ)`.
- **Failure modes**: When the listed coverages exhaust the sites the vacancy vanishes, so that
  saturated coverage vector is a boundary point outside `ReducedOpenSimplex` rather than an
  element of it; this does not empty `ReducedOpenSimplex`, which still contains vectors with a
  strictly positive vacancy (a single species at `1/2`, for instance). Interior statements simply
  have no instance at a boundary coverage vector.
- **Regime-independent results**: `withVacancy_closed_iff`, `withVacancy_open_iff` and
  `closedSimplexEquiv` match the reduced and the explicit-vacancy descriptions for every vector.
-/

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

@[simp] theorem dropVacancy_withVacancy (θ : ι → ℝ) : dropVacancy (withVacancy θ) = θ := rfl

theorem withVacancy_dropVacancy {θ : Option ι → ℝ} (h : ∑ i, θ i = 1) :
    withVacancy (dropVacancy θ) = θ := by
  rw [Fintype.sum_option] at h
  funext i
  cases i with
  | none => change 1 - ∑ i, θ (some i) = θ none; linarith
  | some => rfl

theorem sum_withVacancy (θ : ι → ℝ) : ∑ i, withVacancy θ i = 1 := by
  rw [Fintype.sum_option]
  change (1 - ∑ i, θ i) + ∑ i, θ i = 1
  ring

@[simp] theorem vacancy_add_sum (θ : ι → ℝ) :
    withVacancy θ none + ∑ i, withVacancy θ (some i) = 1 := by
  rw [← Fintype.sum_option, sum_withVacancy]

theorem withVacancy_closed_iff (θ : ι → ℝ) :
    ClosedSimplex _ (withVacancy θ) ↔ ReducedClosedSimplex θ := by
  simp [ClosedSimplex, ReducedClosedSimplex, Option.forall, withVacancy, Fintype.sum_option,
    vacancy, and_comm]

theorem withVacancy_open_iff (θ : ι → ℝ) :
    OpenSimplex _ (withVacancy θ) ↔ ReducedOpenSimplex θ := by
  simp [OpenSimplex, ReducedOpenSimplex, Option.forall, withVacancy, Fintype.sum_option,
    vacancy, and_comm]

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
