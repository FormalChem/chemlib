/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Stoichiometric matrices and conservation laws

## Physical Scope

- **Premise structure**: No bundled physical-scope structure; the data are a stoichiometric matrix
  `S : Matrix ι κ K`, an element matrix `E : Matrix ε ι ℤ` whose rows record element counts or
  signed charge, and the balance predicate `ElementBalanced E S`.
- **Physical idealizations**: Reaction extents act linearly on species amounts, so the column span
  of `S` is the linear model of attainable changes and conserved quantities form its left null
  space. The physically reachable changes are a proper subset of that span in general, since
  concentrations are nonnegative and an extent path that drove one negative is inadmissible.
- **Validity regime**: Finite index types over a field `K`; physical amounts and charge counts
  pass from integer data through `castRat` or `castReal`.
- **Failure modes**: Rank statements are only as informative as the cast they are taken over. For
  integer data a rational solution of `S x = 0` clears denominators to an integer one, so the
  rational span of the integer kernel is already the rational kernel; the two differ in the
  discreteness of the integer lattice, not in dimension or span.
- **Regime-independent results**: `stoichSubspace_eq_span_cols`, `mem_conservationSubspace_iff`
  and `dotProduct_eq_zero_of_mem_conservationSubspace` give the range–kernel duality without
  numerical hypotheses.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Foundations.Stoichiometry

open Matrix
open scoped BigOperators

noncomputable section

/-- Integer matrix of net species changes by reaction. -/
abbrev StoichMatrix (S R : Type*) := Matrix S R ℤ
/-- Integer matrix of element counts by species. -/
abbrev ElementMatrix (E S : Type*) := Matrix E S ℤ

variable {ι κ ε : Type*}

/-- Cast each integer entry to a rational number. -/
def castRat (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map (↑)
/-- Cast each integer entry to a real number. -/
def castReal (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (↑)
/-- Cast each rational entry to a real number. -/
def ratCastReal (A : Matrix ι κ ℚ) : Matrix ι κ ℝ := A.map (↑)

/-- Rational extension casts each integer matrix entry. -/
@[simp] theorem castRat_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) :
    castRat A i j = (A i j : ℚ) := rfl

/-- Real extension casts each integer matrix entry. -/
@[simp] theorem castReal_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) :
    castReal A i j = (A i j : ℝ) := rfl

/-- Passing through rational entries agrees with direct real extension. -/
@[simp] theorem ratCastReal_castRat (A : Matrix ι κ ℤ) : ratCastReal (castRat A) = castReal A := by
  ext i j
  exact Rat.cast_intCast _

variable {K : Type*} [Field K]

/-- Linear map sending reaction extents to species changes. -/
abbrev stoichLinMap [Fintype κ] (S : Matrix ι κ K) := S.mulVecLin

/-- Range of the stoichiometric linear map. -/
def stoichSubspace [Fintype κ] (S : Matrix ι κ K) := LinearMap.range (stoichLinMap S)

/-- Left null space of the stoichiometric matrix. -/
def conservationSubspace [Fintype ι] (S : Matrix ι κ K) := LinearMap.ker Sᵀ.mulVecLin

/-- Reaction columns span the space of stoichiometric changes. -/
theorem stoichSubspace_eq_span_cols [Fintype κ] (S : Matrix ι κ K) :
    stoichSubspace S = Submodule.span K (Set.range S.col) := Matrix.range_mulVecLin S

/-- Conserved weights lie in the kernel of the transposed stoichiometric matrix. -/
theorem mem_conservationSubspace_iff [Fintype ι] {S : Matrix ι κ K} {y : ι → K} :
    y ∈ conservationSubspace S ↔ ∀ r, dotProduct y (S.col r) = 0 := by
  change Sᵀ *ᵥ y = 0 ↔ _
  rw [Matrix.mulVec_transpose]
  exact funext_iff

/-- Conserved weights annihilate every stoichiometric change. -/
theorem dotProduct_eq_zero_of_mem_conservationSubspace [Fintype ι] [Fintype κ]
    {S : Matrix ι κ K} {y d : ι → K} (hy : y ∈ conservationSubspace S)
    (hd : d ∈ stoichSubspace S) : dotProduct y d = 0 := by
  obtain ⟨v, rfl⟩ := hd
  change dotProduct y (S *ᵥ v) = 0
  change Sᵀ *ᵥ y = 0 at hy
  rw [← Matrix.dotProduct_transpose_mulVec, hy, dotProduct_zero]

/-- Each row records an element count or a signed charge for every species. -/
def ElementBalanced [Fintype ι] (E : ElementMatrix ε ι) (S : StoichMatrix ι κ) : Prop :=
  ∀ e r, ∑ i, E e i * S i r = 0

/-- Element balance means that the element matrix annihilates the reaction matrix. -/
theorem elementBalanced_iff_mul_eq_zero [Fintype ι] (E : ElementMatrix ε ι) (S : StoichMatrix ι κ) :
    ElementBalanced E S ↔ E * S = 0 := Matrix.ext_iff

/-- A product vanishes exactly when the second map's range lies in the first map's kernel. -/
theorem mul_eq_zero_iff_range_le_ker [Fintype ι] [Fintype κ] (E : Matrix ε ι K) (S : Matrix ι κ K) :
    E * S = 0 ↔ LinearMap.range S.mulVecLin ≤ LinearMap.ker E.mulVecLin := by
  rw [Matrix.ext_iff_mulVec]
  simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact h v
  · intro h v
    exact h ⟨v, rfl⟩

/-- Element balance places the reaction image in the kernel of the element map. -/
theorem elementBalanced_iff_range_le_ker [Fintype ι] [Fintype κ]
    (E : ElementMatrix ε ι) (S : StoichMatrix ι κ) :
    ElementBalanced E S ↔ stoichSubspace (castReal S) ≤ LinearMap.ker (castReal E).mulVecLin := by
  rw [stoichSubspace, stoichLinMap, ← mul_eq_zero_iff_range_le_ker, ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, castReal_apply, Matrix.zero_apply]
  constructor <;> intro h e r <;> exact_mod_cast h e r

/-- The conservation dimension is the species count minus the reaction rank. -/
theorem finrank_conservationSubspace_add_rank [Fintype ι] [Fintype κ] (S : Matrix ι κ K) :
    Module.finrank K (conservationSubspace S) + Matrix.rank S = Fintype.card ι := by
  rw [← Matrix.rank_transpose S, Nat.add_comm]
  rw [← Matrix.finrank_range_mulVecLin, conservationSubspace, ← Module.finrank_pi K (ι := ι)]
  exact Sᵀ.mulVecLin.finrank_range_add_finrank_ker

/-- A conserved weighted sum is constant on a compatibility class. -/
theorem conservation_on_compatClass [Fintype ι] [Fintype κ] {S : Matrix ι κ K} {x c y : ι → K}
    (hx : x - c ∈ stoichSubspace S) (hy : y ∈ conservationSubspace S) :
    dotProduct y x = dotProduct y c := by
  apply sub_eq_zero.mp
  rw [← dotProduct_sub]
  exact dotProduct_eq_zero_of_mem_conservationSubspace hy hx

/-- Element inventories are constant on balanced compatibility classes. -/
theorem element_conservation_on_compatClass [Fintype ι] [Fintype κ]
    {E : ElementMatrix ε ι} {S : StoichMatrix ι κ} {x c : ι → ℝ}
    (h : ElementBalanced E S) (hx : x - c ∈ stoichSubspace (castReal S)) :
    castReal E *ᵥ x = castReal E *ᵥ c := by
  have hz := (elementBalanced_iff_range_le_ker E S).mp h hx
  change castReal E *ᵥ (x - c) = 0 at hz
  rwa [Matrix.mulVec_sub, sub_eq_zero] at hz

section OpenSystem

variable {X Y R : Type*}

/-- Assemble internal species, reservoir species and one electron row in that order. -/
def fullStoichMatrix (SX : StoichMatrix X R) (SY : StoichMatrix Y R) (sElectron : R → ℤ) :
    StoichMatrix (X ⊕ Y ⊕ Unit) R :=
  fromRows SX (fromRows SY (of fun (_ : Unit) => sElectron))

/-- Restricting the full flux to internal species recovers the internal flux. -/
@[simp] theorem fullStoichMatrix_internal_flux [Fintype R]
    (SX : StoichMatrix X R) (SY : StoichMatrix Y R) (sElectron : R → ℤ) (v : R → ℝ) (i : X) :
    (castReal (fullStoichMatrix SX SY sElectron) *ᵥ v) (.inl i) = (castReal SX *ᵥ v) i := rfl

/-- The three contributions to the element and charge balance of each reaction. -/
theorem fullStoichMatrix_balance_blocks [Fintype X] [Fintype Y]
    (EX : ElementMatrix ε X) (EY : ElementMatrix ε Y) (Ee : ElementMatrix ε Unit)
    (SX : StoichMatrix X R) (SY : StoichMatrix Y R) (sElectron : R → ℤ) :
    fromCols EX (fromCols EY Ee) * fullStoichMatrix SX SY sElectron =
      EX * SX + (EY * SY + Ee * (of fun (_ : Unit) => sElectron)) := by
  rw [fullStoichMatrix, fromCols_mul_fromRows, fromCols_mul_fromRows]

/-- The full balance equation includes all three blocks, allowing exchange between them. -/
theorem openSystem_full_conservation [Fintype X] [Fintype Y] [Fintype R]
    (E : ElementMatrix ε (X ⊕ Y ⊕ Unit)) {SX : StoichMatrix X R} {SY : StoichMatrix Y R}
    {sElectron : R → ℤ} {x c : X ⊕ Y ⊕ Unit → ℝ}
    (h : E * fullStoichMatrix SX SY sElectron = 0)
    (hx : x - c ∈ stoichSubspace (castReal (fullStoichMatrix SX SY sElectron))) :
    castReal E *ᵥ x = castReal E *ᵥ c :=
  element_conservation_on_compatClass ((elementBalanced_iff_mul_eq_zero E _).mpr h) hx

end OpenSystem
end
end Chemlib.Foundations.Stoichiometry
