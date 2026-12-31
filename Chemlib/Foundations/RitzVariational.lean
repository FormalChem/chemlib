/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.CourantFischer
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rayleigh--Ritz variational principles

The Rayleigh quotient is evaluated on finite real trial vectors. Symmetric matrices inherit
spectral bounds and stationary-vector characterizations from the Courant--Fischer foundation.

## Physical Scope

- **Physical idealizations**: A finite real symmetric matrix represents a Hermitian observable.
- **Validity regime**: Trial vectors are nonzero and trial subspaces are nested.
- **Failure modes**: The quotient is undefined at the zero vector.
- **Regime-independent results**: Scaling invariance and the eigenvector identity are algebraic.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Foundations.RitzVariational

open Matrix Set
open scoped BigOperators InnerProductSpace
open Chemlib.Foundations.CourantFischer

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Rayleigh quotient of a real matrix on a Euclidean trial vector. -/
def rayleighQuotient (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  CourantFischer.rayleigh A x

private theorem rayleighQuotient_formula (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotient A x =
      dotProduct x.ofLp (A *ᵥ x.ofLp) / dotProduct x.ofLp x.ofLp := by
  unfold rayleighQuotient CourantFischer.rayleigh
  rw [ContinuousLinearMap.rayleighQuotient]
  change RCLike.re (inner ℝ (A.toEuclideanLin x) x) / ‖x‖ ^ 2 = _
  rw [show ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [inner_self_eq_norm_sq_to_K, Real.norm_eq_abs, RCLike.ofReal_real_eq_id,
      id_eq, sq_abs]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  congr 1

/-- The minimum of the Rayleigh quotient on the full trial space. -/
def minEig (A : Matrix n n ℝ) (_hA : A.IsHermitian) : ℝ :=
  sInf (CourantFischer.values A (⊤ : Submodule ℝ (EuclideanSpace ℝ n)))

/-- Scaling a nonzero trial vector leaves the Rayleigh quotient unchanged. -/
theorem rayleighQuotient_smul (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) {c : ℝ}
    (hc : c ≠ 0) : rayleighQuotient A (c • x) = rayleighQuotient A x := by
  exact ContinuousLinearMap.rayleigh_smul A.toEuclideanLin.toContinuousLinearMap x hc

/-- An eigenvector has Rayleigh quotient equal to its eigenvalue. -/
theorem rayleighQuotient_eigenvector (A : Matrix n n ℝ) {v : EuclideanSpace ℝ n} {μ : ℝ}
    (hv : v ≠ 0) (he : A.toEuclideanLin v = (μ : ℝ) • v) :
    rayleighQuotient A v = μ := by
  exact CourantFischer.rayleigh_at_eigenvector (A := A) (by simpa using hv) he

/-- The smallest Rayleigh quotient bounds every nonzero trial vector. -/
theorem rayleighQuotient_ge_minEig [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    minEig A hA ≤ rayleighQuotient A x := by
  have hext := CourantFischer.subspace_extrema (A := A)
    (⊤ : Submodule ℝ (EuclideanSpace ℝ n)) (by simp)
  apply hext.2.2
  exact ⟨x, Submodule.mem_top, hx, rfl⟩

/-- The Rayleigh quotient values on a nonzero part of a trial subspace. -/
def subspaceValues (A : Matrix n n ℝ) (V : Submodule ℝ (n → ℝ)) : Set ℝ :=
  {r | ∃ x ∈ V, x ≠ 0 ∧ rayleighQuotient A (WithLp.toLp 2 x) = r}

/-- Nested nontrivial trial spaces have ordered infima of Rayleigh quotients. -/
theorem rayleighQuotient_subspace_anti {A : Matrix n n ℝ}
    [Nonempty n] (hA : A.IsHermitian)
    {V₁ V₂ : Submodule ℝ (n → ℝ)} (hV : V₁ ≤ V₂) (h₁ : ∃ v ∈ V₁, v ≠ 0) :
    BddBelow (subspaceValues A V₂) ∧
      sInf (subspaceValues A V₂) ≤ sInf (subspaceValues A V₁) := by
  have hbelow : BddBelow (subspaceValues A V₂) := by
    refine ⟨minEig A hA, ?_⟩
    rintro _ ⟨x, _hx, hx0, rfl⟩
    exact rayleighQuotient_ge_minEig hA ((WithLp.toLp_eq_zero 2).not.mpr hx0)
  refine ⟨hbelow, csInf_le_csInf hbelow ?_ ?_⟩
  · obtain ⟨v, hv, hv0⟩ := h₁
    exact ⟨rayleighQuotient A (WithLp.toLp 2 v), ⟨v, hv, hv0, rfl⟩⟩
  · rintro _ ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hV hx, hx0, rfl⟩

/-- A minimum-eigenvalue trial vector is stationary and hence an eigenvector. -/
theorem rayleighQuotient_eq_minEig_iff {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    (hstationary : ∀ v : EuclideanSpace ℝ n,
      HasDerivAt (fun t : ℝ => rayleighQuotient A (x + (t : ℝ) • v)) 0 0) :
    rayleighQuotient A x = minEig A hA ↔
      A.toEuclideanLin x = (minEig A hA : ℝ) • x := by
  constructor
  · intro heq
    obtain ⟨r, hr⟩ := (CourantFischer.rayleigh_stationary_iff hA hx).mp hstationary
    have hrq := rayleighQuotient_eigenvector A hx hr
    have hval : (r : ℝ) = minEig A hA := hrq.symm.trans heq
    simpa [hval] using hr
  · intro he
    exact rayleighQuotient_eigenvector A hx he

/-- A symmetric two-state Hamiltonian with a nonzero off-diagonal coupling. -/
def twoStateRitzMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]

theorem twoStateRitzMatrix_isHermitian : twoStateRitzMatrix.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem twoStateRitzMatrix_offDiagonal : twoStateRitzMatrix 0 1 ≠ 0 := by
  norm_num [twoStateRitzMatrix]

theorem twoStateRitzMatrix_lower (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
    1 ≤ rayleighQuotient twoStateRitzMatrix x := by
  unfold rayleighQuotient CourantFischer.rayleigh
  rw [ContinuousLinearMap.rayleighQuotient]
  rw [le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))]
  rw [one_mul]
  change ‖x‖ ^ 2 ≤ RCLike.re (inner ℝ (twoStateRitzMatrix.toEuclideanLin x) x)
  rw [show ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct]
    ring]
  rw [PiLp.inner_apply]
  rw [show (twoStateRitzMatrix.toEuclideanLin x).ofLp = twoStateRitzMatrix *ᵥ x.ofLp by
    exact Matrix.ofLp_toLpLin (p := 2) (q := 2) twoStateRitzMatrix x]
  simp [Matrix.mulVec, twoStateRitzMatrix, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]

theorem twoStateRitzMatrix_trial_upper :
    1 < rayleighQuotient twoStateRitzMatrix (WithLp.toLp 2 ![1, 0]) := by
  rw [rayleighQuotient_formula]
  norm_num [twoStateRitzMatrix, Matrix.mulVec, dotProduct]

theorem twoStateRitzMatrix_attained :
    rayleighQuotient twoStateRitzMatrix (WithLp.toLp 2 ![1, -1]) = 1 := by
  rw [rayleighQuotient_formula]
  norm_num [twoStateRitzMatrix, Matrix.mulVec, dotProduct]


theorem twoStateRitzMatrix_minEig :
    minEig twoStateRitzMatrix twoStateRitzMatrix_isHermitian = 1 := by
  let V := (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
  have hbound : ∀ r ∈ CourantFischer.values twoStateRitzMatrix V, 1 ≤ r := by
    rintro r ⟨x, _hx, hx0, rfl⟩
    exact twoStateRitzMatrix_lower x hx0
  have hmem : (1 : ℝ) ∈ CourantFischer.values twoStateRitzMatrix V := by
    refine ⟨WithLp.toLp 2 ![1, -1], Submodule.mem_top, ?_, ?_⟩
    · norm_num
    · exact twoStateRitzMatrix_attained
  have hleast : IsLeast (CourantFischer.values twoStateRitzMatrix V) 1 :=
    ⟨hmem, hbound⟩
  unfold minEig
  exact hleast.csInf_eq

end

end Chemlib.Foundations.RitzVariational
