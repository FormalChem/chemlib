/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.LinearTransportClass

/-!
# Onsager response operators

## Physical Scope

The response matrix acts on a finite family of conjugate forces. A parity matrix records
which forces reverse under time reversal. Positive semidefiniteness describes passive
symmetric response. Parallel conductances add, while series conductances add resistances.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Foundations.OnsagerResponse

open Matrix

variable {ι : Type*} [Fintype ι]

/-- A matrix of time-reversal parities. -/
structure ParityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The diagonal parity operator. -/
  E : Matrix ι ι ℝ
  /-- Applying time reversal twice is the identity. -/
  square : E * E = 1
  /-- Parity is symmetric in the chosen force basis. -/
  symmetric : E.transpose = E

/-- The quadratic pairing of a response matrix and a force vector. -/
def dissipation (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  dotProduct x (A *ᵥ x)

/-- Positive semidefiniteness of a finite response matrix. -/
def IsPositiveSemidefinite (A : Matrix ι ι ℝ) : Prop :=
  ∀ x, 0 ≤ dissipation A x

/-- The symmetric part of a response matrix. -/
def symmetricPart (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ)⁻¹ • (A + A.transpose)

/-- A response law with an explicit time-reversal parity matrix. -/
structure ResponseOperator (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The field-dependent response matrix. -/
  L : ℝ → Matrix ι ι ℝ
  /-- Time-reversal parities of the forces. -/
  parity : ParityMatrix ι
  /-- Onsager--Casimir reciprocity. -/
  casimir : ∀ B, L B = parity.E * (L (-B)).transpose * parity.E
  /-- Passive symmetric response. -/
  passive : ∀ B, IsPositiveSemidefinite (symmetricPart (L B))

/-- The parity matrix is an involution. -/
theorem parity_square [DecidableEq ι] (p : ParityMatrix ι) : p.E * p.E = 1 := p.square

/-- The parity matrix is symmetric. -/
theorem parity_symmetric [DecidableEq ι] (p : ParityMatrix ι) : p.E.transpose = p.E := p.symmetric

/-- The defining Onsager--Casimir relation at a specified field. -/
theorem onsager_casimir [DecidableEq ι] (R : ResponseOperator ι) (B : ℝ) :
    R.L B = R.parity.E * (R.L (-B)).transpose * R.parity.E := R.casimir B

/-- Even parity reduces Onsager--Casimir reciprocity to ordinary symmetry. -/
theorem even_parity_symmetric [DecidableEq ι] (R : ResponseOperator ι)
    (hE : R.parity.E = 1) (hEven : ∀ B, R.L (-B) = R.L B) (B : ℝ) :
    (R.L B).transpose = R.L B := by
  have h := R.casimir B
  rw [hE, one_mul, mul_one, hEven] at h
  exact h.symm

/-- Transposing a matrix leaves its quadratic pairing unchanged. -/
theorem dissipation_transpose (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    dissipation A.transpose x = dissipation A x := by
  simp only [dissipation, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The symmetric part has the same quadratic dissipation as the original matrix. -/
theorem dissipation_symmetricPart (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    dissipation (symmetricPart A) x = dissipation A x := by
  simp only [symmetricPart, dissipation, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (dissipation A x + dissipation A.transpose x) = dissipation A x
  rw [dissipation_transpose]
  ring

/-- Passive response gives nonnegative force--flux dissipation. -/
theorem response_dissipation_nonneg [DecidableEq ι] (R : ResponseOperator ι) (B : ℝ)
    (x : ι → ℝ) : 0 ≤ dissipation (R.L B) x := by
  rw [← dissipation_symmetricPart]
  exact R.passive B x

/-- A sum of passive response matrices is passive. -/
theorem isPositiveSemidefinite_add {A C : Matrix ι ι ℝ}
    (hA : IsPositiveSemidefinite A) (hC : IsPositiveSemidefinite C) :
    IsPositiveSemidefinite (A + C) := by
  intro x
  simpa only [dissipation, Matrix.add_mulVec, dotProduct_add] using
    add_nonneg (hA x) (hC x)

/-- Conductances in parallel add. -/
def parallelConductance (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ := A + C

theorem parallelConductance_positive (A C : Matrix ι ι ℝ)
    (hA : IsPositiveSemidefinite A) (hC : IsPositiveSemidefinite C) :
    IsPositiveSemidefinite (parallelConductance A C) := by
  exact isPositiveSemidefinite_add hA hC

/-- The scalar conductance in series is the inverse of the summed resistances. -/
def seriesConductanceScalar (a c : ℝ) : ℝ := (a⁻¹ + c⁻¹)⁻¹

theorem seriesConductanceScalar_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < seriesConductanceScalar a c := by
  unfold seriesConductanceScalar
  positivity

/-- The matrix series law is the inverse of the summed resistance matrices. -/
def seriesConductanceMatrix [DecidableEq ι] (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (A⁻¹ + C⁻¹)⁻¹

theorem seriesConductanceMatrix_posDef [DecidableEq ι] (A C : Matrix ι ι ℝ)
    (hA : A.PosDef) (hC : C.PosDef) :
    (seriesConductanceMatrix A C).PosDef := by
  unfold seriesConductanceMatrix
  exact Matrix.PosDef.inv (Matrix.PosDef.add (Matrix.PosDef.inv hA) (Matrix.PosDef.inv hC))

/-- A legacy name for the parallel composition law. -/
def series (A C : Matrix ι ι ℝ) : Matrix ι ι ℝ := parallelConductance A C

theorem series_positive (A C : Matrix ι ι ℝ) (hA : IsPositiveSemidefinite A)
    (hC : IsPositiveSemidefinite C) : IsPositiveSemidefinite (series A C) := by
  exact parallelConductance_positive A C hA hC

/-- A scalar response embedded as the one-state matrix. -/
def scalarResponse (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => a

/-- A nonnegative scalar response is positive semidefinite. -/
theorem scalar_positive {a : ℝ} (ha : 0 ≤ a) :
    IsPositiveSemidefinite (scalarResponse a) := by
  intro x
  simp [dissipation, scalarResponse, Matrix.mulVec, dotProduct]
  nlinarith [sq_nonneg (x 0)]

/-- A concrete symmetric involution with two distinct parities. -/
def twoStateParityMatrix : ParityMatrix (Fin 2) where
  E := Matrix.diagonal ![1, -1]
  square := by ext i j <;> fin_cases i <;> fin_cases j <;> norm_num
  symmetric := by ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

/-- A concrete nonzero two-state response operator. -/
def twoStateResponseOperator : ResponseOperator (Fin 2) where
  L := fun _ => Matrix.diagonal ![2, 3]
  parity := twoStateParityMatrix
  casimir := by
    intro B
    change Matrix.diagonal ![2, 3] = Matrix.diagonal ![1, -1] *
      (Matrix.diagonal ![2, 3]).transpose * Matrix.diagonal ![1, -1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Function.swap, Fin.sum_univ_two]
  passive := by
    intro B
    change IsPositiveSemidefinite (symmetricPart (Matrix.diagonal ![2, 3]))
    intro x
    simp [symmetricPart, dissipation, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Function.swap]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem twoStateResponseOperator_nonzero : twoStateResponseOperator.L 0 ≠ 0 := by
  have hmat : (Matrix.diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h
    have hentry := congrFun (congrFun h 0) 0
    norm_num at hentry
  simpa [twoStateResponseOperator] using hmat

end Chemlib.Foundations.OnsagerResponse
