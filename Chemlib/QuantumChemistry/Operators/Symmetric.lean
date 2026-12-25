/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Chemlib.QuantumChemistry.SpinHalf
public import Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi

/-!
# Symmetric quantum observables

## Physical scope

Symmetry on the operator domain suffices for reality of expectations and orthogonality
of different energy levels. It does not require a dense domain or imply self-adjointness.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Partial

variable {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
include hA

/-- A domain vector has real quadratic form, even before normalization. -/
theorem expectation_im (x : A.domain) : (⟪(x : H), A x⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm, hA x x]

/-- Conjugation fixes any eigenvalue witnessed by a nonzero domain vector. -/
theorem conj_eigenvalue {x : A.domain} {a : ℂ} (hx : (x : H) ≠ 0)
    (he : A x = a • (x : H)) : starRingEnd ℂ a = a := by
  simpa [he, inner_smul_left, inner_smul_right, hx] using hA x x

/-- The imaginary part of a partial symmetric operator's eigenvalue vanishes. -/
theorem eigenvalue_im {x : A.domain} {a : ℂ} (hx : (x : H) ≠ 0)
    (he : A x = a • (x : H)) : a.im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_eigenvalue hA hx he)

/-- Eigenvectors at distinct levels are orthogonal in the ambient space. -/
theorem orthogonal_eigenvectors {x y : A.domain} {a b : ℂ}
    (hx : A x = a • (x : H)) (hy : A y = b • (y : H)) (hab : a ≠ b) :
    ⟪(x : H), (y : H)⟫_ℂ = 0 := by
  by_cases h : (x : H) = 0
  · simp [h]
  have he := hA x y
  rw [hx, hy, inner_smul_left, inner_smul_right, conj_eigenvalue hA h hx] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hab

end Partial

open Module.End

/-- The total symmetric case, expressed with Mathlib's eigenvalue predicate. -/
theorem symmetric_eigenvalue_im {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    {a : ℂ} (ha : HasEigenvalue A a) : a.im = 0 :=
  Complex.conj_eq_iff_im.mp (hA.conj_eigenvalue_eq_self ha)

/-- Orthogonality in the ambient space for total symmetric operators. -/
theorem symmetric_orthogonal {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    {a b : ℂ} (hab : a ≠ b) {x y : H} (hx : x ∈ eigenspace A a)
    (hy : y ∈ eigenspace A b) : ⟪x, y⟫_ℂ = 0 :=
  hA.orthogonalFamily_eigenspaces hab ⟨x, hx⟩ ⟨y, hy⟩

/-- A bounded self-adjoint observable has real eigenvalues. -/
theorem selfAdjoint_eigenvalue_im [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {a : ℂ} (ha : HasEigenvalue T.toLinearMap a) : a.im = 0 :=
  symmetric_eigenvalue_im hT.isSymmetric ha

/-- Distinct eigenspaces of a bounded self-adjoint observable are orthogonal. -/
theorem selfAdjoint_orthogonal [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {a b : ℂ} (hab : a ≠ b) {x y : H} (hx : x ∈ eigenspace T.toLinearMap a)
    (hy : y ∈ eigenspace T.toLinearMap b) : ⟪x, y⟫_ℂ = 0 :=
  symmetric_orthogonal hT.isSymmetric hab hx hy

/-- Convert a Hermitian matrix, such as a Pauli matrix, to a symmetric observable. -/
theorem matrix_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) :
    (Matrix.toEuclideanLin M : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hM

/-- The three Pauli matrices act symmetrically on complex two-component spinors. -/
theorem pauli_symmetric (k : Fin 3) :
    (Matrix.toEuclideanLin (SpinHalf.pauli k)).IsSymmetric :=
  matrix_symmetric (SpinHalf.pauli_isHermitian k)

open Chemlib.SpectroscopyAndPhotochemistry in
/-- The two-level Rabi Hamiltonian is symmetric for all real couplings and detunings. -/
theorem rabi_symmetric (Ω Δ : ℝ) :
    (Matrix.toEuclideanLin (TwoLevelRabi.hamiltonian Ω Δ)).IsSymmetric :=
  matrix_symmetric (TwoLevelRabi.hamiltonian_isHermitian Ω Δ)

end Chemlib.QuantumChemistry.Operators

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Energy form of a dimensionless operator in a specified energy scale. -/
def quadraticEnergy (A : V →ₗ[ℂ] V) (x : V) (e : Quantity Energy) : Quantity Energy :=
  ((⟪x, A x⟫_ℂ).re : ℝ) • e

/-- Coordinate of the scaled energy. -/
@[chemlib_simp] theorem quadraticEnergy_value (A : V →ₗ[ℂ] V) (x : V) (e : Quantity Energy) :
    (quadraticEnergy A x e).value = ((⟪x, A x⟫_ℂ).re) * e.value := rfl

/-- Coherent conversion leaves the dimensionless coefficient unchanged. -/
@[chemlib_simp] theorem quadraticEnergy_units (u : UnitScale) (A : V →ₗ[ℂ] V) (x : V)
    (e : Quantity Energy) :
    toUnits u (quadraticEnergy A x e) = ((⟪x, A x⟫_ℂ).re) * toUnits u e := by
  unfold quadraticEnergy
  chemlib_units

/-- Symmetry permits exchanging the two slots without changing the form. -/
theorem quadraticEnergy_symmetric {A : V →ₗ[ℂ] V} (h : A.IsSymmetric)
    (x : V) (e : Quantity Energy) : quadraticEnergy A x e = (⟪A x, x⟫_ℂ).re • e := by
  rw [quadraticEnergy, h x x]

end Chemlib.QuantumChemistry.Operators
