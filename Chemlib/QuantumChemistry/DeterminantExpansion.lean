/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.Meta.ChemTacticsCore

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Slater determinants, Laplace expansion and cofactor identities

Rows of the finite square coefficient matrix represent occupied spin-orbitals in a common
basis. Its unnormalised Slater determinant is alternating in the rows. Row and column
expansions use signed minors, and triangular spin blocks factor over any commutative ring.

The permutation formula, vanishing for duplicate or zero rows, transpose, identity,
product and triangular block formulas directly specialize Mathlib determinant theorems.
The cofactor expansions repackage Mathlib's Laplace formulas. The orbital interpretation
uses row alternation to express the sign of an odd exchange and a row combination to
express vanishing for a redundant orbital. Electron exchange permutes columns when
columns index electron coordinates, as follows by transposition and row alternation.
Here the columns index basis functions, so the proved sign law concerns orbital rows.

The overlap matrix uses the bilinear pairing of coefficient rows. Complex conjugation,
wave-function normalisation, infinite bases, Pfaffians and numerical evaluation lie outside
this algebraic model.

## Physical scope

The determinant describes an unnormalized antisymmetric product in a finite orbital basis.
The overlap matrix uses a bilinear pairing without complex conjugation.
-/

@[expose] public section

namespace Chemlib.QuantumChemistry.DeterminantExpansion

noncomputable section
open Matrix

variable {R : Type*} [CommRing R]

/-- Slater determinant of `n` occupied spin-orbitals expanded in `n` basis functions. -/
def slaterDeterminant {n : ℕ} (psi : Fin n → Fin n → R) : R := (Matrix.of psi).det

/-- Cofactor of the entry in row `i` and column `j` of a square matrix of size `n + 1`. -/
def cofactor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) : R :=
  (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det

/-- The overlap matrix between two sets of occupied spin-orbitals. -/
def overlapMatrix {n : ℕ} (psi phi : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ∑ k, psi i k * phi j k

/-- Direct specialization of Mathlib’s `Matrix.det_apply` to orbital coefficients. -/
theorem slaterDeterminant_permutation_expansion {n : ℕ} (psi : Fin n → Fin n → R) :
    slaterDeterminant psi = ∑ sigma : Equiv.Perm (Fin n), sigma.sign • ∏ i, psi (sigma i) i := by
  exact Matrix.det_apply (Matrix.of psi)

/-- Orbital row antisymmetry is `Matrix.detRowAlternating.map_perm` applied to `psi`. -/
theorem slaterDeterminant_antisymmetry {n : ℕ} (psi : Fin n → Fin n → R)
    (sigma : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j => psi (sigma i) j).det = sigma.sign • slaterDeterminant psi := by
  exact (Matrix.detRowAlternating (R := R)).map_perm psi sigma

/-- Exchanging two occupied orbitals reverses the sign, as does any odd row permutation. -/
theorem slaterDeterminant_transposition_flips_sign {n : ℕ} (psi : Fin n → Fin n → R)
    (sigma : Equiv.Perm (Fin n)) (hodd : sigma.sign = -1) :
    (Matrix.of fun i j => psi (sigma i) j).det = -slaterDeterminant psi := by
  rw [slaterDeterminant_antisymmetry, hodd]
  simp [Units.smul_def]

/-- Direct use of `Matrix.det_zero_of_row_eq` for two identical occupied orbitals. -/
theorem slaterDeterminant_duplicate_orbitals {n : ℕ} {psi : Fin n → Fin n → R} {i j : Fin n}
    (hij : i ≠ j) (h : psi i = psi j) :
    slaterDeterminant psi = 0 := by
  exact Matrix.det_zero_of_row_eq (M := Matrix.of psi) hij h

/-- Direct use of `Matrix.det_eq_zero_of_row_eq_zero` for a vanishing orbital. -/
theorem slaterDeterminant_zero_row {n : ℕ} {psi : Fin n → Fin n → R} (i : Fin n)
    (h : ∀ j, psi i j = 0) :
    slaterDeterminant psi = 0 := by
  exact Matrix.det_eq_zero_of_row_eq_zero (A := Matrix.of psi) i h

/-- Direct specialization of `Matrix.det_transpose` to the two indexing conventions. -/
theorem slaterDeterminant_transpose {n : ℕ} (psi : Fin n → Fin n → R) :
    slaterDeterminant (fun i j => psi j i) = slaterDeterminant psi := by
  exact Matrix.det_transpose (Matrix.of psi)

/-- The identity coefficient array is the case `Matrix.det_one`. -/
theorem slaterDeterminant_identity {n : ℕ} :
    slaterDeterminant (fun i j : Fin n => if i = j then (1 : R) else 0) = 1 := by
  change (1 : Matrix (Fin n) (Fin n) R).det = 1
  exact Matrix.det_one

/-- Direct specialization of `Matrix.det_mul`. -/
theorem slaterDeterminant_mul {n : ℕ} (psi phi : Fin n → Fin n → R) :
    (Matrix.of psi * Matrix.of phi).det = slaterDeterminant psi * slaterDeterminant phi := by
  exact Matrix.det_mul (Matrix.of psi) (Matrix.of phi)

/-- Scaling one occupied orbital uses `Matrix.det_updateRow_smul` at its original row. -/
theorem slaterDeterminant_scale_orbital {n : ℕ} (psi : Fin n → Fin n → R) (i : Fin n) (c : R) :
    slaterDeterminant (Function.update psi i (fun j => c * psi i j)) =
      c * slaterDeterminant psi := by
  change ((Matrix.of psi).updateRow i (c • (Matrix.of psi) i)).det = c * (Matrix.of psi).det
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- Mathlib’s `Matrix.det_succ_row` written using the local signed cofactor. -/
theorem slaterDeterminant_row_expansion {n : ℕ} (psi : Fin (n + 1) → Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    slaterDeterminant psi = ∑ j, psi i j * cofactor (Matrix.of psi) i j := by
  simpa only [slaterDeterminant, cofactor, Matrix.of_apply, mul_assoc, mul_left_comm] using
    Matrix.det_succ_row (Matrix.of psi) i

/-- Mathlib’s `Matrix.det_succ_column` written using the local signed cofactor. -/
theorem cofactor_column_expansion {n : ℕ} (psi : Fin (n + 1) → Fin (n + 1) → R)
    (j : Fin (n + 1)) :
    slaterDeterminant psi = ∑ i, psi i j * cofactor (Matrix.of psi) i j := by
  simpa only [slaterDeterminant, cofactor, Matrix.of_apply, mul_assoc, mul_left_comm] using
    Matrix.det_succ_column (Matrix.of psi) j

/-- Direct application of `Matrix.det_fromBlocks_zero₂₁` to an upper triangular block array. -/
theorem slaterDeterminant_block_triangular {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det := by
  exact Matrix.det_fromBlocks_zero₂₁ A B D

/-- Direct application of `Matrix.det_fromBlocks_zero₁₂` to a lower triangular block array. -/
theorem slaterDeterminant_spin_blocks {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det := by
  exact Matrix.det_fromBlocks_zero₁₂ A C D

/-- The bilinear orbital overlap is definitionally the product with the transpose. -/
theorem overlapMatrix_det_eq {n : ℕ} (psi phi : Fin n → Fin n → R) :
    (overlapMatrix psi phi).det = (Matrix.of psi * (Matrix.of phi)ᵀ).det := by
  rfl

/-- A redundant orbital gives zero by `Matrix.det_updateRow_sum` when its expansion
uses only other occupied rows. This explicit condition also works over rings with zero divisors. -/
theorem slaterDeterminant_linear_dependent_orbitals {n : ℕ} {psi : Fin n → Fin n → R}
    (h : ∃ i, ∃ coeff : Fin n → R, (∀ j, psi i j = ∑ k, coeff k * psi k j) ∧ coeff i = 0) :
    slaterDeterminant psi = 0 := by
  obtain ⟨i, coeff, hrow, hcoeff⟩ := h
  have row_eq : (Matrix.of psi) i = ∑ k, coeff k • (Matrix.of psi) k := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] using hrow j
  have hdet := Matrix.det_updateRow_sum (Matrix.of psi) i coeff
  rwa [← row_eq, Matrix.updateRow_eq_self, hcoeff, zero_smul] at hdet

end

end Chemlib.QuantumChemistry.DeterminantExpansion

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.DeterminantExpansion

variable {n : ℕ}

/-- Energy weighted by the squared real determinant amplitude. -/
def determinantEnergy (ψ : Fin n → Fin n → ℝ) (e : Quantity Energy) : Quantity Energy :=
  (slaterDeterminant ψ ^ 2 : ℝ) • e

/-- Coordinate of the scaled energy. -/
@[chemlib_simp] theorem determinantEnergy_value (ψ : Fin n → Fin n → ℝ) (e : Quantity Energy) :
    (determinantEnergy ψ e).value = (slaterDeterminant ψ ^ 2) * e.value := rfl

/-- Coherent conversion leaves the dimensionless coefficient unchanged. -/
@[chemlib_simp] theorem determinantEnergy_units (u : UnitScale) (ψ : Fin n → Fin n → ℝ)
    (e : Quantity Energy) :
    toUnits u (determinantEnergy ψ e) = (slaterDeterminant ψ ^ 2) * toUnits u e := by
  unfold determinantEnergy
  chemlib_units

/-- Duplicate orbitals eliminate this contribution. -/
theorem determinantEnergy_duplicate {ψ : Fin n → Fin n → ℝ} {i j : Fin n}
    (hij : i ≠ j) (h : ψ i = ψ j) (e : Quantity Energy) : determinantEnergy ψ e = 0 := by
  simp [determinantEnergy, slaterDeterminant_duplicate_orbitals hij h]

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem

/-- Probability weighting preserves the variational energy bound. -/
theorem determinantEnergy_bound {Q H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [QuantumHamiltonianSystem Q H]
    (q : Q) (z : (op q).domain) (hz : z.val ≠ 0) (ψ : Fin n → Fin n → ℝ) :
    determinantEnergy ψ ⟨groundEnergy q⟩ ≤ determinantEnergy ψ ⟨rayleigh q z⟩ :=
  mul_le_mul_of_nonneg_left (rayleigh_lower_bound q z hz) (sq_nonneg _)

end Chemlib.QuantumChemistry.DeterminantExpansion
