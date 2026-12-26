/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.Operators.SymmetricCore
public import Chemlib.QuantumChemistry.SpinHalf
public import Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi

/-!
# Symmetry of the Pauli and Rabi operators
-/

@[expose] public section

namespace Chemlib.QuantumChemistry.Operators

/-- The three Pauli matrices act symmetrically on complex two-component spinors. -/
theorem pauli_symmetric (k : Fin 3) :
    (Matrix.toEuclideanLin (SpinHalf.pauli k)).IsSymmetric :=
  matrix_symmetric (SpinHalf.pauli_isHermitian k)

open Chemlib.SpectroscopyAndPhotochemistry in
/-- The two-level Rabi Hamiltonian is symmetric for all real couplings and detunings. -/
theorem rabi_symmetric (Ω Δ : ℝ) :
    (Matrix.toEuclideanLin (TwoLevelRabi.hamiltonian Ω Δ)).IsSymmetric :=
  matrix_symmetric (TwoLevelRabi.hamiltonian_isHermitian Ω Δ)

open Chemlib.Foundations.Units QuantumHamiltonianSystem
open scoped InnerProductSpace

/-- Physical Pauli energy for a normalized trial state of a Pauli Hamiltonian. -/
theorem pauli_trialEnergy {Q : Type*} [QuantumHamiltonianSystem Q (EuclideanSpace ℂ (Fin 2))]
    (q : Q) (x : (op q).domain) (hx : ‖x.val‖ = 1) (k : Fin 3)
    (ha : (op q).op x = Matrix.toEuclideanLin (SpinHalf.pauli k) x.val)
    (e : Quantity Energy) :
    rayleigh q x • e = quadraticEnergy (Matrix.toEuclideanLin (SpinHalf.pauli k)) x.val e := by
  rw [rayleigh_of_unit q x hx, ha, quadraticEnergy]

end Chemlib.QuantumChemistry.Operators
