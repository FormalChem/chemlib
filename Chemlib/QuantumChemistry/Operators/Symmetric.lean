/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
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

end Chemlib.QuantumChemistry.Operators
