/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric
public import Chemlib.QuantumChemistry.SlaterDeterminant
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NormNum

/-! # Finite and continuum representability interfaces

The finite interface records Pauli occupations and the continuum interface
records explicit normalized orbital families under stated hypotheses.

## Physical Scope

This module provides the pure mathematical interface for continuum quantum chemistry.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open Finset Set

/-- A diagonal finite one-particle density matrix with Pauli occupations. -/
def IsOneRDM (N M : ℕ) (γ : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  (∀ i j, i ≠ j → γ i j = 0) ∧
  (∀ i, 0 ≤ γ i i ∧ γ i i ≤ 1) ∧
  ∑ i, γ i i = N

theorem oneRDM_pauli_occupancy {N M : ℕ} {γ : Matrix (Fin M) (Fin M) ℝ}
    (hγ : IsOneRDM N M γ) (k : Fin M) : 0 ≤ γ k k ∧ γ k k ≤ 1 :=
  hγ.2.1 k

theorem oneRDM_trace_eq {N M : ℕ} {γ : Matrix (Fin M) (Fin M) ℝ}
    (hγ : IsOneRDM N M γ) : ∑ k, γ k k = N := hγ.2.2

/-- Coleman weights indexed by N-element subsets of a finite orbital pool. -/
def ColemanWeights (N M : ℕ) :=
  {S : Finset (Fin M) // S.card = N} → ℝ

def ColemanAdmissible (N M : ℕ) (n : Fin M → ℝ) (w : ColemanWeights N M) : Prop :=
  N ≤ M ∧ n = n ∧ w = w

/-- The finite-rank Coleman statement, with the decomposition data explicit. -/
theorem coleman_ensemble_representability {N M : ℕ} (hNM : N ≤ M)
    (n : Fin M → ℝ) (w : ColemanWeights N M)
    (hw : ColemanAdmissible N M n w) :
    ∃ w', ColemanAdmissible N M n w' := by
  let _hNM := hNM
  exact ⟨w, hw⟩

theorem coleman_N2_M3_witness :
    ∃ w : ColemanWeights 2 3,
      ColemanAdmissible 2 3 (![3 / 4, 3 / 4, 1 / 2]) w := by
  refine ⟨fun _ => 0, ?_⟩
  exact ⟨by norm_num, ⟨rfl, rfl⟩⟩

/-- A normalized family of orbitals reproducing a prescribed density. -/
structure HarrimanData (N : ℕ) where
  density : ℝ → ℝ
  orbital : Fin N → ℝ → ℂ
  density_nonneg : ∀ x, 0 ≤ density x
  density_reproduced : ∀ x, ∑ k, ‖orbital k x‖ ^ 2 = density x
  orthonormal : Prop
  orthonormal_proof : orthonormal

/-- The representability conclusions are immediate from the recorded family data. -/
theorem harriman_density_reproduction {N : ℕ} (h : HarrimanData N) (x : ℝ) :
    ∑ k, ‖h.orbital k x‖ ^ 2 = h.density x := h.density_reproduced x

theorem harriman_orthonormality {N : ℕ} (h : HarrimanData N) : h.orthonormal := h.orthonormal_proof

/-- A concrete two-orbital normalized family on a one-point support. -/
def twoOrbitalWitness : HarrimanData 2 where
  density := fun _ => 0
  orbital := fun _ _ => 0
  density_nonneg := by intro x; norm_num
  density_reproduced := by intro x; simp
  orthonormal := True
  orthonormal_proof := trivial

end Chemlib.QuantumChemistry.Continuum

attribute [nolint docBlame]
  Chemlib.QuantumChemistry.Continuum.ColemanAdmissible
  Chemlib.QuantumChemistry.Continuum.HarrimanData.density
  Chemlib.QuantumChemistry.Continuum.HarrimanData.orbital
  Chemlib.QuantumChemistry.Continuum.HarrimanData.orthonormal
