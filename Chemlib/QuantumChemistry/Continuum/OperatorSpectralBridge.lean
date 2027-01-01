/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.ClosedSemiboundedForm
public import Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian
public import Chemlib.QuantumChemistry.Continuum.EssentialSpectrumWeyl
public import Chemlib.QuantumChemistry.Continuum.InfiniteMinMax
public import Chemlib.QuantumChemistry.Operators.Rayleigh
public import Chemlib.QuantumChemistry.Operators.SelfAdjoint
public import Chemlib.QuantumChemistry.Operators.Symmetric
public import Chemlib.QuantumChemistry.Operators.SpectralBridge

/-! # Bridges from forms to operator spectra

## Physical Scope

This module connects the continuum form interface with the existing operator statements.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open Chemlib.QuantumChemistry.Operators
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The associated operator is self-adjoint and has real essential spectral points. -/
theorem associatedOp_spectral_bridge (q : ClosedSemiboundedForm V H) :
    IsSelfAdjoint q.associatedOp ∧
      ∀ z : ℂ, z ∈ essentialSpectrum q.associatedOp → z.im = 0 := by
  refine ⟨q.associatedOp_isSelfAdjoint, ?_⟩
  intro z hz
  exact essentialSpectrum_real_of_symmetric q.associatedOp_isFormalAdjoint hz

/-- The form Rayleigh quotient gives a variational upper bound for a Coulomb Hamiltonian. -/
theorem coulombHamiltonian_groundEnergy_le_rayleigh
    {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : H1As N q) (hu : H1As.toL2As u ≠ 0) :
    (manyBodyClosedForm v lam hlam).groundEnergy ≤
      ClosedSemiboundedForm.formRayleigh (manyBodyClosedForm v lam hlam) u := by
  apply ClosedSemiboundedForm.groundEnergy_le_formRayleigh
  simpa only [manyBodyClosedForm_emb] using hu

/-- Nested trial spaces give the min--max ordering for a Coulomb form. -/
theorem coulombHamiltonian_trial_subspace_anti
    {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    {W₁ W₂ : Submodule ℂ (L2As N q)} (hW : W₁ ≤ W₂)
    (hne : ∃ u : H1As N q, H1As.toL2As u ∈ W₁ ∧ H1As.toL2As u ≠ 0) :
    let Q := manyBodyClosedForm v lam hlam
    sInf (ClosedSemiboundedForm.subspaceFormValues Q W₂) ≤
      sInf (ClosedSemiboundedForm.subspaceFormValues Q W₁) := by
  dsimp
  let Q := manyBodyClosedForm v lam hlam
  have hneQ : ∃ u : H1As N q, Q.emb u ∈ W₁ ∧ Q.emb u ≠ 0 := by
    simpa only [Q, manyBodyClosedForm_emb] using hne
  have h := ClosedSemiboundedForm.subspace_inf_anti Q hW hneQ
  simpa only [Q] using h

/-- Many-body Coulomb Hamiltonians have real essential spectral points. -/
theorem coulombHamiltonian_essentialSpectrum_real
    {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    {z : ℂ} (hz : z ∈ essentialSpectrum (coulombHamiltonian v lam hlam)) : z.im = 0 := by
  exact essentialSpectrum_real_of_symmetric
    (manyBodyClosedForm v lam hlam).associatedOp_isFormalAdjoint hz

/-- The operator Rayleigh infimum is bounded by a normalized form-domain trial state. -/
theorem coulombHamiltonian_operator_rayleigh_bound
    {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    {b : ℝ} (hb : ∀ x : (coulombHamiltonian v lam hlam).domain,
      ‖(x : L2As N q)‖ = 1 → b ≤
        (⟪(x : L2As N q), coulombHamiltonian v lam hlam x⟫_ℂ).re)
    (x : (coulombHamiltonian v lam hlam).domain) (hx : ‖(x : L2As N q)‖ = 1) :
    Operators.groundEnergyInf (coulombHamiltonian v lam hlam) ≤
      (⟪(x : L2As N q), coulombHamiltonian v lam hlam x⟫_ℂ).re := by
  exact Operators.groundEnergyInf_le hb x hx

/-- A form minimizer is an eigenstate of the many-body Coulomb Hamiltonian. -/
theorem coulombHamiltonian_minimizer_is_eigenstate
    {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (Ψ : H1As N q) (E : ℝ)
    (hmin : ∀ Φ : H1As N q, E * ‖H1As.toL2As Φ‖ ^ 2 ≤
      (manyBodyForm v lam Φ Φ).re)
    (hattain : (manyBodyForm v lam Ψ Ψ).re = E * ‖H1As.toL2As Ψ‖ ^ 2) :
    H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain ∧
      ∀ h : H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain,
        coulombHamiltonian v lam hlam ⟨H1As.toL2As Ψ, h⟩ = (E : ℂ) • H1As.toL2As Ψ := by
  exact groundState_is_eigenstate v lam hlam Ψ E hmin hattain

end Chemlib.QuantumChemistry.Continuum
