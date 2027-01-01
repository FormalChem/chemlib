/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.EssentialSpectrumWeyl
public import Chemlib.QuantumChemistry.Continuum.InfiniteMinMax
public import Chemlib.QuantumChemistry.Continuum.OperatorSpectralBridge

@[expose] public section

noncomputable section

namespace ChemlibTest.ContinuumSpectrum

open Chemlib.QuantumChemistry.Continuum
open Chemlib.QuantumChemistry.Operators
open scoped InnerProductSpace

example (c : ℝ) : (c : ℂ) ∈ essentialSpectrum (shiftDiagOp c) :=
  shiftDiag_mem_essentialSpectrum c

example (c : ℝ) {K : Diagonal.Space →L[ℂ] Diagonal.Space}
    (hK : IsFiniteRankOp K) :
    essentialSpectrum (addBounded (shiftDiagOp c) K) = essentialSpectrum (shiftDiagOp c) :=
  shiftDiag_add_finiteRank_essentialSpectrum c hK

example {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) :
    IsSelfAdjoint q.associatedOp :=
  (associatedOp_spectral_bridge q).1

example {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) (u : V) (hu : q.emb u ≠ 0) :
    q.groundEnergy ≤ ClosedSemiboundedForm.formRayleigh q u :=
  ClosedSemiboundedForm.groundEnergy_le_formRayleigh q hu

example {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : H1As N q) (hu : H1As.toL2As u ≠ 0) :
    (manyBodyClosedForm v lam hlam).groundEnergy ≤
      ClosedSemiboundedForm.formRayleigh (manyBodyClosedForm v lam hlam) u :=
  coulombHamiltonian_groundEnergy_le_rayleigh v lam hlam u hu

example : True := by
  fail_if_success exact shiftDiag_mem_essentialSpectrum (0 : ℝ)
  trivial

example : True := by
  fail_if_success exact ClosedSemiboundedForm.formRayleigh
  trivial

end ChemlibTest.ContinuumSpectrum
