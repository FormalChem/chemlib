/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Chemlib.QuantumChemistry.Continuum.EssentialSpectrumWeyl
public import Chemlib.QuantumChemistry.Continuum.InfiniteMinMax
public import Chemlib.QuantumChemistry.Continuum.OperatorSpectralBridge

/-! # Continuum spectrum checks

## Physical Scope

These examples exercise the essential-spectrum and min--max bridges.
-/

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
    (q : ClosedSemiboundedForm V H) {z : ℂ}
    (hz : z ∈ essentialSpectrum q.associatedOp) : z.im = 0 :=
  associatedOp_essentialSpectrum_real q hz

example {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) :
    ClosedSemiboundedForm.minMaxLevel q 0 = q.groundEnergy :=
  ClosedSemiboundedForm.minMaxLevel_zero_eq_groundEnergy q

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ essentialSpectrum T) :
    z ∈ operatorSpectrum T :=
  mem_operatorSpectrum_of_mem_essentialSpectrum hz

example : True := by
  fail_if_success exact mem_operatorSpectrum_of_mem_essentialSpectrum
  trivial

end ChemlibTest.ContinuumSpectrum
