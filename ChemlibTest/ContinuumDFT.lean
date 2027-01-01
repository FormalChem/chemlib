/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.AbstractTwoStateHK
public import Chemlib.QuantumChemistry.Continuum.HohenbergKohnContinuum
public import Chemlib.QuantumChemistry.Continuum.DualPairingFenchel
public import Chemlib.QuantumChemistry.Continuum.LevyLiebFunctional
public import Chemlib.QuantumChemistry.Continuum.FermionicRepresentability
public import Chemlib.QuantumChemistry.Continuum.HellmannFeynmanVirial

@[expose] public section
namespace ChemlibTest.ContinuumDFT

open Chemlib.QuantumChemistry.Continuum
open MeasureTheory

example {V H Pot : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot]
    (P : TwoStatePairing V H Pot) [CompleteSpace V] (h k : Pot) :
    X12SeminormSq P (h + k) + X12SeminormSq P (h - k) =
      2 * X12SeminormSq P h + 2 * X12SeminormSq P k :=
  X12SeminormSq_parallelogram P h k

example {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y] [Nonempty Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) {x : X} {y : Y}
    (hb : BddAbove (dualFenchelValues B f y)) :
    B x y ≤ f x + dualFenchelConjugate B f y :=
  fenchel_young B f hb

example : dualFenchelConjugate realBilinearPairing (fun x : ℝ => x ^ 2 / 2) 1 = 1 / 2 :=
  by simpa using quadratic_witness 1

example : ∃ w : ColemanWeights 2 3,
    ColemanAdmissible 2 3 (![3 / 4, 3 / 4, 1 / 2]) w :=
  coleman_N2_M3_witness

example : 2 * ((1 : ℝ) ^ 2 / 2) + (-1 : ℝ) = 0 := by norm_num

example (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) :
    liebFunctional n q ρ = 0 := by simp [liebFunctional]

#check theorem_4E1_stability
#check theorem_4E1_stability_N
#check theorem_4E1_quotient_stability
#check X12_seminorm_eq_zero_iff_ae_const

end ChemlibTest.ContinuumDFT
