/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib

noncomputable section

namespace ChemlibTest.V29NewAPIs

open Chemlib Foundations Units Thermodynamics Kinetics QuantumChemistry.Operators
open StatisticalMechanics.IsingPhaseTransition Dynamics.NeumannPoincareRD

example {L : ℕ} (o : Peierls.Site L) (β J : ℝ) (h : Peierls.Cold (β * J)) :
    0 < Peierls.magnetization β J o := by
  have hm := peierls_long_range_order o β J h
  exact hm.1.trans_le hm.2

example {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
    {k : Rates R} (hk : PosRates k) (hd : N.deficiency = 0) (hw : N.IsWeaklyReversible)
    (x : S → ℝ) (hx : IsPos x) : ∃ y, N.PosCompatClass x y ∧ N.IsComplexBalanced k y := by
  let m : RatedNetwork S C R := ⟨N, k, hk⟩
  obtain ⟨y, ⟨hy, _, hb⟩, _⟩ := (ReactionNetworkSystem.toNetwork m).deficiency_zero_theorem
    (ReactionNetworkSystem.rateConst_pos m) hd hw x hx
  exact ⟨y, hy, hb⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example {A B : DenselyDefinedSymmetricOp H} {a b : ℝ} (ha : A.IsSelfAdjointOp)
    (h : A.IsRelativelyBounded B a b) : (A.perturb B h.dom).IsSelfAdjointOp :=
  (DenselyDefinedSymmetricOp.kato_rellich_selfAdjoint ha h).1

example : QuantumHamiltonianSystem (PerturbedHamiltonian H) H := inferInstance
example : ThermodynamicPhase IdealGasPhaseState Unit := inferInstance
example : ChemicalMixture MargulesBinaryMixture (Fin 2) := inferInstance
example : ReactionNetworkSystem FirstOrderDecayNetwork (Fin 2) := inferInstance

#check Dynamics.NeumannPoincare.wirtinger
#check ForwardMultiFlow.convergence
#check Data.convergence
#check Data.tendsto_distance

example : Pressure + Volume = Energy := by chemlib_units

example (x : ℝ) : x + 0 = x := by
  fail_if_success chemlib_units
  exact add_zero x

end ChemlibTest.V29NewAPIs
