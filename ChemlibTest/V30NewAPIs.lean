/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib.ComputationalChemistry.ComputationalStructureSynthesis
import Chemlib.ComputationalChemistry.CoupledClusterField
import Chemlib.ComputationalChemistry.EquivarianceD
import Chemlib.Dynamics.BoxNeumannPoincare
import Chemlib.Dynamics.CaratheodoryFlow
import Chemlib.Dynamics.PositiveInvariance
import Chemlib.Electrochemistry.BatteryThermodynamics
import Chemlib.Electrochemistry.TafelIdentifiability.UnconstrainedObserver
import Chemlib.Foundations.DirectedMatrixTree
import Chemlib.Kinetics.DirectedKernelBridge
import Chemlib.Kinetics.MassActionJacobian
import Chemlib.Kinetics.PetriCRNComposition
import Chemlib.Kinetics.ReactionDynamicsSynthesis
import Chemlib.Kinetics.RealReactionNetwork
import Chemlib.Kinetics.SiphonClosure
import Chemlib.QuantumChemistry.HartreeFockExistence
import Chemlib.QuantumChemistry.MolecularSymmetryAction
import Chemlib.QuantumChemistry.Operators.CoulombHardy
import Chemlib.QuantumChemistry.Operators.HamiltonianModels
import Chemlib.StatisticalMechanics.IsingGibbsCoexistence
import Chemlib.StatisticalMechanics.MultiDimLatticeLimit
import Chemlib.Structure.SachsTheorem.Basic
import Chemlib.SurfaceAndCatalysis.UnicyclicCatalyticCycle
import Chemlib.Thermodynamics.ActivityCoefficients
import Chemlib.Thermodynamics.ExcessGibbsPhaseEq
import Chemlib.Thermodynamics.IdealSolutionMixing

set_option warningAsError true

noncomputable section

namespace ChemlibTest.V30NewAPIs

open Chemlib Foundations Units Kinetics Dynamics QuantumChemistry QuantumChemistry.Operators
open ComputationalChemistry StatisticalMechanics Thermodynamics

#check RadialWavefunction.hardy
#check DenselyDefinedSymmetricOp.coulomb_selfAdjoint_lower_bound
#check MolecularSymmetryAction.multiplet_degeneracy
#check QuantumHamiltonianSystem.toUnits_ionization_gap_of_trials

open HartreeFockExistence in
example {M N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ) (V : Fin M → Fin M → Fin M → Fin M → ℂ)
    (hn : N ≤ M) : ∃ C ∈ Stiefel M N, ∀ D ∈ Stiefel M N, hfEnergy h V C ≤ hfEnergy h V D := by
  obtain ⟨C, hc, hm⟩ := exists_hfEnergy_minimizer h V hn
  exact ⟨C, hc, fun _ hd => hm hd⟩

example {I : Type*} {dim : I → ℕ} [∀ i, Nonempty (Fin (dim i))]
    (system : ∀ i, MatrixSystem (dim i)) (i : I) :
    QuantumHamiltonianSystem.sectorEnergy (system i) =
      (⟨VariationalPrinciple.groundEnergy (system i).matrix (system i).hermitian⟩ :
        Quantity Energy) :=
  MatrixSystem.sectorEnergy_eq system i

#check MultiDimLatticeLimit.Model.pressure_limit
#check MultiDimLatticeLimit.Model.pressure_convex
#check IsingCenteredBox.finite_dlr

open IsingGibbsCoexistence IsingPhaseTransition in
example {β J : ℝ} (h : Peierls.Cold (β * J)) :
    ∃ μ ν : State, IsGibbs β J μ ∧ IsGibbs β J ν ∧ μ ≠ ν := by
  obtain ⟨μ, ν, _, _, hp, hm, _, _, hn⟩ := coexistence h
  exact ⟨μ, ν, hp, hm, hn⟩

#check BoxNeumannPoincare.wirtinger
#check BoxNeumannPoincare.sharp
#check IsCaratheodoryForwardSolution.massAction_conservation
#check PositiveInvariance.exponential_lower_bound
#check DirectedMatrixTree.DirectedGraph.directedLaplacian_treeWeightVec
#check PetriCRNComposition.serial_balanced
#check PetriCRNComposition.nonnegative_seq

section
variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

example (k : Rates R) {x : S → ℝ} (hx : IsPos x) :
    fderiv ℝ (N.toRealNetwork.massActionVFR k) x = N.toRealNetwork.massActionJacobian k x := by
  rw [N.massActionVFR_eq_massActionVF]
  exact (N.hasFDerivAt_massActionVF k hx).fderiv

example (W : Finset S) : N.IsSiphon (N.greatestSiphon W) :=
  (N.greatestSiphon_isGreatest W).1.2

example (k : Rates R) : N.laplacian k (N.linkageWeights k) = 0 := by
  rw [← N.directedGraph_mulVec]
  exact N.linkageWeights_kernel k

end

#check ReactionDynamicsSynthesis.forwardPositive
#check ReactionDynamicsSynthesis.steadyDirected
#check ExcessGibbsPhaseEq.envelope_eq_iff_tpd
#check ExcessGibbsPhaseEq.binary_common_tangent
#check SurfaceAndCatalysis.UnicyclicCatalyticCycle.campbell_sum

open Electrochemistry.TafelIdentifiability.UnconstrainedObserver in
example (p : UnconstrainedVTParams) {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < vtSteadyCurrent p c η ∧ vtSteadyTheta p c η < 1 :=
  ⟨vtSteadyCurrent_pos p hc η, (vtSteadyTheta_mem_Ioo p hc η).2⟩

open Electrochemistry.TafelIdentifiability.UnconstrainedObserver in
example (p : UnconstrainedVHParams) (η : ℝ) :
    letI := Electrochemistry.ElectrochemicalSystemsSynthesis.transferBranches
      UnconstrainedVHParams.k2p0 UnconstrainedVHParams.k2m0 UnconstrainedVHParams.β2
      UnconstrainedVHParams.f UnconstrainedVHParams.k2p0_pos UnconstrainedVHParams.k2m0_pos
    ReversibleInterface.fwd p η = vhK2p p η := rfl

#check Electrochemistry.ElectrochemicalSystemsSynthesis.dischargeEfficiency
#check EquivarianceD.sum_torqueD_eq_zero_of_SOd
#check ComputationalStructureSynthesis.averageNetForce
#check ComputationalStructureSynthesis.trialFreeEnergyBound
#check CoupledClusterField.bch_exact
#check CoupledClusterField.bch_exact_real
#check Structure.SachsTheorem.MatePerm
#check Structure.SachsTheorem.matesEquivMatchings
#check ActivityCoefficients.expandPartial
#check ActivityCoefficients.fittedLog
#check ActivityCoefficients.weightedExcess
#check IdealSolutionMixing.isOpen_posOrthant
#check IdealSolutionMixing.idealGibbs_hasFDerivAt

end ChemlibTest.V30NewAPIs
