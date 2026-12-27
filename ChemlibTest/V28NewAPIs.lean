/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib

/-! # Downstream visibility of chemistry interfaces, tactics and domain theorems -/

namespace ChemlibTest.V28NewAPIs

open Chemlib Chemlib.Foundations Units Premises Matrix

#check ChemicalMixture
#check Thermodynamics.ThermodynamicPhase
#check Kinetics.ReactionNetworkSystem.toNetwork
#check QuantumChemistry.Operators.QuantumHamiltonianSystem

example (s : ThermalState) : 0 < s.R * s.T := by chemlib_pos

example : Pressure + MolarVolume = MolarEnergy := by chemlib_units

example (n F D δ cb : ℝ) :
    Electrochemistry.LimitingCurrent.current n F D δ cb cb = 0 := by chemlib_simp_all

example {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v w : κ → ℝ) :
    A *ᵥ (v + w) = A *ᵥ v + A *ᵥ w := by chemlib_stoich

example (U p V T S : ℝ) : U + p * V - T * S = U - T * S + p * V := by chemlib_thermo

#check QuantumChemistry.Operators.DenselyDefinedSymmetricOp.kato_rellich
#check QuantumChemistry.Laguerre.orthogonal
#check QuantumChemistry.Hydrogen.Atom.eigenfunction
#check StatisticalMechanics.LatticeThermodynamicLimit.Potential.pressure_limit
#check StatisticalMechanics.IsingPhaseTransition.Peierls.uniform_order
#check Kinetics.ReactionNetwork.deficiency_zero_with_witness
#check Kinetics.ReactionNetwork.stationary_probability
#check Kinetics.ReactionNetwork.poisson_large_deviation
#check Dynamics.ReactionDiffusionPDE.MultiFlow.convergence
#check Dynamics.TuringInstability.Model.continuous_iff
#check SpectroscopyAndPhotochemistry.MolecularOrbitalSelection.laporte

end ChemlibTest.V28NewAPIs
