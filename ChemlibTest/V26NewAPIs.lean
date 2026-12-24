/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib

namespace ChemlibTest.V26NewAPIs

open Chemlib Chemlib.Foundations Chemlib.Foundations.Units
open Chemlib.Foundations.QuantityBridge Chemlib.Foundations.UnitSystems

example {d : Dimension} (u : UnitScale) (x y : Quantity d) :
    sameDimRatio x y = ⟨toUnits u x / toUnits u y⟩ := by
  quantity_bridge (sameDimRatio_in_units u x y)

open Thermodynamics.EquationOfStateClass Thermodynamics.EquationOfStateQuantity

example {M : Type*} [EquationOfState M] {m : M} (s : MolarState m)
    (h : s.zQ.value = 1) : s.pressureQ = s.ideal :=
  s.pressure_eq_ideal h

example (s : Electrochemistry.NernstQuantityBridge.NernstState) :
    s.nernstPotentialQ.value =
      Electrochemistry.NernstEquation.nernst
        s.E0.value s.R.value s.T.value s.n s.F.value s.Q.value :=
  s.nernstPotentialQ_value

example {M S R : Type*} [Fintype R] [StoichiometricSystem M S R] (m : M) :
    StoichiometricSystem.change m 0 = 0 :=
  StoichiometricSystem.change_zero m

example {M : Type*} [LinearTransportLaw M] (m : M) (x : ℝ) :
    0 ≤ x * LinearTransportLaw.J m x :=
  LinearTransportLaw.dissipation_nonneg m x

example {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearFluxLaw M E]
    (m : M) (x : E) : LinearFluxLaw.dissipation m x = LinearFluxLaw.symmPart m x x :=
  LinearFluxLaw.dissipation_eq_symm_part m x

open Kinetics Kinetics.ReversibleInterface

noncomputable section

example : StoichiometricSystem (StoichiometricSystem.KineticStoich (Fin 3) (Fin 2) (Fin 1))
    (Fin 3) (Fin 1) := inferInstance
example : LinearTransportLaw LinearTransportLaw.FickSlab := inferInstance
example : LinearFluxLaw (LinearFluxLaw.OnsagerLinearFlux 2)
    (Thermodynamics.EntropyProduction.Force 2) := inferInstance
example : ReversibleInterface ButlerVolmer ℝ := inferInstance

end

example {M X : Type*} [ReversibleInterface M X] (m : M) (x : X) (hx : x ∈ domain m) :
    netFlux m x = 0 ↔ affinity m x = 0 :=
  netFlux_eq_zero_iff m x hx

open QuantumChemistry.Operators

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : selfAdjoint (H →L[ℂ] H)) (t : ℝ) (ψ : H) :
    ‖(evolve A t).val ψ‖ = ‖ψ‖ :=
  norm_evolve A t ψ

example : groundEnergyInf (Diagonal.multiplier Diagonal.oscillator) = 1 / 2 :=
  Diagonal.oscillator_groundEnergyInf

example (k : Quantity Frequency) :
    DimensionalKinetics.firstOrderHalfLife k =
      NuclearAndRadiochemistry.DimensionalNuclear.halfLife k :=
  Bridges.DimensionalCrossDomain.halfLife_eq k

-- These declarations must also be available to clients of the root facade.
example := @pauli_symmetric
example := @robertson_schrodinger
example := @Structure.PointGroupRepresentation.character_inversion
open SpectroscopyAndPhotochemistry.RepresentationSelection in
example := @dipole_transition_forbidden_of_char_sum_zero
example := @Kinetics.LindemannFalloff.productFlux_error
example := @StatisticalMechanics.CanonicalMicroscopicBridge.heatCapacity_eq_finset
example := @Thermodynamics.NonidealSolution.gibbsDuhem_isothermal_isobaric
example := @Thermodynamics.NonidealOpenThermodynamics.freeEnergy_balance
example := @Bridges.ThermodynamicCrossDomain.boltz_stationary

end ChemlibTest.V26NewAPIs
