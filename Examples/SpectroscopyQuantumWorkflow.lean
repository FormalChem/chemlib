/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.SpectroscopyAndPhotochemistry.SelectionRules
public import Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi
public import Chemlib.Foundations.DimensionalChemistry

/-!
# Resonant excitation and absorbance of the excited population
-/

@[expose] public section

namespace Examples.SpectroscopyQuantumWorkflow
open Chemlib.SpectroscopyAndPhotochemistry SelectionRules TwoLevelRabi
open Chemlib.Foundations.Units Chemlib.Foundations.Premises
open Chemlib.Foundations.DimensionalChemistry

-- An odd dipole couples the even ground state to the odd excited state.
example (field : ℝ) (hf : 0 < field) :
    0 < field * planeDot (0, 1) (planeSwap (1, 0)) := by
  rw [example_transition_nonvanishing.2.2.2, mul_one]
  exact hf

-- Match the measured gap to the SI photon energy.
example (h : PlanckConstant) (hh : h = planckConstantOfUnits)
    (ν : Quantity Frequency) (hν : 0 < ν.value) (gap : Quantity Energy)
    (hg : gap.value = h.h * ν.value) : photonEnergy ν = gap := by
  apply Quantity.ext
  rw [photonEnergy_si ν hν, hg, hh]

-- A selective probe sees the full concentration after a resonant π pulse.
example {Ω : ℝ} (hΩ : 0 < Ω) {ψ : ℝ → State} (hψ : GroundIVP Ω 0 ψ)
    (ε : Quantity MolarAbsorptivity) (b : Quantity Length) (c : Quantity Concentration)
    (hε : 0 < ε.value) (hb : 0 < b.value) (hc : 0 < c.value) :
    (beerLambert ε b (excitedPopulation ψ (Real.pi / Ω) • c)).value =
      ε.value * b.value * c.value := by
  rw [(resonance_pulses hΩ hψ).1, one_smul, beerLambert_si ε b c hε hb hc]

end Examples.SpectroscopyQuantumWorkflow
