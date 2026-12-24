/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.All
public import Chemlib.Foundations.Units
public import Chemlib.PolymerAndSoftMatter.GaussianChainSpring

/-!
# Canonical heat capacities and Gaussian chain elasticity
-/

@[expose] public section

namespace Examples.Canonical
open Chemlib.StatisticalMechanics EnsembleCore.SummableEnsemble
open Chemlib.Foundations.Units
open Chemlib.PolymerAndSoftMatter.GaussianChainSpring

noncomputable section

/-- A ground state and two degenerate excited states in reduced energy units. -/
def levels : Fin 3 → ℝ := ![0, 2, 2]

example (β : ℝ) (hβ : 0 < β) :
    (ofFintype β levels).partitionZ = 1 + 2 * Real.exp (-(β * 2)) := by
  rw [(EnsembleBridge.ofFintype_eq_boltzmann levels hβ).1]
  simp [BoltzmannGibbs.Z, Fin.sum_univ_succ, levels]
  ring

example (β : ℝ) :
    (ofFintype β levels).heatCapacityMolar gasConstantOfUnits.R =
      avogadroConstant.value *
        (ofFintype β levels).heatCapacityPerParticle boltzmannConstantOfUnits.kB :=
  heatCapacityMolar_eq_mul_perParticle _ gasConstantOfUnits_eq_avogadro_mul_boltzmann

/-- A hundred unit segments with kB set to one. -/
def chain : ModelAssumptions where
  segments := 100
  segments_pos := by decide
  length := 1
  length_pos := zero_lt_one
  kB := 1
  kB_pos := zero_lt_one
  internalEnergy := 0

example {V : ℝ} (hV : 0 < V) (T r : ℝ) :
    deriv (freeEnergyWithRefVolume chain V T) r = 3 * T * r / 100 := by
  rw [deriv_freeEnergyWithRefVolume chain hV, force_eq]
  norm_num [chain]

end
end Examples.Canonical
