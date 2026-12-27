/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.IdealGasAndEnsembles
public import Chemlib.Thermodynamics.NonidealOpenThermodynamics
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics

/-!
# Canonical ensembles and molar phases

A molecular spectrum uses β = 1/(k_B T). Matching a phase instead requires a molar
spectrum with β = 1/(R T). The energy zero must agree in both descriptions.
Mechanical data and composition come from the phase.

## ModelAssumptions

- **Premise structure** `Corresponds` matches temperature, energy, entropy and heat capacity.
- **Physical idealizations** The ensemble represents the phase at one fixed volume.
- **Validity regime** The molar spectrum shares the energy reference and the scale R T.
- **Failure modes** A molecular inverse temperature changes the conversion to molar quantities.
- **Regime-independent results** The molecular Legendre identity needs no matching phase.
-/

@[expose] public section

namespace Chemlib.Bridges.PhaseCanonicalBridge

open Chemlib.Foundations Chemlib.Foundations.Premises
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.StatisticalMechanics CanonicalSystem CanonicalEnsemble
open Chemlib.Thermodynamics ThermodynamicPhase

variable {A : Type*} [CanonicalEnsemble A]

/-- Molecular Helmholtz energy from the partition sum. -/
theorem molecularHelmholtz {M : Type*} [CanonicalEnsemble M] (a : M)
    (k : BoltzmannConstant) (t : PositiveTemperature)
    (hb : invTemp a = 1 / (k.kB * t.T)) :
    freeEnergy a = -(k.kB * t.T) * Real.log (partitionZ a) := by
  rw [freeEnergy_eq, hb, one_div_one_div]

/-- The molecular Legendre transform restores entropy units with Boltzmann's constant. -/
theorem molecularLegendre (a : A) (k : BoltzmannConstant) (t : PositiveTemperature)
    (hb : invTemp a = 1 / (k.kB * t.T)) :
    freeEnergy a = meanEnergy a - t.T * (k.kB * canonicalEntropy a) := by
  have hp : 0 < invTemp a := by rw [hb]; chemlib_pos
  rw [freeEnergy_eq_meanEnergy_sub_entropy_div_invTemp a hp, hb,
    div_div_eq_mul_div, div_one]
  chemlib_thermo

/-- The nonnegative reduced heat capacity is the scaled second cumulant. -/
theorem reducedCapacity (a : A) :
    heatCapacity a = invTemp a ^ 2 * energyVariance a ∧ 0 ≤ heatCapacity a :=
  ⟨heatCapacity_eq a, heatCapacity_nonneg a⟩

/-- The canonical entropy agrees with the Shannon sum of finite Boltzmann weights. -/
theorem boltzmannEntropy {I : Type*} [Fintype I] (m : BoltzmannCanonical I)
    (hb : 0 < m.β) : canonicalEntropy m = BoltzmannGibbs.entropy m.β m.energy := by
  let _ := m.nonempty
  rw [canonicalEntropy_eq_log_partition_add_meanEnergy m hb.ne',
    BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ _ _ hb, add_comm]
  rfl

/-- Translational fluctuations reproduce the ideal gas heat capacity. -/
theorem idealGasFluctuations (g : IdealGasAndEnsembles.IdealGasCanonical) :
    g.k.kB * (invTemp g ^ 2 * energyVariance g) = g.k.kB * (3 * g.particles / 2) := by
  rw [← heatCapacity_eq]
  exact IdealGasAndEnsembles.idealGas_heatCapacity g

variable {P S : Type*} [Fintype S] [ChemicalMixture P S] [ThermodynamicPhase P S]

/-- Matching data for a molar spectrum at one state, including its isochoric response. -/
structure Corresponds (p : P) (a : A) : Prop where
  /-- The mixture fixes the thermal scale. -/
  beta : invTemp a = 1 / ((ChemicalMixture.thermalState p).R * (temperature p).T)
  /-- The mean uses the same molar reference energy as the phase. -/
  energy : molarInternalEnergy p = meanEnergy a
  /-- The phase entropy includes the molar gas constant. -/
  entropy : molarEntropy p = (ChemicalMixture.thermalState p).R * canonicalEntropy a
  /-- The response is for the same fixed-volume experiment. -/
  response : heatCapacityV p = heatCapacityMolar a (ChemicalMixture.thermalState p).R

/-- A single zero-energy level matches a pure phase with unit pressure work. -/
theorem singleton_correspondence :
    ∃ p : StablePhase (ActivityMixtureState Unit) Unit,
      ∃ a : BoltzmannCanonical Unit, Corresponds p a := by
  let m : ActivityMixtureState Unit :=
    ⟨⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => 1,
      ⟨⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩⟩⟩, fun _ => 1, fun _ => zero_lt_one⟩
  let p : StablePhase (ActivityMixtureState Unit) Unit :=
    ⟨m, ⟨1, zero_lt_one⟩, ⟨1⟩, zero_lt_one, ⟨0⟩, ⟨0⟩, le_rfl, ⟨0⟩, ⟨0⟩, le_rfl, le_rfl⟩
  refine ⟨p, ⟨inferInstance, 1, fun _ => 0⟩, ?_, ?_, ?_, ?_⟩
  · change (1 : ℝ) = 1 / (1 * 1)
    simp
  · change (∑ _ : Unit, (1 : ℝ) * (1 + 1 * 1 * Real.log 1)) / (∑ _ : Unit, (1 : ℝ)) +
      1 * 0 - 1 * 1 = BoltzmannGibbs.meanE 1 (fun _ : Unit => 0)
    simp [BoltzmannGibbs.meanE]
  · change (0 : ℝ) = 1 * (1 * (BoltzmannGibbs.meanE 1 (fun _ : Unit => 0) -
      BoltzmannGibbs.freeEnergy 1 (fun _ : Unit => 0)))
    simp [BoltzmannGibbs.meanE, BoltzmannGibbs.freeEnergy, BoltzmannGibbs.Z]
  · change (0 : ℝ) = 1 * BoltzmannGibbs.heatCapacity 1 (fun _ : Unit => 0)
    simp [BoltzmannGibbs.heatCapacity, BoltzmannGibbs.varE, BoltzmannGibbs.meanE]

/-- A matching spectrum determines the internal energy by the partition sum and entropy. -/
theorem internalEnergy {M X I : Type*} [CanonicalEnsemble M] [Fintype I]
    [ChemicalMixture X I] [ThermodynamicPhase X I] {x : X} {m : M} (h : Corresponds x m) :
    molarInternalEnergy x = (canonicalEntropy m - Real.log (partitionZ m)) / invTemp m := by
  have hb : 0 < invTemp m := by
    rw [h.beta]
    exact one_div_pos.mpr (mul_pos (ChemicalMixture.thermalState x).R_pos (temperature x).T_pos)
  rw [h.energy, canonicalEntropy_eq_log_partition_add_meanEnergy m hb.ne',
    add_sub_cancel_left, mul_div_cancel_left₀ _ hb.ne']

namespace Corresponds

variable {p : P} {a : A} (h : Corresponds p a)
include h

/-- The inverse temperature is strictly positive. -/
theorem beta_pos : 0 < invTemp a := by
  rw [h.beta]
  exact one_div_pos.mpr (mul_pos (ChemicalMixture.thermalState p).R_pos (temperature p).T_pos)

/-- The macroscopic Legendre transform equals the microscopic Helmholtz energy. -/
theorem helmholtz : molarHelmholtz p = freeEnergy a := by
  rw [helmholtz_eq, h.energy, h.entropy,
    freeEnergy_eq_meanEnergy_sub_entropy_div_invTemp a h.beta_pos, h.beta,
    div_div_eq_mul_div, div_one]
  chemlib_thermo

/-- Molar Helmholtz energy is minus RT times the log partition sum. -/
theorem partition :
    molarHelmholtz p = -((ChemicalMixture.thermalState p).R * (temperature p).T) *
      Real.log (partitionZ a) := by
  rw [h.helmholtz, freeEnergy_eq, h.beta, one_div_one_div]

/-- The log partition sum and mean energy determine the molar entropy. -/
theorem entropy_formula :
    molarEntropy p = (ChemicalMixture.thermalState p).R *
      (Real.log (partitionZ a) + invTemp a * molarInternalEnergy p) := by
  rw [h.entropy, h.energy, canonicalEntropy_eq_log_partition_add_meanEnergy a h.beta_pos.ne']

/-- The mixture's Gibbs energy adds pressure work to the canonical free energy. -/
theorem gibbs :
    ChemicalMixture.molarGibbs p = freeEnergy a + (pressure p).P * molarVolume p := by
  rw [← mixture_eq, gibbs_eq_helmholtz_add_pv, h.helmholtz]

/-- Isochoric molar heat capacity in terms of molar energy fluctuations. -/
theorem fluctuations :
    heatCapacityV p = (ChemicalMixture.thermalState p).R *
      (invTemp a ^ 2 * energyVariance a) := by
  rw [h.response, heatCapacityMolar, heatCapacity_eq]

/-- The fluctuation law independently implies isochoric stability. -/
theorem stable : 0 ≤ heatCapacityV p := by
  rw [h.response]
  exact heatCapacityMolar_nonneg a (ChemicalMixture.thermalState p).R_pos

/-- Partition formula with a dimensionally checked molar thermal scale. -/
theorem helmholtzQuantity :
    (⟨molarHelmholtz p⟩ : Quantity MolarEnergy) =
      (-Real.log (partitionZ a)) • Quantity.cast (by dim_eq)
        (gasConstantQuantity (ChemicalMixture.thermalState p).toGasConstant *
          temperatureQuantity (temperature p)) := by
  rw [h.partition]
  unfold gasConstantQuantity temperatureQuantity
  chemlib_units

/-- The reduced response multiplies the molar gas constant in any system of units. -/
theorem capacityReading (u : UnitScale) :
    toUnits u (⟨heatCapacityV p⟩ : Quantity MolarEntropy) =
      heatCapacity a * toUnits u (gasConstantQuantity
        (ChemicalMixture.thermalState p).toGasConstant) := by
  rw [h.response]
  exact toUnits_molarCapacityQuantity u a
    (gasConstantQuantity (ChemicalMixture.thermalState p).toGasConstant)

/-- Pressure work and the canonical contribution transform coherently. -/
theorem gibbsReading (u : UnitScale) :
    toUnits u (gibbsQuantity p) = toUnits u (⟨freeEnergy a⟩ : Quantity MolarEnergy) +
      toUnits u (pressureQuantity p) * toUnits u (molarVolumeQuantity p) := by
  rw [toUnits_gibbs, h.helmholtz]

end Corresponds

end Chemlib.Bridges.PhaseCanonicalBridge
