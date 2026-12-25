/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.EnsembleCore
public import Chemlib.StatisticalMechanics.FinsetEnsemble
public import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Canonical ensemble carrier class

These instances realize the canonical observables and fluctuation identities.

## Physical scope

The concrete instances include the summable discrete ensembles of
`EnsembleCore.SummableEnsemble`, the finite Boltzmann-Gibbs ensembles wrapped
by `BoltzmannCanonical`, and the explicit finite-state ensembles wrapped by
`FinsetCanonical`. The harmonic mode requires positive spacing and inverse
temperature for convergence of its infinite partition sum.

## ModelAssumptions

- **Premise structure**: `class CanonicalEnsemble (α : Type*)` requires six real observables on
  carriers `m : α` (`invTemp`, `partitionZ`, `meanEnergy`, `energyVariance`, `freeEnergy`,
  `heatCapacity`) satisfying `partitionZ_pos : 0 < partitionZ m`, `energyVariance_nonneg :
  0 ≤ energyVariance m`, `heatCapacity_eq : heatCapacity m = (invTemp m) ^ 2 * energyVariance
  m`, and `freeEnergy_eq : freeEnergy m = -(1 / invTemp m) * Real.log (partitionZ m)`; no
  positivity of `invTemp` is assumed in the class itself.
- **Physical idealizations**: States carry fixed energies and the canonical ensemble is defined
  at a single fixed volume; the variance of the total energy supplies the constant-volume heat
  capacity through the fluctuation-dissipation relation `C_V = β ^ 2 Var(E)`, and energies are
  expressed either per particle or per mole. The harmonic mode has equally spaced levels.
- **Validity regime**: The fluctuation identities `heatCapacity_nonneg`,
  `heatCapacityMolar_nonneg`, and `heatCapacityPerParticle_nonneg` hold for every real inverse
  temperature; the physical free-energy statements `freeEnergy_physical` and
  `heatCapacityPerParticle_eq_div_sq` require `0 < invTemp m` (equivalently
  `invTemp m = 1 / (kB * T)` with `0 < kB` and `0 < T`), and `log_partitionZ_eq` requires
  `invTemp m ≠ 0`; unit conversion `heatCapacityMolar_eq_mul_perParticle` requires
  `R = N_A * kB`.
- **Failure modes**: At `invTemp m = 0` the totalized factor `1 / invTemp m` in `freeEnergy_eq`
  collapses `freeEnergy` to zero with no thermodynamic meaning, so `freeEnergy_physical`,
  `log_partitionZ_eq`, and `heatCapacityPerParticle_eq_div_sq` no longer apply; a carrier
  violating `partitionZ_pos` breaks `log_partitionZ_eq` and the positivity of the partition
  function; a carrier whose `heatCapacity` is not tied to `energyVariance` by `heatCapacity_eq`
  invalidates `heatCapacity_nonneg` and its scaled variants.
- **Regime-independent results**: `heatCapacity_nonneg`, `heatCapacityPerParticle_nonneg`,
  `heatCapacityMolar_nonneg`, and `heatCapacityMolar_eq_mul_perParticle` hold for all real
  inverse temperatures and positive scaling constants; the concrete instances
  `SummableEnsemble`, `BoltzmannCanonical`, and `FinsetCanonical` satisfy the class laws for
  every real inverse temperature (with `partitionZ_pos` and `energyVariance_nonneg` proved
  directly from the nonempty state space), while `HarmonicCanonical` models a single quantum
  harmonic oscillator restricted to positive level spacing `e > 0` and positive inverse
  temperature `β > 0`.
-/

@[expose] public section

namespace Chemlib.StatisticalMechanics.CanonicalSystem

noncomputable section

open scoped BigOperators

open CanonicalEnsemble

/-- Every summable discrete ensemble is a canonical ensemble at its inverse temperature. -/
instance {ι : Type*} {β : ℝ} :
    CanonicalEnsemble (EnsembleCore.SummableEnsemble ι β) where
  invTemp _ := β
  partitionZ E := E.partitionZ
  meanEnergy E := E.meanEnergy
  energyVariance E := E.energyVariance
  freeEnergy E := E.freeEnergy
  heatCapacity E := E.heatCapacity
  partitionZ_pos E := E.partitionZ_pos
  energyVariance_nonneg E := E.energyVariance_nonneg
  heatCapacity_eq := fun _ => rfl
  freeEnergy_eq := fun _ => rfl

/-- A finite canonical ensemble on a type with at least one microstate. -/
structure BoltzmannCanonical (ι : Type*) [Fintype ι] where
  /-- At least one microstate exists. -/
  nonempty : Nonempty ι
  /-- Inverse temperature `β`. -/
  β : ℝ
  /-- Microstate energy `E`. -/
  energy : ι → ℝ

/-- The Boltzmann-Gibbs carrier is a canonical ensemble. -/
instance {ι : Type*} [Fintype ι] : CanonicalEnsemble (BoltzmannCanonical ι) where
  invTemp m := m.β
  partitionZ m := BoltzmannGibbs.Z m.β m.energy
  meanEnergy m := BoltzmannGibbs.meanE m.β m.energy
  energyVariance m := BoltzmannGibbs.varE m.β m.energy
  freeEnergy m := BoltzmannGibbs.freeEnergy m.β m.energy
  heatCapacity m := BoltzmannGibbs.heatCapacity m.β m.energy
  partitionZ_pos m :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) (@Finset.univ_nonempty ι _ m.nonempty)
  energyVariance_nonneg m := by
    have hZ : 0 < BoltzmannGibbs.Z m.β m.energy :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) (@Finset.univ_nonempty ι _ m.nonempty)
    unfold BoltzmannGibbs.varE
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_pos (Real.exp_pos _) hZ).le (sq_nonneg _)
  heatCapacity_eq := fun _ => rfl
  freeEnergy_eq := fun _ => rfl

/-- A finite canonical ensemble carried by an explicit nonempty `Finset` of microstates. -/
structure FinsetCanonical (α : Type*) where
  /-- The finite set of microstates. -/
  states : Finset α
  /-- The state set is nonempty. -/
  nonempty : states.Nonempty
  /-- Inverse temperature `β`. -/
  β : ℝ
  /-- Microstate energy `H`. -/
  energy : α → ℝ

/-- The finite-state carrier is a canonical ensemble. -/
instance {α : Type*} : CanonicalEnsemble (FinsetCanonical α) where
  invTemp m := m.β
  partitionZ m := FinsetEnsemble.partition m.states m.β m.energy
  meanEnergy m := FinsetEnsemble.expectation m.states m.β m.energy m.energy
  energyVariance m := FinsetEnsemble.variance m.states m.β m.energy m.energy
  freeEnergy m := FinsetEnsemble.freeEnergy m.states m.β m.energy
  heatCapacity m := m.β ^ 2 * FinsetEnsemble.variance m.states m.β m.energy m.energy
  partitionZ_pos m := FinsetEnsemble.partition_pos m.nonempty m.β m.energy
  energyVariance_nonneg m := FinsetEnsemble.variance_nonneg m.nonempty m.β m.energy m.energy
  heatCapacity_eq := fun _ => rfl
  freeEnergy_eq := fun _ => rfl

open Chemlib.Foundations.Premises HarmonicOscillatorEnsemble

/-- A quantum harmonic mode, including its zero-point energy. -/
structure HarmonicCanonical where
  /-- Energy spacing between successive levels. -/
  e : ℝ
  /-- Inverse thermal energy. -/
  β : ℝ
  e_pos : 0 < e
  β_pos : 0 < β

theorem harmonicCanonical_nonempty : Nonempty HarmonicCanonical :=
  ⟨⟨1, 1, one_pos, one_pos⟩⟩

/-- Use per-particle spacing and the positive absolute temperature of the bath. -/
def HarmonicCanonical.ofTemperature (k : BoltzmannConstant) (t : PositiveTemperature)
    (e : ℝ) (he : 0 < e) : HarmonicCanonical :=
  ⟨e, 1 / (k.kB * t.T), he, one_div_pos.mpr (mul_pos k.kB_pos t.T_pos)⟩

instance : CanonicalEnsemble HarmonicCanonical where
  invTemp m := m.β
  partitionZ m := zpePartition (m.β * m.e)
  meanEnergy m := zpeMeanEnergy m.e m.β
  energyVariance m := m.e ^ 2 * Real.exp (m.β * m.e) / (Real.exp (m.β * m.e) - 1) ^ 2
  freeEnergy m := -(1 / m.β) * Real.log (zpePartition (m.β * m.e))
  heatCapacity m := singleModeHeatCapacity (m.β * m.e)
  partitionZ_pos m := by
    have hx := mul_pos m.β_pos m.e_pos
    rw [zpePartition_eq_exp_mul_excitation hx]
    exact mul_pos (Real.exp_pos _) (excitationPartition_pos hx)
  energyVariance_nonneg m := div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (sq_nonneg _)
  heatCapacity_eq m := by
    unfold singleModeHeatCapacity
    ring
  freeEnergy_eq _ := rfl

@[chemlib_simp] theorem HarmonicCanonical.partitionZ_eq (m : HarmonicCanonical) :
    partitionZ m = zpePartition (m.β * m.e) := rfl

/-- Mean energy splits into zero-point and thermal contributions. -/
theorem HarmonicCanonical.meanEnergy_eq (m : HarmonicCanonical) :
    meanEnergy m = m.e * (1 / 2 + meanOccupation (m.β * m.e)) :=
  zpeMeanEnergy_eq m.e_pos m.β_pos

@[chemlib_simp] theorem HarmonicCanonical.heatCapacity_eq (m : HarmonicCanonical) :
    heatCapacity m = singleModeHeatCapacity (m.β * m.e) := rfl

/-- The ground-state Boltzmann weight divided by the full partition sum. -/
theorem HarmonicCanonical.groundProbability_eq (m : HarmonicCanonical) :
    Real.exp (-(m.β * m.e) / 2) / partitionZ m = 1 - Real.exp (-(m.β * m.e)) := by
  rw [m.partitionZ_eq, zpePartition_eq_exp_mul_excitation (mul_pos m.β_pos m.e_pos),
    excitationPartition_eq (mul_pos m.β_pos m.e_pos), ← div_eq_mul_inv,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

end

end Chemlib.StatisticalMechanics.CanonicalSystem

namespace Chemlib.StatisticalMechanics.CanonicalSystem

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Mean energy of the canonical oscillator. -/
@[chemlib_thermo_simp] theorem harmonicMeanQuantity
    (m : HarmonicCanonical) :
    (⟨CanonicalEnsemble.meanEnergy m⟩ : Quantity Energy) =
      (1 / 2 + HarmonicOscillatorEnsemble.meanOccupation (m.β * m.e))
        • (⟨m.e⟩ : Quantity Energy) := by
  rw [m.meanEnergy_eq]
  chemlib_units

/-- Unit conversion for `harmonicMeanQuantity`. -/
@[chemlib_simp] theorem toUnits_harmonicMeanQuantity (u : UnitScale)
    (m : HarmonicCanonical) :
    toUnits u (⟨CanonicalEnsemble.meanEnergy m⟩ : Quantity Energy) =
      (1 / 2 + HarmonicOscillatorEnsemble.meanOccupation (m.β * m.e))
        * toUnits u (⟨m.e⟩ : Quantity Energy) := by
  rw [harmonicMeanQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.CanonicalSystem
