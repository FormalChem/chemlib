/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.Premises
import Chemlib.StatisticalMechanics.BoltzmannGibbs
import Chemlib.StatisticalMechanics.EnsembleCore
import Chemlib.StatisticalMechanics.FinsetEnsemble
import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Canonical ensemble carrier class

This module introduces a carrier-parameterized `CanonicalEnsemble` typeclass
that records the thermodynamic observables of a canonical ensemble: inverse
temperature, partition function, mean energy, energy variance, Helmholtz free
energy, and constant-volume heat capacity, together with their defining laws.
Generic fluctuation and thermodynamic identities are derived from the class,
and the concrete instances include the summable discrete ensembles of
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

namespace Chemlib.StatisticalMechanics.CanonicalSystem

noncomputable section

open scoped BigOperators

/-- A canonical ensemble carrier with partition function, free energy, and heat capacity. -/
class CanonicalEnsemble (α : Type*) where
  /-- Inverse temperature `β`. -/
  invTemp : α → ℝ
  /-- Canonical partition function `Z`. -/
  partitionZ : α → ℝ
  /-- Mean energy `⟨E⟩`. -/
  meanEnergy : α → ℝ
  /-- Energy variance `⟨(E - ⟨E⟩) ^ 2⟩`. -/
  energyVariance : α → ℝ
  /-- Helmholtz free energy `F = -(1 / β) log Z`. -/
  freeEnergy : α → ℝ
  /-- Constant-volume heat capacity `C_V = β ^ 2 Var(E)`. -/
  heatCapacity : α → ℝ
  /-- The partition function is positive. -/
  partitionZ_pos : ∀ m, 0 < partitionZ m
  /-- The energy variance is nonnegative. -/
  energyVariance_nonneg : ∀ m, 0 ≤ energyVariance m
  /-- Heat capacity equals inverse temperature squared times energy variance. -/
  heatCapacity_eq : ∀ m, heatCapacity m = (invTemp m) ^ 2 * energyVariance m
  /-- Free energy equals `-(1 / β) log Z`. -/
  freeEnergy_eq : ∀ m, freeEnergy m = -(1 / invTemp m) * Real.log (partitionZ m)

open CanonicalEnsemble

variable {α : Type*} [CanonicalEnsemble α]

/-- Per-particle heat capacity for a spectrum in per-particle energy units. -/
def heatCapacityPerParticle (m : α) (kB : ℝ) : ℝ := kB * heatCapacity m

/-- Molar heat capacity for a spectrum in molar energy units. -/
def heatCapacityMolar (m : α) (R : ℝ) : ℝ := R * heatCapacity m

/-- Canonical heat capacity is nonnegative because energy variance is nonnegative. -/
theorem heatCapacity_nonneg (m : α) : 0 ≤ heatCapacity m := by
  rw [heatCapacity_eq m]
  exact mul_nonneg (sq_nonneg _) (energyVariance_nonneg m)

/-- At positive inverse temperature the free energy recovers the partition function. -/
theorem freeEnergy_physical (m : α) (hβ : 0 < invTemp m) :
    Real.exp (-(invTemp m * freeEnergy m)) = partitionZ m := by
  rw [freeEnergy_eq m]
  have hβ' : invTemp m ≠ 0 := hβ.ne'
  have h : -(invTemp m * (-(1 / invTemp m) * Real.log (partitionZ m))) =
      Real.log (partitionZ m) := by
    field_simp
  rw [h, Real.exp_log (partitionZ_pos m)]

/-- The log partition function is minus inverse temperature times the free energy. -/
theorem log_partitionZ_eq (m : α) (hβ : invTemp m ≠ 0) :
    Real.log (partitionZ m) = -invTemp m * freeEnergy m := by
  rw [freeEnergy_eq m]
  field_simp

/-- Per-particle heat capacity is nonnegative at positive `kB`. -/
theorem heatCapacityPerParticle_nonneg (m : α) {kB : ℝ} (hkB : 0 < kB) :
    0 ≤ heatCapacityPerParticle m kB :=
  mul_nonneg hkB.le (heatCapacity_nonneg m)

/-- Molar heat capacity is nonnegative at positive `R`. -/
theorem heatCapacityMolar_nonneg (m : α) {R : ℝ} (hR : 0 < R) :
    0 ≤ heatCapacityMolar m R :=
  mul_nonneg hR.le (heatCapacity_nonneg m)

/-- Convert the same reduced heat capacity between thermal units. -/
theorem heatCapacityMolar_eq_mul_perParticle (m : α) {R N_A kB : ℝ} (h : R = N_A * kB) :
    heatCapacityMolar m R = N_A * heatCapacityPerParticle m kB := by
  rw [heatCapacityMolar, heatCapacityPerParticle, h, mul_assoc]

/-- The per-particle heat capacity equals the variance divided by `kB * T ^ 2`. -/
theorem heatCapacityPerParticle_eq_div_sq (m : α) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hβ : invTemp m = 1 / (kB * T)) :
    heatCapacityPerParticle m kB = energyVariance m / (kB * T ^ 2) := by
  rw [heatCapacityPerParticle, heatCapacity_eq m, hβ]
  field_simp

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

/-- Dimensionless entropy in units of the thermal constant. -/
def canonicalEntropy (m : α) : ℝ := invTemp m * (meanEnergy m - freeEnergy m)

/-- Partition representation of the dimensionless entropy. -/
theorem canonicalEntropy_eq_log_partition_add_meanEnergy (m : α) (hβ : invTemp m ≠ 0) :
    canonicalEntropy m = Real.log (partitionZ m) + invTemp m * meanEnergy m := by
  rw [canonicalEntropy, log_partitionZ_eq m hβ]
  ring

/-- Recover Helmholtz free energy at positive inverse temperature. -/
theorem freeEnergy_eq_meanEnergy_sub_entropy_div_invTemp (m : α) (hβ : 0 < invTemp m) :
    freeEnergy m = meanEnergy m - canonicalEntropy m / invTemp m := by
  rw [canonicalEntropy, mul_div_cancel_left₀ _ hβ.ne', sub_sub_cancel]

/-- Dimensionless Helmholtz identity, requiring no division. -/
theorem helmholtz_gibbs_identity (m : α) :
    invTemp m * freeEnergy m = invTemp m * meanEnergy m - canonicalEntropy m := by
  rw [canonicalEntropy, mul_sub, sub_sub_cancel]

/-- Independent subsystems in equilibrium with the same bath. -/
structure ProductCanonical (A B : Type*) [CanonicalEnsemble A] [CanonicalEnsemble B] where
  /-- First subsystem. -/
  left : A
  /-- Second subsystem. -/
  right : B
  shared : invTemp left = invTemp right

variable {B : Type*} [CanonicalEnsemble B]

/-- A compatible pair supplies a product carrier. -/
theorem productCanonical_nonempty (a : α) (b : B) (h : invTemp a = invTemp b) :
    Nonempty (ProductCanonical α B) := ⟨⟨a, b, h⟩⟩

instance : CanonicalEnsemble (ProductCanonical α B) where
  invTemp p := invTemp p.left
  partitionZ p := partitionZ p.left * partitionZ p.right
  meanEnergy p := meanEnergy p.left + meanEnergy p.right
  energyVariance p := energyVariance p.left + energyVariance p.right
  freeEnergy p := freeEnergy p.left + freeEnergy p.right
  heatCapacity p := heatCapacity p.left + heatCapacity p.right
  partitionZ_pos p := mul_pos (partitionZ_pos p.left) (partitionZ_pos p.right)
  energyVariance_nonneg p :=
    add_nonneg (energyVariance_nonneg p.left) (energyVariance_nonneg p.right)
  heatCapacity_eq p := by
    rw [heatCapacity_eq p.left, heatCapacity_eq p.right, p.shared, mul_add]
  freeEnergy_eq p := by
    rw [freeEnergy_eq p.left, freeEnergy_eq p.right, p.shared,
      Real.log_mul (partitionZ_pos p.left).ne' (partitionZ_pos p.right).ne', mul_add]

namespace ProductCanonical

variable (p : ProductCanonical α B)

/-- Independent partition sums multiply. -/
theorem partitionZ_eq : partitionZ p = partitionZ p.left * partitionZ p.right := rfl

/-- Mean energies add. -/
theorem meanEnergy_eq : meanEnergy p = meanEnergy p.left + meanEnergy p.right := rfl

/-- Independence removes the covariance term. -/
theorem energyVariance_eq :
    energyVariance p = energyVariance p.left + energyVariance p.right := rfl

/-- Helmholtz free energies add at shared temperature. -/
theorem freeEnergy_eq : freeEnergy p = freeEnergy p.left + freeEnergy p.right := rfl

/-- Reduced heat capacities add. -/
theorem heatCapacity_eq : heatCapacity p = heatCapacity p.left + heatCapacity p.right := rfl

/-- Entropy is extensive for independent subsystems. -/
theorem canonicalEntropy_eq :
    canonicalEntropy p = canonicalEntropy p.left + canonicalEntropy p.right := by
  unfold canonicalEntropy
  rw [p.meanEnergy_eq, p.freeEnergy_eq, ← p.shared]
  change invTemp p.left * _ = _
  ring

end ProductCanonical

end

end Chemlib.StatisticalMechanics.CanonicalSystem
