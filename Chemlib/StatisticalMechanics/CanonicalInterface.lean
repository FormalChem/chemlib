/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Canonical observables and independent products

## ModelAssumptions

The partition function is positive and energy variance is nonnegative. The carrier
supplies the fluctuation and Helmholtz identities. Products share inverse temperature.

## Physical scope

Heat capacity and entropy are dimensionless. Physical free energy requires positive
inverse temperature. Totalized division at zero has no thermodynamic interpretation.
-/

@[expose] public section

namespace Chemlib.StatisticalMechanics.CanonicalSystem

noncomputable section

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

section

open Chemlib.Foundations.Premises

variable {β : Type*} [CanonicalEnsemble β]

/-- At a shared nonzero inverse temperature, a log partition ratio measures ΔF. -/
theorem log_partitionZ_div_eq_neg_invTemp_mul_freeEnergy_sub (m₁ : α) (m₂ : β)
    (hβ : invTemp m₁ = invTemp m₂) (hβne : invTemp m₁ ≠ 0) :
    Real.log (partitionZ m₁ / partitionZ m₂) = -invTemp m₁ * (freeEnergy m₁ - freeEnergy m₂) := by
  rw [Real.log_div (partitionZ_pos m₁).ne' (partitionZ_pos m₂).ne',
    log_partitionZ_eq m₁ hβne, log_partitionZ_eq m₂ (hβ ▸ hβne), ← hβ, mul_sub]

/-- Exponentiating the free energy difference gives the partition ratio. -/
theorem partitionZ_div_eq_exp_neg_invTemp_mul_freeEnergy_sub (m₁ : α) (m₂ : β)
    (hβ : invTemp m₁ = invTemp m₂) (hβne : invTemp m₁ ≠ 0) :
    partitionZ m₁ / partitionZ m₂ = Real.exp (-invTemp m₁ * (freeEnergy m₁ - freeEnergy m₂)) := by
  rw [← log_partitionZ_div_eq_neg_invTemp_mul_freeEnergy_sub m₁ m₂ hβ hβne,
    Real.exp_log (div_pos (partitionZ_pos m₁) (partitionZ_pos m₂))]

/-- Molar free energy in units of the thermal scale gives the negative log partition sum. -/
theorem log_partitionZ_eq_of_thermalState (m : α) (s : ThermalState)
    (hβ : invTemp m = 1 / (s.R * s.T)) :
    Real.log (partitionZ m) = -freeEnergy m / (s.R * s.T) := by
  have h : 0 < invTemp m := hβ.symm ▸ one_div_pos.mpr (mul_pos s.R_pos s.T_pos)
  rw [log_partitionZ_eq m h.ne', hβ]
  ring

/-- The molar Helmholtz free energy is minus RT times the log partition sum. -/
theorem freeEnergy_eq_of_thermalState (m : α) (s : ThermalState)
    (hβ : invTemp m = 1 / (s.R * s.T)) :
    freeEnergy m = -(s.R * s.T) * Real.log (partitionZ m) := by
  rw [freeEnergy_eq, hβ, one_div_one_div]

/-- Two ensembles in the same molar thermal state give a log ratio of −ΔF/(RT). -/
theorem log_partitionZ_div_eq_of_thermalState (m₁ : α) (m₂ : β) (s : ThermalState)
    (h₁ : invTemp m₁ = 1 / (s.R * s.T)) (h₂ : invTemp m₂ = 1 / (s.R * s.T)) :
    Real.log (partitionZ m₁ / partitionZ m₂) = -(freeEnergy m₁ - freeEnergy m₂) / (s.R * s.T) := by
  rw [Real.log_div (partitionZ_pos m₁).ne' (partitionZ_pos m₂).ne',
    log_partitionZ_eq_of_thermalState m₁ s h₁, log_partitionZ_eq_of_thermalState m₂ s h₂]
  ring

end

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

namespace Chemlib.StatisticalMechanics.CanonicalSystem

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Molar heat capacity from the reduced fluctuation response. -/
@[chemlib_thermo_simp] theorem molarCapacityQuantity
    {A : Type*} [CanonicalEnsemble A] (a : A) (r : Quantity MolarEntropy) :
    (⟨heatCapacityMolar a r.value⟩ : Quantity MolarEntropy) =
      CanonicalEnsemble.heatCapacity a • r := by
  unfold heatCapacityMolar
  chemlib_units

/-- Unit conversion for `molarCapacityQuantity`. -/
@[chemlib_simp] theorem toUnits_molarCapacityQuantity (u : UnitScale)
    {A : Type*} [CanonicalEnsemble A] (a : A) (r : Quantity MolarEntropy) :
    toUnits u (⟨heatCapacityMolar a r.value⟩ : Quantity MolarEntropy) =
      CanonicalEnsemble.heatCapacity a * toUnits u r := by
  rw [molarCapacityQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.CanonicalSystem
