/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets

/-!
# Stable phases and chemical coexistence

## Physical scope

All potentials refer to the same homogeneous phase and are molar. Coexistence compares
states on one carrier with shared species references. Stability is assumed locally.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Thermodynamics

open Chemlib.Foundations Chemlib.Foundations.Units Premises UnitSystems

/-- Intensive observables of a stable phase of a chemical mixture. -/
class ThermodynamicPhase (P : Type*) (S : outParam Type*) [Fintype S]
    [ChemicalMixture P S] where
  /-- Absolute temperature. -/
  temperature : P → PositiveTemperature
  /-- Temperature agrees with the chemical state. -/
  temperature_eq : ∀ p, temperature p = (ChemicalMixture.thermalState p).toPositiveTemperature
  /-- Absolute pressure. -/
  pressure : P → PositivePressure
  /-- Volume per mole. -/
  molarVolume : P → ℝ
  /-- Physical volumes are positive. -/
  volume_pos : ∀ p, 0 < molarVolume p
  /-- Internal energy per mole. -/
  molarInternalEnergy : P → ℝ
  /-- Entropy per mole. -/
  molarEntropy : P → ℝ
  /-- Helmholtz free energy per mole. -/
  molarHelmholtz : P → ℝ
  /-- Enthalpy per mole. -/
  molarEnthalpy : P → ℝ
  /-- Gibbs free energy per mole. -/
  molarGibbs : P → ℝ
  /-- Consistency with chemical potentials. -/
  mixture_eq : ∀ p, molarGibbs p = ChemicalMixture.molarGibbs p
  /-- Isothermal compressibility. -/
  isothermalCompressibility : P → ℝ
  /-- Isobaric molar heat capacity. -/
  heatCapacityP : P → ℝ
  /-- Isochoric molar heat capacity. -/
  heatCapacityV : P → ℝ
  /-- Legendre transform in entropy. -/
  helmholtz_eq : ∀ p, molarHelmholtz p = molarInternalEnergy p - (temperature p).T * molarEntropy p
  /-- Legendre transform in volume. -/
  enthalpy_eq : ∀ p, molarEnthalpy p = molarInternalEnergy p + (pressure p).P * molarVolume p
  /-- Gibbs energy from enthalpy. -/
  gibbs_eq : ∀ p, molarGibbs p = molarEnthalpy p - (temperature p).T * molarEntropy p
  /-- Mechanical stability. -/
  kappa_nonneg : ∀ p, 0 ≤ isothermalCompressibility p
  /-- Thermal stability. -/
  cv_nonneg : ∀ p, 0 ≤ heatCapacityV p
  /-- Constant-pressure heating requires at least the constant-volume heat capacity. -/
  cp_ge_cv : ∀ p, heatCapacityV p ≤ heatCapacityP p

namespace ThermodynamicPhase

variable {P S : Type*} [Fintype S] [ChemicalMixture P S] [ThermodynamicPhase P S] (p : P)

/-- The two Legendre transforms commute. -/
theorem gibbs_eq_helmholtz_add_pv :
    molarGibbs p = molarHelmholtz p + (pressure p).P * molarVolume p := by
  rw [gibbs_eq, enthalpy_eq, helmholtz_eq]
  ring

/-- Entropic correction to the enthalpy. -/
theorem gibbs_sub_enthalpy_eq_neg_ts :
    molarGibbs p - molarEnthalpy p = -((temperature p).T * molarEntropy p) := by
  rw [gibbs_eq]
  ring

/-- Enthalpy and Helmholtz energy differ by both work and entropy terms. -/
theorem enthalpy_sub_helmholtz_eq : molarEnthalpy p - molarHelmholtz p =
    (pressure p).P * molarVolume p + (temperature p).T * molarEntropy p := by
  rw [enthalpy_eq, helmholtz_eq]
  ring

/-- Pressure work raises the molar enthalpy above the internal energy. -/
theorem internalEnergy_lt_enthalpy : molarInternalEnergy p < molarEnthalpy p := by
  rw [enthalpy_eq]
  exact lt_add_of_pos_right _ (mul_pos (pressure p).P_pos (volume_pos p))

/-- Pressure work raises Gibbs energy above Helmholtz energy. -/
theorem helmholtz_lt_gibbs : molarHelmholtz p < molarGibbs p := by
  rw [gibbs_eq_helmholtz_add_pv]
  exact lt_add_of_pos_right _ (mul_pos (pressure p).P_pos (volume_pos p))

/-- Isobaric heat capacity is nonnegative. -/
theorem cp_nonneg : 0 ≤ heatCapacityP p := (cv_nonneg p).trans (cp_ge_cv p)

/-- The extra heat capacity is nonnegative. -/
theorem cp_sub_cv_nonneg : 0 ≤ heatCapacityP p - heatCapacityV p := sub_nonneg.mpr (cp_ge_cv p)

/-- Nonnegative compressibility times molar volume. -/
theorem compressibility_volume_nonneg : 0 ≤ isothermalCompressibility p * molarVolume p :=
  mul_nonneg (kappa_nonneg p) (volume_pos p).le

/-- Phase Gibbs energy is the composition average of species potentials. -/
theorem gibbs_eq_sum : molarGibbs p =
    ∑ i, ChemicalMixture.moleFraction p i * ChemicalMixture.chemPot p i := by
  rw [mixture_eq, ChemicalMixture.molarGibbs_eq_sum]

/-- Thermal, mechanical and species-wise chemical equilibrium. -/
def InPhaseCoexistence (q : P) : Prop :=
  temperature p = temperature q ∧ pressure p = pressure q ∧
    ∀ i, ChemicalMixture.chemPot p i = ChemicalMixture.chemPot q i

/-- Every state is in equilibrium with itself. -/
theorem coexistence_refl : InPhaseCoexistence p p := ⟨rfl, rfl, fun _ => rfl⟩

variable {p q r : P}

/-- Coexistence is symmetric. -/
theorem InPhaseCoexistence.symm (h : InPhaseCoexistence p q) : InPhaseCoexistence q p :=
  ⟨h.1.symm, h.2.1.symm, fun i => (h.2.2 i).symm⟩

/-- Two phases in equilibrium with a third are in equilibrium with each other. -/
theorem InPhaseCoexistence.trans (h : InPhaseCoexistence p q) (k : InPhaseCoexistence q r) :
    InPhaseCoexistence p r :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, fun i => (h.2.2 i).trans (k.2.2 i)⟩

/-- Coexisting phases agree on every reaction affinity. -/
theorem InPhaseCoexistence.affinity_eq (h : InPhaseCoexistence p q) (ν : S → ℝ) :
    ChemicalMixture.reactionAffinity p ν = ChemicalMixture.reactionAffinity q ν := by
  unfold ChemicalMixture.reactionAffinity ChemicalMixture.reactionGibbs
  rw [funext h.2.2]

variable (p)

/-- Pressure in coherent units. -/
def pressureQuantity : Quantity Pressure := ⟨(pressure p).P⟩

/-- Volume per amount in coherent units. -/
def molarVolumeQuantity : Quantity MolarVolume := ⟨molarVolume p⟩

/-- Free energy per amount in coherent units. -/
def gibbsQuantity : Quantity MolarEnergy := ⟨molarGibbs p⟩

/-- Pressure times molar volume is a molar energy. -/
theorem pressure_volume_dim : Pressure + MolarVolume = MolarEnergy := by dim_eq

/-- The Gibbs transform with dimensionally checked pressure work. -/
theorem gibbsQuantity_eq : gibbsQuantity p = (⟨molarHelmholtz p⟩ : Quantity MolarEnergy) +
    Quantity.cast pressure_volume_dim (pressureQuantity p * molarVolumeQuantity p) :=
  congrArg Quantity.mk (gibbs_eq_helmholtz_add_pv p)

/-- The Gibbs transform holds in every coherent system of units. -/
theorem toUnits_gibbs (u : UnitScale) : toUnits u (gibbsQuantity p) =
    toUnits u (⟨molarHelmholtz p⟩ : Quantity MolarEnergy) +
      toUnits u (pressureQuantity p) * toUnits u (molarVolumeQuantity p) := by
  rw [gibbsQuantity_eq, toUnits_add, toUnits_cast, toUnits_mul]

end ThermodynamicPhase

end Chemlib.Thermodynamics
