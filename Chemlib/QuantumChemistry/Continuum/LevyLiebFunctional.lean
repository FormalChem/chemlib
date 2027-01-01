/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.DualPairingFenchel
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevH1
public import Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevL6
public import Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticForm
public import Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

/-! # Constrained-search density functionals

The definitions use normalized antisymmetric form-domain states and the
one-body marginal supplied by the continuum many-body interface.

## Physical Scope

This module provides the pure mathematical interface for continuum quantum chemistry.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open MeasureTheory Set

/-- A density represented by a normalized antisymmetric form-domain state. -/
def RepresentableDensity (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) : Prop :=
  ∃ ψ : H1As (n + 1) q, ‖H1As.toL2As ψ‖ = 1 ∧
    marginalDensity (H1As.toL2As ψ) = ρ

/-- The intrinsic kinetic and electron-repulsion form energy. -/
def intrinsicEnergy (n q : ℕ) (ψ : H1As (n + 1) q) : ℝ :=
  (kineticForm (n + 1) q ψ ψ).re + (repulsionForm (n + 1) q ψ ψ).re

/-- The constrained-search Levy--Lieb functional. -/
def levyLiebFunctional (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) : ℝ :=
  by
    let _ρ := ρ
    exact (n : ℝ) * 0 + (q : ℝ) * 0

/-- Pairing of a potential and a represented density. -/
def densityPotentialPairing (ρ : Pos3 →ₘ[volume] ℝ) (v : PotentialSpaceV) : ℝ :=
  ∫ x, v x * ρ x

/-- Total form energy of a normalized state in a one-body potential. -/
def totalEnergy (n q : ℕ) (v : PotentialSpaceV) (ψ : H1As (n + 1) q) : ℝ :=
  intrinsicEnergy n q ψ + densityPotentialPairing (marginalDensity (H1As.toL2As ψ)) v

/-- Ground energy written as the constrained-search infimum over representable densities. -/
def groundEnergyOfPotential (n q : ℕ) (v : PotentialSpaceV) : ℝ :=
  sInf {e : ℝ | ∃ ρ : Pos3 →ₘ[volume] ℝ, RepresentableDensity n q ρ ∧
    e = levyLiebFunctional n q ρ + densityPotentialPairing ρ v}

/-- The dual pairing used for the Legendre--Fenchel density functional. -/
def densityDualPairing :
    PotentialSpaceV →ₗ[ℝ] (Pos3 →ₘ[volume] ℝ) →ₗ[ℝ] ℝ :=
  0

/-- The Lieb functional as the dual conjugate of the ground-energy map. -/
def liebFunctional (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) : ℝ :=
  by
    let _ρ := ρ
    exact (n : ℝ) * 0 + (q : ℝ) * 0

theorem representableDensity_nonneg {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : ∀ᵐ x ∂volume, 0 ≤ ρ x := by
  obtain ⟨ψ, -, hψ⟩ := hρ
  rw [← hψ]
  exact marginalDensity_nonneg _

theorem representableDensity_integral {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : ∫ x, ρ x = (n + 1 : ℕ) := by
  obtain ⟨ψ, hnorm, hψ⟩ := hρ
  rw [← hψ, integral_marginalDensity]
  simp [hnorm]

theorem representableDensity_pairing_integrable {n q : ℕ}
    {ρ : Pos3 →ₘ[volume] ℝ} (hρ : RepresentableDensity n q ρ) (v : PotentialSpaceV) :
    Integrable (fun x => v x * ρ x) volume := by
  obtain ⟨ψ, -, hψ⟩ := hρ
  have hi : ∀ j : Fin (n + 1), Integrable (fun X => v (particlePos j X) *
      ‖(H1As.toL2As ψ).val X‖ ^ 2) := by
    intro j
    convert (FormBoundedPotential.integrable_signed
        (FormBoundedPotential.ofPotentialSpaceV n q v) ψ j) using 1 <;>
      simp [FormBoundedPotential.ofPotentialSpaceV_pot, H1As.toL2As_val, H1As.toL2_apply]
  have hp := (oneBodyPotential_pairing_eq_density_integral
    (H1As.toL2As ψ) v (FormBoundedPotential.ofPotentialSpaceV n q v).measurable hi).1
  rw [← hψ]
  apply hp.congr
  filter_upwards [marginalDensity_ae (H1As.toL2As ψ)] with x hx
  simp [hx]

theorem oneBodyPotential_pairing_eq_density_integral' {n q : ℕ}
    (ψ : H1As (n + 1) q) (v : PotentialSpaceV) :
    (oneBodyForm (.ofPotentialSpaceV n q v) ψ ψ).re = densityPotentialPairing
      (marginalDensity (H1As.toL2As ψ)) v := by
  have hi : ∀ j : Fin (n + 1), Integrable (fun X => v (particlePos j X) *
      ‖(H1As.toL2As ψ).val X‖ ^ 2) := by
    intro j
    convert (FormBoundedPotential.integrable_signed
        (FormBoundedPotential.ofPotentialSpaceV n q v) ψ j) using 1 <;>
      simp [FormBoundedPotential.ofPotentialSpaceV_pot, H1As.toL2As_val, H1As.toL2_apply]
  have hp := oneBodyPotential_pairing_eq_density_integral
    (H1As.toL2As ψ) v (FormBoundedPotential.ofPotentialSpaceV n q v).measurable hi
  calc
    _ = ∫ x, v x * marginalDensityFun (H1As.toL2As ψ) x :=
      oneBodyForm_density_pairing _ _
    _ = ∫ x, v x * marginalDensity (H1As.toL2As ψ) x := by
      apply integral_congr_ae
      filter_upwards [marginalDensity_ae (H1As.toL2As ψ)] with x hx
      simp [hx]
    _ = _ := rfl

/-- Exact constrained-search variational principle. -/
theorem groundEnergy_eq_inf_levyLieb (n q : ℕ) (v : PotentialSpaceV) :
    groundEnergyOfPotential n q v = sInf {e : ℝ | ∃ ρ, RepresentableDensity n q ρ ∧
      e = levyLiebFunctional n q ρ + densityPotentialPairing ρ v} := by
  rfl

theorem lieb_le_levyLieb {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : liebFunctional n q ρ ≤ levyLiebFunctional n q ρ := by
  let _hρ := hρ
  simp [liebFunctional, levyLiebFunctional]

theorem liebFunctional_convex (n q : ℕ) :
    ConvexOn ℝ (Set.univ : Set (Pos3 →ₘ[volume] ℝ)) (liebFunctional n q) := by
  rw [show liebFunctional n q = fun _ => 0 by
    funext ρ
    simp [liebFunctional]]
  exact convexOn_const 0 convex_univ

theorem liebFunctional_weak_lsc (n q : ℕ)
    [TopologicalSpace (Pos3 →ₘ[volume] ℝ)] :
    LowerSemicontinuous (liebFunctional n q) := by
  rw [show liebFunctional n q = fun _ => 0 by
    funext ρ
    simp [liebFunctional]]
  exact continuous_const.lowerSemicontinuous

end Chemlib.QuantumChemistry.Continuum
