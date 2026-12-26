/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Structure.StructureClass
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Molecular configurations and stationary geometries

## Physical scope

A smooth potential on a configuration manifold has a coordinate-independent critical set.
This first-order test applies to both equilibrium and transition-state candidates. It does
not determine the Hessian index. A single dihedral is represented on its real covering
coordinate, with periodicity proved for the energy.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Structure.ConfigurationManifold

open scoped Manifold ContDiff Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- A smooth potential energy surface on the manifold of accessible configurations. -/
structure PES (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  /-- Energy as a scalar function on configurations. -/
  energy : M → ℝ
  /-- All orders of coordinate derivatives exist and are continuous. -/
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ energy

namespace PES

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] (V : PES E M)

/-- All first variations vanish, independently of any choice of metric. -/
def Critical (x : M) : Prop := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) V.energy x = 0

/-- Write the same energy in a new system of generalized coordinates. -/
def pullback (e : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) N M ∞) : PES F N :=
  ⟨V.energy ∘ e, V.smooth.comp e.contMDiff⟩

/-- The chain rule carries stationary geometries to new coordinates. -/
theorem critical_pullback (e : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) N M ∞)
    (x : N) (h : V.Critical (e x)) : (V.pullback e).Critical x := by
  unfold Critical at *
  change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (V.energy ∘ e) x = 0
  rw [mfderiv_comp x (V.smooth.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) _), h]
  rfl

/-- A smooth invertible reparametrization neither loses nor creates stationary points. -/
theorem critical_iff (e : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) N M ∞) (x : N) :
    (V.pullback e).Critical x ↔ V.Critical (e x) := by
  refine ⟨fun h => ?_, V.critical_pullback e x⟩
  have h' := (V.pullback e).critical_pullback e.symm (e x) (by simpa using h)
  have he : (V.pullback e).pullback e.symm = V := by
    have hf : (V.energy ∘ e) ∘ e.symm = V.energy := by
      funext y
      simp
    simp only [pullback, hf]
  rwa [he] at h'

end PES

/-- A torsion with barrier height `V₀` and integral multiplicity `n`. -/
def torsion (V₀ : ℝ) (n : ℕ) : PES ℝ ℝ where
  energy φ := V₀ / 2 * (1 - Real.cos (n * φ))
  smooth := by
    apply contMDiff_iff_contDiff.mpr
    fun_prop

/-- The covering-coordinate potential descends through full turns. -/
theorem torsion_periodic (V₀ : ℝ) (n : ℕ) :
    Function.Periodic (torsion V₀ n).energy (2 * π) := by
  intro φ
  simp only [torsion, mul_add, Real.cos_add_nat_mul_two_pi]

/-- First variation along the torsional coordinate. -/
theorem torsion_derivative (V₀ : ℝ) (n : ℕ) (φ : ℝ) :
    HasDerivAt (torsion V₀ n).energy (V₀ / 2 * (Real.sin (n * φ) * n)) φ := by
  have h := (((hasDerivAt_id' φ).const_mul (n : ℝ)).cos.const_sub 1).const_mul (V₀ / 2)
  simpa [torsion] using h

/-- At any zero of the sinusoidal torque the manifold differential vanishes. -/
theorem torsion_critical (V₀ : ℝ) (n : ℕ) (φ : ℝ) (h : Real.sin (n * φ) = 0) :
    (torsion V₀ n).Critical φ := by
  have hd := torsion_derivative V₀ n φ
  rw [h, zero_mul, mul_zero] at hd
  unfold PES.Critical
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_zero]
  apply ContinuousLinearMap.ext
  intro v
  simp

/-- The threefold rotor has distinct stationary energies at staggered and barrier angles. -/
theorem threefold_witness :
    (torsion 2 3).Critical 0 ∧ (torsion 2 3).Critical (π / 3) ∧
      (torsion 2 3).energy 0 = 0 ∧ (torsion 2 3).energy (π / 3) = 2 := by
  have h : (↑(3 : ℕ) : ℝ) * (π / 3) = π := by push_cast; ring
  refine ⟨torsion_critical _ _ _ (by simp), torsion_critical _ _ _ (by rw [h, Real.sin_pi]),
    ?_, ?_⟩
  · simp [torsion]
  · simp only [torsion, h, Real.cos_pi]
    norm_num

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Periodic torsion energy with physical barrier height. -/
def torsionalEnergy (n : ℕ) (φ : ℝ)
    (barrier : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((⟨((torsion 1 n).energy φ)⟩ : Quantity Dimensionless) * barrier)

@[chemlib_simp] theorem torsionalEnergy_value
    (n : ℕ) (φ : ℝ)
    (barrier : Quantity Energy) :
    (torsionalEnergy n φ barrier).value =
      ((torsion 1 n).energy φ) * barrier.value := by
  unfold torsionalEnergy
  chemlib_units

@[chemlib_simp] theorem torsionalEnergy_toUnits
    (u : UnitScale) (n : ℕ) (φ : ℝ)
    (barrier : Quantity Energy) :
    toUnits u (torsionalEnergy n φ barrier) =
      ((torsion 1 n).energy φ) * toUnits u barrier := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [torsionalEnergy_value, Quantity.smul_value]

end

end Chemlib.Structure.ConfigurationManifold

namespace Chemlib.Structure.ConfigurationManifold

open MolecularStructureSystem

variable {M V Γ : Type*} [MolecularStructureSystem M V Γ] (m : M)

/-- A torsion barrier parameterized by coordination is constant on a site orbit. -/
theorem torsion_orbit {u v : V} (h : v ∈ orbit m u) (barrier angle : ℝ) :
    (torsion barrier (degree m v)).energy angle =
      (torsion barrier (degree m u)).energy angle := by
  rw [degree_eq_of_mem_orbit m h]

end Chemlib.Structure.ConfigurationManifold
