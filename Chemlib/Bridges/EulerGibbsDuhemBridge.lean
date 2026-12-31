/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ExtensiveHomogeneity
public import Chemlib.Thermodynamics.GibbsDuhem
public import Chemlib.Thermodynamics.IdealSolutionMixing
public import Chemlib.SurfaceAndCatalysis.CatalyticCycle
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# Euler and Gibbs--Duhem domain bridges

These declarations apply the homogeneity interface to extensive thermodynamic potentials,
composition fractions, and a catalytic rate profile.

## Physical Scope

- **Premise structure**: Each theorem receives the open domain, regularity, and scaling data
  required by the corresponding physical model.
- **Validity regime**: Positive scaling preserves the stated extensive domain.
- **Failure modes**: A nonextensive potential or a boundary composition invalidates the result.
- **Regime-independent results**: The residual identity follows from the degree-one scaling law.
-/

@[expose] public section

namespace Chemlib.Bridges.EulerGibbsDuhemBridge

open Set
open scoped BigOperators Topology
open Chemlib.Foundations.ExtensiveHomogeneity
open Chemlib.Thermodynamics

noncomputable section

/-- Euler's identity for an extensive Gibbs--Duhem potential. -/
theorem gibbsDuhem_euler_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : GibbsDuhem.State ι → ℝ} {D : Set (GibbsDuhem.State ι)}
    (h : GibbsDuhem.ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : GibbsDuhem.State ι} (hx : x ∈ D) :
    U x = (GibbsDuhem.intensiveVariables U x).1 * x.1 -
      (GibbsDuhem.intensiveVariables U x).2.1 * x.2.1 +
      ∑ i, (GibbsDuhem.intensiveVariables U x).2.2 i * x.2.2 i := by
  let hcone : OpenCone D := ⟨h.isOpen, h.smul_mem⟩
  let hhom : HomogeneousOn U D 1 := by
    intro y hy a ha
    simpa [smul_eq_mul] using h.map_smul y hy a ha
  calc
    U x = fderiv ℝ U x x := by
      simpa [mul_one] using (euler_homogeneous hcone hU hhom hx).symm
    _ = GibbsDuhem.intensiveResidual (GibbsDuhem.intensiveVariables U x) x :=
      GibbsDuhem.internalEnergy_fderiv_apply U x x
    _ = _ := GibbsDuhem.intensiveResidual_apply _ _

/-- The radial Gibbs--Duhem residual is zero on the actual extensive domain. -/
theorem gibbsDuhem_residual_zero {ι : Type*} [Fintype ι]
    {U : GibbsDuhem.State ι → ℝ} {D : Set (GibbsDuhem.State ι)}
    (h : GibbsDuhem.ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : GibbsDuhem.State ι} (hx : x ∈ D) :
    fderiv ℝ U x x - U x = 0 := by
  let hcone : OpenCone D := ⟨h.isOpen, h.smul_mem⟩
  let hhom : HomogeneousOn U D 1 := by
    intro y hy a ha
    simpa [smul_eq_mul] using h.map_smul y hy a ha
  exact gibbs_duhem_residual hcone hU hhom hx

/-- Mole fractions are degree-zero homogeneous on the positive amount cone. -/
theorem idealSolution_moleFraction_euler_zero {n : ℕ} (i : Fin n) {N : Fin n → ℝ}
    (hN : N ∈ IdealSolutionMixing.posOrthant n) :
    fderiv ℝ (fun M : Fin n → ℝ => IdealSolutionMixing.moleFraction M i) N N = 0 := by
  let hcone : OpenCone (IdealSolutionMixing.posOrthant n) :=
    ⟨IdealSolutionMixing.isOpen_posOrthant n,
      fun x hx a ha i => mul_pos ha (hx i)⟩
  have hhom : HomogeneousOn (fun M : Fin n → ℝ => IdealSolutionMixing.moleFraction M i)
      (IdealSolutionMixing.posOrthant n) 0 := by
    intro M hM a ha
    have hs : 0 < ∑ j : Fin n, M j :=
      Finset.sum_pos (fun j _ => hM j) ⟨i, Finset.mem_univ i⟩
    simp only [IdealSolutionMixing.moleFraction, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    field_simp
    simp
  have hdiff : DifferentiableOn ℝ
      (fun M : Fin n → ℝ => IdealSolutionMixing.moleFraction M i)
      (IdealSolutionMixing.posOrthant n) := by
    intro M hM
    have hs : 0 < ∑ j : Fin n, M j :=
      Finset.sum_pos (fun j _ => hM j) ⟨i, Finset.mem_univ i⟩
    have hnum : DifferentiableAt ℝ (fun M : Fin n → ℝ => M i) M :=
      differentiableAt_apply i M
    have hden : DifferentiableAt ℝ (fun M : Fin n → ℝ => (∑ j : Fin n, M j : ℝ)) M := by
      fun_prop
    have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hs.ne').comp M hden.hasFDerivAt
    have hdiv := hnum.hasFDerivAt.mul hinv
    unfold IdealSolutionMixing.moleFraction
    change DifferentiableWithinAt ℝ
      (fun L : Fin n → ℝ => L i * (∑ j : Fin n, L j)⁻¹)
      (IdealSolutionMixing.posOrthant n) M
    exact hdiv.differentiableAt.differentiableWithinAt
  simpa using euler_homogeneous hcone hdiff hhom hN

/-- An extensive ideal Gibbs potential satisfies the degree-one Euler theorem. -/
theorem idealSolution_gibbs_euler {n : ℕ} (hn : 0 < n) (R T : ℝ)
    (mu0 : Fin n → ℝ) {N : Fin n → ℝ}
    (hN : N ∈ IdealSolutionMixing.posOrthant n) :
    ∃ G : (Fin n → ℝ) → ℝ, fderiv ℝ G N N = G N := by
  obtain ⟨G, hG, hD, _, _⟩ := IdealSolutionMixing.exists_extensive_idealGibbs hn R T mu0
  let hcone : OpenCone (IdealSolutionMixing.posOrthant n) :=
    ⟨hG.isOpen, hG.smul_mem⟩
  let hhom : HomogeneousOn G (IdealSolutionMixing.posOrthant n) 1 := by
    intro x hx a ha
    simpa [smul_eq_mul] using hG.map_smul x hx a ha
  exact ⟨G, by simpa [mul_one] using euler_homogeneous hcone hD hhom hN⟩

/-- Euler's finite-coordinate sum gives normalized catalytic rate control. -/
theorem catalyticCycle_euler_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hD : DifferentiableOn ℝ F Set.univ)
    (hH : HomogeneousOn F Set.univ 1) (hF : F 1 ≠ 0) :
    ∑ i, Chemlib.SurfaceAndCatalysis.CatalyticCycle.rateControl F i = 1 := by
  let hcone : OpenCone (Set.univ : Set (ι → ℝ)) :=
    ⟨isOpen_univ, by intro x hx a ha; exact mem_univ _⟩
  have he := euler_sum hcone hD hH (mem_univ (1 : ι → ℝ)) one_ne_zero
  simp only [Chemlib.SurfaceAndCatalysis.CatalyticCycle.rateControl]
  rw [← Finset.sum_div]
  simp only [Pi.single_apply, Finset.sum_apply, inv_one, mul_one,
    Pi.one_apply] at he ⊢
  have hsum : (∑ i, (fderiv ℝ F 1) (Pi.single i 1)) = F 1 := he.symm
  rw [hsum, div_self hF]

end

end Chemlib.Bridges.EulerGibbsDuhemBridge
