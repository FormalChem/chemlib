/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Authors: FormalChem Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Chemlib.QuantumChemistry.Continuum.AbstractTwoStateHK
public import Chemlib.QuantumChemistry.Continuum.HohenbergKohnContinuum
public import Chemlib.QuantumChemistry.Continuum.DualPairingFenchel
public import Chemlib.QuantumChemistry.Continuum.LevyLiebFunctional
public import Chemlib.QuantumChemistry.Continuum.FermionicRepresentability
public import Chemlib.QuantumChemistry.Continuum.HellmannFeynmanVirial

/-! # Continuum DFT checks

## Physical Scope

These examples exercise the six continuum DFT interfaces and their concrete witnesses.
-/

@[expose] public section
namespace ChemlibTest.ContinuumDFT

open Chemlib.QuantumChemistry.Continuum
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

example {V H Pot : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot]
    (P : TwoStatePairing V H Pot) [CompleteSpace V] (h k : Pot) :
    X12SeminormSq P (h + k) + X12SeminormSq P (h - k) =
      2 * X12SeminormSq P h + 2 * X12SeminormSq P k :=
  X12SeminormSq_parallelogram P h k

example {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y] [Nonempty Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) {x : X} {y : Y}
    (hb : BddAbove (dualFenchelValues B f y)) :
    B x y ≤ f x + dualFenchelConjugate B f y :=
  fenchel_young B f hb

example : dualFenchelConjugate realBilinearPairing (fun x : ℝ => x ^ 2 / 2) 1 = 1 / 2 := by
  simpa using quadratic_witness 1

example : ∃ w : SlaterSubset 3 2 → ℝ,
    RepresentsOccupancy 3 2 (![3 / 4, 3 / 4, 1 / 2]) w :=
  coleman_N2_M3_witness

example :
    (∑ k : Fin 2, ‖harrimanOrbital 2 (fun _ => 2)
      (fun x => 2 * Real.pi * x) k 0‖ ^ 2 = 2) :=
  harriman_two_continuum_witness.1

example : ∀ j k : Fin 2, ∫ x in (0 : ℝ)..1,
    starRingEnd ℂ (harrimanOrbital 2 (fun _ => 2)
      (fun x => 2 * Real.pi * x) j x) *
      harrimanOrbital 2 (fun _ => 2) (fun x => 2 * Real.pi * x) k x =
      if j = k then 1 else 0 :=
  harriman_two_continuum_witness.2

example {Z : ℝ} :
    HasDerivAt (fun α : ℝ => (-Z ^ 2) * α + (Z ^ 2 / 2) * α ^ 2) 0 1 ∧
      2 * (Z ^ 2 / 2) + (-Z ^ 2) = 0 :=
  hydrogenic_virial_witness

example {T₀ V₀ : ℝ}
    (h : HasDerivAt (fun α : ℝ => V₀ * α + T₀ * α ^ 2) 0 1) :
    2 * T₀ + V₀ = 0 :=
  (virial_of_stationary_dilation h).1

example {T₀ V₀ : ℝ}
    (h : HasDerivAt (fun α : ℝ => V₀ * α + T₀ * α ^ 2) 0 1) :
    2 * T₀ + V₀ = 0 :=
  coulomb_virial_of_stationary h

example :
    (∀ u v : EuclideanSpace ℂ (Fin 2),
      ⟪u, twoStateH0 v⟫_ℂ = ⟪twoStateH0 u, v⟫_ℂ) ∧
    (∀ u v : EuclideanSpace ℂ (Fin 2),
      ⟪u, twoStateV v⟫_ℂ = ⟪twoStateV u, v⟫_ℂ) ∧
    (∀ t, ‖twoStatePsi t‖ = 1) ∧
    (∀ t, hamiltonianFamily twoStateH0 twoStateV t (twoStatePsi t) =
      (twoStateEnergy t : ℂ) • twoStatePsi t) ∧
    (1 : ℝ) = Complex.re ⟪twoStatePsi 0, twoStateV (twoStatePsi 0)⟫_ℂ :=
  hellmann_feynman_twoState_witness

example {d : ℕ} (α : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (hα : 0 < α) :
    ∫ x, ‖dilationMap α ψ x‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 :=
  dilationMap_L2_norm_sq α ψ hα

example {d : ℕ} (α : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (hα : 0 < α) :
    ∫ x, ‖x‖⁻¹ * ‖dilationMap α ψ x‖ ^ 2 =
      α * ∫ x, ‖x‖⁻¹ * ‖ψ x‖ ^ 2 :=
  dilationMap_coulomb_scaling α ψ hα

example {d : ℕ} (α : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (hα : 0 < α)
    (hψ : Differentiable ℝ ψ) :
    ∫ x, ‖fderiv ℝ (dilationMap α ψ) x‖ ^ 2 =
      α ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 :=
  dilationMap_kinetic_scaling α ψ hα hψ

example : (1 : ℝ) = Complex.re ⟪(1 : ℂ),
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1⟫_ℂ := by
  apply hellmann_feynman (H₀ := 0) (V := LinearMap.id)
    (ψ := fun _ : ℝ => (1 : ℂ)) (E := fun t : ℝ => t) (lam₀ := 0)
    (ψ' := 0) (w₀ := 0) (wV := 0) (E' := 1)
  · intro u v; simp
  · intro u v; simp
  · intro t; norm_num
  · intro t; simp [hamiltonianFamily]
  · simpa using (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  · convert hasDerivAt_id (0 : ℝ) using 1
    funext x
    rfl
  · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · simpa using (hasDerivAt_const (0 : ℝ) (1 : ℂ))

example (n q : ℕ) (v : PotentialSpaceV)
    (hunit : ∃ ψ : H1As (n + 1) q, ‖H1As.toL2As ψ‖ = 1) :
    groundEnergyOfPotential n q v = sInf {e : ℝ | ∃ ρ,
      RepresentableDensity n q ρ ∧
      e = levyLiebFunctional n q ρ + densityPotentialPairing ρ v} :=
  groundEnergy_eq_inf_levyLieb n q v hunit

example {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) :
    liebFunctional n q ρ ≤ levyLiebFunctional n q ρ :=
  lieb_le_levyLieb hρ

example (n q : ℕ) : Convex ℝ (liebEffectiveDomain n q) :=
  liebEffectiveDomain_convex n q

example {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ} (hρ : RepresentableDensity n q ρ) :
    densityPairingFunctional ρ ∈ liebEffectiveDomain n q ∧
    ∀ v, densityPairingFunctional ρ v = densityPotentialPairing ρ v :=
  ⟨densityPairingFunctional_mem_liebEffectiveDomain hρ, densityPairingFunctional_apply hρ⟩

example (n q : ℕ) : ConvexOn ℝ (liebEffectiveDomain n q) (liebFunctionalDual n q) :=
  liebFunctional_convex n q

example (n q : ℕ) [TopologicalSpace (PotentialSpaceV →ₗ[ℝ] ℝ)]
    (hc : ∀ v : PotentialSpaceV, Continuous (fun Λ => evalNegPairing v Λ)) :
    LowerSemicontinuousOn (liebFunctionalDual n q) (liebEffectiveDomain n q) :=
  liebFunctional_weak_lsc n q hc

#check theorem_4E1_stability
#check theorem_4E1_stability_N
#check theorem_4E1_quotient_stability
#check X12_seminorm_eq_zero_iff_ae_const

end ChemlibTest.ContinuumDFT
