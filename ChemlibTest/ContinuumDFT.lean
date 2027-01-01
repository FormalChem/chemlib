/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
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

example {Z : ℝ} :
    2 * (Z ^ 2 / 2) + (-Z ^ 2) = 0 := by ring

example {T₀ V₀ : ℝ}
    (h : HasDerivAt (fun α : ℝ => V₀ * α + T₀ * α ^ 2) 0 1) :
    2 * T₀ + V₀ = 0 :=
  (virial_of_stationary_dilation h).1

example {d : ℕ} (α : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (hα : 0 < α) :
    ∫ x, ‖dilationMap α ψ x‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 :=
  dilationMap_L2_norm_sq α ψ hα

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

example : True := by
  fail_if_success exact (coleman_ensemble_representable (M := 3) (N := 2)
    (by omega) (by simp [IsPauliOccupancy]))
  fail_if_success exact (dilationMap_L2_norm_sq 0 (fun _ => (0 : ℂ)) (by omega))
  trivial

#check theorem_4E1_stability
#check theorem_4E1_stability_N
#check theorem_4E1_quotient_stability
#check X12_seminorm_eq_zero_iff_ae_const

end ChemlibTest.ContinuumDFT
