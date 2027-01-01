/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LegendreDuality
public import Chemlib.Foundations.ConjugatePotential
public import Chemlib.Foundations.ExtensiveHomogeneity
public import Chemlib.Bridges.LegendreMaxwellBridge
public import Chemlib.Bridges.EulerGibbsDuhemBridge
public import Chemlib.Meta.PotentialTactics
public import Mathlib.Tactic.Positivity

/-!
# Potential abstraction tests

## Physical Scope

These examples exercise the duality, conjugate-potential, homogeneity, bridge and
potential-tactic interfaces, including deliberate negative tactic checks.
-/

@[expose] public section

namespace ChemlibTest.AbstractionsPotential

open Set
open Chemlib.Foundations.LegendreDuality
open Chemlib.Foundations.ConjugatePotential
open Chemlib.Foundations.ExtensiveHomogeneity
open Chemlib.Meta.PotentialTactics
open Chemlib.Bridges.LegendreMaxwellBridge

example (f : ℝ → ℝ) {x p : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ))) :
    p * x ≤ f x + realFenchelConjugate f p := by
  exact fenchel_young realPairing f hb

example (f g : ℝ → ℝ) {U : Set ℝ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hs : StrictConvexOn ℝ U f)
    (hf : DifferentiableOn ℝ f U) (hg : ∀ x ∈ U, g x = deriv f x)
    (hm : StrictMonoOn g U) (hp : Proper f)
    (hsp : ∀ x ∈ U, ∀ y, f x + deriv f x * (y - x) ≤ f y)
    (hfin : ∀ q, BddAbove ((fun y => q * y - f y) '' (Set.univ : Set ℝ)))
    (hd : ∀ x ∈ U, DifferentiableAt ℝ (realFenchelConjugate f) (deriv f x)) :
    Set.InjOn g U := by
  exact legendre_deriv_inv ho hc hs hf hg hm hp hsp hfin hd |>.1

example (Φ : ℝ → ℝ) (x v w : ℝ) (hΦ : ContDiffAt ℝ 2 Φ x) :
    responseMap Φ x v w = responseMap Φ x w v := by
  exact maxwell_hessian_symm hΦ v w

example {Φ : ℝ → ℝ} {U : Set ℝ} {x v : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hc : ConvexOn ℝ U Φ)
    (hΦ : DifferentiableOn ℝ Φ U)
    (h₂ : HasDerivAt (deriv Φ) (scalarResponse Φ x) x) :
    0 ≤ scalarResponse Φ x * v ^ 2 := by
  exact response_posSemidef_of_convex hU hx hc hΦ h₂ v

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {k : ℝ} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) (hx : x ∈ U) :
    fderiv ℝ f x x = k * f x := by
  exact euler_homogeneous hU hf hh hx

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U 1) (hx : x ∈ U) :
    fderiv ℝ f x x - f x = 0 := by
  exact gibbs_duhem_residual hU hf hh hx

example (f : ℝ → ℝ) {x p : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ)))
    (hs : ∀ y, f x + p * (y - x) ≤ f y) :
    realFenchelConjugate f p = p * x - f x := by
  fail_if_success ring1
  chemlib_legendre

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {k : ℝ} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) (hx : x ∈ U) :
    fderiv ℝ f x x = k * f x := by
  fail_if_success ring1
  chemlib_euler

example (x y : ℝ) : x + y = y + x := by
  fail_if_success
    exact realFenchelConjugate (fun z => z) x
  ring

example (x y : ℝ) (h : x = y) : x = y := by
  fail_if_success
    exact responseMap (fun z : ℝ => z) x x x
  fail_if_success
    exact scalarResponse (fun z : ℝ => z) x
  exact h

example (x y : ℝ) (h : x = y) : x = y := by
  fail_if_success
    exact euler_homogeneous (U := Set.univ) (f := fun z : ℝ => z)
      (k := 1) (by exact ⟨isOpen_univ, by intro x _ a ha; exact mem_univ _⟩)
      (by fun_prop) (by intro z _ a ha; simp [smul_eq_mul]) (mem_univ x)
  exact h

example (x y : ℝ) (h : False) : x = y := by
  exfalso
  fail_if_success chemlib_legendre
  fail_if_success chemlib_euler
  exact h

end ChemlibTest.AbstractionsPotential
