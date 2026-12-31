/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LegendreDuality
public import Chemlib.Foundations.ConjugatePotential
public import Chemlib.Thermodynamics.LegendreStability
public import Chemlib.Thermodynamics.MaxwellRelations
public import Chemlib.Thermodynamics.VanDerWaals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Legendre and Maxwell domain bridges

The bridge applies the duality and response abstractions to actual thermodynamic potentials.

## Physical Scope

- **Premise structure**: Finite conjugates use a bounded affine support and local smoothness.
- **Validity regime**: Maxwell symmetry requires the displayed second-order smoothness.
- **Failure modes**: Dropping boundedness, convexity, or smoothness removes the corresponding
  dual or response conclusion.
- **Regime-independent results**: The scalar Fenchel--Young inequality is purely analytic.
-/

@[expose] public section

namespace Chemlib.Bridges.LegendreMaxwellBridge

open Set
open Chemlib.Foundations.LegendreDuality
open Chemlib.Foundations.ConjugatePotential
open Chemlib.Thermodynamics

noncomputable section

/-- On the full real line, the stability transform is the real Fenchel conjugate. -/
theorem legendreStability_star_eq_realFenchelConjugate (u : ℝ → ℝ) (t : ℝ) :
    LegendreStability.legendreStar u Set.univ t = realFenchelConjugate u t := by
  rfl

/-- The actual stability transform satisfies Fenchel--Young on its domain. -/
theorem legendreStability_fenchel_young (u : ℝ → ℝ) {s t : ℝ}
    (hb : BddAbove ((fun x => t * x - u x) '' (Set.univ : Set ℝ))) :
    t * s ≤ u s + LegendreStability.legendreStar u Set.univ t := by
  rw [legendreStability_star_eq_realFenchelConjugate]
  exact fenchel_young realPairing u hb

/-- A supporting affine tangent attains the actual scalar conjugate. -/
theorem legendreStability_fenchel_attained (u : ℝ → ℝ) {s t : ℝ}
    (hb : BddAbove ((fun x => t * x - u x) '' (Set.univ : Set ℝ)))
    (hsupport : ∀ y, u s + t * (y - s) ≤ u y) :
    LegendreStability.legendreStar u Set.univ t = t * s - u s := by
  rw [legendreStability_star_eq_realFenchelConjugate]
  exact fenchel_conjugate_attained hb hsupport

/-- The real-domain Fenchel--Young inequality for an actual potential. -/
theorem real_fenchel_young_bound (f : ℝ → ℝ) {x p : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ))) :
    p * x ≤ f x + realFenchelConjugate f p := by
  exact fenchel_young realPairing f hb

/-- A smooth Maxwell field has a symmetric response map in its physical coordinates. -/
theorem maxwell_response_symmetry {U : MaxwellRelations.Field}
    {x : MaxwellRelations.State} (hU : ContDiffAt ℝ 2 U x) :
    responseMap U x (1, 0) (0, 1) = responseMap U x (0, 1) (1, 0) := by
  exact maxwell_hessian_symm hU (1, 0) (0, 1)

/-- Convex Helmholtz response is nonnegative on a van der Waals branch. -/
theorem vanDerWaals_response_nonneg {a b R T : ℝ} {I : Set ℝ} {V : ℝ}
    (hI : IsOpen I) (hV : V ∈ I)
    (hconvex : ConvexOn ℝ I (VanDerWaals.helmholtzFreeEnergy a b R T))
    (hF : DifferentiableOn ℝ (VanDerWaals.helmholtzFreeEnergy a b R T) I)
    (hsecond : HasDerivAt (deriv (VanDerWaals.helmholtzFreeEnergy a b R T))
      (scalarResponse (VanDerWaals.helmholtzFreeEnergy a b R T) V) V) (v : ℝ) :
    0 ≤ scalarResponse (VanDerWaals.helmholtzFreeEnergy a b R T) V * v ^ 2 := by
  exact response_posSemidef_of_convex hI hV hconvex hF hsecond v


end

end Chemlib.Bridges.LegendreMaxwellBridge
