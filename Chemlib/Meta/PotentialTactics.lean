/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ExtensiveHomogeneity
public import Chemlib.Meta.PotentialSimpSets
public import Chemlib.Foundations.LegendreDuality
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tactics for potential duality and homogeneity

The tactics combine the registered duality simplifications with elementary ring and
linear arithmetic.  They are deliberately opt-in so the global simplifier remains
stable across minor releases.

## Physical Scope

- **Premise structure**: Tactic declarations and two local simplification sets.
- **Physical idealizations**: None beyond the hypotheses supplied to the goal.
- **Validity regime**: A goal must expose an algebraic potential or Euler residual.
- **Failure modes**: Missing structural hypotheses leave the goal unchanged.
- **Regime-independent results**: Generated proof terms are checked by the kernel.
-/

@[expose] public section

namespace Chemlib.Meta.PotentialTactics

open Chemlib.Foundations.LegendreDuality
open Chemlib.Foundations.ExtensiveHomogeneity

theorem legendre_realPairing_apply (p x : ℝ) :
    realPairing p x = p * x := rfl

theorem legendre_realPairing_zero (x : ℝ) : realPairing 0 x = 0 := by
  simp [realPairing]

theorem legendre_realFenchelConjugate_def (f : ℝ → ℝ) (p : ℝ) :
    realFenchelConjugate f p = fenchelConjugate realPairing f p := rfl

theorem legendre_conjugate_attainment {f : ℝ → ℝ} {x p : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ)))
    (hs : ∀ y, f x + p * (y - x) ≤ f y) :
    realFenchelConjugate f p = p * x - f x :=
  fenchel_conjugate_attained hb hs

theorem legendre_conjugate_subgradient {f : ℝ → ℝ} {x p q : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ)))
    (hs : ∀ y, f x + p * (y - x) ≤ f y)
    (hq : BddAbove ((fun y => q * y - f y) '' (Set.univ : Set ℝ))) :
    realFenchelConjugate f q ≥ realFenchelConjugate f p + x * (q - p) :=
  fenchel_conjugate_subgradient hb hs q hq

theorem legendre_conjugate_derivative {f : ℝ → ℝ} {x p d : ℝ}
    (hs : ∀ q, realFenchelConjugate f q ≥ realFenchelConjugate f p + x * (q - p))
    (hd : HasDerivAt (realFenchelConjugate f) d p) : d = x :=
  fenchel_conjugate_deriv_eq hs hd

theorem legendre_derivative_inverse {f g : ℝ → ℝ} {U : Set ℝ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hs : StrictConvexOn ℝ U f)
    (hf : DifferentiableOn ℝ f U) (hg : ∀ x ∈ U, g x = deriv f x)
    (hm : StrictMonoOn g U) (hp : Proper f)
    (hsp : ∀ x ∈ U, ∀ y, f x + deriv f x * (y - x) ≤ f y)
    (hfin : ∀ q, BddAbove ((fun y => q * y - f y) '' (Set.univ : Set ℝ)))
    (hd : ∀ x ∈ U, DifferentiableAt ℝ (realFenchelConjugate f) (deriv f x)) :
    Set.InjOn g U :=
  (legendre_deriv_inv ho hc hs hf hg hm hp hsp hfin hd).1

theorem euler_homogeneous_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {k : ℝ} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) (hx : x ∈ U) :
    fderiv ℝ f x x = k * f x :=
  euler_homogeneous hU hf hh hx

theorem euler_identity_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {k : ℝ} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) (hx : x ∈ U) (hk : k ≠ 0) :
    f x = (1 / k) * fderiv ℝ f x x :=
  euler_identity hU hf hh hx hk

theorem euler_sum_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} {k : ℝ} {x : ι → ℝ}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) (hx : x ∈ U) (hk : k ≠ 0) :
    f x = ∑ i, fderiv ℝ f x (Pi.single i 1) * x i * k⁻¹ :=
  euler_sum hU hf hh hx hk

theorem euler_gibbsDuhem_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U 1) (hx : x ∈ U) :
    fderiv ℝ f x x - f x = 0 :=
  gibbs_duhem_residual hU hf hh hx

theorem euler_residual_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) :
    fderiv ℝ f x x - f x = 0 ↔ fderiv ℝ f x x = f x := by
  constructor <;> intro h <;> linarith

theorem euler_zero_degree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {x : E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U 0) (hx : x ∈ U) :
    fderiv ℝ f x x = 0 := by
  simpa using euler_homogeneous hU hf hh hx

set_option warning.simp.varHead false in
attribute [chemlib_legendre_simp] legendre_realPairing_apply legendre_realPairing_zero
  legendre_conjugate_attainment
  legendre_conjugate_subgradient legendre_conjugate_derivative
  legendre_derivative_inverse
set_option warning.simp.varHead false in
attribute [chemlib_euler_simp] euler_homogeneous_apply euler_identity_apply euler_sum_apply
  euler_gibbsDuhem_apply euler_residual_iff euler_zero_degree

theorem potential_tactic_legendre_identity (U T S : ℝ) :
    U - T * S + T * S = U := by
  ring

theorem potential_tactic_euler_identity (U T S : ℝ) :
    U - T * S + T * S - U = 0 := by
  ring

/-- Simplify a Legendre expression using opt-in identities and ring normalization. -/
syntax (name := chemlibLegendre) "chemlib_legendre" : tactic

macro_rules
  | `(tactic| chemlib_legendre) =>
    `(tactic| first
      | (simp (disch := assumption) [chemlib_legendre_simp, chemlib_simp])
      | ring1
      | linarith
      | (field_simp <;> ring1))

/-- Close a homogeneous Euler or Gibbs--Duhem residual. -/
syntax (name := chemlibEuler) "chemlib_euler" : tactic

macro_rules
  | `(tactic| chemlib_euler) =>
    `(tactic| first
      | (simp (disch := assumption) [chemlib_euler_simp, chemlib_simp])
      | ring1
      | linarith
      | (linear_combination 1 * (by assumption)))

end Chemlib.Meta.PotentialTactics
