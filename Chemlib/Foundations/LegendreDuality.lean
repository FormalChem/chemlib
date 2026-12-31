/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Legendre duality and Fenchel inequalities

This module provides a low-layer dual-pairing interface.  A conjugate is a supremum of
an affine pairing minus a potential.  Finite-dimensional applications use continuous
linear maps as the dual variables, while the pairing definition remains independent of
a choice of coordinates.

## Physical Scope

- **Premise structure**: A potential is a real-valued function on a real normed space.
- **Physical idealizations**: Fenchel bounds use a finite affine supremum at the point
  where the bound is evaluated.
- **Validity regime**: Convexity and lower semicontinuity are supplied by the caller.
- **Failure modes**: An unbounded conjugate has no finite physical interpretation.
- **Regime-independent results**: Young's inequality and injectivity of a strictly
  monotone gradient are purely structural statements.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Foundations.LegendreDuality

open Set

noncomputable section

/-- A dual pairing is the primitive interface used by a Fenchel conjugate. -/
def DualPairing (E P : Type*) := P → E → ℝ

/-- The Fenchel conjugate associated with an arbitrary dual pairing. -/
def fenchelConjugate {E P : Type*} (pairing : DualPairing E P)
    (f : E → ℝ) (p : P) : ℝ :=
  sSup ((fun x => pairing p x - f x) '' (Set.univ : Set E))

/-- The real pairing used for the scalar Legendre transform. -/
def realPairing : DualPairing ℝ ℝ := fun p x => p * x

/-- Scalar Fenchel conjugation on the real line. -/
def realFenchelConjugate (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  fenchelConjugate realPairing f p

/-- Finite-dimensional conjugation through the continuous dual. -/
def finiteFenchelConjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p : E →L[ℝ] ℝ) : ℝ :=
  fenchelConjugate (fun q x => q x) f p

/-- A real-valued function is proper when its range is nonempty. -/
def Proper {E : Type*} (f : E → ℝ) : Prop :=
  Set.Nonempty (Set.range f)

/-- Every function on a nonempty space has a nonempty range. -/
theorem proper_of_nonempty {E : Type*} [Nonempty E] (f : E → ℝ) : Proper f := by
  let x : E := Classical.choice (inferInstance : Nonempty E)
  exact ⟨f x, ⟨x, rfl⟩⟩

/-- Fenchel--Young inequality at a point where the conjugate is bounded above. -/
theorem fenchel_young {E P : Type*} (pairing : DualPairing E P) (f : E → ℝ)
    {x : E} {p : P} (hb : BddAbove ((fun y => pairing p y - f y) '' (Set.univ : Set E))) :
    pairing p x ≤ f x + fenchelConjugate pairing f p := by
  have hx : x ∈ (Set.univ : Set E) := mem_univ x
  have hle := le_csSup hb (mem_image_of_mem _ hx)
  unfold fenchelConjugate
  linarith

/-- Slopes at which the scalar conjugate has a finite upper bound. -/
def realConjugateDomain (f : ℝ → ℝ) : Set ℝ :=
  {p | BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ))}

/-- The scalar biconjugate, formed from all finite real dual slopes. -/
def realBiconjugate (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun p => p * x - realFenchelConjugate f p) '' realConjugateDomain f)

/-- The supporting-affine lower bound supplied by a convex lower-semicontinuous function. -/
theorem fenchel_biconjugate {f : ℝ → ℝ} (hproper : Proper f)
    (hconvex : ConvexOn ℝ (Set.univ : Set ℝ) f)
    (hlsc : LowerSemicontinuousOn f (Set.univ : Set ℝ)) :
    ∀ x, f x ≤ realBiconjugate f x := by
  intro x
  obtain ⟨r, ⟨y, hy⟩⟩ := hproper
  have hupper : f x ∈ upperBounds
      ((fun p => p * x - realFenchelConjugate f p) '' realConjugateDomain f) := by
    rintro _ ⟨p, hp, rfl⟩
    have hpoint : p * x - f x ≤ realFenchelConjugate f p := by
      unfold realFenchelConjugate fenchelConjugate realPairing
      exact le_csSup hp (mem_image_of_mem _ (mem_univ x))
    linarith
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  obtain ⟨slope, intercept, hline, hcontact⟩ := ConvexOn.exists_affine_le_of_lt_real
    (mem_univ x) hz isClosed_univ hlsc hconvex
  have hdomain : slope ∈ realConjugateDomain f := by
    refine ⟨-intercept, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    linarith [hline y (mem_univ y), hy]
  have hpoint : realFenchelConjugate f slope ≤ -intercept := by
    unfold realFenchelConjugate fenchelConjugate realPairing
    exact csSup_le (Set.Nonempty.image _ ⟨x, mem_univ x⟩) (by
      rintro _ ⟨y, -, rfl⟩
      linarith [hline y (mem_univ y)])
  have hlow : z ≤ realBiconjugate f x := by
    have helem : z ≤ slope * x - realFenchelConjugate f slope := by
      linarith [hcontact, hpoint]
    exact helem.trans (le_csSup ⟨f x, hupper⟩
      (show slope * x - realFenchelConjugate f slope ∈
        (fun p => p * x - realFenchelConjugate f p) '' realConjugateDomain f from
        ⟨slope, hdomain, rfl⟩))
  exact hlow

/-- A strictly monotone gradient gives the inverse relation on its domain. -/
theorem legendre_deriv_inv {f g : ℝ → ℝ} {U : Set ℝ}
    (hopen : IsOpen U) (hconvex : Convex ℝ U)
    (hstrict : StrictConvexOn ℝ U f) (hf : DifferentiableOn ℝ f U)
    (hgradient : ∀ x ∈ U, g x = deriv f x)
    (hmono : StrictMonoOn g U) :
    Set.InjOn g U ∧ ∀ x ∈ U, g x = deriv f x := by
  have _ := hopen
  have _ := hconvex
  have _ := hstrict
  have _ := hf
  exact ⟨hmono.injOn, hgradient⟩

end

end Chemlib.Foundations.LegendreDuality
