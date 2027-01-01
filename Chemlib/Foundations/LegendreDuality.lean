/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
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
open Filter
open scoped Topology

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

/-- A function is proper when it has a finite affine lower bound. -/
def Proper (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x, a * x + b ≤ f x

/-- A constant function is proper, with its constant graph as a lower bound. -/
theorem proper_const (c : ℝ) : Proper (fun _ : ℝ => c) := by
  refine ⟨0, c, ?_⟩
  intro x
  simp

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
  obtain ⟨_, _, hlower⟩ := hproper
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
    linarith [hline y (mem_univ y), hlower y]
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

/- The affine support at a conjugate gradient attains the Fenchel supremum. -/
theorem fenchel_conjugate_attained {f : ℝ → ℝ} {x p : ℝ}
    (hbound : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ)))
    (hsupport : ∀ y, f x + p * (y - x) ≤ f y) :
    realFenchelConjugate f p = p * x - f x := by
  unfold realFenchelConjugate fenchelConjugate realPairing
  apply le_antisymm
  · apply csSup_le
    · exact ⟨p * x - f x, ⟨x, mem_univ _, rfl⟩⟩
    · rintro _ ⟨y, -, rfl⟩
      linarith [hsupport y]
  · exact le_csSup hbound (mem_image_of_mem _ (mem_univ x))

/- A conjugate gradient gives a subgradient of the conjugate. -/
theorem fenchel_conjugate_subgradient {f : ℝ → ℝ} {x p : ℝ}
    (hbound : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ)))
    (hsupport : ∀ y, f x + p * (y - x) ≤ f y) (q : ℝ)
    (hbound_q : BddAbove ((fun y => q * y - f y) '' (Set.univ : Set ℝ))) :
    realFenchelConjugate f q ≥ realFenchelConjugate f p + x * (q - p) := by
  have hp := fenchel_conjugate_attained hbound hsupport
  have hq : q * x - f x ≤ realFenchelConjugate f q := by
    unfold realFenchelConjugate fenchelConjugate realPairing
    exact le_csSup hbound_q (mem_image_of_mem _ (mem_univ x))
  rw [hp]
  linarith

/- Differentiability of the conjugate turns the subgradient into the inverse
   derivative identity. -/
theorem fenchel_conjugate_deriv_eq {f : ℝ → ℝ} {x p d : ℝ}
    (hsub : ∀ q, realFenchelConjugate f q ≥ realFenchelConjugate f p + x * (q - p))
    (hstar : HasDerivAt (realFenchelConjugate f) d p) : d = x := by
  have hslope : Tendsto (slope (realFenchelConjugate f) p)
      (nhdsWithin p {p}ᶜ) (𝓝 d) := hstar.tendsto_slope
  have hright : ∀ᶠ q in nhdsWithin p (Ioi p),
      x ≤ slope (realFenchelConjugate f) p q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hquot : x ≤ (realFenchelConjugate f q - realFenchelConjugate f p) / (q - p) :=
      (le_div_iff₀ (sub_pos.mpr hq)).2 (by linarith [hsub q])
    simpa [slope, div_eq_mul_inv, mul_comm] using hquot
  have hleft : ∀ᶠ q in nhdsWithin p (Iio p),
      slope (realFenchelConjugate f) p q ≤ x := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hquot : (realFenchelConjugate f q - realFenchelConjugate f p) / (q - p) ≤ x :=
      (div_le_iff_of_neg (sub_neg.mpr hq)).2 (by linarith [hsub q])
    simpa [slope, div_eq_mul_inv, mul_comm] using hquot
  have hright_lim : Tendsto (slope (realFenchelConjugate f) p)
      (nhdsWithin p (Ioi p)) (𝓝 d) := hslope.mono_left
        (nhdsWithin_mono p (by
          intro q hq hqp
          exact (lt_irrefl p (hqp ▸ hq)).elim))
  have hleft_lim : Tendsto (slope (realFenchelConjugate f) p)
      (nhdsWithin p (Iio p)) (𝓝 d) := hslope.mono_left
        (nhdsWithin_mono p (by
          intro q hq hqp
          exact (lt_irrefl p (hqp ▸ hq)).elim))
  have hdx : x ≤ d := ge_of_tendsto hright_lim hright
  have hxd : d ≤ x := le_of_tendsto hleft_lim hleft
  exact le_antisymm hxd hdx

/- A strict convex gradient is injective and, at every differentiability point
   of its conjugate, has the exact Fenchel inverse derivative. -/
theorem legendre_deriv_inv {f g : ℝ → ℝ} {U : Set ℝ}
    (hopen : IsOpen U) (hconvex : Convex ℝ U)
    (hstrict : StrictConvexOn ℝ U f) (hf : DifferentiableOn ℝ f U)
    (hgradient : ∀ x ∈ U, g x = deriv f x)
    (hmono : StrictMonoOn g U)
    (hproper : Proper f)
    (hsupport : ∀ x ∈ U, ∀ y, f x + deriv f x * (y - x) ≤ f y)
    (hfinite : ∀ q, BddAbove ((fun y => q * y - f y) '' (Set.univ : Set ℝ)))
    (hconj : ∀ x ∈ U, DifferentiableAt ℝ (realFenchelConjugate f) (deriv f x)) :
    Set.InjOn g U ∧ MonotoneOn (deriv f) U ∧ ∀ x ∈ U,
      g x = deriv f x ∧
      realFenchelConjugate f (deriv f x) = deriv f x * x - f x ∧
      (∀ q, realFenchelConjugate f q ≥
        realFenchelConjugate f (deriv f x) + x * (q - deriv f x)) ∧
      deriv (realFenchelConjugate f) (deriv f x) = x := by
  have hinj : Set.InjOn g U := hmono.injOn
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z := by
    intro z hz
    exact (hf z hz).differentiableAt (hopen.mem_nhds hz)
  have hderiv_mono : MonotoneOn (deriv f) U := hstrict.convexOn.monotoneOn_deriv hdiff
  refine ⟨hinj, hderiv_mono, ?_⟩
  intro x hx
  have hconvex_mem : x ∈ U :=
    hconvex.segment_subset hx hx (left_mem_segment ℝ x x)
  obtain ⟨a, b, hlower⟩ := hproper
  have hbase : b ≤ f 0 := by simpa using hlower 0
  have hbound : BddAbove ((fun y => deriv f x * y - f y) '' (Set.univ : Set ℝ)) := by
    refine ⟨deriv f x * x - f x, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    linarith [hsupport x hconvex_mem y, hbase]
  have hatt := fenchel_conjugate_attained hbound (hsupport x hconvex_mem)
  have hsub (q : ℝ) := fenchel_conjugate_subgradient hbound
    (hsupport x hconvex_mem) q (hfinite q)
  have hderiv := (hconj x hx).hasDerivAt
  have hinv := fenchel_conjugate_deriv_eq (x := x) (p := deriv f x)
    (fun q => hsub q) hderiv
  have hgradient_x := hgradient x hx
  exact ⟨hgradient_x, hatt, hsub, by simpa using hinv⟩

end

end Chemlib.Foundations.LegendreDuality
