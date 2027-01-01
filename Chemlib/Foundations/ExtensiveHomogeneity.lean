/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Homogeneity, Euler's theorem and Gibbs--Duhem sums

An open cone is the domain-level contract for positive rescaling of extensive
coordinates.  Homogeneity of degree `k` differentiates to Euler's identity.  The
finite-coordinate summation form is provided for composition and reaction models.

## Physical Scope

- **Premise structure**: `OpenCone` and `HomogeneousOn` carry domain and scaling data.
- **Physical idealizations**: Positive scale factors preserve the extensive state domain.
- **Validity regime**: Euler identities require `DifferentiableOn` on the open cone.
- **Failure modes**: A non-conic domain or a nonhomogeneous constitutive law invalidates
  the scaling derivative.
- **Regime-independent results**: The theorem is valid for any real normed state space.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Foundations.ExtensiveHomogeneity

open Set
open Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive-scale invariant open domain. -/
structure OpenCone (U : Set E) : Prop where
  isOpen : IsOpen U
  smul_mem : ∀ x ∈ U, ∀ a : ℝ, 0 < a → a • x ∈ U

/-- Homogeneity of a real-valued potential on a cone. -/
def HomogeneousOn (f : E → ℝ) (U : Set E) (k : ℝ) : Prop :=
  ∀ x ∈ U, ∀ a : ℝ, 0 < a → f (a • x) = a ^ k * f x

/-- Euler's homogeneous theorem in Fréchet-derivative form. -/
theorem euler_homogeneous {f : E → ℝ} {U : Set E} {k : ℝ}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) {x : E} (hx : x ∈ U) :
    fderiv ℝ f x x = k * f x := by
  have hscale : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hchain := ((hf x hx).differentiableAt (hU.isOpen.mem_nhds hx)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 1 hscale (one_smul ℝ x).symm
  have hpow : HasDerivAt (fun a : ℝ => a ^ k) k 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := k)
      (Or.inl one_ne_zero))
  have heq : (fun a => a ^ k * f x) =ᶠ[𝓝 1] f ∘ (fun a => a • x) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact (hh x hx a ha).symm
  have hleft := (hpow.mul_const (f x)).congr_of_eventuallyEq heq.symm
  have hd := hleft.unique hchain
  change k * f x = fderiv ℝ f x x at hd
  exact hd.symm

/-- The scalar Euler identity written with the usual gradient notation. -/
theorem euler_identity {f : E → ℝ} {U : Set E} {k : ℝ}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) {x : E} (hx : x ∈ U) (hk : k ≠ 0) :
    f x = (1 / k) * fderiv ℝ f x x := by
  have he := euler_homogeneous hU hf hh hx
  rw [he]
  field_simp [hk]

/-- Euler's identity expanded over a finite list of extensive coordinates. -/
theorem euler_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} {k : ℝ}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U k) {x : ι → ℝ} (hx : x ∈ U) (hk : k ≠ 0) :
    f x = ∑ i, fderiv ℝ f x (Pi.single i 1) * x i * k⁻¹ := by
  have he := euler_homogeneous hU hf hh hx
  have hexpand : fderiv ℝ f x x = ∑ i, fderiv ℝ f x (Pi.single i 1) * x i := by
    calc
      fderiv ℝ f x x = fderiv ℝ f x (∑ i, x i • Pi.single i 1) := by
        congr 1
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      _ = ∑ i, fderiv ℝ f x (x i • Pi.single i 1) := by
        rw [map_sum]
      _ = ∑ i, fderiv ℝ f x (Pi.single i 1) * x i := by
        simp [map_smul, smul_eq_mul, mul_comm]
  calc
    f x = (fderiv ℝ f x x) * k⁻¹ := by rw [he]; field_simp [hk]
    _ = (∑ i, fderiv ℝ f x (Pi.single i 1) * x i) * k⁻¹ := by rw [hexpand]
    _ = ∑ i, fderiv ℝ f x (Pi.single i 1) * x i * k⁻¹ := by
      rw [Finset.sum_mul]

/-- The Gibbs--Duhem residual of a degree-one potential vanishes. -/
theorem gibbs_duhem_residual {f : E → ℝ} {U : Set E}
    (hU : OpenCone U) (hf : DifferentiableOn ℝ f U)
    (hh : HomogeneousOn f U 1) {x : E} (hx : x ∈ U) :
    fderiv ℝ f x x - f x = 0 := by
  rw [euler_homogeneous hU hf hh hx]
  ring

end

end Chemlib.Foundations.ExtensiveHomogeneity
