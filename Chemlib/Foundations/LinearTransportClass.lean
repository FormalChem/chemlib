/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units

/-!
# Scalar and coupled linear transport

## Physical Scope

For a scalar drop x, the mathematical power x * J is nonnegative. For conjugate variables
in power units at absolute temperature T > 0, the entropy production is σ = (x * J) / T.
Concentration and head drops may require additional physical conversion factors.
The coupled law pairs a test force with a flux in the dual space. Nonnegative dissipation
does not imply reciprocity. Antisymmetric responses, including Hall terms in a magnetic
field, make no contribution to the diagonal pairing.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Foundations

/-- A passive scalar channel with fixed conductance. -/
class LinearTransportLaw (M : Type*) where
  /-- Conductance. -/
  L : M → ℝ
  /-- Flux as a function of the driving drop. -/
  J : M → ℝ → ℝ
  /-- The conductance is nonnegative. -/
  nonneg : ∀ m, 0 ≤ L m
  /-- Flux is proportional to the drop. -/
  linear : ∀ m x, J m x = L m * x

namespace LinearTransportLaw

variable {M N : Type*} [LinearTransportLaw M] [LinearTransportLaw N] (m : M)

/-- No driving drop gives no flux. -/
theorem flux_zero : J m 0 = 0 := by rw [linear, mul_zero]

/-- Reversing the drop reverses the flux. -/
theorem flux_neg (x : ℝ) : J m (-x) = -J m x := by rw [linear, linear, mul_neg]

/-- Responses to superposed drops add. -/
theorem flux_add (x y : ℝ) : J m (x + y) = J m x + J m y := by
  simp only [linear, mul_add]

/-- Scaling the drive scales the response. -/
theorem flux_smul (a x : ℝ) : J m (a * x) = a * J m x := by
  rw [linear, linear, mul_left_comm]

/-- Passivity of the scalar pairing. -/
theorem dissipation_nonneg (x : ℝ) : 0 ≤ x * J m x := by
  rw [linear, mul_left_comm, ← sq]
  exact mul_nonneg (nonneg m) (sq_nonneg x)

/-- Increasing the drop cannot decrease flux. -/
theorem flux_mono : Monotone (J m) := by
  intro x y h
  rw [linear, linear]
  exact mul_le_mul_of_nonneg_left h (nonneg m)

/-- Positive conductance gives a strictly increasing flux. -/
theorem strictMono_of_pos (h : 0 < L m) : StrictMono (J m) := by
  intro x y hxy
  rw [linear, linear]
  exact mul_lt_mul_of_pos_left hxy h

/-- A common flux through two conducting channels gives additive resistances. -/
theorem series_resistance (n : N) (hm : 0 < L m) (hn : 0 < L n)
    {x y q : ℝ} (hx : J m x = q) (hy : J n y = q) :
    x + y = ((L m)⁻¹ + (L n)⁻¹) * q := by
  rw [add_mul]
  congr 1
  · rw [← hx, linear, inv_mul_cancel_left₀ hm.ne']
  · rw [← hy, linear, inv_mul_cancel_left₀ hn.ne']

/-- A common drop gives additive conductances. -/
theorem parallel_conductance (n : N) (x : ℝ) :
    J m x + J n x = (L m + L n) * x := by rw [linear, linear, add_mul]

end LinearTransportLaw

/-- A coupled response pairing a test force with the flux driven by another force. -/
structure LinearFluxLaw (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Continuous bilinear pairing in test-force, driving-force order. -/
  response : E →L[ℝ] E →L[ℝ] ℝ

namespace LinearFluxLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (law : LinearFluxLaw E)

/-- Power evaluated at the driving force. -/
def dissipation (x : E) : ℝ := law.response x x

/-- A positive semidefinite response has nonnegative dissipation. -/
theorem dissipation_nonneg_of_posSemidef (h : ∀ y : E, 0 ≤ law.response y y) (x : E) :
    0 ≤ law.dissipation x := h x

/-- Reciprocity follows from symmetry under interchange of the two forces. -/
theorem reciprocity_of_symm (h : law.response.flip = law.response) (x y : E) :
    law.response x y = law.response y x :=
  congrArg (fun f : E →L[ℝ] E →L[ℝ] ℝ => f y x) h

/-- The symmetric part of the continuous response. -/
def symmPart : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (law.response + law.response.flip)

/-- Antisymmetric terms drop out of the quadratic pairing. -/
theorem dissipation_eq_symm_part (x : E) : law.dissipation x = law.symmPart x x := by
  simp only [dissipation, symmPart, smul_apply,
    add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

end LinearFluxLaw

namespace QuantityLinearTransport

open Chemlib.Foundations.Units

/-- A dimensioned flux is the product of a dimensioned conductance and force. -/
def quantityFlux {d e : Dimension} (conductance : Quantity d) (force : Quantity e) :
    Quantity (d + e) := conductance * force

/-- Native dimensional transport is linear in the force coordinate. -/
theorem quantityFlux_smul {d e : Dimension} (conductance : Quantity d)
    (force : Quantity e) (r : ℝ) :
    quantityFlux conductance (r • force) = r • quantityFlux conductance force := by
  apply Quantity.ext
  change conductance.value * (r * force.value) = r * (conductance.value * force.value)
  ring

/-- A scalar passive law lifted to a typed quantity flux. -/
def lawQuantityFlux {M : Type*} [LinearTransportLaw M] {e : Dimension}
    (m : M) (force : Quantity e) : Quantity e :=
  Quantity.cast (by simp [Dimensionless])
    ((⟨LinearTransportLaw.L m⟩ : Quantity Dimensionless) * force)

theorem lawQuantityFlux_value {M : Type*} [LinearTransportLaw M] {e : Dimension}
    (m : M) (force : Quantity e) :
    (lawQuantityFlux m force).value = LinearTransportLaw.J m force.value := by
  change LinearTransportLaw.L m * force.value = _
  rw [LinearTransportLaw.linear]

/-- Passive dissipation is nonnegative for every signed force. -/
theorem lawQuantityDissipation_nonneg {M : Type*} [LinearTransportLaw M] {e : Dimension}
    (m : M) (force : Quantity e) :
    0 ≤ (force * lawQuantityFlux m force).value := by
  change 0 ≤ force.value * (lawQuantityFlux m force).value
  rw [lawQuantityFlux_value]
  exact LinearTransportLaw.dissipation_nonneg m force.value

end QuantityLinearTransport

end Chemlib.Foundations
