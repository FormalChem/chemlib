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

/-!
# Scalar and coupled linear transport

## Physical scope

For a scalar drop x, the mathematical power x * J is nonnegative. For conjugate variables
in power units at absolute temperature T > 0, the entropy production is σ = (x * J) / T.
Concentration and head drops may require additional physical conversion factors.
The coupled law pairs a test force with a flux in the dual space. Nonnegative dissipation
does not imply reciprocity. Antisymmetric responses, including Hall terms in a magnetic
field, make no contribution to the diagonal pairing.
-/

@[expose] public section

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
class LinearFluxLaw (M E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Continuous bilinear pairing in test-force, driving-force order. -/
  response : M → E →L[ℝ] E →L[ℝ] ℝ

namespace LinearFluxLaw

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearFluxLaw M E]
    (m : M)

/-- Power evaluated at the driving force. -/
def dissipation (x : E) : ℝ := response m x x

/-- A positive semidefinite response has nonnegative dissipation. -/
theorem dissipation_nonneg_of_posSemidef (h : ∀ y : E, 0 ≤ response m y y) (x : E) :
    0 ≤ dissipation m x := h x

/-- Reciprocity follows from symmetry under interchange of the two forces. -/
theorem reciprocity_of_symm (h : (response m (E := E)).flip = response m) (x y : E) :
    response m x y = response m y x :=
  congrArg (fun f : E →L[ℝ] E →L[ℝ] ℝ => f y x) h

/-- The symmetric part of the continuous response. -/
def symmPart : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (response m + (response m (E := E)).flip)

/-- Antisymmetric terms drop out of the quadratic pairing. -/
theorem dissipation_eq_symm_part (x : E) : dissipation m x = symmPart m x x := by
  simp only [dissipation, symmPart, smul_apply,
    add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

end LinearFluxLaw

end Chemlib.Foundations
