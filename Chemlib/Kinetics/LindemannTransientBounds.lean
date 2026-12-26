/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Kinetics.LindemannFalloff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Transient accuracy of the Lindemann stationary approximation

## Physical scope

Fixed positive bath-gas concentration and single-intermediate kinetics are essential.
The estimate separates the initial mismatch from forcing by the moving reactant level.
-/

@[expose] public section

namespace Chemlib.Kinetics.LindemannFalloff

noncomputable section

open Set Real

variable (k : RateConstants) {m t : ℝ} {a excited p : ℝ → ℝ}

/-- Departure of the excited population from its instantaneous stationary value. -/
def residual (m : ℝ) (a excited : ℝ → ℝ) (t : ℝ) : ℝ :=
  excited t - activation k m / loss k m * a t

private theorem positiveLoss (hm : 0 < m) : 0 < loss k m :=
  add_pos (mul_pos k.deactivation_pos hm) k.reaction_pos

/-- The stationary target moves at a rate proportional to the reactant derivative. -/
theorem residual_hasDerivAt (hm : 0 < m) {v : ℝ} (ha : HasDerivAt a v t)
    (he : HasDerivAt excited (activation k m * a t - loss k m * excited t) t) :
    HasDerivAt (residual k m a excited)
      (-loss k m * residual k m a excited t - activation k m / loss k m * v) t := by
  apply (he.sub (ha.const_mul (activation k m / loss k m))).congr_deriv
  unfold residual
  have hl := (positiveLoss k hm).ne'
  field_simp
  ring

private theorem comparison {e v : ℝ → ℝ} {l q M : ℝ}
    (hl : 0 < l) (hq : 0 < q) (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt e (-l * e s - q * v s) s)
    (hv : ∀ s ∈ Icc 0 t, |v s| ≤ M) :
    |e t| ≤ exp (-l * t) * |e 0| + q / l * M * (1 - exp (-l * t)) := by
  have hex (s : ℝ) : HasDerivAt (fun x => exp (l * x)) (exp (l * s) * l) s := by
    simpa using ((hasDerivAt_id' s).const_mul l).exp
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => exp (l * x) * e x) (-(exp (l * s) * q * v s)) s := by
    apply ((hex s).mul (hd s hs)).congr_deriv
    ring
  have hb (s : ℝ) :
      HasDerivAt (fun x => |e 0| + q / l * M * (exp (l * x) - 1))
        (exp (l * s) * q * M) s := by
    apply ((((hex s).sub_const 1).const_mul (q / l * M)).const_add |e 0|).congr_deriv
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp) hb (fun s hs => by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (mul_pos (exp_pos _) hq)]
      exact mul_le_mul_of_nonneg_left (hv s (Ico_subset_Icc_self hs))
        (mul_pos (exp_pos _) hq).le) (right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)] at h
  rw [neg_mul, exp_neg]
  apply (mul_le_mul_iff_right₀ (exp_pos (l * t))).mp
  refine h.trans_eq ?_
  field_simp

/-- Integrating the forced residual with factor `exp (loss * t)` bounds the QSSA error. -/
theorem residual_bound (hm : 0 < m) (ht : 0 ≤ t) {v : ℝ → ℝ} {M : ℝ}
    (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (v s) s)
    (he : ∀ s ∈ Icc 0 t,
      HasDerivAt excited (activation k m * a s - loss k m * excited s) s)
    (hv : ∀ s ∈ Icc 0 t, |v s| ≤ M) :
    |residual k m a excited t| ≤ exp (-loss k m * t) * |residual k m a excited 0| +
      activation k m / loss k m ^ 2 * M * (1 - exp (-loss k m * t)) := by
  rw [sq, ← div_div]
  exact comparison (positiveLoss k hm)
    (div_pos (mul_pos k.activation_pos hm) (positiveLoss k hm)) ht
    (fun s hs => residual_hasDerivAt k hm (ha s hs) (he s hs)) hv

/-- Specialization to the full Lindemann balances. -/
theorem solution_residual_bound (hm : 0 < m) (ht : 0 ≤ t) (h : IsSolution k m a excited p)
    {M : ℝ} (hv : ∀ s ∈ Icc 0 t, |deriv a s| ≤ M) :
    |residual k m a excited t| ≤ exp (-loss k m * t) * |residual k m a excited 0| +
      activation k m / loss k m ^ 2 * M * (1 - exp (-loss k m * t)) := by
  refine residual_bound k hm ht (fun s _ => (h.reactant s).differentiableAt.hasDerivAt)
    (fun s _ => (h.intermediate s).congr_deriv ?_) hv
  unfold excitedBalance activationFlux deactivationFlux productFlux loss
  ring

/-- Multiplication by the product formation constant transfers the exact error. -/
theorem productFlux_error (m : ℝ) (a excited : ℝ → ℝ) (t : ℝ) :
    |productFlux k (excited t) - effectiveRate k m * a t| =
      k.k₂ * |residual k m a excited t| := by
  rw [← abs_of_pos k.reaction_pos, ← abs_mul]
  congr 1
  unfold productFlux effectiveRate productFlux activationFlux residual
  ring

end

end Chemlib.Kinetics.LindemannFalloff

namespace Chemlib.Kinetics.LindemannFalloff

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Product flux error from the transient residual. -/
noncomputable def residualFlux (K : RateConstants) (m : ℝ) (a b : ℝ → ℝ) (t : ℝ)
    (decay : Quantity Frequency) :
    Quantity ReactionRate :=
  Quantity.cast (by dim_eq) ((⟨residual K m a b t⟩ : Quantity Concentration) * decay)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem residualFlux_value (K : RateConstants) (m : ℝ) (a b : ℝ → ℝ) (t : ℝ)
    (decay : Quantity Frequency) :
    (residualFlux K m a b t decay).value =
      residual K m a b t * decay.value := by
  rfl

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_residualFlux (u : UnitScale)
    (K : RateConstants) (m : ℝ) (a b : ℝ → ℝ) (t : ℝ)
    (decay : Quantity Frequency) :
    toUnits u (residualFlux K m a b t decay) =
      toUnits u (⟨residual K m a b t⟩ : Quantity Concentration) * toUnits u decay := by
  unfold residualFlux
  chemlib_units

end Chemlib.Kinetics.LindemannFalloff

noncomputable section

namespace Chemlib.Kinetics.LindemannFalloff

open Chemlib.Foundations

/-- Product formation is a linear drain on the excited pool. -/
instance productDrain : LinearTransportLaw RateConstants where
  L k := k.k₂
  J k := productFlux k
  nonneg k := k.reaction_pos.le
  linear _ _ := rfl

/-- Superposing excitation errors superposes their signed product fluxes. -/
@[chemlib_simp] theorem productFlux_add (k : RateConstants) (a b : ℝ) :
    productFlux k (a + b) = productFlux k a + productFlux k b :=
  LinearTransportLaw.flux_add k a b

end Chemlib.Kinetics.LindemannFalloff

end
