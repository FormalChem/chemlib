module
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.Basic

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Associated Laguerre polynomials

The raising formula fixes the classical normalization for natural weight exponents.
Integration by parts transfers each raising step to a derivative of the other factor.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/
@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Laguerre

open Polynomial MeasureTheory Set Filter Real
open scoped Topology

/-- Classical associated Laguerre polynomial of index k and parameter a. -/
def L : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | k + 1, a =>
    let p := L k (a + 1)
    C ((k : ℝ) + 1)⁻¹ * ((C ((a : ℝ) + 1) - X) * p + X * derivative p)

/-- Raising identity in the radial coordinate. -/
theorem raise_eq (k a : ℕ) (x : ℝ) :
    (k + 1 : ℝ) * (L (k + 1) a).eval x =
      (a + 1 - x) * (L k (a + 1)).eval x + x * (derivative (L k (a + 1))).eval x := by
  simp only [L, eval_mul, eval_add, eval_sub, eval_C, eval_X]
  field_simp

/-- Constant member. -/
@[simp] theorem zero (a : ℕ) : L 0 a = 1 := rfl

/-- Linear member. -/
theorem one (a : ℕ) (x : ℝ) : (L 1 a).eval x = a + 1 - x := by
  simpa using raise_eq 0 a x

/-- Differentiation lowers the index and increases the weight exponent. -/
theorem lowering (k a : ℕ) :
    derivative (L (k + 1) a) = -L k (a + 1) := by
  induction k generalizing a with
  | zero => simp [L]
  | succ k ih =>
    apply Polynomial.funext
    intro x
    rw [L]
    simp only [derivative_mul, derivative_C, derivative_add, derivative_sub, derivative_X,
      ih, map_neg, eval_neg, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero, eval_one]
    push_cast
    field_simp
    have h := raise_eq k (a + 1) x
    push_cast at h
    linear_combination h

/-- Quadratic member. -/
theorem two (a : ℕ) (x : ℝ) :
    (L 2 a).eval x = ((a + 1) * (a + 2) - 2 * (a + 2) * x + x ^ 2) / 2 := by
  have h := raise_eq 1 a x
  rw [one, lowering, zero, eval_neg, eval_one] at h
  push_cast at h
  linarith

/-- The associated Laguerre differential equation. -/
theorem ode (k a : ℕ) (x : ℝ) :
    x * (derivative (derivative (L k a))).eval x +
      (a + 1 - x) * (derivative (L k a)).eval x + k * (L k a).eval x = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [lowering, map_neg, eval_neg, eval_neg, Nat.cast_succ]
    linear_combination raise_eq k a x

/-- Shift of the weight exponent. -/
theorem shift (k a : ℕ) :
    L (k + 1) a = L (k + 1) (a + 1) - L k (a + 1) := by
  induction k generalizing a with
  | zero =>
    apply Polynomial.funext
    intro x
    rw [eval_sub, one, one, zero, eval_one]
    push_cast
    ring
  | succ k ih =>
    apply Polynomial.funext
    intro x
    rw [eval_sub]
    apply mul_left_cancel₀ (show ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 by positivity)
    rw [mul_sub, raise_eq, raise_eq, ih (a + 1), map_sub, eval_sub, eval_sub,
      lowering, eval_neg]
    have h := raise_eq k (a + 1) x
    rw [ih (a + 1), eval_sub] at h
    push_cast at *
    linear_combination h

/-- Three consecutive degrees at the same parameter. -/
theorem recurrence (k a : ℕ) (x : ℝ) :
    (k + 2 : ℝ) * (L (k + 2) a).eval x =
      (2 * k + a + 3 - x) * (L (k + 1) a).eval x -
        (k + a + 1) * (L k a).eval x := by
  have aux (j : ℕ) : (j + 1 : ℝ) * (L (j + 1) a).eval x =
      (j + a + 1) * (L j a).eval x - x * (L j (a + 1)).eval x := by
    induction j generalizing a with
    | zero => simp [one]
    | succ j ih =>
      rw [raise_eq, lowering, eval_neg, shift j a, eval_sub]
      have h := ih (a + 1)
      push_cast at *
      linear_combination -h
  have h := aux (k + 1)
  rw [show L (k + 1) (a + 1) = L (k + 1) a + L k (a + 1) from
    (sub_eq_iff_eq_add.mp (shift k a).symm)] at h
  rw [eval_add] at h
  push_cast at h
  linear_combination h - aux k

/-- Exponential damping makes every polynomial integrable on the positive axis. -/
theorem integrable_exp (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x => p.eval x * exp (-b * x)) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_mul]
    exact Integrable.add hp hq
  | monomial n c =>
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1 : ℝ) < n by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos hb
    simpa [eval_monomial, Real.rpow_natCast, mul_assoc, IntegrableOn] using h.const_mul c

/-- Exponential damping controls boundary terms at infinity. -/
theorem limit_exp (p : ℝ[X]) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => p.eval x * exp (-b * x)) atTop (𝓝 0) := by
  have h := (p.comp (C b⁻¹ * X)).tendsto_div_exp_atTop.comp
    (tendsto_id.const_mul_atTop hb)
  simpa [Function.comp_def, eval_comp, ← mul_assoc, hb.ne', neg_mul, exp_neg,
    div_eq_mul_inv] using h

/-- The weighted product, including the square when the indices coincide. -/
def weight (a k m : ℕ) (x : ℝ) : ℝ :=
  x ^ a * exp (-x) * (L k a).eval x * (L m a).eval x

/-- Absolute integrability of all weighted products. -/
theorem integrable (a k m : ℕ) : IntegrableOn (weight a k m) (Ioi 0) := by
  convert integrable_exp (X ^ a * L k a * L m a) one_pos using 1
  ext x
  simp [weight]
  ring

/-- Integration by parts for a single raising step. -/
theorem transfer (a k m : ℕ) :
    (k + 1 : ℝ) * (∫ x in Ioi 0, weight a (k + 1) m x) =
      if m = 0 then 0 else ∫ x in Ioi 0, weight (a + 1) k (m - 1) x := by
  let p := L k (a + 1)
  let q := L m a
  let f := fun x : ℝ => x ^ (a + 1) * exp (-x) * p.eval x * q.eval x
  let g := fun x : ℝ => x ^ (a + 1) * exp (-x) * p.eval x * (derivative q).eval x
  have hi : IntegrableOn g (Ioi 0) := by
    convert integrable_exp (X ^ (a + 1) * p * derivative q) one_pos using 1
    ext x
    simp [g]
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    convert limit_exp (X ^ (a + 1) * p * q) one_pos using 1
    ext x
    simp [f]
    ring
  have hd (x : ℝ) (_ : x ∈ Ici 0) :
      HasDerivAt f ((k + 1 : ℝ) * weight a (k + 1) m x + g x) x := by
    convert ((((hasDerivAt_pow (a + 1) x).mul
      (hasDerivAt_id' x).neg.exp).mul (p.hasDerivAt x)).mul (q.hasDerivAt x)) using 1
    simp only [Pi.mul_apply, Pi.neg_apply, weight, g, p, q, Nat.add_sub_cancel,
      Nat.cast_succ, pow_succ]
    linear_combination x ^ a * exp (-x) * (L m a).eval x * raise_eq k a x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (((integrable a (k + 1) m).const_mul _).add hi) ht
  rw [integral_add ((integrable a (k + 1) m).const_mul _) hi, integral_const_mul] at h
  have hf : f 0 = 0 := by simp [f]
  rw [hf, sub_self] at h
  cases m with
  | zero => simpa [g, q] using h
  | succ m =>
    have hg : g = fun x => -weight (a + 1) k m x := by
      ext x
      simp [g, q, p, lowering, weight]
    rw [hg, integral_neg, ← sub_eq_add_neg] at h
    simpa using sub_eq_zero.mp h

/-- Orthogonality with the classical Laguerre weight. -/
theorem orthogonal (a k m : ℕ) (hne : k ≠ m) :
    (∫ x in Ioi 0, weight a k m x) = 0 := by
  induction k generalizing a m with
  | zero =>
    cases m with
    | zero => exact (hne rfl).elim
    | succ m =>
      have h := transfer a m 0
      simp only [↓reduceIte] at h
      have he : weight a 0 (m + 1) = weight a (m + 1) 0 := by
        ext x
        simp [weight]
      rw [he]
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  | succ k ih =>
    have h := transfer a k m
    split at h
    · exact (mul_eq_zero.mp h).resolve_left (by positivity)
    · rw [ih _ _ (by omega)] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- Squared norm in the classical normalization. -/
theorem norm_sq (a k : ℕ) :
    (∫ x in Ioi 0, weight a k k x) = ((a + k).factorial : ℝ) / k.factorial := by
  induction k generalizing a with
  | zero =>
    simpa [weight, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using
      integral_rpow_mul_exp_neg_mul_rpow one_pos
        (show (-1 : ℝ) < a by linarith [Nat.cast_nonneg (α := ℝ) a]) one_pos
  | succ k ih =>
    have h := transfer a k (k + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
    rw [ih, show a + 1 + k = a + (k + 1) by omega] at h
    rw [Nat.factorial_succ k, Nat.cast_mul, Nat.cast_succ]
    field_simp at h ⊢
    linarith

/-- Differential form of the lowering identity. -/
theorem hasDerivAt (k a : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (L (k + 1) a).eval t) (-(L k (a + 1)).eval x) x := by
  simpa only [lowering, eval_neg] using (L (k + 1) a).hasDerivAt x

/-- Square integrability with respect to the Laguerre weight. -/
theorem weighted_square (a k : ℕ) :
    IntegrableOn (fun x => x ^ a * exp (-x) * (L k a).eval x ^ 2) (Ioi 0) := by
  convert integrable a k k using 1
  ext x
  rw [weight, sq, mul_assoc _ ((L k a).eval x)]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Radial argument in units of the decay length, with the hydrogenic factor two. -/
def radialArgument (r ρ : Quantity (base .length)) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((2 : ℝ) • r / ρ)

/-- Coherent length readings give the same radial polynomial. -/
@[chemlib_simp] theorem radial_eval_units (u : UnitScale) (r ρ : Quantity (base .length))
    (k a : ℕ) :
    (L k a).eval (2 * toUnits u r / toUnits u ρ) = (L k a).eval (radialArgument r ρ).value := by
  unfold radialArgument
  rw [← toUnits_smul, dimensionless_ratio_unit_invariant]
  chemlib_simp_all

/-- The first excited radial factor vanishes at half the decay length times a + 1. -/
@[chemlib_simp] theorem first_node (a : ℕ) (ρ : Quantity (base .length)) (hρ : 0 < ρ.value) :
    (L 1 a).eval (radialArgument ((((a : ℝ) + 1) / 2) • ρ) ρ).value = 0 := by
  have hn : ρ.value ≠ 0 := hρ.ne'
  rw [one, sub_eq_zero]
  change (a : ℝ) + 1 = 2 * (((a : ℝ) + 1) / 2 * ρ.value) / ρ.value
  field_simp [hn]

open Chemlib.Foundations.LinearTransportLaw

/-- The integrated radial weight fixes the gain relative to a unit input. -/
theorem integrated_signal {M : Type*} [Chemlib.Foundations.LinearTransportLaw M] (m : M)
    (a k : ℕ) : J m (∫ x in Ioi 0, weight a k k x) =
      ((a + k).factorial : ℝ) / k.factorial * J m 1 := by
  rw [norm_sq, linear, linear, mul_one, mul_comm]

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.QuantumChemistry.Laguerre
