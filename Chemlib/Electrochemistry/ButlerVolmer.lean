/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Meta.Attributes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Butler–Volmer current and overpotential

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` records `i0`, `alpha`, `f` and four strict bounds.
- **Physical idealizations**: One charge-transfer step has a common exchange current in both
  directions, constant transfer coefficient and no mass-transport limitation.
- **Validity regime**: The exchange current and inverse thermal voltage are positive,
  `0 < alpha < 1`, and `f * eta` is dimensionless. The anodic approximation requires
  `f * eta` large and positive.
- **Failure modes**: Zero exchange current or zero inverse thermal voltage removes strict
  monotonicity. A relative error normalized by the forward current requires a nonzero branch.
- **Regime-independent results**: Cancellation and the derivative at zero are exact for all
  real parameters. The relative error formula holds at every bias for positive exchange current.
-/

namespace Chemlib.Electrochemistry

noncomputable section

/-- Forward Butler–Volmer rate coefficient at overpotential `eta`. -/
def bvForward (k0 alpha f eta : ℝ) := k0 * Real.exp (alpha * f * eta)

/-- Reverse Butler–Volmer rate coefficient at overpotential `eta`. -/
def bvReverse (k0 alpha f eta : ℝ) := k0 * Real.exp (-(1 - alpha) * f * eta)

@[simp, chemlib_simp]
theorem bvForward_zero_eta (k0 alpha f : ℝ) : bvForward k0 alpha f 0 = k0 := by
  simp [bvForward]

@[simp, chemlib_simp]
theorem bvReverse_zero_eta (k0 alpha f : ℝ) : bvReverse k0 alpha f 0 = k0 := by
  simp [bvReverse]

@[simp, chemlib_simp]
theorem bvForward_zero_k0 (alpha f eta : ℝ) : bvForward 0 alpha f eta = 0 := by
  simp [bvForward]

@[simp, chemlib_simp]
theorem bvReverse_zero_k0 (alpha f eta : ℝ) : bvReverse 0 alpha f eta = 0 := by
  simp [bvReverse]

@[gcongr]
theorem bvForward_le_bvForward_of_eta {k0 alpha f eta₁ eta₂ : ℝ}
    (hk : 0 ≤ k0) (haf : 0 ≤ alpha * f) (h : eta₁ ≤ eta₂) :
    bvForward k0 alpha f eta₁ ≤ bvForward k0 alpha f eta₂ :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h haf)) hk

@[gcongr]
theorem bvReverse_le_bvReverse_of_eta {k0 alpha f eta₁ eta₂ : ℝ}
    (hk : 0 ≤ k0) (haf : 0 ≤ (1 - alpha) * f) (h : eta₂ ≤ eta₁) :
    bvReverse k0 alpha f eta₁ ≤ bvReverse k0 alpha f eta₂ := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hk
  rw [neg_mul]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr haf)

theorem bvForward_pos {k0 : ℝ} (hk : 0 < k0) (alpha f eta : ℝ) :
    0 < bvForward k0 alpha f eta := mul_pos hk (Real.exp_pos _)

theorem bvReverse_pos {k0 : ℝ} (hk : 0 < k0) (alpha f eta : ℝ) :
    0 < bvReverse k0 alpha f eta := mul_pos hk (Real.exp_pos _)

theorem bv_ratio (kp km alpha f eta : ℝ) :
    bvForward kp alpha f eta / bvReverse km alpha f eta = (kp / km) * Real.exp (f * eta) := by
  unfold bvForward bvReverse
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Parameters of the single-step current law. -/
structure ModelAssumptions where
  /-- Exchange current. -/
  i0 : ℝ
  /-- Anodic transfer coefficient. -/
  alpha : ℝ
  /-- Inverse thermal voltage. -/
  f : ℝ
  i0_pos : 0 < i0
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  f_pos : 0 < f

/-- A symmetric barrier with unit exchange current and inverse thermal voltage. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1 / 2, 1, one_pos, by norm_num, by norm_num, one_pos⟩⟩

/-- Net current, positive in the anodic direction. -/
def bvCurrent (i0 alpha f eta : ℝ) : ℝ :=
  bvForward i0 alpha f eta - bvReverse i0 alpha f eta

@[simp, chemlib_simp]
theorem bvCurrent_zero_i0 (alpha f eta : ℝ) : bvCurrent 0 alpha f eta = 0 := by
  simp [bvCurrent]

@[simp, chemlib_simp]
theorem bvCurrent_zero (i0 alpha f : ℝ) : bvCurrent i0 alpha f 0 = 0 := by
  simp [bvCurrent]

theorem bvCurrent_strictMono {i0 alpha f : ℝ} (hi : 0 < i0) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hf : 0 < f) : StrictMono (bvCurrent i0 alpha f) := by
  intro x y hxy
  exact sub_lt_sub
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hxy (mul_pos ha hf))) hi)
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left hxy
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr ha1)) hf))) hi)

@[gcongr]
theorem bvCurrent_le_bvCurrent_of_eta {i0 alpha f eta₁ eta₂ : ℝ}
    (hi : 0 < i0) (ha : 0 < alpha) (ha1 : alpha < 1) (hf : 0 < f) (h : eta₁ ≤ eta₂) :
    bvCurrent i0 alpha f eta₁ ≤ bvCurrent i0 alpha f eta₂ :=
  (bvCurrent_strictMono hi ha ha1 hf).monotone h

@[gcongr]
theorem bvCurrent_lt_bvCurrent_of_eta {i0 alpha f eta₁ eta₂ : ℝ}
    (hi : 0 < i0) (ha : 0 < alpha) (ha1 : alpha < 1) (hf : 0 < f) (h : eta₁ < eta₂) :
    bvCurrent i0 alpha f eta₁ < bvCurrent i0 alpha f eta₂ :=
  bvCurrent_strictMono hi ha ha1 hf h

theorem bvCurrent_eq_zero_iff {i0 alpha f eta : ℝ} (hi : 0 < i0) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hf : 0 < f) : bvCurrent i0 alpha f eta = 0 ↔ eta = 0 := by
  simpa only [bvCurrent_zero] using
    (bvCurrent_strictMono hi ha ha1 hf).injective.eq_iff (a := eta) (b := 0)

/-- The small-signal conductance at equilibrium is independent of the transfer coefficient. -/
theorem hasDerivAt_bvCurrent_zero (i0 alpha f : ℝ) :
    HasDerivAt (bvCurrent i0 alpha f) (i0 * f) 0 := by
  have branch (a : ℝ) :
      HasDerivAt (fun eta => i0 * Real.exp (a * eta)) (i0 * a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).exp.const_mul i0)
  apply ((branch (alpha * f)).fun_sub (branch (-(1 - alpha) * f))).congr_deriv
  ring

/-- Exact relative error with the anodic Tafel branch as the reference current. -/
theorem bvCurrent_anodic_rel_error {i0 : ℝ} (hi : 0 < i0) (alpha f eta : ℝ) :
    |bvCurrent i0 alpha f eta / bvForward i0 alpha f eta - 1| = Real.exp (-f * eta) := by
  have hp := bvForward_pos hi alpha f eta
  rw [bvCurrent, sub_div, div_self hp.ne', sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_pos (div_pos (bvReverse_pos hi alpha f eta) hp)]
  unfold bvForward bvReverse
  rw [mul_div_mul_left _ _ hi.ne', ← Real.exp_sub]
  congr 1
  ring

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    StrictMono (bvCurrent M.i0 M.alpha M.f) ∧
      (∀ eta, bvCurrent M.i0 M.alpha M.f eta = 0 ↔ eta = 0) ∧
      HasDerivAt (bvCurrent M.i0 M.alpha M.f) (M.i0 * M.f) 0 ∧
      ∀ eta, |bvCurrent M.i0 M.alpha M.f eta / bvForward M.i0 M.alpha M.f eta - 1| =
        Real.exp (-M.f * eta) :=
  ⟨bvCurrent_strictMono M.i0_pos M.alpha_pos M.alpha_lt_one M.f_pos,
    fun _ => bvCurrent_eq_zero_iff M.i0_pos M.alpha_pos M.alpha_lt_one M.f_pos,
    hasDerivAt_bvCurrent_zero _ _ _, bvCurrent_anodic_rel_error M.i0_pos M.alpha M.f⟩

end
end Chemlib.Electrochemistry
