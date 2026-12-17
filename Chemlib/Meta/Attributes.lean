/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Rat.Init

/-!
# Simplification attributes and dimension equalities

## ModelAssumptions

- **Premise structure**: A dimension assigns a rational exponent to each index in `α`.
- **Physical idealizations**: Exponents describe dimensions independently of unit scales.
- **Validity regime**: The identities hold for every index type and all rational exponents.
- **Failure modes**: Unregistered abbreviations can leave goals that require further unfolding.
- **Regime-independent results**: Cancellation and scalar multiplication identities follow
  pointwise from rational arithmetic.
-/

/-- Simplification attribute for unfolding SI physical dimension abbreviations. -/
register_simp_attr chemlib_dim

/-- Simplification attribute for canonical chemistry-domain normalization lemmas. -/
register_simp_attr chemlib_simp

/-- Prove equalities between rational dimension exponent maps (`α → ℚ`) by unfolding
`@[chemlib_dim]` abbreviations, reducing pointwise operations, and closing with `ring`. -/
syntax (name := dimEq) "dim_eq" : tactic

macro_rules
  | `(tactic| dim_eq) =>
    `(tactic| (
      funext _
      try simp only [chemlib_dim, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, Pi.zero_apply]
      try simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat]
      try ring))

namespace Chemlib.Meta.Attributes

theorem dim_add_sub_cancel {α : Type*} (f g : α → ℚ) : (f + g) - g = f := by
  funext _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem dim_smul_sub_self {α : Type*} (f : α → ℚ) :
    (3 : ℕ) • f - (2 : ℕ) • f - f = 0 := by
  funext _
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem dim_sub_self {α : Type*} (f : α → ℚ) : f - f = 0 := by
  funext _
  simp only [Pi.sub_apply, Pi.zero_apply]
  ring

theorem dim_sub_add_cancel {α : Type*} (f g : α → ℚ) : f - g + g = f := by
  funext _
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end Chemlib.Meta.Attributes
