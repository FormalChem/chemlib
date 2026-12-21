/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Meta.SimpSets
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Rat.Init

/-! # Tactic for dimension equalities -/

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
