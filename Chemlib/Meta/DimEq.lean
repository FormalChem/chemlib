/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.SimpSets
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Rat.Init

/-!
# Tactic for dimension equalities

## Mathematical scope

- **Objects**: Rational dimension-exponent maps `α → ℚ` with pointwise addition,
  subtraction, negation, natural and integer scalar multiplication and zero;
  `@[chemlib_dim]` abbreviations unfold under `simp`.

## Validity

- **Applicability**: Goals are equalities between dimension-exponent maps that become
  syntactic pointwise equalities after unfolding and scalar normalization; any residual
  equality is discharged by `ring`.

## Guarantees

- **Behavior**: `dim_eq` applies `funext _` and then attempts `simp` with `chemlib_dim`
  and pointwise `Pi` lemmas, `zsmul`/`nsmul` normalization, and `ring`; if the goal is
  not closed, it leaves the resulting pointwise residual goal for the caller.
-/

@[expose] public section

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
