/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ExtensiveHomogeneity
public import Chemlib.Foundations.LegendreDuality
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tactics for potential duality and homogeneity

The tactics combine the registered duality simplifications with elementary ring and
linear arithmetic.  They are deliberately opt-in so the global simplifier remains
stable across minor releases.

## Physical Scope

- **Premise structure**: Tactic declarations and two local simplification sets.
- **Physical idealizations**: None beyond the hypotheses supplied to the goal.
- **Validity regime**: A goal must expose an algebraic potential or Euler residual.
- **Failure modes**: Missing structural hypotheses leave the goal unchanged.
- **Regime-independent results**: Generated proof terms are checked by the kernel.
-/

@[expose] public section

/-- The Legendre simplification set is opt-in and separate from global simp. -/
register_simp_attr chemlib_legendre_simp

/-- The Euler simplification set is opt-in and separate from global simp. -/
register_simp_attr chemlib_euler_simp

namespace Chemlib.Meta.PotentialTactics

theorem potential_tactic_legendre_identity (U T S : ℝ) :
    U - T * S + T * S = U := by
  ring

theorem potential_tactic_euler_identity (U T S : ℝ) :
    U - T * S + T * S - U = 0 := by
  ring

/-- Simplify a Legendre expression using opt-in identities and ring normalization. -/
syntax (name := chemlibLegendre) "chemlib_legendre" : tactic

macro_rules
  | `(tactic| chemlib_legendre) =>
    `(tactic| first
      | (simp (disch := assumption) [chemlib_legendre_simp, chemlib_simp])
      | ring1
      | linarith
      | (field_simp <;> ring1))

/-- Close a homogeneous Euler or Gibbs--Duhem residual. -/
syntax (name := chemlibEuler) "chemlib_euler" : tactic

macro_rules
  | `(tactic| chemlib_euler) =>
    `(tactic| first
      | (simp (disch := assumption) [chemlib_euler_simp, chemlib_simp])
      | ring1
      | linarith
      | (linear_combination 1 * (by assumption)))

end Chemlib.Meta.PotentialTactics
