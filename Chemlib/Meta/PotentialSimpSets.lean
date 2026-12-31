/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Independent simplification sets for potential identities

## Physical Scope

- **Premise structure**: Two opt-in simplification sets for duality and homogeneity.
- **Physical idealizations**: None.
- **Validity regime**: Rules are applied only when explicitly requested.
- **Failure modes**: Missing assumptions leave a goal unchanged.
- **Regime-independent results**: Registration is elaborator metadata.
-/

@[expose] public section

/-- Opt-in rules for Fenchel and Legendre identities. -/
register_simp_attr chemlib_legendre_simp

/-- Opt-in rules for Euler and Gibbs--Duhem identities. -/
register_simp_attr chemlib_euler_simp
