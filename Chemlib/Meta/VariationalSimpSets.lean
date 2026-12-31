/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Variational simplification registration

This module declares the opt-in attribute used by the abstraction simplifier.

## Physical Scope

- **Premise structure**: The module only registers an elaborator attribute.
- **Validity regime**: Rules are supplied by importing modules.
- **Failure modes**: The attribute has no effect without registered rules.
- **Regime-independent results**: Registration leaves global simp unchanged.
-/

@[expose] public section

/-- Simplification rules for variational abstraction identities. -/
register_simp_attr chemlib_variational_simp
