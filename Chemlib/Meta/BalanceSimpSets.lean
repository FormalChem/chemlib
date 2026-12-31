/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Opt-in balance simplification rules

## Physical Scope

This module only registers an explicit simplification set.  It introduces no
physical assumptions and leaves the global simp set unchanged.
-/

@[expose] public section

/-- Opt-in simplification rules for balance identities. -/
register_simp_attr chemlib_balance_simp
