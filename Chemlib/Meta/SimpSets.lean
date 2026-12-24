/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Chemistry simplification attributes

## Mathematical scope

- **Objects**: Registers the simplification attributes `chemlib_dim` for unfolding SI
  physical dimension abbreviations and `chemlib_simp` for canonical chemistry-domain
  normalization lemmas.

## Validity

- **Applicability**: The attributes are compile-time metadata available after importing
  this module; registering them does not itself prove any theorem.

## Guarantees

- **Behavior**: Declarations tagged `@[chemlib_dim]` or `@[chemlib_simp]` are collected by
  `simp` in downstream modules, and the attributes are global to the imported environment.
-/

@[expose] public section

/-- Simplification attribute for unfolding SI physical dimension abbreviations. -/
register_simp_attr chemlib_dim

/-- Simplification attribute for canonical chemistry-domain normalization lemmas. -/
register_simp_attr chemlib_simp
