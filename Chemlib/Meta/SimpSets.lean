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

## Physical Scope

- **Premise structure**: `SimpSets` contains Lean metaprogramming declarations for the
  repository's formal syntax, attributes, simplification, or tactic interfaces.
- **Physical idealizations**: No physical model is introduced; behavior is determined by
  elaborator state, registered attributes, and explicit tactic hypotheses.
- **Validity regime**: The declarations apply to the imported Lean environment and the
  documented chemical expressions accepted by their types and typeclass instances.
- **Failure modes**: Missing imports, attributes, instances, or well-typed hypotheses
  prevent the corresponding elaboration, simplification, or tactic result.
- **Regime-independent results**: Soundness follows from Lean kernel checking of the
  generated terms and from the explicit propositions used by each tactic.
-/

@[expose] public section

/-- Simplification attribute for unfolding SI physical dimension abbreviations. -/
register_simp_attr chemlib_dim

/-- Simplification attribute for canonical chemistry-domain normalization lemmas. -/
register_simp_attr chemlib_simp
