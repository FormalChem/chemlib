/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.SimpSets

/-!
# Independent simplification sets for reaction balances and thermodynamic identities

## Physical Scope

- **Premise structure**: `DomainSimpSets` contains Lean metaprogramming declarations for the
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

/-- Stoichiometric conservation, orthogonality and reaction extent rules. -/
register_simp_attr chemlib_stoich_simp

/-- Legendre transforms, Gibbs–Helmholtz and standard-state equilibrium rules. -/
register_simp_attr chemlib_thermo_simp
