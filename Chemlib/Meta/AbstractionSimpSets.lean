/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.PotentialSimpSets
public import Chemlib.Meta.PotentialTactics
public import Chemlib.Meta.BalanceSimpSets
public import Chemlib.Meta.BalanceTactics
public import Chemlib.Meta.ResponseTactics
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.VariationalSimpSets
public import Chemlib.Foundations.RitzVariational
public import Chemlib.Foundations.EntropyVariational

/-!
# Unified opt-in simplification for abstraction layers

The variational rules join the existing potential, balance, response, and
Maxwell sets.  The combined tactic remains opt-in.

## Physical Scope

- **Premise structure**: Rules are proved identities from abstraction foundations.
- **Validity regime**: Side conditions remain explicit to simplification.
- **Failure modes**: Missing premises leave expressions unchanged.
- **Regime-independent results**: Registration does not change the global simp set.
-/

@[expose] public section

open Chemlib.Foundations.RitzVariational Chemlib.Foundations.EntropyVariational in
attribute [chemlib_variational_simp]
  rayleighQuotient_smul rayleighQuotient_eigenvector
  klDivergence_eq_zero_iff gibbsFreeEnergy_eq_equilibrium_add_kl

/-- Simplifies goals with the registered Chemlib abstraction rules. -/
syntax (name := chemlibAbstractionSimp) "chemlib_abstraction_simp" : tactic

macro_rules
  | `(tactic| chemlib_abstraction_simp) =>
    `(tactic| simp [chemlib_legendre_simp, chemlib_euler_simp,
      chemlib_balance_simp, chemlib_variational_simp, chemlib_maxwell_simp,
      chemlib_simp, Chemlib.Foundations.RitzVariational.rayleighQuotient_smul,
      Chemlib.Foundations.EntropyVariational.klDivergence_eq_zero_iff])
