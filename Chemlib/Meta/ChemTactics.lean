/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Basic
public import Chemlib.Meta.StoichTactics
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Meta.Positivity
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Meta.CRNTactics

/-!
# Chemistry tactics with domain-specific positivity extensions

## Physical Scope

- **Premise structure**: `ChemTactics` contains Lean metaprogramming declarations for the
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

-- A simp attribute becomes available in the first module importing its registration.
open Chemlib.Meta.MaxwellTactics Chemlib.Meta.ThermoTactics in
attribute [chemlib_maxwell_simp] dX_neg dY_neg SliceC2.symmetry jacobian_self
  jacobian_cancel jacobian_comp gibbs_add_heat helmholtz_add_heat enthalpy_sub_work gibbs_transforms
