/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.StoichTactics
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Meta.Positivity
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Meta.CRNTactics

/-!
# Chemistry tactics with domain-specific positivity extensions
-/

@[expose] public section

-- A simp attribute becomes available in the first module importing its registration.
open Chemlib.Meta.MaxwellTactics Chemlib.Meta.ThermoTactics in
attribute [chemlib_maxwell_simp] dX_neg dY_neg MixedPartials.symmetry jacobian_self
  jacobian_cancel jacobian_comp gibbs_add_heat helmholtz_add_heat enthalpy_sub_work gibbs_transforms
