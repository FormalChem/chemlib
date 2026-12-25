/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.SimpSets

/-!
# Independent simplification sets for reaction balances and thermodynamic identities
-/

@[expose] public section

/-- Stoichiometric conservation, orthogonality and reaction extent rules. -/
register_simp_attr chemlib_stoich_simp

/-- Legendre transforms, Gibbs–Helmholtz and standard-state equilibrium rules. -/
register_simp_attr chemlib_thermo_simp
