/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Attributes
public import Chemlib.Foundations.Units

/-!
# Dimension equalities and quantity simplification

## ModelAssumptions

- **Premise structure**: Dimensions are rational exponent maps and quantities have real values.
- **Physical idealizations**: Dimension equality ignores the choice of unit scale.
- **Validity regime**: Addition requires matching dimensions.
- **Failure modes**: Unregistered dimension abbreviations may need explicit unfolding.
- **Regime-independent results**: Exponent arithmetic and scalar projection use no physical law.
-/

@[expose] public section

namespace Chemlib.Meta.Tactics

open Chemlib.Foundations.Units

/-- Normalize dimension exponents or simplify quantity expressions. -/
syntax (name := chemlibDim) &"chemlib_dim" : tactic

macro_rules
  | `(tactic| chemlib_dim) => `(tactic| first | dim_eq | simp only [chemlib_simp])

/-- A pressure times a volume has the dimension of energy. -/
theorem pressure_mul_volume_dimension : Pressure + Volume = Energy := by chemlib_dim

/-- Project a scaled sum of like quantities to its numerical value. -/
theorem scaled_add_value {d : Dimension} (r : ℝ) (x y : Quantity d) :
    (r • (x + y)).value = r * (x.value + y.value) := by chemlib_dim

end Chemlib.Meta.Tactics
