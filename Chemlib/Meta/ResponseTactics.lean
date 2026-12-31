/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.OnsagerResponse
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dissipation tactic

## Physical Scope

The tactic closes scalar flux--force and quadratic response inequalities from explicit
nonnegative coefficients.  It does not introduce assumptions about a model or infer signs
for an unregistered constitutive law.
-/

@[expose] public section

namespace Chemlib.Meta.ResponseTactics

open Chemlib.Foundations Chemlib.Foundations.OnsagerResponse

/-- The elementary quadratic certificate used by `chemlib_dissip`. -/
theorem flux_force_nonneg {L x : ℝ} (hL : 0 ≤ L) : 0 ≤ x * (L * x) := by
  nlinarith [sq_nonneg x]

/-- A registered scalar transport law has nonnegative flux--force power. -/
theorem linear_transport_dissip {M : Type*} [LinearTransportLaw M] (m : M) (x : ℝ) :
    0 ≤ x * LinearTransportLaw.J m x := by
  rw [LinearTransportLaw.linear]
  exact flux_force_nonneg (LinearTransportLaw.nonneg m)

/-- A positive semidefinite response has nonnegative quadratic power. -/
@[nolint unusedArguments]
theorem response_dissip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsPositiveSemidefinite A) (x : ι → ℝ) :
    0 ≤ dissipation A x := hA x

/-- Discharge a registered scalar or quadratic dissipation inequality. -/
syntax (name := chemlibDissip) "chemlib_dissip" : tactic

macro_rules
  | `(tactic| chemlib_dissip) =>
    `(tactic| first
      | (apply Chemlib.Meta.ResponseTactics.linear_transport_dissip)
      | (apply Chemlib.Meta.ResponseTactics.flux_force_nonneg; assumption)
      | positivity)

end Chemlib.Meta.ResponseTactics
