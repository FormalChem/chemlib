/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Bridges.ResponseSpectrumBridge
public import Chemlib.Meta.ResponseTactics

/-!
# Response abstraction tests

## Physical Scope

These checks exercise the finite response, reversible-generator, bridge, and dissipation
interfaces.  Negative checks ensure that the tactic does not invent a missing sign premise.
-/

@[expose] public section

namespace ChemlibTest.AbstractionsResponse

open Chemlib.Foundations Chemlib.Foundations.OnsagerResponse
open Chemlib.Bridges.ResponseSpectrumBridge
open Chemlib.Foundations.ReversibleGenerator
open Chemlib.Meta.ResponseTactics

example (a : ℝ) (ha : 0 ≤ a) :
    IsPositiveSemidefinite (scalarResponse a) := by
  exact scalar_response_nonneg ha

example {L x : ℝ} (hL : 0 ≤ L) : 0 ≤ x * (L * x) := by
  chemlib_dissip

example {M : Type*} [LinearTransportLaw M] (m : M) (x : ℝ) :
    0 ≤ x * LinearTransportLaw.J m x := by
  chemlib_dissip

example {_L _x : ℝ} (_hL : ¬ 0 ≤ _L) : 0 = 0 := by
  fail_if_success chemlib_dissip
  rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsPositiveSemidefinite A) (x : ι → ℝ) :
    0 ≤ dissipation A x := by
  exact response_dissip hA x

end ChemlibTest.AbstractionsResponse
