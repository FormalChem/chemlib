/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.BalanceSimpSets
public import Chemlib.Foundations.DissipativeChannel
public import Chemlib.Foundations.FluxContinuity
public import Chemlib.Meta.SimpSets
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Balance and dissipation tactic

The tactic uses an opt-in balance simp set, followed by elementary normalization.

## Physical Scope

The tactic exposes only already-proved balance and dissipation identities.  It
cannot manufacture missing positivity, steady-state, or nullspace premises.
-/

@[expose] public section

namespace Chemlib.Meta.BalanceTactics

open Chemlib.Foundations
open Chemlib.Foundations.FluxContinuity

set_option warning.simp.varHead false in
attribute [chemlib_balance_simp]
  MonotoneChannel.dissipation_nonneg
  MonotoneChannel.dissipation_eq_zero_iff
  MonotoneChannel.flux_eq_zero_iff
  DeDonderChannel.deDonder_dissipation_nonneg
  DeDonderChannel.deDonder_dissipation_eq_zero_iff
  DeDonderChannel.deDonder_entropyRate_nonneg
  ControlVolumeBalance.steady_state_outflow
  ControlVolumeBalance.steady_state_no_generation
  left_nullspace_dot_zero
  moiety_conserved
  isomerization_moiety_conserved

/-- Close a balance or scalar dissipation goal from explicit premises. -/
syntax (name := chemlibBalance) "chemlib_balance" : tactic

macro_rules
  | `(tactic| chemlib_balance) =>
    `(tactic| first
      | assumption
      | (simp (disch := assumption) [chemlib_balance_simp, chemlib_simp])
      | ring1
      | linarith
      | (field_simp <;> ring1)
      | (linear_combination 1 * (by assumption)))

/-- The balance tactic applies the monotone-channel dissipation theorem. -/
theorem balance_tactic_channel_nonneg (C : MonotoneChannel) (X : ℝ) :
    0 ≤ C.dissipation X := by
  chemlib_balance

end Chemlib.Meta.BalanceTactics
