/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Bridges.DissipativeChannelBridge
public import Chemlib.Bridges.FluxContinuityBridge
public import Chemlib.Meta.BalanceTactics

/-!
# Balance abstraction tests

## Physical Scope

These examples exercise dissipative channels, control-volume balances, stoichiometric
moieties, domain bridges, concrete witnesses, and the opt-in balance tactic.  Negative
checks ensure missing physical premises are not silently supplied.
-/

@[expose] public section

namespace ChemlibTest.AbstractionsBalance

open Set
open scoped BigOperators
open Chemlib.Foundations
open Chemlib.Foundations.FluxContinuity
open Chemlib.Foundations.DeDonderChannel
open Chemlib.Electrochemistry
open Chemlib.ChemicalEngineering.Reactors
open Chemlib.Bridges.DissipativeChannelBridge
open Chemlib.Bridges.FluxContinuityBridge
open Chemlib.Meta.BalanceTactics

example : 0 < twoConductanceChannel.dissipation 3 := by
  exact twoConductanceChannel_dissipation_pos

example (C : MonotoneChannel) (X : ℝ) : 0 ≤ C.dissipation X := by
  fail_if_success ring1
  fail_if_success linarith
  chemlib_balance

example : 0 < asymmetricDeDonderChannel.dissipation := by
  exact asymmetricDeDonderChannel_dissipation_pos

example (C : DeDonderChannel) : 0 ≤ C.dissipation := by
  fail_if_success ring1
  fail_if_success linarith
  chemlib_balance

example (B : ControlVolumeBalance) (hs : B.accumulation = 0) :
    B.outflow = B.inflow + B.generation := by
  fail_if_success ring1
  fail_if_success linarith
  chemlib_balance

example (t : ℝ) :
    isomerizationTrajectory t 0 + isomerizationTrajectory t 1 = 1 := by
  exact isomerization_total_conserved t

example (t : ℝ) :
    ∑ s, isomerizationWeight s * isomerizationTrajectory t s =
      ∑ s, isomerizationWeight s * isomerizationTrajectory 0 s := by
  fail_if_success ring1
  fail_if_success linarith
  have h := isomerization_moiety_conserved t
  chemlib_balance

example (i0 alpha f eta : ℝ) (hi : 0 < i0) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hf : 0 < f) :
    0 ≤ eta * bvCurrent i0 alpha f eta := by
  exact butlerVolmer_dissipation_nonneg i0 alpha f eta hi ha ha1 hf

example (Q V Cin Cout : ℝ) (r : ℝ → ℝ)
    (h : IsSteadyCSTRBalance Q V Cin Cout r) :
    Q * Cout = Q * Cin - V * r Cout := by
  exact cstr_steady_outflow h

example (B : ControlVolumeBalance) (hn : B.accumulation ≠ 0) :
    ¬ B.outflow = B.inflow + B.generation := by
  intro heq
  fail_if_success chemlib_balance
  rcases lt_or_gt_of_ne hn with hlt | hgt <;> linarith [B.balance]

example (rf rb R T : ℝ) (hrf : 0 < rf) (hrb : 0 < rb)
    (hR : 0 < R) (hT : 0 < T) :
    (DeDonderChannel.mk rf rb R T hrf hrb hR hT).dissipation = 0 ↔ rf = rb := by
  exact deDonderAffinity_channel_eq_zero_iff hrf hrb hR hT

end ChemlibTest.AbstractionsBalance
