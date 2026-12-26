/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.StoichTactics
public import Chemlib.Foundations.ReactionBalancing
public import Chemlib.Kinetics.Network

/-! # Certificates for finite chemical reaction networks -/

@[expose] public section

namespace Chemlib.Meta.CRNTactics

open Chemlib.Foundations.Stoichiometry Chemlib.Foundations.ReactionBalancing
open Chemlib.Kinetics Chemlib.Kinetics.ReactionNetwork
open LinearMap Module Matrix

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- A lower bound on the species image matching the incidence rank certifies zero deficiency. -/
theorem deficiency_of_rank
    (h : finrank ℝ (LinearMap.range N.incidenceMap) ≤
      finrank ℝ (LinearMap.range (N.complexMap.comp N.incidenceMap))) : N.deficiency = 0 := by
  rw [deficiency, Submodule.finrank_eq_zero, inf_comm, ← disjoint_iff]
  rw [range_comp] at h
  exact Submodule.disjoint_ker_of_finrank_le _ h

/-- An injective complex map suffices even without computing either rank. -/
theorem deficiency_of_injective (h : Function.Injective N.complexMap) : N.deficiency = 0 := by
  rw [deficiency, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot.mpr h, bot_inf_eq]

/-- Opposite channels cancel even if they have different reaction labels. -/
theorem reverse_channels {r s : R} (ht : N.target r = N.source s)
    (hs : N.source r = N.target s) : N.rxnVec r + N.rxnVec s = 0 := by
  funext i
  simp only [Pi.add_apply, rxnVec, ht, hs, Pi.zero_apply]
  ring

/-- Check balance and siphon predicates by finite evaluation, or use kernel and rank witnesses. -/
syntax (name := chemlibCrn) "chemlib_crn" : tactic

macro_rules
  | `(tactic| chemlib_crn) =>
    `(tactic| solve
      | (apply deficiency_of_rank <;> first | assumption | omega)
      | (apply deficiency_of_injective <;> assumption)
      | (rw [deficiency, Submodule.finrank_eq_zero] <;> assumption)
      | (apply reverse_channels <;> first | assumption | rfl | symm <;> assumption)
      | (apply rxnVec_of_loop <;> first | assumption | rfl | symm <;> assumption)
      | (simp only [ElementBalanced, IsBalancedReaction, IsSteadyStateFlux, IsSiphon] <;>
          decide)
      | (rw [isSiphon_iff] <;> assumption)
      | (rw [elementBalanced_iff_mul_eq_zero] <;> assumption)
      | (rw [isBalancedReaction_iff_mulVec_eq_zero] <;> assumption)
      | (rw [isSteadyStateFlux_iff_mulVec_eq_zero] <;> assumption)
      | (apply conserved_extent <;> assumption)
      | (apply balanced_extent <;> assumption)
      | chemlib_stoich)

end Chemlib.Meta.CRNTactics
