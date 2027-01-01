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

These checks exercise finite response, reversible-generator, bridge, and dissipation
interfaces. Negative checks ensure that the tactic does not invent a missing sign premise.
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

example {D L a b : ℝ} {c J : ℝ → ℝ}
    (P : Chemlib.ChemicalEngineering.FickDiffusion.SteadySlabProfile D L a b c J) :
    IsPositiveSemidefinite (scalarResponse (D / L)) := by
  exact fick_response P

example {R T f b : ℝ} (hR : 0 < R) (hT : 0 < T) (hf : 0 < f) (hb : 0 < b) :
    IsPositiveSemidefinite
      (scalarResponse ((R * T * Real.log (f / b)) * (f - b) / T)) := by
  exact de_donder_response hR hT hf hb rfl

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsPositiveSemidefinite A) (x : ι → ℝ) :
    0 ≤ dissipation A x := by
  chemlib_dissip

example {u : ℝ → (Fin 2 → ℝ)}
    (hu : ∀ t, HasDerivAt u (Matrix.mulVec (twoStateGenerator).Q (u t)) t)
    (hc : ∀ t, weightedInner (twoStateGenerator).π (u t) (fun _ => 1) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedNormSq (twoStateGenerator).π (u t) ≤
      Real.exp (-4 * t) * weightedNormSq (twoStateGenerator).π (u 0) := by
  convert trajectory_relaxation twoStateGenerator twoStateGapCertificate hu hc ht using 1;
    norm_num [twoStateGapCertificate]

example {L : ℝ} (hL : ¬ 0 ≤ L) : ¬ (0 ≤ (1 : ℝ) * (L * 1)) := by
  fail_if_success chemlib_dissip
  nlinarith [lt_of_not_ge hL]

end ChemlibTest.AbstractionsResponse
