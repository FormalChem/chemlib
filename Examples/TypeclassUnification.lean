/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib

/-!
# Shared laws across chemical models
-/

@[expose] public section

namespace Examples.TypeclassUnification
open Chemlib.SurfaceAndCatalysis.IsothermClass
open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.StatisticalMechanics.CanonicalSystem

-- The same vacancy bound applies to homogeneous and heterogeneous sites.
example (s : LangmuirSite) (t : TemkinSurface) {p : ℝ} (hp : 0 ≤ p) :
    vacancy s p ∈ Set.Icc (0 : ℝ) 1 ∧ vacancy t p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨vacancy_mem_Icc s hp, vacancy_mem_Icc t hp⟩

-- Divide rates from different carriers without unfolding either exponential.
theorem rateRatio_pos {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (b : β) {rt : ℝ} (h : 0 < rt) :
    0 < ActivatedRateLaw.rate a rt / ActivatedRateLaw.rate b rt :=
  div_pos (rate_pos a h) (rate_pos b h)

example (a : ArrheniusProcess) (b : ButlerVolmerAnodic) {rt : ℝ} (h : 0 < rt) :
    0 < ActivatedRateLaw.rate a rt / ActivatedRateLaw.rate b rt :=
  rateRatio_pos a b h

-- Unit compressibility has the same interpretation for both equations of state.
example (i : IdealGasEOS) (w : VanDerWaalsEOS) {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) (hw : w.b < V) :
    (compressibilityFactor i T V = 1 ↔ EquationOfState.pressure i T V * V = i.R * T) ∧
    (compressibilityFactor w T V = 1 ↔ EquationOfState.pressure w T V * V = w.R * T) :=
  ⟨compressibilityFactor_eq_one_iff i hT hV, compressibilityFactor_eq_one_iff w hT hw⟩

-- The fluctuation law supplies both signs independently of the state representation.
example (a : BoltzmannCanonical (Fin 2)) (b : FinsetCanonical ℕ) :
    0 ≤ CanonicalEnsemble.heatCapacity a + CanonicalEnsemble.heatCapacity b :=
  add_nonneg (heatCapacity_nonneg a) (heatCapacity_nonneg b)

end Examples.TypeclassUnification
