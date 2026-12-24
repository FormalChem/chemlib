/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Foundations.DimensionalLaws

/-!
# Pressure and coverage bounds for adsorption isotherms
-/

@[expose] public section

namespace Examples.SurfaceCatalysisIsotherms
open Chemlib.SurfaceAndCatalysis IsothermClass
open Chemlib.Foundations.Units Chemlib.Foundations.DimensionalLaws

-- Raising the pressure cannot lower occupancy with fixed competitors.
example (s : CompetitiveSlice) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    CompetitiveLangmuir.coverage1 s.K 1 p s.bg ≤
      CompetitiveLangmuir.coverage1 s.K 1 q s.bg :=
  coverage_le_of_le s hp hpq

-- Removing the background recovers the single-site isotherm.
example (s : LangmuirSite) (p : ℝ) :
    CompetitiveLangmuir.coverage1 s.K 1 p 0 = AdsorptionIsotherm.coverage s p :=
  CompetitiveLangmuir.coverage1_eq_langmuir_of_zero_competitor

-- Averaging over weaker sites cannot exceed the strongest site's coverage.
example (t : TemkinSurface) {p : ℝ} (hp : 0 < p) :
    AdsorptionIsotherm.coverage t p ≤ LangmuirIsotherm.coverage t.K p :=
  (TemkinIsotherm.meanCoverage_langmuir_bounds t.K_pos t.a_nonneg hp).2

example (K : Quantity InversePressure) (p : Quantity Pressure) (hK : 0 < K) (hp : 0 < p) :
    (langmuirCoverage K p).value < 1 := by
  rw [langmuirCoverage_value K p (le_of_lt hK) (le_of_lt hp)]
  exact LangmuirIsotherm.coverage_lt_one hK hp

end Examples.SurfaceCatalysisIsotherms
