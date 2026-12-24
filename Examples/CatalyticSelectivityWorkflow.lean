/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Meta.Tactics

/-!
# Coverage and ensemble weighting of parallel catalytic channels
-/

@[expose] public section

namespace Examples.CatalyticSelectivityWorkflow
open Chemlib.Foundations.Units Chemlib.Foundations.Premises
open Chemlib.SurfaceAndCatalysis IsothermClass
open Chemlib.StatisticalMechanics.CanonicalSystem CanonicalEnsemble
open Chemlib.Thermodynamics.EquationOfStateClass Chemlib.Kinetics.ActivatedRateClass

noncomputable section

structure Site where
  K : ℝ
  hK : 0 < K

local instance : AdsorptionIsotherm Site :=
  AdsorptionIsotherm.ofPositivePressure (fun s => LangmuirIsotherm.coverage s.K)
    (fun s _ hp => (LangmuirIsotherm.coverage_pos s.hK hp).le)
    (fun s _ hp => (LangmuirIsotherm.coverage_lt_one s.hK hp).le)
    (fun s => (LangmuirIsotherm.coverage_strictMonoOn s.hK).monotoneOn)

/-- Feed pressure at the supplied molar volume. -/
def feed (s : FluidState) : Quantity Pressure :=
  ⟨EquationOfState.pressure (IdealGasEOS.ofGasConstant s.toGasConstant) s.T s.V⟩

def thermalEnergy (s : FluidState) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (feed s * (⟨s.V⟩ : Quantity MolarVolume))

theorem thermalEnergy_value (s : FluidState) : (thermalEnergy s).value = s.R * s.T :=
  div_mul_cancel₀ _ s.V_pos.ne'

-- Weight the activated rate ratio by site occupancy and the partition ratio.
example (s : FluidState) (site : Site) (a b : ArrheniusProcess)
    (x y : BoltzmannCanonical (Fin 2)) (h : invTemp x = invTemp y) (hx : invTemp x ≠ 0) :
    AdsorptionIsotherm.coverage site (feed s).value *
      selectivityRatio a b (thermalEnergy s).value * (partitionZ x / partitionZ y) =
    LangmuirIsotherm.coverage site.K (feed s).value *
      selectivityRatio a b (s.R * s.T) * Real.exp (-invTemp x * (freeEnergy x - freeEnergy y)) := by
  have hp : 0 < (feed s).value := s.idealPressure_pos
  rw [thermalEnergy_value, partitionZ_div_eq_exp_neg_invTemp_mul_freeEnergy_sub x y h hx,
    show AdsorptionIsotherm.coverage site (feed s).value = _ from
      extendZeroPressure_of_pos (LangmuirIsotherm.coverage site.K) hp]

end
end Examples.CatalyticSelectivityWorkflow
