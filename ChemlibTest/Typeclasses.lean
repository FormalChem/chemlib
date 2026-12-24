/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib.Kinetics.ActivatedRateClass
import Chemlib.StatisticalMechanics.CanonicalSystem
import Chemlib.SurfaceAndCatalysis.IsothermClass
import Chemlib.Thermodynamics.EquationOfStateClass

namespace ChemlibTest.Typeclasses
open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Kinetics.ActivatedRateClass Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.SurfaceAndCatalysis.IsothermClass Chemlib.Thermodynamics.EquationOfStateClass
open CanonicalEnsemble

set_option maxHeartbeats 20000

example (s : FluidState) :
    0 < EquationOfState.pressure (IdealGasEOS.ofGasConstant s.toGasConstant) s.T s.V :=
  s.idealPressure_pos

example (a : ArrheniusProcess) (b : ButlerVolmerAnodic) (s : ThermalState)
    (q : Quantity MolarEnergy) (hq : 0 < q.value) :
    0 < ActivatedRateLaw.rate a (s.R * s.T) / ActivatedRateLaw.rate b q.value :=
  div_pos (rate_pos_of_thermalState a s) (rate_pos_of_molarEnergy b q hq)

example (a : BoltzmannCanonical (Fin 2)) (b : FinsetCanonical ℕ)
    (h : invTemp a = invTemp b) (ha : invTemp a ≠ 0) :
    partitionZ a / partitionZ b = Real.exp (-invTemp a * (freeEnergy a - freeEnergy b)) :=
  partitionZ_div_eq_exp_neg_invTemp_mul_freeEnergy_sub a b h ha

-- A saturated surface is occupied at every positive pressure, but empty in vacuum.
noncomputable local instance : AdsorptionIsotherm Unit :=
  AdsorptionIsotherm.ofPositivePressure (fun _ _ => 1)
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)

example (p : PositivePressure) :
    AdsorptionIsotherm.coverage () 0 = 0 ∧ AdsorptionIsotherm.coverage () p.P = 1 :=
  ⟨AdsorptionIsotherm.coverage_zero (), extendZeroPressure_of_pos (fun _ => 1) p.P_pos⟩

end ChemlibTest.Typeclasses
