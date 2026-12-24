/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Foundations.DimensionalLaws

/-!
# Critical compressibility, vapour pressure and phase equilibrium
-/

@[expose] public section

namespace Examples.ThermodynamicsPhaseAndEOS
open Chemlib.Thermodynamics EquationOfStateClass PhaseCoexistence ClapeyronEquation
open Chemlib.Thermodynamics.ChemicalPotential
open Chemlib.Foundations.Units Chemlib.Foundations.DimensionalLaws

-- Compare the critical compressibility with the same ratio in physical units.
example (m : VanDerWaalsEOS) {T V : ℝ} (hc : VanDerWaals.IsCritical m.a m.b m.R T V)
    {a : Quantity (Pressure + 2 • MolarVolume)} {b : Quantity MolarVolume}
    (ha : 0 < a) (hb : 0 < b) :
    compressibilityFactor m T V = (vdwCriticalPressureQ a b).value *
      (vdwCriticalVolumeQ b).value / (gasConstant.value * (vdwCriticalTempQ a b).value) := by
  rw [vdw_critical_compressibility m hc, vdwCriticalCompressibility_eq_three_eighths ha hb]

-- The slope against inverse temperature measures the enthalpy jump.
example {ph : Phases} {p : ℝ → ℝ} {R T : ℝ} (h : IdealVapourAt ph p R T) :
    deriv (fun x => Real.log (p x⁻¹)) T⁻¹ = -(jump molarEnthalpy ph (T, p T)) / R :=
  (clausiusClapeyron h).2.deriv

-- Equal standard potentials force equal activities at phase equilibrium.
example {R T μ a b : ℝ} (hR : 0 < R) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (h : PhaseEquilibrium R T μ μ a b) : a = b := by
  have ratio := activity_ratio_of_phaseEquilibrium hR hT ha hb h
  rw [partitionConstant_self] at ratio
  exact (div_eq_one_iff_eq hb.ne').mp ratio

end Examples.ThermodynamicsPhaseAndEOS
