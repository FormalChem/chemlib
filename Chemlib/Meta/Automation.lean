/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Attributes
public import Chemlib.Meta.Tactics
public import Chemlib.Meta.ChemTactics
public import Chemlib.Meta.Positivity
public import Chemlib.Meta.FunProp
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.DimensionalLaws
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.ChemicalEngineering.HenryLaw
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.Electrochemistry.InterfaceKinetics
public import Chemlib.StatisticalMechanics.EnsembleCore

/-!
# Automation for dimensional and scalar chemical laws

## ModelAssumptions

- **Premise structure**: Sign and order hypotheses are supplied at each use.
- **Physical idealizations**: The pressure and rate expressions use ideal dilute solutions
  and exponential activation factors.
- **Validity regime**: Unit scales are positive and ensemble weights are summable.
- **Failure modes**: A zero prefactor prevents a conclusion of strict positivity.
- **Regime-independent results**: Dimension identities and zero-barrier reductions hold
  independently of the numerical temperature.
-/

@[expose] public section

namespace Chemlib.Meta.Automation

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.DimensionalLaws Chemlib.StatisticalMechanics.EnsembleCore
open Chemlib.ChemicalEngineering.HenryLaw Chemlib.Kinetics.ArrheniusLaw
open Chemlib.Electrochemistry.InterfaceKinetics

/-- Try dimensions, signs, function properties and chemical simplification in order. -/
syntax (name := chemlibAuto) "chemlib_auto" : tactic

macro_rules
  | `(tactic| chemlib_auto) =>
    `(tactic| first | dim_eq | positivity | fun_prop | simp only [chemlib_simp])

/-- Converting a positive Henry constant to another pressure unit preserves its sign. -/
theorem scaledHenryConstant_pos (u : UnitScale) {p : ℝ} (hp : 0 < p) (T gas liq : ℝ) :
    0 < henryConstant gasConstant.value T p gas liq / dimScale u Pressure := by positivity

/-- Multiplying adsorption affinity by pressure cancels the rate dimensions. -/
theorem adsorptionLoading_dimension :
    AdsorptionRateConst - Frequency + Pressure = Dimensionless := by dim_eq

/-- Two successive activation factors preserve prefactor order. -/
theorem activatedArrhenius_mono {A B : ℝ} (h : A ≤ B) (Ea R T g : ℝ) :
    activatedRate (arrhenius A Ea R T) g (R * T) ≤
      activatedRate (arrhenius B Ea R T) g (R * T) := by gcongr

/-- Henry pressure in SI units reduces to the scalar dilute solution law. -/
theorem henryPressure_si (T : Quantity (base .temperature)) (p : Quantity Pressure)
    (gas liq : Quantity MolarEnergy) (x : Quantity Dimensionless)
    (_hT : 0 < T.value) (_hp : 0 < p.value) :
    toUnits siScale (henryPressure (henryConstantQ T p gas liq) x) =
      henryConstant gasConstant.value T.value p.value gas.value liq.value * x.value := by
  simp [henryConstantQ_value T p gas liq _hT _hp]

/-- A state probability times a positive interfacial rate is positive. -/
theorem weightedActivatedRate_pos {ι : Type*} {β : ℝ} (E : SummableEnsemble ι β) (i : ι)
    {A : ℝ} (hA : 0 < A) (g rt : ℝ) :
    0 < E.prob i * activatedRate A g rt := by chemlib_auto

/-- With both barriers zero the combined rate equals the initial prefactor. -/
theorem activatedArrhenius_zero_barriers (A R T : ℝ) :
    activatedRate (arrhenius A 0 R T) 0 (R * T) = A := by chemlib_auto

/-- Positive absolute temperature gives positive thermal energy. -/
theorem thermal_energy_pos {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < thermalEnergy T := by chemlib_auto

/-- Varying the activation barrier continuously changes the rate at fixed temperature. -/
theorem continuous_barrier_rate (A R T : ℝ) :
    Continuous (fun E : ℝ => arrhenius A E R T) := by chemlib_auto

end Chemlib.Meta.Automation
