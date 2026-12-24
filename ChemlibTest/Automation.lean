/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib.Meta.Automation
import Chemlib.Meta.ChemTactics

/-!
# Regression examples for chemistry proof automation
-/

namespace ChemlibTest.Automation
open Chemlib.Foundations.Units Chemlib.Kinetics.ArrheniusLaw
open Chemlib.Electrochemistry.InterfaceKinetics

example (a b : Quantity MolarEnergy) (x : ℝ) :
    (x • (a - b)).value = x * (a.value - b.value) := by simp only [chemlib_simp]

example : Pressure + MolarVolume = MolarEnergy := by dim_eq
example : Action + Frequency = Energy := by chemlib_dim

example {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (E g R T : ℝ) :
    0 < arrhenius A E R T / activatedRate B g (R * T) := by positivity

example (A R T : ℝ) : Continuous (fun E => arrhenius A E R T) := by fun_prop

example (A B R T : ℝ) :
    Differentiable ℝ (fun E => arrhenius A E R T + activatedRate B E (R * T)) := by
  fun_prop

example {A E₁ E₂ R T : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R) (ht : 0 ≤ T) (he : E₁ ≤ E₂) :
    arrhenius A E₂ R T ≤ arrhenius A E₁ R T := by gcongr

/--
error: incompatible dimensions
⊢ Pressure = Energy
-/
#guard_msgs in
example : Pressure = Energy := by
  first | solve | dim_eq
        | fail "incompatible dimensions"

/-- error: failed to prove positivity/nonnegativity/nonzeroness -/
#guard_msgs in
example (A E R T : ℝ) : 0 < arrhenius A E R T := by positivity

open Chemlib.Foundations.Premises Chemlib.Foundations.UnitSystems
open Chemlib.Electrochemistry.NernstEquation
open Chemlib.Thermodynamics.ChemicalPotential

example (s : ThermalState) (k : BoltzmannConstant) (p : PlanckConstant) :
    0 < k.kB * s.T / p.h * s.R := by chemlib_pos

example (s : FluidState) (n : PositiveAmount) :
    n.n * s.R * s.T / s.V ≠ 0 := by chemlib_pos

example (s : SolutionState) (a : PositiveActivity) (E : ℝ) :
    0 ≤ arrhenius s.c E s.R s.T / a.a := by chemlib_pos

example (t : PositiveTemperature) (p : PositivePressure) (v : PositiveVolume)
    (r : GasConstant) (f : FaradayConstant) :
    0 < p.P * v.V / (r.R * t.T) + f.F / t.T := by chemlib_pos

example (s : FluidState) (f : FaradayConstant) (n : PositiveAmount) :
    0 < nernstSlope s.R s.T n.n f.F / s.V := by
  have hV := s.V_pos
  chemlib_pos

example (states : ℕ → SolutionState) (c : PositiveConcentration) :
    0 < (states 0).c / c.c * (states 0).T := by
  have hc := (states 0).c_pos
  have ht := (states 0).T_pos
  chemlib_pos

example (s : SolutionState) : ∃ t : ThermalState, 0 < s.c * t.R * t.T := by
  have t := s.toThermalState
  exact ⟨t, by chemlib_pos⟩

example (states : ℕ → FluidState) :
    0 < (states 0).R * (states 0).T / (states 0).V := by
  let s := states 0
  change 0 < s.R * s.T / s.V
  chemlib_pos

example (s : ThermalState) (A E : ℝ) (hA : 0 ≤ A) :
    0 ≤ arrhenius A E s.R s.T := by
  fail_if_success have : 0 < arrhenius A E s.R s.T := by chemlib_pos
  chemlib_pos

example (s : ThermalState) (f : FaradayConstant) :
    0 < molarThermalEnergyQuantity s / faradayQuantity f := by chemlib_pos

example (k : BoltzmannConstant) (p : PlanckConstant) (t : PositiveTemperature) :
    (molecularThermalEnergyQuantity k t / planckQuantity p).value ≠ 0 := by chemlib_pos

example : Pressure + MolarVolume - base .temperature = MolarEntropy := by
  fail_if_success have : Pressure + MolarVolume = Energy := by chemlib_units
  chemlib_units

example (p q : Quantity Pressure) (v : Quantity Volume) :
    Quantity.cast pressure_add_volume ((p + q) * v) =
      Quantity.cast pressure_add_volume (q * v) +
      Quantity.cast pressure_add_volume (p * v) := by chemlib_units

example (x : Quantity Energy) (y : Quantity Volume) (hy : 0 < y) :
    Quantity.cast (show Energy - Volume + Volume = Energy by chemlib_units) ((x / y) * y) =
      x := by chemlib_units

example (q : Quantity Energy) (v : Quantity Volume) :
    (q / v).value * v.value = q.value ∨ v.value = 0 := by
  fail_if_success left; chemlib_units
  by_cases hv : v.value = 0
  · exact Or.inr hv
  · left
    chemlib_units

example (s : ThermalState) (k : BoltzmannConstant) :
    (gasConstantQuantity s.toGasConstant * boltzmannQuantity k).value = k.kB * s.R := by
  chemlib_units

example (u : UnitScale) (p : Quantity Pressure) (v : Quantity Volume) :
    toUnits u (Quantity.cast pressure_add_volume (p * v)) =
      toUnits u v * toUnits u p := by chemlib_units

example (u : UnitScale) (q : Quantity (base .temperature)) :
    toUnits u q * u.scale .temperature = q.value := by chemlib_units

example (u v : UnitScale) (q : Quantity Energy) :
    ofUnits v Energy (toUnits v (ofUnits u Energy (toUnits u q))) = q := by chemlib_units

example (u : UnitScale) (x y : ℝ) :
    ofUnits u Energy (x + y) = ofUnits u Energy y + ofUnits u Energy x := by chemlib_units

open Chemlib.Foundations.DimensionalLaws

example (s : ThermalState) (A : Quantity Frequency) (hA : 0 < A) :
    (arrheniusRate A 0 (temperatureQuantity s.toPositiveTemperature)).value / A.value = 1 := by
  chemlib_simp_all

example (s : ThermalState) (f : FaradayConstant) (n : PositiveAmount) (E : ℝ) :
    nernst E s.R s.T n.n f.F (equilibriumConstantFromE0 0 s.R s.T n.n f.F) = E := by
  chemlib_simp_all

example (s : SolutionState) (μ : ℝ) :
    chemicalPotential μ s.R s.T (partitionConstant s.R s.T μ μ) +
      activatedRate (arrhenius s.c 0 s.R s.T) 0 (s.R * s.T) = s.c + μ := by
  chemlib_simp_all

example (s : FluidState) (E : ℝ) :
    0 < activatedRate (arrhenius s.V E s.R s.T) 0 (s.R * s.T) := by chemlib_simp_all

example (s : ThermalState) (a : PositiveActivity) :
    arrhenius a.a 0 s.R s.T / (s.R * s.T) * s.T = a.a / s.R := by chemlib_simp_all

end ChemlibTest.Automation
