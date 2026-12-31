/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib.Meta.UnitConvertTactics
import Chemlib.Bridges.DimensionalLaws
import Chemlib.Bridges.LinearTransportInterface
import Chemlib.Foundations.LinearTransportClass
import Chemlib.Kinetics.DimensionalKinetics
import Chemlib.Electrochemistry.DimensionalElectrochemistry
import Chemlib.ChemicalEngineering.DimensionalTransport
import Chemlib.Foundations.DimensionalChemistry

namespace ChemlibTest.UnitsInteropV36

open Chemlib.Foundations.Premises
open Chemlib.Foundations.Units
open Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge

example (x : Quantity Energy) (hx : 0 < x.value) :
    0 < (x.qpow (1 / 2 : ℚ)).value := by
  exact Quantity.qpow_pos x _ hx

example (x : Quantity Dimensionless) (hx : 0 < x.value) :
    0 < (x.rpow (1 / 2 : ℝ)).value := by
  exact Quantity.rpow_pos x _ hx

example (x : Quantity Dimensionless) :
    HasQuantityDerivAt (fun q : Quantity Dimensionless => q)
      (Quantity.cast (by simp [Dimensionless]) (⟨1⟩ : Quantity Dimensionless)) x := by
  change HasDerivAt (fun t : ℝ => t) 1 x.value
  simpa using hasDerivAt_id' x.value

example (t : PositiveTemperature) : 0 < t.toQuantity.value :=
  t.toQuantity_pos

example (r : GasConstant) : 0 < r.toQuantity.value := r.toQuantity_pos
example (k : BoltzmannConstant) : 0 < k.toQuantity.value := k.toQuantity_pos
example (f : FaradayConstant) : 0 < f.toQuantity.value := f.toQuantity_pos
example (p : PlanckConstant) : 0 < p.toQuantity.value := p.toQuantity_pos
example (v : PositiveVolume) : 0 < v.toQuantity.value := v.toQuantity_pos
example (p : PositivePressure) : 0 < p.toQuantity.value := p.toQuantity_pos
example (n : PositiveAmount) : 0 < n.toQuantity.value := n.toQuantity_pos
example (c : PositiveConcentration) : 0 < c.toQuantity.value := c.toQuantity_pos
example (a : PositiveActivity) : 0 < a.toQuantity.value := a.toQuantity_pos

example : Pressure + Volume = Energy := by
  dim_check

example (u : UnitScale) (x : ℝ) :
    toUnits u (ofUnits u Energy x) = x := by
  unit_convert

example (h : Pressure = Volume) : Pressure = Volume := by
  fail_if_success dim_check
  exact h

example (x : Quantity Dimensionless) (hx : x.value = 0) :
    x.value / x.value = 0 := by
  fail_if_success unit_convert
  simp [hx]

example : (Quantity.zpow (⟨0⟩ : Quantity Dimensionless) (-1)).value = 0 := by
  fail_if_success exact Quantity.zpow_pos (⟨0⟩ : Quantity Dimensionless) (-1) (by norm_num)
  norm_num [Quantity.zpow_value]

example (x : Quantity Dimensionless) (hx : x.value ≤ 0)
    (hbad : Quantity.exp (Quantity.log x) = x) : False := by
  fail_if_success exact Quantity.exp_log x (by positivity)
  have hp : 0 < (Quantity.exp (Quantity.log x)).value := Quantity.exp_pos _
  rw [hbad] at hp
  exact (not_lt_of_ge hx) hp

example (u : UnitScale) (x : ℝ) (h : x + 273.15 = x) :
    toUnits u (ofUnits u (base .temperature) (x + 273.15)) = x := by
  fail_if_success unit_convert
  rw [toUnits_ofUnits, h]

example (c : Quantity Energy) (f : Quantity Frequency) :
    Chemlib.Foundations.QuantityLinearTransport.quantityFlux c f = c * f := rfl

example (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) :
    Chemlib.Kinetics.DimensionalKinetics.arrheniusQuantity A Ea T =
      Quantity.cast (add_zero Frequency) (A * Quantity.exp
        (-Chemlib.Kinetics.DimensionalKinetics.arrheniusRatio Ea T)) := by
  exact Chemlib.Kinetics.DimensionalKinetics.arrheniusQuantity_eq A Ea T

example (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) :
    Chemlib.Electrochemistry.DimensionalElectrochemistry.nernstPotentialQuantity E₀ T n Q =
      E₀ - Quantity.cast (by dim_eq)
        ((gasConstant * T / (n * faradayConstant)) * Quantity.log Q) := by
  exact Chemlib.Electrochemistry.DimensionalElectrochemistry.nernstPotentialQuantity_signature
    E₀ T n Q

example (D : Quantity Chemlib.ChemicalEngineering.DimensionalTransport.Diffusivity)
    (g : Quantity (Concentration - base .length)) :
    Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient D g =
      Quantity.cast (by dim_eq) (-(D * g)) := by
  exact Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient_signature D g

example (Vmax Km S : Quantity Concentration) :
    Chemlib.Foundations.DimensionalChemistry.michaelisMentenQuantity Vmax Km S =
      Quantity.cast (by dim_eq) (Vmax * S / (Km + S)) := by
  exact Chemlib.Foundations.DimensionalChemistry.michaelisMentenQuantity_signature Vmax Km S

example (mu0 : Quantity MolarEnergy) (R : Quantity MolarEntropy)
    (T : Quantity (base .temperature)) :
    Chemlib.Bridges.DimensionalLawsV36.chemicalPotentialQ mu0 R T Quantity.one = mu0 := by
  exact Chemlib.Bridges.DimensionalLawsV36.chemicalPotentialQ_one mu0 R T

example :
    (⟨Chemlib.Kinetics.Autocatalysis.extinction
      Chemlib.Kinetics.Autocatalysis.positiveFeedModel⟩ :
      Quantity Dimensionless).value = 16 := by
  exact Chemlib.Kinetics.DimensionalKinetics.autocatalysis_quantity_closure

end ChemlibTest.UnitsInteropV36
