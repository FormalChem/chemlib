/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors.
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

/-!
# Units interop V36 tests

## Physical Scope

These examples exercise typed quantities, unit conversion, positivity guards and derivative bridges.
-/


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

example (x : Quantity Energy) (hx : 0 < x.value) :
    (x.qpow (1 / 3 : ℚ)).value * (x.qpow (2 / 3 : ℚ)).value = x.value := by
  have h := Quantity.qpow_add x (1 / 3 : ℚ) (2 / 3 : ℚ) hx
  have hv := congrArg Quantity.value h
  convert hv.symm using 1 <;> norm_num

example (x : Quantity Dimensionless) (hx : 0 < x.value) :
    (x.rpow (1 / 3 : ℝ)).value * (x.rpow (2 / 3 : ℝ)).value = x.value := by
  have h := Quantity.rpow_add x (1 / 3 : ℝ) (2 / 3 : ℝ) hx
  have hv := congrArg Quantity.value h
  convert hv.symm using 1 <;> norm_num

example (u : UnitScale) (f : Quantity Energy → Quantity Frequency)
    (f' : Quantity (Frequency - Energy)) (x : Quantity Energy)
    (hf : HasQuantityDerivAt f f' x) :
    HasDerivAt (fun s : ℝ => toUnits u (f (ofUnits u Energy s)))
      (toUnits u f') (toUnits u x) := by
  exact hasQuantityDerivAt_scale_covariant u f f' x hf

example {ι : Type*} [Fintype ι] (a : ι → Quantity Dimensionless) (ν : ι → ℝ)
    (ha : ∀ i, 0 < (a i).value) :
    0 < (reactionQuotient a ν).value := by
  exact reactionQuotient_pos a ν ha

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

example (Vmax : Quantity ReactionRate) (Km S : Quantity Concentration)
    (h : 0 < Km.value + S.value) :
    HasQuantityDerivAt
      (fun s : Quantity Concentration =>
        Chemlib.Foundations.DimensionalChemistry.michaelisMentenQuantity Vmax Km s)
      (Quantity.cast (by dim_eq) (Vmax * Km / ((Km + S) * (Km + S)))) S := by
  exact Chemlib.Foundations.DimensionalChemistry.michaelisMenten_hasQuantityDerivAt
    Vmax Km S h

example (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) (hT : 0 < T.value) (hn : 0 < n.value) (hQ : 0 < Q.value) :
    HasQuantityDerivAt
      (fun q : Quantity Dimensionless =>
        Chemlib.Electrochemistry.DimensionalElectrochemistry.nernstPotentialQuantity E₀ T n q)
      (Quantity.cast (by dim_eq) (-(gasConstant * T / (n * faradayConstant)) / Q)) Q := by
  exact Chemlib.Electrochemistry.DimensionalElectrochemistry.nernst_log_derivative
    E₀ T n Q hT hn hQ

example (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) (hA : 0 < A.value) (hT : 0 < T.value) :
    HasQuantityDerivAt
      (fun temp : Quantity (base .temperature) =>
        Chemlib.Kinetics.DimensionalKinetics.arrheniusQuantity A Ea temp)
      (⟨Chemlib.Kinetics.ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value *
        (Ea.value / (gasConstant.value * T.value ^ 2))⟩ :
        Quantity (Frequency - base .temperature)) T := by
  exact Chemlib.Kinetics.DimensionalKinetics.arrheniusQuantity_exp_deriv A Ea T hA hT

example (D : Quantity Chemlib.ChemicalEngineering.DimensionalTransport.Diffusivity)
    (c : Quantity (base .length) → Quantity Concentration)
    (g : Quantity (Concentration - base .length)) (x : Quantity (base .length))
    (hg : HasQuantityDerivAt c g x) :
    (Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient D g).value =
        -D.value * g.value := by
  exact (Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient_profile
    D c g x hg).1

example {M : Type*} [Chemlib.Foundations.LinearTransportLaw M] (m : M)
    (force : Quantity ElectricPotential) :
    0 ≤ (force * Chemlib.Foundations.QuantityLinearTransport.lawQuantityFlux m force).value := by
  exact Chemlib.Foundations.QuantityLinearTransport.lawQuantityDissipation_nonneg m force

end ChemlibTest.UnitsInteropV36
