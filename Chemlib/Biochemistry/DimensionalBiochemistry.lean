/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum

/-!
# Dimensional laws for biochemical systems

## Physical scope

The membrane voltage and pH differences use the same orientation. Folding uses signed molar
changes. Only the positive branches of these differences have positivity conclusions. Catalytic
efficiency is the low-substrate slope per enzyme and turnover time assumes saturation. Osmosis
assumes an ideal dilute solute.
-/

@[expose] public section

namespace Chemlib.Biochemistry.DimensionalBiochemistry

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (V : Quantity ElectricPotential) (T : Quantity (base .temperature)) (pH : ℝ)

/-- Proton-motive voltage. -/
def protonMotiveForce (V : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (pH : ℝ) :
    Quantity ElectricPotential :=
  V - (Real.log 10 * pH) • Quantity.cast (by dim_eq) (gasConstant * T / faradayConstant)

/-- Positivity of proton-motive voltage in the stated regime. -/
theorem protonMotiveForce_pos (_hT : 0 < T.value)
    (h : (Real.log 10 * pH) * (gasConstant.value * T.value / faradayConstant.value) < V.value) :
    0 < (protonMotiveForce V T pH).value :=
  sub_pos.mpr h

/-- Coherent unit conversion for proton-motive voltage. -/
theorem protonMotiveForce_toUnits (u : UnitScale)
    (_hT : 0 < T.value) :
    toUnits u (protonMotiveForce V T pH) =
      toUnits u V - (Real.log 10 * pH) * (toUnits u gasConstant * toUnits u T /
        toUnits u faradayConstant) := by
  unfold protonMotiveForce
  rw [show ∀ x y : Quantity ElectricPotential, toUnits u (x - y) = toUnits u x - toUnits u y from
    fun x y => (sub_div x.value y.value _)]
  simp only [toUnits_cast, toUnits_mul, toUnits_div, toUnits_smul]

/-- SI reading of proton-motive voltage. -/
theorem protonMotiveForce_si (hT : 0 < T.value) :
    (protonMotiveForce V T pH).value =
      V.value - (Real.log 10 * pH) * (gasConstant.value * T.value / faradayConstant.value) := by
  simpa only [toUnits_si] using protonMotiveForce_toUnits V T pH siScale hT

end

section

variable (k : Quantity Frequency) (K : Quantity Concentration)

/-- Catalytic efficiency. -/
def catalyticEfficiency (k : Quantity Frequency) (K : Quantity Concentration) :
    Quantity (Frequency - Concentration) :=
  Quantity.cast (by dim_eq) (k / K)

/-- Positivity of catalytic efficiency in the stated regime. -/
theorem catalyticEfficiency_pos (hk : 0 < k.value) (hK : 0 < K.value) :
    0 < (catalyticEfficiency k K).value :=
  div_pos hk hK

/-- Coherent unit conversion for catalytic efficiency. -/
theorem catalyticEfficiency_toUnits (u : UnitScale)
    (_hk : 0 < k.value) (_hK : 0 < K.value) :
    toUnits u (catalyticEfficiency k K) =
      toUnits u k / toUnits u K := by
  simp only [catalyticEfficiency, toUnits_cast, toUnits_div]

/-- SI reading of catalytic efficiency. -/
theorem catalyticEfficiency_si (hk : 0 < k.value) (hK : 0 < K.value) :
    (catalyticEfficiency k K).value =
      k.value / K.value := by
  simpa only [toUnits_si] using catalyticEfficiency_toUnits k K siScale hk hK

end

section

variable (c : Quantity Concentration) (T : Quantity (base .temperature))

/-- Ideal dilute osmotic pressure. -/
def osmoticPressure (c : Quantity Concentration) (T : Quantity (base .temperature)) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) (c * gasConstant * T)

/-- Positivity of ideal dilute osmotic pressure in the stated regime. -/
theorem osmoticPressure_pos (hc : 0 < c.value) (hT : 0 < T.value) :
    0 < (osmoticPressure c T).value :=
  mul_pos (mul_pos hc gasConstant_pos) hT

/-- Coherent unit conversion for ideal dilute osmotic pressure. -/
theorem osmoticPressure_toUnits (u : UnitScale)
    (_hc : 0 < c.value) (_hT : 0 < T.value) :
    toUnits u (osmoticPressure c T) =
      toUnits u c * toUnits u gasConstant * toUnits u T := by
  simp only [osmoticPressure, toUnits_cast, toUnits_mul]

/-- SI reading of ideal dilute osmotic pressure. -/
theorem osmoticPressure_si (hc : 0 < c.value) (hT : 0 < T.value) :
    (osmoticPressure c T).value =
      c.value * gasConstant.value * T.value := by
  simpa only [toUnits_si] using osmoticPressure_toUnits c T siScale hc hT

end

section

variable (ΔH : Quantity MolarEnergy) (T : Quantity (base .temperature))
    (ΔS : Quantity MolarEntropy)

/-- Molar Gibbs energy of folding. -/
def foldingEnergy (ΔH : Quantity MolarEnergy) (T : Quantity (base .temperature))
    (ΔS : Quantity MolarEntropy) :
    Quantity MolarEnergy :=
  ΔH - Quantity.cast (by dim_eq) (T * ΔS)

/-- Positivity of molar Gibbs energy of folding in the stated regime. -/
theorem foldingEnergy_pos (_hT : 0 < T.value)
    (h : T.value * ΔS.value < ΔH.value) :
    0 < (foldingEnergy ΔH T ΔS).value :=
  sub_pos.mpr h

/-- Coherent unit conversion for molar Gibbs energy of folding. -/
theorem foldingEnergy_toUnits (u : UnitScale)
    (_hT : 0 < T.value) :
    toUnits u (foldingEnergy ΔH T ΔS) =
      toUnits u ΔH - toUnits u T * toUnits u ΔS := by
  unfold foldingEnergy
  rw [show ∀ x y : Quantity MolarEnergy, toUnits u (x - y) = toUnits u x - toUnits u y from
    fun x y => (sub_div x.value y.value _)]
  simp only [toUnits_cast, toUnits_mul]

/-- SI reading of molar Gibbs energy of folding. -/
theorem foldingEnergy_si (hT : 0 < T.value) :
    (foldingEnergy ΔH T ΔS).value =
      ΔH.value - T.value * ΔS.value := by
  simpa only [toUnits_si] using foldingEnergy_toUnits ΔH T ΔS siScale hT

end

section

variable (k : Quantity Frequency)

/-- Mean time per catalytic cycle. -/
def turnoverTime (k : Quantity Frequency) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (Quantity.one / k)

/-- Positivity of mean time per catalytic cycle in the stated regime. -/
theorem turnoverTime_pos (hk : 0 < k.value) :
    0 < (turnoverTime k).value :=
  div_pos one_pos hk

/-- Coherent unit conversion for mean time per catalytic cycle. -/
theorem turnoverTime_toUnits (u : UnitScale)
    (_hk : 0 < k.value) :
    toUnits u (turnoverTime k) =
      1 / toUnits u k := by
  have h : toUnits u Quantity.one = 1 := by
    change (1 : ℝ) / dimScale u 0 = 1
    rw [dimScale_zero, div_one]
  simp only [turnoverTime, toUnits_cast, toUnits_div, h]

/-- SI reading of mean time per catalytic cycle. -/
theorem turnoverTime_si (hk : 0 < k.value) :
    (turnoverTime k).value =
      1 / k.value := by
  simpa only [toUnits_si] using turnoverTime_toUnits k siScale hk

end

end

open Chemlib.Foundations.LinearTransportLaw

/-- Low-substrate limit of a single enzyme, with flux per enzyme molecule. -/
structure DiluteEnzyme where
  /-- Catalytic frequency. -/
  k : Quantity Frequency
  /-- Michaelis concentration. -/
  K : Quantity Concentration
  /-- Nonnegative turnover. -/
  hk : 0 ≤ k.value
  /-- Positive Michaelis scale. -/
  hK : 0 < K.value

/-- Scalar response in SI coordinates, with fixed material parameters. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw DiluteEnzyme where
  L m := (catalyticEfficiency m.k m.K).value
  J m x := m.k.value * x / m.K.value
  nonneg m := div_nonneg m.hk m.hK.le
  linear m x := by
    change _ = m.k.value / m.K.value * x
    rw [div_mul_eq_mul_div]

/-- The substrate-free limit has zero turnover. -/
@[chemlib_simp] theorem DiluteEnzyme.zero (m : DiluteEnzyme) : J m 0 = 0 := flux_zero m

/-- The low-substrate response coefficient is the measured catalytic efficiency. -/
@[chemlib_simp] theorem DiluteEnzyme.efficiency (m : DiluteEnzyme) :
    L m = (catalyticEfficiency m.k m.K).value := rfl

/-- Multiplying the per-enzyme response by enzyme concentration yields a reaction rate. -/
theorem DiluteEnzyme.rate (m : DiluteEnzyme) (s e : Quantity Concentration) :
    (Quantity.cast (by dim_eq) (catalyticEfficiency m.k m.K * s * e) :
      Quantity ReactionRate).value = J m s.value * e.value := by
  rw [linear]
  change _ = (catalyticEfficiency m.k m.K).value * s.value * e.value
  chemlib_units

end Chemlib.Biochemistry.DimensionalBiochemistry
