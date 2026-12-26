/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.Positivity

/-!
# Dimensional thermodynamics

## Physical scope

The pressure, reversible isothermal work coefficient and Mayer relation assume an ideal gas. The
Gibbs energy is signed even for positive enthalpy and entropy. Only its positivity result assumes
enthalpy exceeds the entropy term. The van ’t Hoff ratio uses a positive molar reaction enthalpy.
All input readings are positive.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.DimensionalThermodynamics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (n : Quantity (base .amount)) (T : Quantity (base .temperature)) (V : Quantity Volume)

/-- Ideal gas pressure. -/
def idealGasPressure (n : Quantity (base .amount)) (T : Quantity (base .temperature)) (V :
    Quantity Volume) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) (((n * gasConstant) * T) / V)

/-- Positivity of the ideal gas pressure. -/
theorem idealGasPressure_pos (hn : 0 < n.value) (hT : 0 < T.value) (hV : 0 < V.value) :
    0 < (idealGasPressure n T V).value :=
  div_pos (mul_pos (mul_pos hn gasConstant_pos) hT) hV

/-- Coherent unit conversion for the ideal gas pressure. -/
theorem idealGasPressure_toUnits (u : UnitScale)
    (_hn : 0 < n.value) (_hT : 0 < T.value) (_hV : 0 < V.value) :
    toUnits u (idealGasPressure n T V) =
      ((toUnits u n * toUnits u gasConstant) * toUnits u T) / toUnits u V := by
  simp only [idealGasPressure, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the ideal gas pressure. -/
theorem idealGasPressure_si (hn : 0 < n.value) (hT : 0 < T.value) (hV : 0 < V.value) :
    (idealGasPressure n T V).value =
      ((n.value * gasConstantOfUnits.R) * T.value) / V.value := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using idealGasPressure_toUnits n T V siScale hn hT hV

end

section

variable (n : Quantity (base .amount)) (T : Quantity (base .temperature))

/-- Isothermal work per unit log volume ratio. -/
def isothermalWorkScale (n : Quantity (base .amount)) (T : Quantity (base .temperature)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) ((n * gasConstant) * T)

/-- Positivity of the isothermal work per unit log volume ratio. -/
theorem isothermalWorkScale_pos (hn : 0 < n.value) (hT : 0 < T.value) :
    0 < (isothermalWorkScale n T).value :=
  mul_pos (mul_pos hn gasConstant_pos) hT

/-- Coherent unit conversion for the isothermal work per unit log volume ratio. -/
theorem isothermalWorkScale_toUnits (u : UnitScale)
    (_hn : 0 < n.value) (_hT : 0 < T.value) :
    toUnits u (isothermalWorkScale n T) =
      (toUnits u n * toUnits u gasConstant) * toUnits u T := by
  simp only [isothermalWorkScale, toUnits_cast, toUnits_mul]

/-- SI reading of the isothermal work per unit log volume ratio. -/
theorem isothermalWorkScale_si (hn : 0 < n.value) (hT : 0 < T.value) :
    (isothermalWorkScale n T).value =
      (n.value * gasConstantOfUnits.R) * T.value := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using isothermalWorkScale_toUnits n T siScale hn hT

end

section

variable (H : Quantity Energy) (T : Quantity (base .temperature)) (S : Quantity Entropy)

/-- Gibbs energy. -/
def gibbsEnergy (H : Quantity Energy) (T : Quantity (base .temperature)) (S : Quantity Entropy) :
    Quantity Energy :=
  H - Quantity.cast (by dim_eq) (T * S)

/-- Positivity of the Gibbs energy. -/
theorem gibbsEnergy_pos (_hH : 0 < H.value) (_hT : 0 < T.value) (_hS : 0 < S.value)
    (hbound : T.value * S.value < H.value) :
    0 < (gibbsEnergy H T S).value :=
  sub_pos.mpr hbound

/-- Coherent unit conversion for the Gibbs energy. -/
theorem gibbsEnergy_toUnits (u : UnitScale)
    (_hH : 0 < H.value) (_hT : 0 < T.value) (_hS : 0 < S.value) :
    toUnits u (gibbsEnergy H T S) =
      toUnits u H - (toUnits u T * toUnits u S) := by
  rw [gibbsEnergy, show ∀ x y : Quantity Energy, toUnits u (x - y) =
    toUnits u x - toUnits u y from fun x y => sub_div _ _ _, toUnits_cast, toUnits_mul]

/-- SI reading of the Gibbs energy. -/
theorem gibbsEnergy_si (hH : 0 < H.value) (hT : 0 < T.value) (hS : 0 < S.value) :
    (gibbsEnergy H T S).value =
      H.value - (T.value * S.value) := by
  simpa only [toUnits_si] using gibbsEnergy_toUnits H T S siScale hH hT hS

end

section

variable (Cv : Quantity MolarEntropy)

/-- Molar heat capacity difference with Cp modeled as Cv plus R. -/
def heatCapacityDifference (Cv : Quantity MolarEntropy) :
    Quantity MolarEntropy :=
  Cv + gasConstant - Cv

/-- Positivity of the molar heat capacity difference with Cp modeled as Cv plus R. -/
theorem heatCapacityDifference_pos (_hCv : 0 < Cv.value) :
    0 < (heatCapacityDifference Cv).value := by
  rw [heatCapacityDifference, add_sub_cancel_left]
  exact gasConstant_pos

/-- Coherent unit conversion for the molar heat capacity difference with Cp modeled as Cv plus R. -/
theorem heatCapacityDifference_toUnits (u : UnitScale)
    (_hCv : 0 < Cv.value) :
    toUnits u (heatCapacityDifference Cv) =
      toUnits u gasConstant := by
  rw [heatCapacityDifference, add_sub_cancel_left]

/-- SI reading of the molar heat capacity difference with Cp modeled as Cv plus R. -/
theorem heatCapacityDifference_si (hCv : 0 < Cv.value) :
    (heatCapacityDifference Cv).value =
      gasConstantOfUnits.R := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using heatCapacityDifference_toUnits Cv siScale hCv

end

section

variable (ΔH : Quantity MolarEnergy) (T : Quantity (base .temperature))

/-- Reduced reaction enthalpy. -/
def vanTHoffRatio (ΔH : Quantity MolarEnergy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (ΔH / (gasConstant * T))

/-- Positivity of the reduced reaction enthalpy. -/
theorem vanTHoffRatio_pos (hΔH : 0 < ΔH.value) (hT : 0 < T.value) :
    0 < (vanTHoffRatio ΔH T).value :=
  div_pos hΔH (mul_pos gasConstant_pos hT)

/-- Coherent unit conversion for the reduced reaction enthalpy. -/
theorem vanTHoffRatio_toUnits (u : UnitScale)
    (_hΔH : 0 < ΔH.value) (_hT : 0 < T.value) :
    toUnits u (vanTHoffRatio ΔH T) =
      toUnits u ΔH / (toUnits u gasConstant * toUnits u T) := by
  simp only [vanTHoffRatio, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the reduced reaction enthalpy. -/
theorem vanTHoffRatio_si (hΔH : 0 < ΔH.value) (hT : 0 < T.value) :
    (vanTHoffRatio ΔH T).value =
      ΔH.value / (gasConstantOfUnits.R * T.value) := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using vanTHoffRatio_toUnits ΔH T siScale hΔH hT

end

end

end Chemlib.Thermodynamics.DimensionalThermodynamics

namespace Chemlib.Thermodynamics.DimensionalThermodynamics

open Chemlib.Foundations Units ThermodynamicPhase

/-- Scaling molar observables by amount commutes with forming Gibbs energy. -/
theorem phase_gibbs {M S : Type*} [Fintype S] [ChemicalMixture M S] [ThermodynamicPhase M S]
    (m : M) (n : Quantity (base .amount)) :
    (gibbsEnergy ⟨n.value * molarEnthalpy m⟩ ⟨(temperature m).T⟩
      ⟨n.value * molarEntropy m⟩).value = n.value * molarGibbs m := by
  rw [gibbs_eq]
  change n.value * molarEnthalpy m - (temperature m).T * (n.value * molarEntropy m) = _
  ring

open Chemlib.Meta.MaxwellTactics

variable (U : Quantity Energy) (T : Quantity (base .temperature)) (S : Quantity Entropy)
    (p : Quantity Pressure) (V : Quantity Volume)

/-- Evaluating Gibbs energy from U and PV commutes with the entropy transform. -/
theorem gibbs_from_work :
    (gibbsEnergy ⟨U.value + p.value * V.value⟩ T S).value =
      U.value - T.value * S.value + p.value * V.value := by
  change U.value + p.value * V.value - T.value * S.value = _
  chemlib_maxwell

/-- Reversing the entropy transform recovers the dimensioned enthalpy reading. -/
theorem recover_enthalpy :
    (gibbsEnergy U T S).value + T.value * S.value = U.value := by
  change U.value - T.value * S.value + T.value * S.value = _
  chemlib_maxwell

end Chemlib.Thermodynamics.DimensionalThermodynamics
