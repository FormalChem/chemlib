/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.Electrochemistry.DimensionalElectrochemistry

/-!
# Nernst potentials in coherent units

## Physical scope

The reaction quotient is positive and dimensionless. A concentration ratio represents
an activity ratio only when the chosen chemical model justifies that substitution.
The electron count is a positive scalar and the potential uses the reduction convention.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.NernstQuantityBridge

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge

noncomputable section

/-- Quantities and positivity assumptions for a single Nernst potential. -/
structure NernstState where
  /-- Absolute temperature. -/
  T : Quantity (base .temperature)
  /-- Standard potential. -/
  E0 : Quantity ElectricPotential
  /-- Dimensionless reaction quotient. -/
  Q : Quantity Dimensionless
  /-- Molar gas constant. -/
  R : Quantity MolarEntropy
  /-- Faraday constant. -/
  F : Quantity MolarCharge
  /-- Number of electrons transferred. -/
  n : ℝ
  /-- Absolute temperature is positive. -/
  T_pos : 0 < T.value
  /-- The reaction quotient lies in the physical domain of the logarithm. -/
  Q_pos : 0 < Q.value
  /-- The gas constant is positive. -/
  R_pos : 0 < R.value
  /-- The Faraday constant is positive. -/
  F_pos : 0 < F.value
  /-- Electron transfer has positive magnitude. -/
  n_pos : 0 < n

namespace NernstState

/-- Form a quotient from two positive activities or concentrations using SI constants. -/
def ofRatio {d : Dimension} (T : Quantity (base .temperature)) (E0 : Quantity ElectricPotential)
    (n : ℝ) (x y : Quantity d) (hT : 0 < T.value) (hn : 0 < n)
    (hx : 0 < x.value) (hy : 0 < y.value) : NernstState :=
  ⟨T, E0, sameDimRatio x y, gasConstant, faradayConstant, n, hT, div_pos hx hy,
    gasConstant_pos, faradayConstant_pos, hn⟩

/-- Changing the common unit leaves the logarithmic activity term unchanged. -/
theorem log_ratio_in_units (u : UnitScale) {d : Dimension} (x y : Quantity d)
    (_hx : 0 < x.value) (_hy : 0 < y.value) :
    (sameDimRatio x y).log.value = Real.log (toUnits u x / toUnits u y) :=
  congrArg Real.log (sameDimRatio_in_units u x y)

variable (s : NernstState)

/-- Supply the numerical hypotheses for the existing Nernst laws. -/
def toModel : NernstEquation.NernstEquationData :=
  ⟨⟨⟨s.T.value, s.T_pos⟩, ⟨s.R.value, s.R_pos⟩⟩, ⟨s.F.value, s.F_pos⟩,
    s.E0.value, s.n, s.n_pos, s.Q.value, s.Q_pos⟩

/-- Potential per unit change in the natural logarithm, expressed as a magnitude. -/
def slopeQ : Quantity ElectricPotential :=
  Quantity.cast molarEnergy_sub_molarCharge
    (Quantity.cast molarEntropy_add_temperature (s.R * s.T) / (s.n • s.F))

/-- With the standard constants the slope agrees with dimensional electrochemistry. -/
theorem slopeQ_standard (hR : s.R = gasConstant) (hF : s.F = faradayConstant) :
    s.slopeQ = DimensionalElectrochemistry.nernstSlope s.T s.n := by
  rw [slopeQ, hR, hF]
  rfl

/-- Standard potential minus the Nernst correction. -/
def nernstPotentialQ : Quantity ElectricPotential :=
  s.E0 - s.Q.log.value • s.slopeQ

/-- The SI coordinate agrees with the scalar Nernst equation. -/
@[chemlib_simp] theorem nernstPotentialQ_value :
    s.nernstPotentialQ.value =
      NernstEquation.nernst s.E0.value s.R.value s.T.value s.n s.F.value s.Q.value := by
  rw [nernstPotentialQ, Quantity.sub_value, Quantity.smul_value, mul_comm]
  rfl

/-- Evaluating the Nernst equation on coherent readings gives the potential in those units. -/
theorem nernstPotentialQ_reading (u : UnitScale) :
    toUnits u s.nernstPotentialQ =
      NernstEquation.nernst (toUnits u s.E0) (toUnits u s.R) (toUnits u s.T)
        s.n (toUnits u s.F) (toUnits u s.Q) := by
  rw [nernstPotentialQ, toUnits_sub, toUnits_smul, slopeQ, toUnits_cast, toUnits_div,
    toUnits_cast, toUnits_mul, toUnits_smul, toUnits_dimensionless, mul_comm s.Q.log.value]
  rfl

end NernstState

end

end Chemlib.Electrochemistry.NernstQuantityBridge
