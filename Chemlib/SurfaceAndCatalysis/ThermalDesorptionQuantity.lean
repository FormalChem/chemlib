/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.CRNTactics

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.SurfaceAndCatalysis.ThermalDesorption
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Kinetics.ActivatedRateClass

/-! # Temperature ramps and desorption peaks in coherent units -/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity

open Chemlib.SurfaceAndCatalysis.ThermalDesorption

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

open Chemlib.Foundations.QuantityBridge Chemlib.Kinetics.ActivatedRateClass

/-- Temperature change per unit time along a linear ramp. -/
abbrev HeatingRate := base .temperature - base .time

/-- Absolute temperature at elapsed time t. -/
def ramp (T₀ : Quantity (base .temperature)) (β : Quantity HeatingRate)
    (t : Quantity (base .time)) : Quantity (base .temperature) :=
  T₀ + Quantity.cast (by unfold HeatingRate; dim_eq) (β * t)

/-- SI coordinates of a linear ramp. -/
@[chemlib_simp] theorem ramp_value (T₀ : Quantity (base .temperature)) (β : Quantity HeatingRate)
    (t : Quantity (base .time)) : (ramp T₀ β t).value = T₀.value + β.value * t.value := by
  unfold ramp
  chemlib_simp_all

/-- The heating rate and elapsed time convert together. -/
@[chemlib_simp] theorem toUnits_ramp (u : UnitScale) (T₀ : Quantity (base .temperature))
    (β : Quantity HeatingRate) (t : Quantity (base .time)) :
    toUnits u (ramp T₀ β t) = toUnits u T₀ + toUnits u β * toUnits u t := by
  unfold ramp
  chemlib_units

/-- First-order Polanyi–Wigner desorption frequency at instantaneous coverage θ. -/
def polanyiWigner (ν : Quantity Frequency) (E : Quantity MolarEnergy)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) (θ : ℝ) :
    Quantity Frequency :=
  (Real.exp (-(E.value / (R.value * T.value))) * θ) • ν

/-- The rate agrees with the activated process having this barrier and attempt frequency. -/
theorem polanyiWigner_rate (ν : Quantity Frequency) (E : Quantity MolarEnergy)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) (θ : ℝ) (hν : 0 < ν.value) :
    (polanyiWigner ν E R T θ).value =
      ActivatedRateLaw.rate (⟨ν.value, E.value, hν⟩ : ArrheniusProcess)
        (R.value * T.value) * θ := by
  rw [rate_eq_arrhenius, polanyiWigner, Quantity.smul_value]
  unfold Chemlib.Kinetics.ArrheniusLaw.arrhenius
  chemlib_thermo

/-- The reduced activation energy is independent of energy and temperature units. -/
theorem reducedBarrier_in_units (u : UnitScale) (E : Quantity MolarEnergy)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) :
    toUnits u E / (toUnits u R * toUnits u T) = E.value / (R.value * T.value) := by
  rw [← toUnits_mul, ← toUnits_cast u (show MolarEntropy + base .temperature = MolarEnergy by
    dim_eq), dimensionless_ratio_unit_invariant]
  rfl

/-- Evaluation in the chosen frequency units gives the converted desorption rate. -/
@[chemlib_simp] theorem toUnits_polanyiWigner (u : UnitScale) (ν : Quantity Frequency)
    (E : Quantity MolarEnergy) (R : Quantity MolarEntropy) (T : Quantity (base .temperature))
    (θ : ℝ) : toUnits u (polanyiWigner ν E R T θ) =
      Chemlib.Kinetics.ArrheniusLaw.arrhenius (toUnits u ν) (toUnits u E)
        (toUnits u R) (toUnits u T) * θ := by
  unfold polanyiWigner Chemlib.Kinetics.ArrheniusLaw.arrhenius
  rw [toUnits_smul, reducedBarrier_in_units]
  ring

/-- Redhead estimate with empirical logarithmic correction 3.64. At a peak the 2% bound
in `redhead_relative_error` applies for `E / (R * T) ∈ [25, 40]`. -/
def redheadEnergy (ν : Quantity Frequency) (β : Quantity HeatingRate)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) : Quantity MolarEnergy :=
  (Real.log (ν.value * T.value / β.value) - 3.64) • Quantity.cast (by dim_eq) (R * T)

/-- The Redhead logarithm uses a dimensionless ratio of heating rates. -/
theorem toUnits_redheadEnergy (u : UnitScale) (ν : Quantity Frequency) (β : Quantity HeatingRate)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) :
    toUnits u (redheadEnergy ν β R T) = toUnits u R * toUnits u T *
      (Real.log (toUnits u ν * toUnits u T / toUnits u β) - 3.64) := by
  have h : Frequency + base .temperature = HeatingRate := by unfold HeatingRate; dim_eq
  rw [← toUnits_mul u ν T, ← toUnits_cast u h, dimensionless_ratio_unit_invariant,
    redheadEnergy, toUnits_smul, toUnits_cast, toUnits_mul, Quantity.cast_value,
    Quantity.mul_value, mul_comm]

/-- At a peak with `E / (R * T) ∈ [25, 40]`, the Redhead estimate using the empirical
constant 3.64 has relative error at most 2%. -/
theorem redhead_relative_error (ν : Quantity Frequency) (β : Quantity HeatingRate)
    (E : Quantity MolarEnergy) (R : Quantity MolarEntropy) (T : Quantity (base .temperature))
    (hE : 0 < E.value) (hR : 0 < R.value) (hT : 0 < T.value)
    (hp : IsPeak E.value ν.value β.value R.value T.value)
    (hw : E.value / (R.value * T.value) ∈ Set.Icc (25 : ℝ) 40) :
    |(redheadEnergy ν β R T).value - E.value| / E.value ≤ 0.02 := by
  rw [redheadEnergy, Quantity.smul_value, Quantity.cast_value, Quantity.mul_value, mul_comm]
  exact redhead_error_bound hE hR hT hp hw.1 hw.2

/-- Positive physical inputs determine a unique positive peak temperature. -/
theorem peakTemperature_unique (E : Quantity MolarEnergy) (ν : Quantity Frequency)
    (β : Quantity HeatingRate) (R : Quantity MolarEntropy) (hE : 0 < E.value)
    (hν : 0 < ν.value) (hβ : 0 < β.value) (hR : 0 < R.value) :
    ∃! T : Quantity (base .temperature), 0 < T.value ∧
      IsPeak E.value ν.value β.value R.value T.value := by
  obtain ⟨t, ht, h⟩ := peak_exists_unique hE hν hβ hR
  refine ⟨⟨t⟩, ht, fun q hq => ?_⟩
  exact Quantity.ext (h q.value hq)

/-- A nonnegative elapsed time preserves positivity during heating. -/
theorem ramp_pos (T₀ : Quantity (base .temperature)) (β : Quantity HeatingRate)
    (t : Quantity (base .time)) (h₀ : 0 < T₀.value) (hβ : 0 < β.value) (ht : 0 ≤ t.value) :
    0 < (ramp T₀ β t).value := by
  rw [ramp_value]
  chemlib_pos

end

end Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity

namespace Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity

/-- Desorption and readsorption of a dissociatively bound diatomic molecule. -/
def desorptionMatrix : Matrix (Fin 3) (Fin 2) ℚ :=
  !![-2, 2;
     2, -2;
     1, -1]

/-- A strictly positive conserved weighting of the desorption coordinates. -/
theorem desorption_conserved_weights :
    ∃ w : Fin 3 → ℚ, (∀ i, 0 < w i) ∧ ∀ j : Fin 2,
      ∑ i, w i * desorptionMatrix i j = 0 := by
  chemlib_crn

/-- A steady flux that uses every desorption channel. -/
theorem desorption_steady_flux :
    ∃ v : Fin 2 → ℚ, (∀ j, 0 < v j) ∧ ∀ i : Fin 3,
      ∑ j, desorptionMatrix i j * v j = 0 := by
  chemlib_crn

end Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity

namespace Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity

open Chemlib.Foundations.Units Chemlib.Kinetics.ActivatedRateClass

/-- Strictly positive loading gives a positive desorption frequency. -/
theorem polanyiWigner_pos (ν : Quantity Frequency) (E : Quantity MolarEnergy)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) (θ : ℝ)
    (hν : 0 < ν.value) (hR : 0 < R.value) (hT : 0 < T.value) (hθ : 0 < θ) :
    0 < (polanyiWigner ν E R T θ).value := by
  rw [polanyiWigner_rate ν E R T θ hν]
  exact mul_pos (rate_pos _ (mul_pos hR hT)) hθ

end Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity
