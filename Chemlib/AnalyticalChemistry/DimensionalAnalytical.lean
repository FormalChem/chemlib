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
public import Mathlib.Tactic.Positivity

/-!
# Dimensional laws for analytical measurements

## Physical scope

Decadic absorbance assumes monochromatic light and a homogeneous dilute sample.
Retention time uses the mean migration speed of the analyte band. Plate height uses an
effective plate count. Charge integrates a constant current magnitude. The indicator
voltage is the one-electron Nernst coefficient for a natural logarithm at equilibrium.
All inputs are positive magnitudes.
-/

@[expose] public section

namespace Chemlib.AnalyticalChemistry.DimensionalAnalytical

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

section

variable (ε : Quantity (Area - base .amount))
    (b : Quantity (base .length)) (c : Quantity Concentration)

/-- Beer–Lambert absorbance. -/
def molarAbsorbance (ε : Quantity (Area - base .amount))
    (b : Quantity (base .length)) (c : Quantity Concentration) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (ε * b * c)

/-- Strict positivity of the Beer–Lambert absorbance. -/
theorem molarAbsorbance_pos (hε : 0 < ε.value) (hb : 0 < b.value) (hc : 0 < c.value) :
    0 < (molarAbsorbance ε b c).value := by
  change 0 < ε.value * b.value * c.value
  positivity

/-- Coherent unit conversion for the Beer–Lambert absorbance. -/
theorem molarAbsorbance_toUnits (u : UnitScale)
    (_hε : 0 < ε.value) (_hb : 0 < b.value) (_hc : 0 < c.value) :
    toUnits u (molarAbsorbance ε b c) =
      toUnits u ε * toUnits u b * toUnits u c := by
  simp only [molarAbsorbance, toUnits_cast, toUnits_mul]

/-- SI reading of the Beer–Lambert absorbance. -/
theorem molarAbsorbance_si (hε : 0 < ε.value) (hb : 0 < b.value) (hc : 0 < c.value) :
    (molarAbsorbance ε b c).value =
      ε.value * b.value * c.value := by
  simpa only [toUnits_si] using molarAbsorbance_toUnits ε b c siScale hε hb hc

end

section

variable (L : Quantity (base .length)) (v : Quantity Velocity)

/-- Chromatographic retention time. -/
def retentionTime (L : Quantity (base .length)) (v : Quantity Velocity) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (L / v)

/-- Strict positivity of the chromatographic retention time. -/
theorem retentionTime_pos (hL : 0 < L.value) (hv : 0 < v.value) :
    0 < (retentionTime L v).value := by
  change 0 < L.value / v.value
  positivity

/-- Coherent unit conversion for the chromatographic retention time. -/
theorem retentionTime_toUnits (u : UnitScale)
    (_hL : 0 < L.value) (_hv : 0 < v.value) :
    toUnits u (retentionTime L v) =
      toUnits u L / toUnits u v := by
  simp only [retentionTime, toUnits_cast, toUnits_div]

/-- SI reading of the chromatographic retention time. -/
theorem retentionTime_si (hL : 0 < L.value) (hv : 0 < v.value) :
    (retentionTime L v).value =
      L.value / v.value := by
  simpa only [toUnits_si] using retentionTime_toUnits L v siScale hL hv

end

section

variable (L : Quantity (base .length)) (N : Quantity Dimensionless)

/-- Height equivalent to a theoretical plate. -/
def plateHeight (L : Quantity (base .length)) (N : Quantity Dimensionless) :
    Quantity (base .length) :=
  Quantity.cast (by dim_eq) (L / N)

/-- Strict positivity of the height equivalent to a theoretical plate. -/
theorem plateHeight_pos (hL : 0 < L.value) (hN : 0 < N.value) :
    0 < (plateHeight L N).value := by
  change 0 < L.value / N.value
  positivity

/-- Coherent unit conversion for the height equivalent to a theoretical plate. -/
theorem plateHeight_toUnits (u : UnitScale)
    (_hL : 0 < L.value) (_hN : 0 < N.value) :
    toUnits u (plateHeight L N) =
      toUnits u L / toUnits u N := by
  simp only [plateHeight, toUnits_cast, toUnits_div]

/-- SI reading of the height equivalent to a theoretical plate. -/
theorem plateHeight_si (hL : 0 < L.value) (hN : 0 < N.value) :
    (plateHeight L N).value =
      L.value / N.value := by
  simpa only [toUnits_si] using plateHeight_toUnits L N siScale hL hN

end

section

variable (I : Quantity (base .current)) (t : Quantity (base .time))

/-- Coulometric charge. -/
def coulometricCharge (I : Quantity (base .current)) (t : Quantity (base .time)) :
    Quantity Charge :=
  Quantity.cast (by dim_eq) (I * t)

/-- Strict positivity of the coulometric charge. -/
theorem coulometricCharge_pos (hI : 0 < I.value) (ht : 0 < t.value) :
    0 < (coulometricCharge I t).value := by
  change 0 < I.value * t.value
  positivity

/-- Coherent unit conversion for the coulometric charge. -/
theorem coulometricCharge_toUnits (u : UnitScale)
    (_hI : 0 < I.value) (_ht : 0 < t.value) :
    toUnits u (coulometricCharge I t) =
      toUnits u I * toUnits u t := by
  simp only [coulometricCharge, toUnits_cast, toUnits_mul]

/-- SI reading of the coulometric charge. -/
theorem coulometricCharge_si (hI : 0 < I.value) (ht : 0 < t.value) :
    (coulometricCharge I t).value =
      I.value * t.value := by
  simpa only [toUnits_si] using coulometricCharge_toUnits I t siScale hI ht

end

section

variable (T : Quantity (base .temperature))

/-- Indicator thermal voltage. -/
def indicatorThermalVoltage (T : Quantity (base .temperature)) :
    Quantity ElectricPotential :=
  Quantity.cast (by dim_eq) (gasConstant * T / faradayConstant)

/-- Strict positivity of the indicator thermal voltage. -/
theorem indicatorThermalVoltage_pos (hT : 0 < T.value) :
    0 < (indicatorThermalVoltage T).value := by
  let state : ThermalState := thermalStateOfQuantity T hT
  have hR : 0 < gasConstant.value := state.R_pos
  have hF := faradayConstant_pos
  change 0 < gasConstant.value * T.value / faradayConstant.value
  positivity

/-- Coherent unit conversion for the indicator thermal voltage. -/
theorem indicatorThermalVoltage_toUnits (u : UnitScale)
    (_hT : 0 < T.value) :
    toUnits u (indicatorThermalVoltage T) =
      toUnits u gasConstant * toUnits u T / toUnits u faradayConstant := by
  simp only [indicatorThermalVoltage, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the indicator thermal voltage. -/
theorem indicatorThermalVoltage_si (hT : 0 < T.value) :
    (indicatorThermalVoltage T).value =
      gasConstantOfUnits.R * T.value / faradayConstantOfUnits.F := by
  rw [gasConstantOfUnits_R, faradayConstantOfUnits_F]
  simpa only [toUnits_si] using indicatorThermalVoltage_toUnits T siScale hT

end

end

open Chemlib.Foundations.LinearTransportLaw

/-- Coulometric cell in its ohmic regime. -/
structure OhmicCell where
  /-- Conductance at fixed composition. -/
  G : Quantity (base .current - ElectricPotential)
  /-- Nonnegative conductance. -/
  hG : 0 ≤ G.value

/-- Scalar response in SI coordinates, with fixed material parameters. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw OhmicCell where
  L m := m.G.value
  J m x := (m.G * (⟨x⟩ : Quantity ElectricPotential)).value
  nonneg m := m.hG
  linear _ _ := rfl

/-- Zero voltage transfers no net charge over a finite interval. -/
@[chemlib_simp] theorem OhmicCell.zero (m : OhmicCell) (t : Quantity (base .time)) :
    coulometricCharge ⟨J m 0⟩ t = 0 := by
  rw [flux_zero]
  unfold coulometricCharge
  chemlib_units

/-- Reversing voltage over a fixed interval reverses the transferred charge. -/
@[chemlib_simp] theorem OhmicCell.reverse (m : OhmicCell) (v : ℝ) (t : Quantity (base .time)) :
    coulometricCharge ⟨J m (-v)⟩ t = -coulometricCharge ⟨J m v⟩ t := by
  rw [flux_neg]
  unfold coulometricCharge
  chemlib_units

/-- Integrated charge under a constant applied voltage. -/
theorem OhmicCell.charge (m : OhmicCell) (v : Quantity ElectricPotential)
    (t : Quantity (base .time)) :
    (coulometricCharge (Quantity.cast (by dim_eq) (m.G * v)) t).value =
      J m v.value * t.value := by
  change _ = (m.G * v).value * t.value
  unfold coulometricCharge
  chemlib_units

end Chemlib.AnalyticalChemistry.DimensionalAnalytical
