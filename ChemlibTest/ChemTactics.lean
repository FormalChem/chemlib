/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTactics

/-!
# Chemistry tactic regression tests

Check coordinate rewrites, local sign witnesses, dimensional identities, unit conversions
and the distinction between readings and arbitrary scalar equalities.
-/

public section

namespace ChemlibTest.ChemTactics

open Chemlib.Foundations.Premises Chemlib.Foundations.UnitSystems Chemlib.Foundations.Units

theorem temperatureRewrite (t : PositiveTemperature) (P : ℝ → Prop)
    (h : P (temperatureQuantity t).value) : P (t.T) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.temperatureQuantity_value] at direct
  guard_hyp direct :ₛ P (t.T)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (t.T)
  exact h

theorem gasConstantRewrite (r : GasConstant) (P : ℝ → Prop)
    (h : P (gasConstantQuantity r).value) : P (r.R) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.gasConstantQuantity_value] at direct
  guard_hyp direct :ₛ P (r.R)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (r.R)
  exact h

theorem boltzmannRewrite (k : BoltzmannConstant) (P : ℝ → Prop)
    (h : P (boltzmannQuantity k).value) : P (k.kB) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.boltzmannQuantity_value] at direct
  guard_hyp direct :ₛ P (k.kB)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (k.kB)
  exact h

theorem faradayRewrite (f : FaradayConstant) (P : ℝ → Prop)
    (h : P (faradayQuantity f).value) : P (f.F) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.faradayQuantity_value] at direct
  guard_hyp direct :ₛ P (f.F)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (f.F)
  exact h

theorem planckRewrite (p : PlanckConstant) (P : ℝ → Prop)
    (h : P (planckQuantity p).value) : P (p.h) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.planckQuantity_value] at direct
  guard_hyp direct :ₛ P (p.h)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (p.h)
  exact h

theorem molarThermalEnergyRewrite (s : ThermalState) (P : ℝ → Prop)
    (h : P (molarThermalEnergyQuantity s).value) : P (s.R * s.T) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.molarThermalEnergyQuantity_value] at direct
  guard_hyp direct :ₛ P (s.R * s.T)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (s.R * s.T)
  exact h

theorem molecularThermalEnergyRewrite (k : BoltzmannConstant) (t : PositiveTemperature)
    (P : ℝ → Prop) (h : P (molecularThermalEnergyQuantity k t).value) : P (k.kB * t.T) := by
  have direct := h
  simp only [Chemlib.Foundations.UnitSystems.molecularThermalEnergyQuantity_value] at direct
  guard_hyp direct :ₛ P (k.kB * t.T)
  simp only [chemlib_simp] at h
  guard_hyp h :ₛ P (k.kB * t.T)
  exact h

theorem localProduct (s : ThermalState) : 0 < s.R * s.T := by
  chemlib_pos

theorem positiveRatio (s : ThermalState) (k : BoltzmannConstant) (t : PositiveTemperature) :
    0 < (s.R * s.T + k.kB * t.T) / s.T := by
  chemlib_pos

theorem sumNonnegative (s : ThermalState) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ s.R * x + s.T := by
  chemlib_pos

theorem coordinateNonzero (s : ThermalState) : (molarThermalEnergyQuantity s).value ≠ 0 := by
  chemlib_pos

theorem explicitNegation (k : BoltzmannConstant) (t : PositiveTemperature) :
    ¬ ((molecularThermalEnergyQuantity k t).value = 0) := by
  chemlib_pos

theorem difference (s : ThermalState) (x y : ℝ) (h : x < y) : 0 < (y - x) * s.R := by
  have _hdiff : 0 < y - x := sub_pos.mpr h
  chemlib_pos

theorem appliedStateR (states : ℕ → ThermalState) : 0 < (states 0).R := by
  let s := states 0
  change 0 < s.R
  chemlib_pos

theorem appliedStateT (states : ℕ → ThermalState) : 0 < (states 0).T := by
  let s := states 0
  change 0 < s.T
  chemlib_pos

theorem appliedProduct (states : ℕ → ThermalState) : 0 < (states 0).R * (states 0).T := by
  let s := states 0
  change 0 < s.R * s.T
  chemlib_pos

theorem appliedCoordinate (states : ℕ → ThermalState) :
    0 < (molarThermalEnergyQuantity (states 0)).value := by
  let s := states 0
  change 0 < (molarThermalEnergyQuantity s).value
  chemlib_pos

theorem letState (states : ℕ → ThermalState) : 0 < (states 0).R * (states 0).T := by
  let s := states 0
  change 0 < s.R * s.T
  chemlib_pos

theorem letProduct (s : ThermalState) : 0 < (molarThermalEnergyQuantity s).value := by
  let energy := s.R * s.T
  change 0 < energy
  chemlib_pos

theorem nestedWitness (s : ThermalState) : ∃ x : ℝ, 0 < x ∧ x ≠ 0 := by
  refine ⟨s.R * s.T, ?_, ?_⟩
  · chemlib_pos
  · chemlib_pos

theorem multiplyStrict (s : ThermalState) (x y : ℝ) (h : x < y) : s.T * x < s.T * y := by
  gcongr
  chemlib_pos

theorem baseScale (u : UnitScale) (b : BaseDimension) : 0 < u.scale b := by
  positivity

theorem reducedBaseScale (u : UnitScale) (b : BaseDimension) : 0 < dimScale u (base b) := by
  rw [dimScale_base]
  positivity

theorem generalScale (u : UnitScale) (d : Dimension) : 0 < dimScale u d := by
  chemlib_pos

theorem scaleProduct (u v : UnitScale) (b : BaseDimension) : 0 < u.scale b / v.scale b := by
  positivity

theorem unitBoundary : 0 < (1 : ℝ) := by
  chemlib_pos

theorem zeroBoundary : 0 ≤ (0 : ℝ) := by
  chemlib_pos

theorem emptyProduct (f : ℕ → ℝ) : 0 < (∅ : Finset ℕ).prod f := by
  simp only [Finset.prod_empty]
  chemlib_pos

theorem pressureVolume : Pressure + Volume = Energy := by
  chemlib_units

theorem pressureMolarVolume : Pressure + MolarVolume = MolarEnergy := by
  chemlib_units

theorem subtractPressure : MolarEnergy - Pressure = MolarVolume := by
  chemlib_units

theorem cancelDimension (d e : Dimension) : d + e - e = d := by
  chemlib_units

theorem castRoundTrip (d e : Dimension) (q : Quantity d) (h : d = e) :
    Quantity.cast h.symm (Quantity.cast h q) = q := by
  chemlib_units

theorem castEnergy (q : Quantity (Pressure + MolarVolume)) :
    Quantity.cast (show Pressure + MolarVolume = MolarEnergy by chemlib_units) q =
      (⟨q.value⟩ : Quantity MolarEnergy) := by
  chemlib_units

-- Each equality contains just one occurrence of one of the four reading or scale constants.
theorem valueOnly (d : Dimension) (q : Quantity d) : q.value * 0 = 0 := by
  chemlib_units

theorem toUnitsOnly (u : UnitScale) (d : Dimension) (q : Quantity d) : 0 = 0 * toUnits u q := by
  chemlib_units

theorem baseScaleOnly (u : UnitScale) (b : BaseDimension) : u.scale b ^ 0 = 1 := by
  chemlib_units

theorem dimScaleOnly (u : UnitScale) (d : Dimension) : 1 = dimScale u d ^ 0 := by
  chemlib_units

theorem readingRoundTrip (u : UnitScale) (d : Dimension) (x : ℝ) :
    toUnits u (ofUnits u d x) = x := by
  chemlib_units

theorem quantityRoundTrip (u : UnitScale) (d : Dimension) (q : Quantity d) :
    ofUnits u d (toUnits u q) = q := by
  chemlib_units

theorem reorderedReading (u : UnitScale) (b : BaseDimension) (x y : ℝ) :
    (ofUnits u (base b) (x * y)).value = y * (u.scale b * x) := by
  chemlib_units

theorem baseReading (u : UnitScale) (b : BaseDimension) (q : Quantity (base b)) :
    toUnits u q * u.scale b = q.value := by
  chemlib_units

theorem acrossScales (u v : UnitScale) (d : Dimension) (x : ℝ) :
    toUnits v (ofUnits u d x) * dimScale v d = x * dimScale u d := by
  chemlib_units

theorem cancelPositive (x y : ℝ) (hy : 0 < y) : x / y * y = x := by
  fail_if_success chemlib_units
  chemlib_simp_all

theorem cancelNonzero (x y : ℝ) (hy : y ≠ 0) : x / y * y = x := by
  fail_if_success chemlib_units
  chemlib_simp_all

theorem cancelPositiveReading (q : Quantity Energy) (y : ℝ) (hy : 0 < y) :
    q.value / y * y = q.value := by
  chemlib_units

theorem cancelReading (u : UnitScale) (d : Dimension) (q : Quantity d) (y : ℝ) (hy : y ≠ 0) :
    toUnits u q / y * y = toUnits u q := by
  chemlib_units

theorem cancelCoordinate (s : ThermalState) (d : Dimension) (q : Quantity d) :
    (⟨q.value / (molarThermalEnergyQuantity s).value *
      (molarThermalEnergyQuantity s).value⟩ : Quantity d) = q := by
  rw [Quantity.ext_iff]
  change q.value / (molarThermalEnergyQuantity s).value *
    (molarThermalEnergyQuantity s).value = q.value
  have _hn : (molarThermalEnergyQuantity s).value ≠ 0 := by chemlib_pos
  chemlib_units

theorem simplifyRatio (s : ThermalState) :
    (molarThermalEnergyQuantity s).value / (s.R * s.T) = 1 := by
  chemlib_simp_all

theorem simplifySign (k : BoltzmannConstant) (t : PositiveTemperature) :
    0 < (molecularThermalEnergyQuantity k t).value + 0 := by
  chemlib_simp_all

theorem simplifyNonnegative (t : PositiveTemperature) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (temperatureQuantity t).value * (x + 0) := by
  chemlib_simp_all

theorem simplifyNonzero (r : GasConstant) : (gasConstantQuantity r).value * 1 ≠ 0 := by
  chemlib_simp_all

theorem simplifyAlgebra (s : ThermalState) :
    (molarThermalEnergyQuantity s).value + s.T * s.R = 2 * (s.R * s.T) := by
  chemlib_simp_all

theorem simplifyScale (u : UnitScale) (b : BaseDimension) :
    dimScale u (base b) / u.scale b = 1 := by
  chemlib_simp_all

theorem sufficesReading (u : UnitScale) (s : ThermalState) :
    0 < toUnits u (molarThermalEnergyQuantity s) := by
  suffices h : 0 < (molarThermalEnergyQuantity s).value / dimScale u MolarEnergy by
    have hr : toUnits u (molarThermalEnergyQuantity s) =
        (molarThermalEnergyQuantity s).value / dimScale u MolarEnergy := by
      generalize molarThermalEnergyQuantity s = q
      chemlib_units
    rw [hr]
    exact h
  simp only [chemlib_simp]
  chemlib_pos

theorem appliedViaLocalRule (states : ℕ → ThermalState) :
    0 < (states 0).R * (states 0).T := by
  let s := states 0
  change 0 < s.R * s.T
  chemlib_pos

theorem ratioPositive (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  chemlib_pos

theorem ratioNonzero (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : x / y ≠ 0 := by
  chemlib_pos

theorem scaleWithWitness (u : UnitScale) (b : BaseDimension) (x : ℝ) (hx : 0 < x) :
    0 < u.scale b * x := by
  positivity

theorem positiveCoordinate (q : Quantity MolarEnergy) (h : 0 < q.value) :
    q.value / q.value = 1 := by
  chemlib_units

theorem simplifyWithWitness (y : ℝ) (hy : y ≠ 0) : y / y = 1 := by
  chemlib_simp_all

theorem simplifyZeroNumerator (y : ℝ) : (0 : ℝ) / y = 0 := by
  chemlib_simp_all

theorem positiveOfPositiveReading (u : UnitScale) (b : BaseDimension)
    (x : ℝ) (hx : 0 < x) : 0 < (ofUnits u (base b) x).value := by
  have h : (ofUnits u (base b) x).value = x * u.scale b := by chemlib_units
  rw [h]
  chemlib_pos

theorem simplifyAfterRewrite (k : BoltzmannConstant) (t : PositiveTemperature) :
    (molecularThermalEnergyQuantity k t).value / t.T = k.kB := by
  rw [molecularThermalEnergyQuantity_value]
  chemlib_simp_all

theorem rejectFalse :
    (False) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectEquality (x y : ℝ) :
    (x = y) ∨ True := by
  fail_if_success (left; chemlib_pos)
  exact Or.inr trivial

theorem rejectNegative :
    (0 < (-1 : ℝ)) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectStrictZero :
    (0 < (0 : ℝ)) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectNegativeWeak :
    (0 ≤ (-1 : ℝ)) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectZeroNonzero :
    ((0 : ℝ) ≠ 0) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectZeroFactor (s : ThermalState) :
    (0 < s.T * 0) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectZeroNumerator (t : PositiveTemperature) :
    (0 < (0 : ℝ) / t.T) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectUnconstrained (x : ℝ) :
    (0 < x) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectWeakToStrict (x : ℝ) (_hx : 0 ≤ x) :
    (0 < x) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectUnknownNonzero (x : ℝ) :
    (x ≠ 0) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectUnknownNegation (x : ℝ) :
    (¬ (x = 0)) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectUnsignedRatio (x y : ℝ) (_hx : 0 < x) :
    (0 < x / y) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectNonzeroAsPositive (x y : ℝ) (_hx : 0 < x) (_hy : y ≠ 0) :
    (0 < x / y) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectDimensionAsSign (q : Quantity MolarEnergy) :
    (0 < q.value) ∨ True := by
  fail_if_success (left; chemlib_pos)
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectSignedScale (u : UnitScale) (b : BaseDimension) (x : ℝ) :
    (0 < u.scale b * x) ∨ True := by
  fail_if_success (left; positivity)
  fail_if_success (left; chemlib_pos)
  exact Or.inr trivial

theorem rejectArbitraryScale (f : BaseDimension → ℝ) (b : BaseDimension) :
    (0 < f b) ∨ True := by
  fail_if_success (left; positivity)
  exact Or.inr trivial

theorem rejectDimensionMismatch :
    (Pressure + MolarVolume = Energy) ∨ True := by
  fail_if_success (left; chemlib_units)
  exact Or.inr trivial

theorem rejectInvalidReading (u : UnitScale) (d : Dimension) (x : ℝ) :
    (toUnits u (ofUnits u d x) = x + 1) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectScalarMismatch :
    ((1 : ℝ) = 0) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectCancellation (x y : ℝ) :
    (x / y * y = x) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectWeakDenominator (y : ℝ) (_hy : 0 ≤ y) :
    (y / y = 1) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectZeroDenominator :
    ((1 : ℝ) / 0 * 0 = 1) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectFreeCoordinate (d : Dimension) (q : Quantity d) :
    (q.value / q.value = 1) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectReadingCancellation (u : UnitScale) (d : Dimension) (q : Quantity d) (y : ℝ) :
    (toUnits u q / y * y = toUnits u q) ∨ True := by
  fail_if_success (left; chemlib_units)
  fail_if_success (left; chemlib_simp_all)
  exact Or.inr trivial

theorem rejectTrivial : True := by
  fail_if_success chemlib_pos
  trivial

theorem rejectTrivialByUnits : True := by
  fail_if_success chemlib_units
  trivial

theorem rejectScalarOne : (1 : ℝ) = 1 := by
  fail_if_success chemlib_units
  rfl

theorem rejectPositiveOne : (0 : ℝ) < 1 := by
  fail_if_success chemlib_units
  exact zero_lt_one

theorem rejectReflexivity (x : ℝ) : x = x := by
  fail_if_success chemlib_units
  fail_if_success chemlib_pos
  rfl

theorem rejectConjunction (t : PositiveTemperature) : 0 < t.T ∧ 0 < t.T := by
  fail_if_success chemlib_pos
  constructor <;> chemlib_pos

theorem rejectSignByUnits (s : ThermalState) : 0 < s.R := by
  fail_if_success chemlib_units
  chemlib_pos

theorem rejectWholeDisjunction (x y : ℝ) : y = 0 ∨ x / y * y = x := by
  fail_if_success chemlib_pos
  fail_if_success chemlib_units
  by_cases hy : y = 0
  · exact Or.inl hy
  · right
    fail_if_success chemlib_units
    chemlib_simp_all

theorem rejectWrongBranch (y : ℝ) (hy : y = 0) : y / y = 1 ∨ y / y = 0 := by
  fail_if_success (left; chemlib_units)
  right
  rw [hy]
  fail_if_success chemlib_units
  chemlib_simp_all

end ChemlibTest.ChemTactics
