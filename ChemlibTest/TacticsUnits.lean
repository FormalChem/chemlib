/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.UnitConvertTactics

/-! # Exact conversions and interval certificates for chemical readings -/

@[expose] public section

namespace ChemlibTest.V31TacticsUnits

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

theorem electronVoltPerMole :
    toUnits kJPerMolScale (avogadroConstant * electronVolt) = 96.4853321233100184 := by
  chemlib_convert

theorem perParticle :
    toUnits evScale (kilojoulePerMole / avogadroConstant) = 1 / 96.4853321233100184 := by
  chemlib_convert

example : toUnits barScale standardAtmosphere = 1.01325 := by chemlib_convert
example : toUnits atmScale barPressure = 1 / 1.01325 := by chemlib_convert
example : dimScale angstromScale (base .length) = 1 / 10 ^ 10 := by chemlib_convert
example : toUnits angstromScale (ofUnits siScale (base .length) 1) = 10 ^ 10 := by
  chemlib_convert

example : toUnits kJPerMolScale kilocaloriePerMole = 4.184 := by chemlib_convert
example : toUnits kcalPerMolScale kilojoulePerMole = 1 / 4.184 := by chemlib_convert

example (a : AtomicUnits) : dimScale (bohrScale a) (base .length) = a.bohr := by
  chemlib_convert

example (a : AtomicUnits) (x : ℝ) :
    toUnits (hartreeScale a) (ofUnits siScale Energy (x * a.hartree)) = x := by
  chemlib_convert

example : dimScale (wavenumberScale planckConstantOfUnits) Energy =
    planckConstant.value * 299792458 * 100 := by chemlib_convert

example (x : ℝ) : ofUnits evScale Energy x = x • electronVolt := by chemlib_convert
example : ReciprocalAmount + Energy = MolarEnergy := by chemlib_convert
example : gasConstant.value = avogadroConstant.value * boltzmannConstant.value := by
  chemlib_convert

theorem molarInterval :
    toUnits kJPerMolScale (avogadroConstant * electronVolt) ∈ Set.Ioo 96.48 96.49 := by
  chemlib_interval

theorem gasInterval : gasConstant.value ∈ Set.Icc 8.314 8.315 := by chemlib_interval

theorem faradayInterval :
    96485 < faradayConstant.value ∧ faradayConstant.value < 96486 := by chemlib_interval

theorem thermalInterval :
    gasConstant.value * 298.15 / kilojoulePerMole.value ∈ Set.Ioo 2.478 2.479 := by
  chemlib_interval

example : boltzmannConstant.value * 298.15 / electronVolt.value ∈ Set.Ioo 0.02569 0.02570 := by
  chemlib_interval

example : toUnits barScale standardAtmosphere ∈ Set.Icc 1.01325 1.01325 := by chemlib_interval
example : toUnits atmScale barPressure < 0.987 := by chemlib_interval
example : 4.18 < toUnits kJPerMolScale kilocaloriePerMole := by chemlib_interval
example : toUnits kcalPerMolScale kilojoulePerMole ≤ 0.24 := by chemlib_interval
example : 1 / 10 ^ 10 ≤ dimScale angstromScale (base .length) := by chemlib_interval
example : planckConstant.value * 10 ^ 34 ∈ Set.Ioo 6.626 6.627 := by chemlib_interval
example : elementaryCharge.value * 10 ^ 19 ∈ Set.Icc 1.602 1.603 := by chemlib_interval
example : avogadroConstant.value / 10 ^ 23 ∈ Set.Ioo 6.02 6.03 := by chemlib_interval

example : 1 + 1 = 2 := by
  fail_if_success chemlib_convert
  norm_num

example : 1 < 2 := by
  fail_if_success chemlib_interval
  norm_num

example : (1 : ℝ) + 1 = 2 := by
  fail_if_success chemlib_convert
  norm_num

example (x : ℝ) : x + x = 2 * x := by
  fail_if_success chemlib_convert
  ring

example : (1 : ℝ) < 2 := by
  fail_if_success chemlib_interval
  norm_num

example : (1 : ℝ) ∈ Set.Icc 0 2 := by
  fail_if_success chemlib_interval
  exact ⟨by norm_num, by norm_num⟩

example : gasConstant.value < 9 ∧ (1 : ℝ) < 2 := by
  fail_if_success chemlib_interval
  exact ⟨by chemlib_interval, by norm_num⟩

example : toUnits barScale standardAtmosphere = 1 ∨ True := by
  fail_if_success (left; chemlib_convert)
  exact Or.inr trivial

example : toUnits kJPerMolScale electronVolt = 96.4853321233100184 ∨ True := by
  fail_if_success (left; chemlib_convert)
  exact Or.inr trivial

example : gasConstant.value ∈ Set.Ioo 8.31 8.314 ∨ True := by
  fail_if_success (left; chemlib_interval)
  exact Or.inr trivial

example (a : AtomicUnits) : dimScale (hartreeScale a) Energy = 1 ∨ True := by
  fail_if_success (left; chemlib_convert)
  exact Or.inr trivial

end ChemlibTest.V31TacticsUnits
