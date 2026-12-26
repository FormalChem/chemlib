/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Exact chemical readings in coherent unit systems -/

@[expose] public section

namespace Chemlib.Foundations.UnitSystems

open Chemlib.Foundations.Units Chemlib.Foundations.Premises

noncomputable section

/-- Change one SI base unit and retain the six others. -/
def singleBaseScale (b : BaseDimension) (x : ℝ) (hx : 0 < x) : UnitScale where
  scale i := if i = b then x else 1
  scale_pos i := by split <;> first | exact hx | exact one_pos

/-- One electronvolt per energy unit, with metre and second unchanged. -/
def evScale : UnitScale := singleBaseScale .mass electronVolt.value elementaryCharge_pos

/-- One bar per pressure unit. -/
def barScale : UnitScale := singleBaseScale .mass barPressure.value (by norm_num [barPressure])

/-- One standard atmosphere per pressure unit. -/
def atmScale : UnitScale :=
  singleBaseScale .mass standardAtmosphere.value (by norm_num [standardAtmosphere])

/-- One angstrom per length unit. -/
def angstromScale : UnitScale := singleBaseScale .length (1 / 10 ^ 10) (by norm_num)

/-- One kilojoule per mole per molar energy unit, retaining the joule as energy unit. -/
def kJPerMolScale : UnitScale :=
  singleBaseScale .amount (1 / kilojoulePerMole.value) (by norm_num [kilojoulePerMole])

/-- One thermochemical kilocalorie per mole per molar energy unit, retaining the joule. -/
def kcalPerMolScale : UnitScale :=
  singleBaseScale .amount (1 / kilocaloriePerMole.value) (by norm_num [kilocaloriePerMole])

/-- Positive atomic calibrations in metres and joules. -/
structure AtomicUnits where
  /-- Bohr radius in metres. -/
  bohr : ℝ
  bohr_pos : 0 < bohr
  /-- Hartree energy in joules. -/
  hartree : ℝ
  hartree_pos : 0 < hartree

/-- Length measured in Bohr radii. -/
def bohrScale (a : AtomicUnits) : UnitScale := singleBaseScale .length a.bohr a.bohr_pos

/-- Energy measured in hartrees. -/
def hartreeScale (a : AtomicUnits) : UnitScale := singleBaseScale .mass a.hartree a.hartree_pos

/-- Energy of a photon at one inverse centimetre, using the exact SI speed of light. -/
def wavenumberScale (p : PlanckConstant) : UnitScale :=
  singleBaseScale .mass (p.h * 299792458 * 100) (by chemlib_pos)

/-- Expand the coherent factors of chemical readings without expanding real powers. -/
syntax (name := chemlibConvert) "chemlib_convert" : tactic

macro_rules
  | `(tactic| chemlib_convert) =>
    `(tactic| first
      | solve
        | (simp only [Quantity.ext_iff, Chemlib.Foundations.UnitSystems.toUnits,
            ofUnits, dimScale_si, siScale,
            evScale, barScale, atmScale, angstromScale, kJPerMolScale, kcalPerMolScale,
            bohrScale, hartreeScale, wavenumberScale, electronVolt, elementaryCharge,
            barPressure, standardAtmosphere, kilojoulePerMole, kilocaloriePerMole,
            Energy, Pressure, MolarEnergy, two_smul, dimScale_sub, dimScale_add,
            dimScale_base, singleBaseScale, chemlib_simp] <;>
            norm_num <;> first
            | chemlib_pos | ring1 | (field_simp (disch := chemlib_pos) <;> ring1))
      | chemlib_units)

/-- Close numerical bounds, including pairs of interval endpoints and symbolic sign goals. -/
syntax (name := chemlibBound) "chemlib_bound" : tactic

macro_rules
  | `(tactic| chemlib_bound) =>
    `(tactic| solve
      | ((try simp only [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo]) <;>
          (repeat' apply And.intro) <;>
          first | (solve | norm_num) | chemlib_pos | nlinarith))

/-- An electronvolt is the energy unit of the electronvolt scale. -/
theorem electronVolt_reading : toUnits evScale electronVolt = 1 := by chemlib_convert

/-- Energy calibration for a photon of wavenumber one inverse centimetre. -/
theorem wavenumber_energy (p : PlanckConstant) :
    dimScale (wavenumberScale p) Energy = p.h * 299792458 * 100 := by chemlib_convert

/-- A multiple of the calibrated Hartree energy retains its coefficient. -/
theorem hartree_reading (a : AtomicUnits) (x : ℝ) :
    toUnits (hartreeScale a) (ofUnits siScale Energy (a.hartree * x)) = x := by
  chemlib_convert

end

end Chemlib.Foundations.UnitSystems
