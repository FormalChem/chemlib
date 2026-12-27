/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.AnalyticalChemistry.DimensionalAnalytical
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

/-!
# Complexometric and redox titration feasibility

## Physical scope

Skoog, West, Holler and Crouch, Fundamentals of Analytical Chemistry,
9th edition (2014), chapters 17-20. Concentrations are those after mixing.
In a buffered aqueous medium, ligand protonation is included in the unbound
EDTA pool. The metal has no competing complex in this model. Other fixed
medium effects on the redox couples are included in their formal potentials.
The results concern equilibrium; electrode kinetics, indicator transition
widths and kinetic hindrance are outside the model.
-/

@[expose] public section

namespace Chemlib.AnalyticalChemistry.ComplexometricAndRedoxTitration

/-- Analytical totals of a metal and EDTA at fixed pH.
The active ligand is the fully deprotonated part of the unbound pool. -/
structure EDTAEquilibrium where
  /-- Total concentration of free and complexed metal. -/
  metalTotal : ℝ
  /-- Total concentration of free and complexed EDTA. -/
  ligandTotal : ℝ
  /-- Free metal ion concentration. -/
  metal : ℝ
  /-- Concentration of unbound EDTA across all protonation states. -/
  ligand : ℝ
  /-- Concentration of fully deprotonated unbound EDTA. -/
  active : ℝ
  /-- Concentration of the metal–EDTA complex. -/
  bound : ℝ
  /-- Formation constant for binding of fully deprotonated EDTA to free metal. -/
  absoluteK : ℝ
  /-- Free metal is present. -/
  metal_pos : 0 < metal
  /-- Some unbound ligand is active. -/
  active_pos : 0 < active
  /-- Active ligand belongs to the free ligand pool. -/
  active_le : active ≤ ligand
  /-- The formation constant is positive. -/
  absoluteK_pos : 0 < absoluteK
  /-- The equilibrium complex concentration obeys mass action. -/
  mass_action : bound = absoluteK * metal * active
  /-- Free and complexed metal account for the total. -/
  metal_balance : metal + bound = metalTotal
  /-- Free and complexed ligand account for the total. -/
  ligand_balance : ligand + bound = ligandTotal

/-- Operational formation quotient using the entire unbound ligand pool. -/
noncomputable def conditionalK (m : EDTAEquilibrium) : ℝ := m.bound / (m.metal * m.ligand)

/-- The active ligand fraction scales the absolute formation constant. -/
theorem conditionalFormation_eq (m : EDTAEquilibrium) :
    conditionalK m = m.absoluteK * (m.active / m.ligand) := by
  have hL := m.active_pos.trans_le m.active_le
  unfold conditionalK
  rw [m.mass_action]
  field_simp [m.metal_pos.ne', hL.ne']

/-- The conditional formation constant cannot exceed the absolute constant. -/
theorem conditionalFormation_le_absolute (m : EDTAEquilibrium) :
    conditionalK m ≤ m.absoluteK := by
  rw [conditionalFormation_eq]
  exact mul_le_of_le_one_right m.absoluteK_pos.le
    ((div_le_one (m.active_pos.trans_le m.active_le)).mpr m.active_le)

/-- At equal analytical totals, the two free concentrations agree. -/
theorem freeLigand_eq_freeMetal (m : EDTAEquilibrium) (he : m.metalTotal = m.ligandTotal) :
    m.ligand = m.metal := by
  linarith only [m.metal_balance, m.ligand_balance, he]

private lemma bound_pos (m : EDTAEquilibrium) : 0 < m.bound := by
  rw [m.mass_action]
  exact mul_pos (mul_pos m.absoluteK_pos m.metal_pos) m.active_pos

private lemma total_pos (m : EDTAEquilibrium) : 0 < m.metalTotal :=
  m.metal_balance ▸ add_pos m.metal_pos (bound_pos m)

/-- Eliminate the two free concentrations in favor of the bound fraction. -/
theorem conversion_massAction (m : EDTAEquilibrium)
    (he : m.metalTotal = m.ligandTotal) :
    conditionalK m * m.metalTotal =
      (m.bound / m.metalTotal) / (1 - m.bound / m.metalTotal) ^ 2 := by
  have hfree : m.metalTotal - m.bound = m.metal := by linarith only [m.metal_balance]
  have hres : 1 - m.bound / m.metalTotal = m.metal / m.metalTotal := by
    rw [← hfree, sub_div, div_self (total_pos m).ne']
  rw [hres, conditionalK, freeLigand_eq_freeMetal m he]
  field_simp [m.metal_pos.ne', (total_pos m).ne']

/-- The formation demand increases strictly with target conversion. -/
theorem conversionDemand_strictMonoOn :
    StrictMonoOn (fun f : ℝ => f / (1 - f) ^ 2) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hx1 := sub_pos.mpr hx.2
  have hy1 := sub_pos.mpr hy.2
  change x / (1 - x) ^ 2 < y / (1 - y) ^ 2
  calc
    _ < y / (1 - x) ^ 2 := div_lt_div_of_pos_right hxy (sq_pos_of_pos hx1)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hy.1 (sq_pos_of_pos hy1)
      gcongr

private lemma fraction_mem (m : EDTAEquilibrium) : m.bound / m.metalTotal ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨(div_pos (bound_pos m) (total_pos m)).le, (div_lt_one (total_pos m)).mpr ?_⟩
  linarith only [m.metal_pos, m.metal_balance]

/-- A threshold on formation strength characterizes attainment of the conversion target. -/
theorem conversion_target_iff (m : EDTAEquilibrium)
    (he : m.metalTotal = m.ligandTotal) {target : ℝ}
    (ht : target ∈ Set.Ico (0 : ℝ) 1) :
    target ≤ m.bound / m.metalTotal ↔
      target / (1 - target) ^ 2 ≤ conditionalK m * m.metalTotal := by
  rw [conversion_massAction m he]
  exact (conversionDemand_strictMonoOn.le_iff_le ht (fraction_mem m)).symm

/-- Equality suffices to attain the target; exceeding it requires strict inequality. -/
theorem conversion_999_per_mille (m : EDTAEquilibrium)
    (he : m.metalTotal = m.ligandTotal) :
    (999 / 1000 ≤ m.bound / m.metalTotal ↔ 999000 ≤ conditionalK m * m.metalTotal) ∧
    (999 / 1000 < m.bound / m.metalTotal ↔ 999000 < conditionalK m * m.metalTotal) := by
  have ht : (999 / 1000 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  constructor
  · convert conversion_target_iff m he ht using 1
    norm_num
  · rw [conversion_massAction m he]
    have h := (conversionDemand_strictMonoOn.lt_iff_lt ht (fraction_mem m)).symm
    norm_num at h
    exact h

/-- Analyte A starts reduced and titrant B starts oxidized. Both exchange
the same number n of electrons, so one A oxidized produces one B reduced.
The common natural-log Nernst slope is s = R*T/(n*F). -/
structure RedoxMixture (formalA formalB s : ℝ) where
  /-- Concentration of oxidized analyte A. -/
  oxA : ℝ
  /-- Concentration of reduced analyte A. -/
  redA : ℝ
  /-- Concentration of oxidized titrant B. -/
  oxB : ℝ
  /-- Concentration of reduced titrant B. -/
  redB : ℝ
  /-- Equilibrium potential shared by the two redox couples. -/
  potential : ℝ
  /-- The oxidized form of A is present. -/
  oxA_pos : 0 < oxA
  /-- The reduced form of A is present. -/
  redA_pos : 0 < redA
  /-- Oxidizing A and reducing B exchange equal electron counts. -/
  electron_balance : oxA = redB
  /-- The oxidized form of B is present. -/
  oxB_pos : 0 < oxB
  /-- The first couple has the measured Nernst potential. -/
  nernstA : potential = formalA + s * Real.log (oxA / redA)
  /-- The second couple has the same potential. -/
  nernstB : potential = formalB + s * Real.log (oxB / redB)

variable {formalA formalB s : ℝ}

/-- At equivalence, the total concentrations of A and B are equal. -/
def AtEquivalence (m : RedoxMixture formalA formalB s) : Prop := m.oxA + m.redA = m.oxB + m.redB

/-- The two redox quotients are reciprocal at equivalence. -/
theorem equivalence_reciprocal_quotients (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) : m.oxB / m.redB = (m.oxA / m.redA)⁻¹ := by
  unfold AtEquivalence at he
  have hres : m.redA = m.oxB := by linarith only [he, m.electron_balance]
  rw [← hres, ← m.electron_balance, inv_div]

/-- The equivalence potential is the mean of the formal potentials. -/
theorem equivalence_potential_mean (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) : m.potential = (formalA + formalB) / 2 := by
  have hb := m.nernstB
  rw [equivalence_reciprocal_quotients m he, Real.log_inv] at hb
  linarith only [m.nernstA, hb]

/-- The log redox ratio determines formal potential separation at equivalence. -/
theorem formalSeparation_eq_log_ratio (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) : formalB - formalA = 2 * s * Real.log (m.oxA / m.redA) := by
  linarith only [equivalence_potential_mean m he, m.nernstA]

/-- A lower bound on the quotient is equivalent to a minimum potential separation. -/
theorem redox_ratio_iff_separation (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    r ≤ m.oxA / m.redA ↔ 2 * s * Real.log r ≤ formalB - formalA := by
  rw [formalSeparation_eq_log_ratio m he, mul_le_mul_iff_right₀ (by positivity : 0 < 2 * s),
    Real.log_le_log_iff hr (div_pos m.oxA_pos m.redA_pos)]

/-- The requested redox conversion fixes the required logarithmic potential separation. -/
theorem redox_conversion_target_iff (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) (hs : 0 < s) {f : ℝ} (hf : 0 < f) (hf1 : f < 1) :
    f ≤ m.oxA / (m.oxA + m.redA) ↔ 2 * s * Real.log (f / (1 - f)) ≤ formalB - formalA := by
  rw [← redox_ratio_iff_separation m he hs (div_pos hf (sub_pos.mpr hf1)),
    le_div_iff₀ (add_pos m.oxA_pos m.redA_pos),
    div_le_div_iff₀ (sub_pos.mpr hf1) m.redA_pos]
  constructor <;> intro h <;> linarith

/-- A product-to-residual ratio of 1000 at equivalence costs six Nernst decades. -/
theorem redox_threeDecade_separation (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) (hs : 0 < s) :
    1000 ≤ m.oxA / m.redA ↔ 6 * (s * Real.log 10) ≤ formalB - formalA := by
  have h := redox_ratio_iff_separation m he hs (by norm_num : (0 : ℝ) < 10 ^ 3)
  rw [Real.log_pow] at h
  convert h using 1
  · norm_num
  · push_cast
    ring_nf

/-- At the rounded one-electron slope for 25 degrees C, the threshold is
about 0.355 V. The bounds retain the uncertainty from rounding the slope. -/
theorem redox_roomTemperature_separation (m : RedoxMixture formalA formalB s)
    (he : AtEquivalence m) (hs : 0 < s)
    (hlo : 0.0591 ≤ s * Real.log 10) (hhi : s * Real.log 10 ≤ 0.0592) :
    (1000 ≤ m.oxA / m.redA → 0.3546 ≤ formalB - formalA) ∧
    (0.3552 ≤ formalB - formalA → 1000 ≤ m.oxA / m.redA) := by
  rw [redox_threeDecade_separation m he hs]
  constructor <;> intro h <;> linarith

/-- Across two additions bracketing equivalence, suppose the excess partner
has at least (r+1)/r times the analytical total of the deficient partner.
The formal potential gap minus two logarithmic corrections bounds the
observable equilibrium rise from below. Taking r = 1000 brackets equivalence
within about one part per thousand on either side at the stated boundaries. -/
theorem endpoint_potential_jump (beforeMix afterMix : RedoxMixture formalA formalB s)
    (hs : 0 < s) {r : ℝ} (hr : 0 < r)
    (hbefore : (r + 1) * (beforeMix.oxB + beforeMix.redB) ≤
      r * (beforeMix.oxA + beforeMix.redA))
    (hafter : (r + 1) * (afterMix.oxA + afterMix.redA) ≤
      r * (afterMix.oxB + afterMix.redB)) :
    formalB - formalA - 2 * s * Real.log r ≤ afterMix.potential - beforeMix.potential := by
  rw [← beforeMix.electron_balance] at hbefore
  rw [afterMix.electron_balance] at hafter
  have ha : beforeMix.oxA / beforeMix.redA ≤ r := by
    apply (div_le_iff₀ beforeMix.redA_pos).mpr
    nlinarith only [hbefore, mul_nonneg (by linarith : 0 ≤ r + 1) beforeMix.oxB_pos.le]
  have hb : r⁻¹ ≤ afterMix.oxB / afterMix.redB := by
    rw [← one_div, div_le_div_iff₀ hr (afterMix.electron_balance ▸ afterMix.oxA_pos)]
    nlinarith only [hafter, mul_nonneg (by linarith : 0 ≤ r + 1) afterMix.redA_pos.le]
  have hA := mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos beforeMix.oxA_pos beforeMix.redA_pos) ha) hs.le
  have hB := mul_le_mul_of_nonneg_left (Real.log_le_log (inv_pos.mpr hr) hb) hs.le
  rw [Real.log_inv] at hB
  linarith only [beforeMix.nernstA, afterMix.nernstB, hA, hB]

/-- For a one-electron couple the Nernst factor RT/F sets the required separation. -/
theorem redox_ratio_iff_thermalSeparation (state : Chemlib.Foundations.Premises.ThermalState)
    (faraday : Chemlib.Foundations.Premises.FaradayConstant)
    (m : RedoxMixture formalA formalB (state.R * state.T / faraday.F))
    (he : AtEquivalence m) {r : ℝ} (hr : 0 < r) :
    r ≤ m.oxA / m.redA ↔
      2 * (state.R * state.T / faraday.F) * Real.log r ≤ formalB - formalA :=
  redox_ratio_iff_separation m he (div_pos (mul_pos state.R_pos state.T_pos) faraday.F_pos) hr

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Titrant volume at 1:1 metal–EDTA equivalence. -/
noncomputable def equivalenceVolume
    (metal : Quantity (base .amount)) (titrant : Quantity Concentration) :
    Quantity Volume :=
  Quantity.cast (by dim_eq) (metal / titrant)

/-- SI reading of titrant volume at 1:1 metal–EDTA equivalence. -/
@[chemlib_simp] theorem equivalenceVolume_value
    (metal : Quantity (base .amount)) (titrant : Quantity Concentration) :
    (equivalenceVolume metal titrant).value =
      metal.value / titrant.value := by
  unfold equivalenceVolume
  chemlib_units

/-- Coherent unit conversion for titrant volume at 1:1 metal–EDTA equivalence. -/
@[chemlib_simp] theorem equivalenceVolume_toUnits (u : UnitScale)
    (metal : Quantity (base .amount)) (titrant : Quantity Concentration) :
    toUnits u (equivalenceVolume metal titrant) =
      toUnits u metal / toUnits u titrant := by
  simp only [equivalenceVolume, toUnits_cast, toUnits_div]

/-- Positive titrant strength and metal loading give a positive endpoint volume. -/
theorem equivalenceVolume_pos (metal : Quantity (base .amount)) (titrant : Quantity Concentration)
    (hm : 0 < metal.value) (ht : 0 < titrant.value) :
    0 < (equivalenceVolume metal titrant).value := by
  rw [equivalenceVolume_value]
  chemlib_pos

/-- Voltage separation criterion calibrated at the indicator temperature. -/
theorem indicator_separation {a b r : ℝ} (t : Quantity (base .temperature))
    (ht : 0 < t.value)
    (m : RedoxMixture a b (DimensionalAnalytical.indicatorThermalVoltage t).value)
    (he : AtEquivalence m) (hr : 0 < r) :
    r ≤ m.oxA / m.redA ↔
      2 * (DimensionalAnalytical.indicatorThermalVoltage t).value * Real.log r ≤ b - a :=
  redox_ratio_iff_separation m he (DimensionalAnalytical.indicatorThermalVoltage_pos t ht) hr

end Chemlib.AnalyticalChemistry.ComplexometricAndRedoxTitration
