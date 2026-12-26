/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Meta.SimpSets
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Canonical ensemble of a quantum harmonic oscillator

## ModelAssumptions

- **Premise structure**: No premise structure. Theorems take real parameters with explicit
  hypotheses `x > 0` or `e > 0` and `β > 0`, where `x = β * e`.
- **Physical idealizations**: One harmonic mode has infinitely many equally spaced levels.
  Including the zero-point energy shifts each level by half a quantum.
- **Validity regime**: The physical domain is `x = β * ℏ * ω > 0`. At fixed positive
  spacing the classical limit is `x → 0⁺` and the low-temperature limit is `x → +∞`.
- **Failure modes**: For `x ≤ 0` the weights do not tend to zero and both series diverge.
- **Regime-independent results**: A common energy shift preserves all level spacings.
-/

@[expose] public section

namespace Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

noncomputable section

open Filter Real
open scoped Topology

/-- Partition sum measured from the ground state. -/
def excitationPartition (x : ℝ) : ℝ := ∑' n : ℕ, exp (-(n : ℝ) * x)

/-- Partition sum including the zero-point energy. -/
def zpePartition (x : ℝ) : ℝ := ∑' n : ℕ, exp (-x * ((n : ℝ) + 1 / 2))

/-- Canonical mean number of excitation quanta. -/
def meanOccupation (x : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * exp (-(n : ℝ) * x)) / excitationPartition x

/-- Mean energy including the zero-point contribution. -/
def zpeMeanEnergy (e β : ℝ) : ℝ := -deriv (fun u => log (zpePartition (u * e))) β

/-- Heat capacity in units of the Boltzmann constant for `0 < x`. At zero the formula
evaluates to zero by totalized division, whereas its right-hand limit is one. -/
def singleModeHeatCapacity (x : ℝ) : ℝ := x ^ 2 * exp x / (exp x - 1) ^ 2

theorem excitation_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-(n : ℝ) * x)) (1 - exp (-x))⁻¹ := by
  simp_rw [neg_mul, neg_mul_eq_mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

theorem excitationPartition_eq {x : ℝ} (hx : 0 < x) :
    excitationPartition x = (1 - exp (-x))⁻¹ :=
  (excitation_hasSum hx).tsum_eq

theorem excitationPartition_pos {x : ℝ} (hx : 0 < x) : 0 < excitationPartition x := by
  rw [excitationPartition_eq hx]
  exact inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))

theorem zpe_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-x * ((n : ℝ) + 1 / 2))) (exp (-x / 2) / (1 - exp (-x))) := by
  rw [div_eq_mul_inv (exp _)]
  convert (excitation_hasSum hx).mul_left (exp (-x / 2)) using 1
  funext n
  rw [← exp_add]
  congr 1
  ring

theorem zpePartition_eq_exp_mul_excitation {x : ℝ} (hx : 0 < x) :
    zpePartition x = exp (-x / 2) * excitationPartition x := by
  rw [excitationPartition_eq hx, ← div_eq_mul_inv]
  exact (zpe_hasSum hx).tsum_eq

theorem zpePartition_eq {x : ℝ} (hx : 0 < x) :
    zpePartition x = exp (-x / 2) / (1 - exp (-x)) :=
  (zpe_hasSum hx).tsum_eq

theorem finitePartition_tendsto_zpe {e β : ℝ} (he : 0 < e) (hβ : 0 < β) :
    Tendsto (fun m : ℕ => BoltzmannGibbs.Z β
      (fun n : Fin m => e * ((n : ℝ) + 1 / 2))) atTop (𝓝 (zpePartition (β * e))) := by
  rw [zpePartition_eq (mul_pos hβ he)]
  convert (zpe_hasSum (mul_pos hβ he)).tendsto_sum_nat using 1
  funext m
  unfold BoltzmannGibbs.Z
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  ring

private theorem modeRatio_norm_lt_one {x : ℝ} (hx : 0 < x) : ‖Real.exp (-x)‖ < 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)

/-- Normalizing the first moment of the geometric weights gives the Planck occupation. -/
theorem meanOccupation_eq {x : ℝ} (hx : 0 < x) :
    meanOccupation x = 1 / (Real.exp x - 1) := by
  have hd := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  simp_rw [meanOccupation, excitationPartition_eq hx, neg_mul,
    neg_mul_eq_mul_neg, Real.exp_nat_mul]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (modeRatio_norm_lt_one hx), div_inv_eq_mul,
    sq, ← div_div, div_mul_cancel₀ _ hd,
    div_eq_div_iff hd (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne',
    mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem log_excitationPartition_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => log (excitationPartition u)) (-meanOccupation x) x := by
  have hd := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  have h := (((hasDerivAt_id x).neg.exp.const_sub 1).log hd).neg
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with u hu
    simp [excitationPartition_eq hu]
  · dsimp
    rw [meanOccupation_eq hx, exp_neg]
    have hpos := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
    rw [exp_neg] at hd
    field_simp

theorem log_zpePartition_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => log (zpePartition u)) (-(1 / 2 + meanOccupation x)) x := by
  have h := ((hasDerivAt_id x).neg.div_const 2).add (log_excitationPartition_hasDerivAt hx)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with u hu
    rw [zpePartition_eq_exp_mul_excitation hu,
      log_mul (exp_pos _).ne' (excitationPartition_pos hu).ne', log_exp]
    rfl
  · ring

theorem zpeMeanEnergy_eq {e β : ℝ} (he : 0 < e) (hβ : 0 < β) :
    zpeMeanEnergy e β = e * (1 / 2 + meanOccupation (β * e)) := by
  have h := (log_zpePartition_hasDerivAt (mul_pos hβ he)).comp β ((hasDerivAt_id β).mul_const e)
  unfold zpeMeanEnergy
  rw [show (fun u => log (zpePartition (u * e))) =
    (fun x => log (zpePartition x)) ∘ (fun u => id u * e) from rfl, h.deriv]
  ring

theorem meanOccupation_hasDerivAt_fluctuation {x : ℝ} (hx : 0 < x) :
    HasDerivAt meanOccupation (-(meanOccupation x * (1 + meanOccupation x))) x := by
  have hd := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  have h := ((hasDerivAt_id x).exp.sub_const 1).inv hd
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with u hu
    simp [meanOccupation_eq hu]
  · dsimp
    rw [meanOccupation_eq hx]
    field_simp
    ring

theorem singleModeHeatCapacity_eq_sinh {x : ℝ} (hx : 0 < x) :
    singleModeHeatCapacity x = ((x / 2) / sinh (x / 2)) ^ 2 := by
  unfold singleModeHeatCapacity
  set y := x / 2
  have hy : 0 < y := half_pos hx
  have hdouble : x = y + y := by dsimp [y]; ring
  have hs : sinh y = (exp y ^ 2 - 1) / (2 * exp y) := by
    rw [sinh_eq, exp_neg]
    field_simp
  have hd : exp y ^ 2 - 1 ≠ 0 := by
    have h := one_lt_exp_iff.mpr hy
    nlinarith [sq_nonneg (exp y - 1)]
  rw [hs, hdouble, exp_add, ← sq]
  field_simp [hd]
  ring

/-- Increasing the positive reduced spacing decreases the excitation partition sum. -/
@[gcongr]
theorem excitationPartition_anti {x₁ x₂ : ℝ} (hx : 0 < x₁) (h : x₁ ≤ x₂) :
    excitationPartition x₂ ≤ excitationPartition x₁ := by
  rw [excitationPartition_eq (hx.trans_le h), excitationPartition_eq hx]
  exact inv_anti₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h)) _)

/-- The mean excitation number decreases with positive reduced spacing. -/
@[gcongr]
theorem meanExcitation_anti {x₁ x₂ : ℝ} (hx : 0 < x₁) (h : x₁ ≤ x₂) :
    meanOccupation x₂ ≤ meanOccupation x₁ := by
  rw [meanOccupation_eq (hx.trans_le h), meanOccupation_eq hx]
  exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hx))
    (sub_le_sub (exp_le_exp.mpr h) le_rfl)

/-- The totalized heat capacity formula evaluates to zero at zero spacing. -/
private theorem singleModeHeatCapacity_zero : singleModeHeatCapacity 0 = 0 := by
  simp [singleModeHeatCapacity]

/-- The heat capacity formula is even in the reduced spacing. -/
private theorem singleModeHeatCapacity_neg (x : ℝ) :
    singleModeHeatCapacity (-x) = singleModeHeatCapacity x := by
  rw [singleModeHeatCapacity, singleModeHeatCapacity, exp_neg, neg_sq,
    show (exp x)⁻¹ - 1 = -(exp x - 1) / exp x by field_simp; ring,
    div_pow, neg_sq, div_div_eq_mul_div]
  congr 1
  field_simp

/-- The high-temperature limit from positive spacings is one in units of `k_B`. -/
theorem singleModeHeatCapacity_tendsto_one :
    Tendsto singleModeHeatCapacity (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ => (exp x - 1) / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using (hasDerivAt_exp 0).tendsto_slope_zero_right
  have he : Tendsto exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_exp.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have h := he.div (hs.pow 2) (by norm_num)
  rw [one_pow, div_one] at h
  exact h.congr fun x => by
    simp only [Pi.div_apply, div_pow, div_div_eq_mul_div, singleModeHeatCapacity, mul_comm]

/-- The low-temperature limit at fixed positive level spacing is zero. -/
theorem singleModeHeatCapacity_tendsto_zero :
    Tendsto singleModeHeatCapacity atTop (𝓝 0) := by
  have hd : Tendsto (fun x : ℝ => (1 - exp (-x)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero
      (a := (1 : ℝ))).pow 2
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div hd one_ne_zero
  rw [div_one] at h
  exact h.congr fun x => by
    rw [Pi.div_apply, ← singleModeHeatCapacity_neg, singleModeHeatCapacity, neg_sq,
      ← neg_sub (exp (-x)) 1, neg_sq]

end

end Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

namespace Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Mode energy including the zero-point contribution. -/
@[chemlib_thermo_simp] theorem modeEnergyQuantity
    (e : Quantity Energy) (he : 0 < e.value) {β : ℝ} (hβ : 0 < β) :
    (⟨zpeMeanEnergy e.value β⟩ : Quantity Energy) =
      (1 / 2 + meanOccupation (β * e.value)) • e := by
  rw [zpeMeanEnergy_eq he hβ]
  chemlib_units

/-- Unit conversion for `modeEnergyQuantity`. -/
@[chemlib_simp] theorem toUnits_modeEnergyQuantity (u : UnitScale)
    (e : Quantity Energy) (he : 0 < e.value) {β : ℝ} (hβ : 0 < β) :
    toUnits u (⟨zpeMeanEnergy e.value β⟩ : Quantity Energy) =
      (1 / 2 + meanOccupation (β * e.value)) * toUnits u e := by
  rw [modeEnergyQuantity e he hβ, toUnits_smul]

end Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

noncomputable section

namespace Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- An oscillator with the ground level chosen as the energy reference. -/
structure ExcitationMode where
  /-- Level spacing. -/
  gap : ℝ
  /-- Inverse thermal energy. -/
  β : ℝ
  gap_pos : 0 < gap
  β_pos : 0 < β

/-- The geometric distribution of excitation counts gives the energy fluctuations. -/
instance : CanonicalEnsemble ExcitationMode where
  invTemp m := m.β
  partitionZ m := excitationPartition (m.β * m.gap)
  meanEnergy m := m.gap * meanOccupation (m.β * m.gap)
  energyVariance m :=
    m.gap ^ 2 * Real.exp (m.β * m.gap) / (Real.exp (m.β * m.gap) - 1) ^ 2
  freeEnergy m := -(1 / m.β) * Real.log (excitationPartition (m.β * m.gap))
  heatCapacity m := singleModeHeatCapacity (m.β * m.gap)
  partitionZ_pos m := excitationPartition_pos (mul_pos m.β_pos m.gap_pos)
  energyVariance_nonneg _ := by chemlib_pos
  heatCapacity_eq _ := by unfold singleModeHeatCapacity; ring
  freeEnergy_eq _ := rfl

/-- Excitation energy has the Bose occupation factor. -/
@[chemlib_simp] theorem ExcitationMode.mean (m : ExcitationMode) :
    CanonicalEnsemble.meanEnergy m = m.gap / (Real.exp (m.β * m.gap) - 1) := by
  change m.gap * meanOccupation (m.β * m.gap) = _
  rw [meanOccupation_eq (mul_pos m.β_pos m.gap_pos), mul_one_div]

/-- Level spacing relative to the energy of the bath. -/
def modeArgument (e : Quantity Energy) (k : BoltzmannConstant) (t : PositiveTemperature) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (e / molecularThermalEnergyQuantity k t)

/-- A coherent change of energy unit preserves the argument of the oscillator sum. -/
@[chemlib_simp] theorem modeArgument_reading (u : UnitScale) (e : Quantity Energy)
    (k : BoltzmannConstant) (t : PositiveTemperature) :
    toUnits u (modeArgument e k t) = e.value / (k.kB * t.T) := by
  rw [modeArgument, toUnits_cast, toUnits_div, dimensionless_ratio_unit_invariant]
  rfl

end Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

end
