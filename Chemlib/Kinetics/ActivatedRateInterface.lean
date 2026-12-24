/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Ring

/-!
# Activated rates at fixed prefactor and barrier

## ModelAssumptions

- **Thermal scale**: Thermal energy is positive and uses the same units as the barrier.
- **Prefactor**: Each process has a positive prefactor independent of thermal energy.
- **Barrier**: The effective barrier is constant and may have either sign.
- **Scope**: The law describes a single branch and excludes temperature-dependent prefactors.
-/

@[expose] public section

namespace Chemlib.Kinetics.ActivatedRateClass

noncomputable section

/-- A process with a fixed attempt rate and a Boltzmann factor at positive thermal energy. -/
class ActivatedRateLaw (α : Type*) where
  /-- Rate scale in the absence of a barrier. -/
  prefactor : α → ℝ
  /-- Signed activation energy. -/
  barrier : α → ℝ
  /-- The attempt rate is positive. -/
  prefactor_pos : ∀ m, 0 < prefactor m
  /-- Rate as a function of thermal energy. -/
  rate : α → ℝ → ℝ
  /-- The barrier sets the exponential correction to the attempt rate. -/
  rate_eq : ∀ (m : α) {rt : ℝ}, 0 < rt → rate m rt = prefactor m * Real.exp (-barrier m / rt)

open ActivatedRateLaw

section

variable {α : Type*} [ActivatedRateLaw α] (m : α) {rt : ℝ}

/-- Activation gives a positive rate at positive thermal energy. -/
theorem rate_pos (hrt : 0 < rt) : 0 < rate m rt := by
  rw [rate_eq m hrt]
  exact mul_pos (prefactor_pos m) (Real.exp_pos _)

/-- The log rate is affine in reciprocal thermal energy. -/
theorem log_rate_eq (hrt : 0 < rt) :
    Real.log (rate m rt) = Real.log (prefactor m) - barrier m / rt := by
  rw [rate_eq m hrt, Real.log_mul (prefactor_pos m).ne' (Real.exp_pos _).ne',
    Real.log_exp, neg_div, sub_eq_add_neg]

/-- Removing the log prefactor isolates the dimensionless barrier with reversed sign. -/
theorem log_rate_sub_log_prefactor (hrt : 0 < rt) :
    Real.log (rate m rt) - Real.log (prefactor m) = -barrier m / rt := by
  rw [log_rate_eq m hrt, neg_div]
  ring

/-- With no barrier the rate equals the attempt rate. -/
theorem rate_eq_prefactor_of_barrier_zero (hb : barrier m = 0) (hrt : 0 < rt) :
    rate m rt = prefactor m := by
  simp [rate_eq m hrt, hb]

/-- A nonnegative barrier cannot enhance the rate above its prefactor. -/
theorem rate_le_prefactor_of_barrier_nonneg (hb : 0 ≤ barrier m) (hrt : 0 < rt) :
    rate m rt ≤ prefactor m := by
  rw [rate_eq m hrt]
  exact mul_le_of_le_one_right (prefactor_pos m).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hrt.le))

/-- Heating accelerates a process with a positive barrier. -/
theorem rate_strictMonoOn_of_barrier_pos (hb : 0 < barrier m) :
    StrictMonoOn (rate m) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [rate_eq m hx, rate_eq m hy, neg_div, neg_div]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (neg_lt_neg (div_lt_div_of_pos_left hb hx hxy))) (prefactor_pos m)

/-- Heating slows a process with a negative effective barrier. -/
theorem rate_strictAntiOn_of_barrier_neg (hb : barrier m < 0) :
    StrictAntiOn (rate m) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [rate_eq m hx, rate_eq m hy]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_left (neg_pos.mpr hb) hx hxy)) (prefactor_pos m)

/-- The rate ratio at two thermal energies eliminates the common prefactor. -/
theorem rate_ratio_eq_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rate m y / rate m x = Real.exp (barrier m * (1 / x - 1 / y)) := by
  rw [rate_eq m hy, rate_eq m hx, mul_div_mul_left _ _ (prefactor_pos m).ne', ← Real.exp_sub]
  congr 1
  ring

/-- Time scale for exponential decay at the given rate. -/
def characteristicTime (rt : ℝ) : ℝ := 1 / rate m rt

/-- Time to halve a population undergoing first-order decay. -/
def halfLife (rt : ℝ) : ℝ := Real.log 2 / rate m rt

/-- A positive thermal energy gives a positive half-life. -/
theorem halfLife_pos (hrt : 0 < rt) : 0 < halfLife m rt :=
  div_pos (Real.log_pos (by norm_num)) (rate_pos m hrt)

/-- A positive barrier makes the half-life decrease strictly on heating. -/
theorem halfLife_strictAntiOn_of_barrier_pos (hb : 0 < barrier m) :
    StrictAntiOn (halfLife m) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact div_lt_div_of_pos_left (Real.log_pos (by norm_num)) (rate_pos m hx)
    (rate_strictMonoOn_of_barrier_pos m hb hx hy hxy)

/-- The slope of an Arrhenius plot against inverse thermal energy is the negated barrier. -/
theorem hasDerivAt_log_rate_invThermal {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => Real.log (rate m (1 / v))) (-barrier m) u := by
  have h := ((hasDerivAt_id' u).const_mul (barrier m)).const_sub (Real.log (prefactor m))
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with v hv
  rw [log_rate_eq m (one_div_pos.mpr hv), one_div, div_inv_eq_mul]

variable {β : Type*} [ActivatedRateLaw β] (n : β)

/-- Ratio of two rates evaluated at a common thermal energy in compatible units. -/
def selectivityRatio (rt : ℝ) : ℝ := rate m rt / rate n rt

/-- Selectivity is positive for any two activated channels. -/
theorem selectivityRatio_pos (hrt : 0 < rt) : 0 < selectivityRatio m n rt :=
  div_pos (rate_pos m hrt) (rate_pos n hrt)

/-- The prefactor ratio and barrier difference determine selectivity. -/
theorem selectivityRatio_eq_exp (hrt : 0 < rt) :
    selectivityRatio m n rt =
      prefactor m / prefactor n * Real.exp (-(barrier m - barrier n) / rt) := by
  rw [selectivityRatio, rate_eq m hrt, rate_eq n hrt, mul_div_mul_comm, ← Real.exp_sub,
    ← sub_div, neg_sub, neg_sub_neg]

/-- Log selectivity is affine in reciprocal thermal energy. -/
theorem log_selectivityRatio_eq (hrt : 0 < rt) :
    Real.log (selectivityRatio m n rt) =
      Real.log (prefactor m / prefactor n) - (barrier m - barrier n) / rt := by
  rw [selectivityRatio_eq_exp m n hrt,
    Real.log_mul (div_pos (prefactor_pos m) (prefactor_pos n)).ne' (Real.exp_pos _).ne',
    Real.log_exp, neg_div, ← sub_eq_add_neg]

/-- Heating favors the numerator channel when it has the higher barrier. -/
theorem selectivityRatio_strictMonoOn_of_barrier_lt (hb : barrier n < barrier m) :
    StrictMonoOn (selectivityRatio m n) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [selectivityRatio_eq_exp m n hx, selectivityRatio_eq_exp m n hy, neg_div, neg_div]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (neg_lt_neg (div_lt_div_of_pos_left (sub_pos.mpr hb) hx hxy)))
    (div_pos (prefactor_pos m) (prefactor_pos n))

/-- Candidate thermal energy at which the two rates coincide. -/
def isokineticThermalEnergy : ℝ :=
  (barrier m - barrier n) / Real.log (prefactor m / prefactor n)

/-- Compensation requires the barrier difference and log prefactor ratio to agree in sign. -/
theorem isokineticThermalEnergy_pos
    (hc : 0 < (barrier m - barrier n) * Real.log (prefactor m / prefactor n)) :
    0 < isokineticThermalEnergy m n := by
  rcases mul_pos_iff.mp hc with h | h
  · exact div_pos h.1 h.2
  · exact div_pos_of_neg_of_neg h.1 h.2

/-- Under strict compensation the two channels have equal rates at the crossover. -/
theorem selectivityRatio_eq_one_at_isokinetic
    (hc : 0 < (barrier m - barrier n) * Real.log (prefactor m / prefactor n)) :
    selectivityRatio m n (isokineticThermalEnergy m n) = 1 := by
  have ht := isokineticThermalEnergy_pos m n hc
  have hb := left_ne_zero_of_mul hc.ne'
  rw [← Real.exp_log (selectivityRatio_pos m n ht), log_selectivityRatio_eq m n ht,
    isokineticThermalEnergy, div_div_eq_mul_div, mul_div_cancel_left₀ _ hb, sub_self,
    Real.exp_zero]

/-- Strict compensation excludes equal barriers and gives a unique positive crossover. -/
theorem existsUnique_isokineticThermalEnergy
    (hc : 0 < (barrier m - barrier n) * Real.log (prefactor m / prefactor n)) :
    ∃! rt : ℝ, 0 < rt ∧ rate m rt = rate n rt := by
  have ht := isokineticThermalEnergy_pos m n hc
  refine ⟨_, ⟨ht, (div_eq_one_iff_eq (rate_pos n ht).ne').mp
    (selectivityRatio_eq_one_at_isokinetic m n hc)⟩, ?_⟩
  rintro x ⟨hx, he⟩
  have h := log_selectivityRatio_eq m n hx
  rw [selectivityRatio, he, div_self (rate_pos n hx).ne', Real.log_one] at h
  rw [isokineticThermalEnergy, sub_eq_zero.mp h.symm, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (left_ne_zero_of_mul hc.ne')]

end

open Chemlib.Foundations.Premises

/-- Evaluate a law with a molar barrier at an absolute temperature. -/
def molarRate {α : Type*} [ActivatedRateLaw α] (m : α) (r : GasConstant)
    (t : PositiveTemperature) : ℝ := rate m (r.R * t.T)

/-- Positive gas constant and temperature give a positive molar rate. -/
theorem molarRate_pos {α : Type*} [ActivatedRateLaw α] (m : α) (r : GasConstant)
    (t : PositiveTemperature) : 0 < molarRate m r t :=
  rate_pos m (mul_pos r.R_pos t.T_pos)

variable {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β] (m : α) (n : β)

/-- A molar activated process has positive rate at any thermal state. -/
theorem rate_pos_of_thermalState (s : ThermalState) : 0 < rate m (s.R * s.T) :=
  rate_pos m (mul_pos s.R_pos s.T_pos)

/-- The log rate uses the molar thermal scale of the state. -/
theorem log_rate_eq_of_thermalState (s : ThermalState) :
    Real.log (rate m (s.R * s.T)) = Real.log (prefactor m) - barrier m / (s.R * s.T) :=
  log_rate_eq m (mul_pos s.R_pos s.T_pos)

/-- The molar barrier difference controls log selectivity at a shared thermal state. -/
theorem log_selectivityRatio_eq_of_thermalState (s : ThermalState) :
    Real.log (selectivityRatio m n (s.R * s.T)) =
      Real.log (prefactor m / prefactor n) - (barrier m - barrier n) / (s.R * s.T) :=
  log_selectivityRatio_eq m n (mul_pos s.R_pos s.T_pos)

open Chemlib.Foundations.Units in
/-- A positive molar thermal energy gives a positive rate for a molar barrier. -/
theorem rate_pos_of_molarEnergy (q : Quantity MolarEnergy) (hq : 0 < q.value) :
    0 < rate m q.value :=
  rate_pos m hq

end

end Chemlib.Kinetics.ActivatedRateClass
