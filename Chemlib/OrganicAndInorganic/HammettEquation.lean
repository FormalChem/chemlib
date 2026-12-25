/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.Meta.ThermoTactics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets

/-!
# Hammett substituent constants and the linear free-energy relation

For one reaction series at fixed solvent and temperature, the base-ten logarithm of the
rate ratio `k_X / k_H` relative to the unsubstituted reference is linear in the substituent
constant `σ`, with slope `ρ`, the sensitivity of the series. The substituent constant is
defined against the ionisation equilibrium of benzoic acids in water at 25 °C:
`σ_X = log₁₀(K_X / K_H)`, where `K_X` and `K_H` are the acid dissociation constants of the
substituted and unsubstituted benzoic acid. Because the activation free-energy difference is
`ΔG‡_X - ΔG‡_H = -R T log(k_X / k_H)`, the same linearity is a linear free-energy relation.
Only positive rate ratios of rates measured in the same units enter the statements, so no
logarithm is ever taken of a dimensionful quantity. With `ρ' := -(log 10) R T ρ`, the
catalogue form `ΔG‡_X - ΔG‡_H = ρ' σ` is the same statement; a positive product `ρ σ` lowers
the barrier (`ΔG‡_X < ΔG‡_H`) and a negative product raises it. The model covers one series
in one solvent: meta/para additivity holds only to first order, and steric and through-space
effects are excluded.

## Physical scope

- **Dimensions and positivity:** `R` (J·mol⁻¹·K⁻¹) and `T` (K) are positive constants.
  `kh` is the strictly positive reference rate or equilibrium constant (carrying the units of
  the measured rate or equilibrium constant), while `rho` and `sigma` are dimensionless real
  parameters.
- **Model choices:** Empirical linear free-energy correlation
  `rateRatio rho sigma = Real.exp (Real.log 10 * rho * sigma)` linking substituent sensitivity
  to −RT ln(k_X/k_H).
- **Validity window:** Constant-mechanism aromatic reaction series without steric disruption.
  The formalized theorems impose no small-magnitude cutoff on |rho · sigma|.
- **Failure modes:** A change in the rate-determining step can break linearity of the measured
  log rate ratio in sigma. The algebraic identities `rateRatio_pos` and `hammett_relation` still
  hold for all real `rho` and `sigma`, and `rateRatio_zero` gives ratio `1` at `sigma = 0` for
  all real `rho`.
-/

@[expose] public section

namespace Chemlib.OrganicAndInorganic.HammettEquation

noncomputable section

/-- Base-ten logarithm as a real-valued function. -/
noncomputable def log10 (x : ℝ) : ℝ := Real.log x / Real.log 10

/-- Rate ratio relative to the reference substituent, `k / k₀ = 10 ^ (ρ σ)`. -/
noncomputable def rateRatio (rho sigma : ℝ) : ℝ := Real.exp (Real.log 10 * rho * sigma)

/-- Substituent constant read off an equilibrium ratio `K_X / K_H`. -/
noncomputable def sigmaFromRatio (ratio : ℝ) : ℝ := log10 ratio

/-- Activation free-energy difference relative to the reference, `-R T log(k_X / k_H)`. -/
noncomputable def freeEnergyDifference (R T kx kh : ℝ) : ℝ := -R * T * Real.log (kx / kh)

/-- The Hammett prediction for the activation free-energy difference, `-(log 10) R T ρ σ`. -/
noncomputable def deltaG (R T rho sigma : ℝ) : ℝ := -(Real.log 10) * R * T * rho * sigma

theorem log10_exp (x : ℝ) : log10 (Real.exp (Real.log 10 * x)) = x := by
  have h : Real.log 10 ≠ 0 := by
    have hpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    exact hpos.ne'
  unfold log10
  rw [Real.log_exp]
  field_simp

theorem rateRatio_pos (rho sigma : ℝ) : 0 < rateRatio rho sigma :=
  Real.exp_pos _

theorem rateRatio_zero (rho : ℝ) : rateRatio rho 0 = 1 := by
  simp [rateRatio]

theorem hammett_relation (rho sigma : ℝ) : log10 (rateRatio rho sigma) = rho * sigma := by
  unfold rateRatio
  rw [show Real.log 10 * rho * sigma = Real.log 10 * (rho * sigma) from by ring]
  exact log10_exp _

/-- The Hammett law for two positive rates measured in the same units. -/
theorem hammett_relation_of_rates (rho sigma kx kh : ℝ) (hkx : 0 < kx) (hh : 0 < kh)
    (hxr : kx = kh * rateRatio rho sigma) :
    log10 (kx / kh) = rho * sigma ∧ 0 < kx / kh :=
  ⟨by rw [hxr, mul_div_cancel_left₀ _ hh.ne', hammett_relation], div_pos hkx hh⟩

/-- The Hammett rate law and the activation free-energy relation are equivalent for
positive rates: `log₁₀(k_X/k_H) = ρ σ` if and only if
`-R T log(k_X/k_H) = -(log 10) R T ρ σ`. -/
theorem hammett_iff_freeEnergy {R T rho sigma kx kh : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hx : 0 < kx) (hh : 0 < kh) :
    log10 (kx / kh) = rho * sigma ↔
      freeEnergyDifference R T kx kh = deltaG R T rho sigma := by
  have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos : kx / kh ≠ 0 := (div_pos hx hh).ne'
  constructor
  · intro h
    have h' : Real.log (kx / kh) = Real.log 10 * (rho * sigma) := by
      unfold log10 at h
      field_simp [hpos] at h
      linarith [h]
    unfold freeEnergyDifference deltaG
    rw [h']
    ring
  · intro h
    unfold freeEnergyDifference deltaG at h
    have h' : Real.log (kx / kh) = Real.log 10 * (rho * sigma) := by
      field_simp [hpos] at h
      linarith [h]
    unfold log10
    rw [h']
    field_simp

/-- A positive product `ρ σ` lowers the activation barrier relative to the reference. -/
theorem barrier_lowered_iff {R T rho sigma : ℝ} (hR : 0 < R) (hT : 0 < T) :
    deltaG R T rho sigma < 0 ↔ 0 < rho * sigma := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 10 * (R * T) := mul_pos hlog (mul_pos hR hT)
  unfold deltaG
  constructor
  · intro h
    have h' : 0 < (Real.log 10 * (R * T)) * (rho * sigma) := by
      nlinarith [h]
    exact (mul_pos_iff_of_pos_left hc).mp h'
  · intro h
    have h' : 0 < (Real.log 10 * (R * T)) * (rho * sigma) := mul_pos hc h
    nlinarith [h']

theorem sigmaFromRatio_mul (Kx Kh : ℝ) (hx : 0 < Kx) (hh : 0 < Kh) :
    sigmaFromRatio (Kx / Kh) = sigmaFromRatio Kx - sigmaFromRatio Kh := by
  unfold sigmaFromRatio log10
  rw [Real.log_div hx.ne' hh.ne']
  ring

theorem sigmaFromRatio_one : sigmaFromRatio 1 = 0 := by
  simp [sigmaFromRatio, log10]

theorem sigmaFromRatio_pos_iff {Kx Kh : ℝ} (hx : 0 < Kx) (hh : 0 < Kh) :
    0 < sigmaFromRatio (Kx / Kh) ↔ Kh < Kx := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold sigmaFromRatio log10
  rw [div_pos_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · have h2 := (lt_div_iff₀ hh).mp ((Real.log_pos_iff (by positivity)).mp h1)
      simpa using h2
    · exact absurd h2 (not_lt.mpr hlog.le)
  · intro h
    refine Or.inl ⟨(Real.log_pos_iff (by positivity)).mpr ?_, hlog⟩
    exact (lt_div_iff₀ hh).mpr (by simpa using h)

theorem sigmaFromRatio_swap {Kx Kh : ℝ} (hx : 0 < Kx) (hh : 0 < Kh) :
    sigmaFromRatio (Kh / Kx) = - sigmaFromRatio (Kx / Kh) := by
  unfold sigmaFromRatio log10
  rw [Real.log_div hh.ne' hx.ne', Real.log_div hx.ne' hh.ne']
  ring

theorem sigmaFromRatio_neg_iff {Kx Kh : ℝ} (hx : 0 < Kx) (hh : 0 < Kh) :
    sigmaFromRatio (Kx / Kh) < 0 ↔ Kx < Kh := by
  have hswap := sigmaFromRatio_swap (Kx := Kx) (Kh := Kh) hx hh
  have hneg : sigmaFromRatio (Kx / Kh) = - sigmaFromRatio (Kh / Kx) := by
    rw [hswap, neg_neg]
  rw [hneg, neg_lt_zero]
  exact sigmaFromRatio_pos_iff (Kx := Kh) (Kh := Kx) hh hx

theorem rateRatio_strictMono (rho : ℝ) (hrho : 0 < rho) : StrictMono (rateRatio rho) := by
  intro a b hab
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold rateRatio
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (mul_pos hlog hrho))

theorem rateRatio_strictAnti (rho : ℝ) (hrho : rho < 0) : StrictAnti (rateRatio rho) := by
  intro a b hab
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold rateRatio
  have hpos : Real.log 10 * rho < 0 := mul_neg_of_pos_of_neg hlog hrho
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab hpos)

theorem rateRatio_add (rho sigma₁ sigma₂ : ℝ) :
    rateRatio rho (sigma₁ + sigma₂) = rateRatio rho sigma₁ * rateRatio rho sigma₂ := by
  unfold rateRatio
  rw [← Real.exp_add]
  ring_nf

open Chemlib.Foundations.Premises

/-- At positive temperature the substituent lowers the barrier exactly when ρσ is positive. -/
@[chemlib_simp] theorem thermal_barrier_lowered_iff (state : ThermalState) (ρ σ : ℝ) :
    deltaG state.R state.T ρ σ < 0 ↔ 0 < ρ * σ :=
  barrier_lowered_iff state.R_pos state.T_pos

/-- Eyring rate with unit transmission coefficient and molar activation energy. -/
def eyringRate (s : ThermalState) (b : BoltzmannConstant) (p : PlanckConstant) (G : ℝ) : ℝ :=
  b.kB * s.T / p.h * Real.exp (-G / (s.R * s.T))

/-- A shared Eyring prefactor cancels, leaving only the change in activation energy. -/
theorem eyringRatio (s : ThermalState) (b : BoltzmannConstant) (p : PlanckConstant)
    (G G₀ : ℝ) :
    eyringRate s b p G / eyringRate s b p G₀ = Real.exp ((G₀ - G) / (s.R * s.T)) := by
  have h := div_pos (mul_pos b.kB_pos s.T_pos) p.h_pos
  unfold eyringRate
  rw [mul_div_mul_left _ _ h.ne', ← Real.exp_sub, ← sub_div, neg_sub_neg]

/-- A linear perturbation of the activation barrier gives the Hammett rate ratio. -/
theorem eyringRatio_eq_rateRatio (s : ThermalState) (b : BoltzmannConstant)
    (p : PlanckConstant) {G G₀ ρ σ : ℝ}
    (hG : G = G₀ - ρ * σ * s.R * s.T * Real.log 10) :
    eyringRate s b p G / eyringRate s b p G₀ = rateRatio ρ σ := by
  rw [eyringRatio, hG, sub_sub_cancel, rateRatio]
  congr 1
  field_simp [s.R_pos.ne', s.T_pos.ne']

/-- Natural logarithm of the Eyring rate ratio under a Hammett perturbation. -/
theorem ln_eyringRatio (s : ThermalState) (b : BoltzmannConstant) (p : PlanckConstant)
    {G G₀ ρ σ : ℝ} (hG : G = G₀ - ρ * σ * s.R * s.T * Real.log 10) :
    Real.log (eyringRate s b p G / eyringRate s b p G₀) = ρ * σ * Real.log 10 := by
  rw [eyringRatio_eq_rateRatio s b p hG, rateRatio, Real.log_exp]
  ring

/-- Decimal logarithm of the Eyring rate ratio recovers the Hammett equation. -/
theorem log10_eyringRatio (s : ThermalState) (b : BoltzmannConstant) (p : PlanckConstant)
    {G G₀ ρ σ : ℝ} (hG : G = G₀ - ρ * σ * s.R * s.T * Real.log 10) :
    log10 (eyringRate s b p G / eyringRate s b p G₀) = ρ * σ := by
  rw [eyringRatio_eq_rateRatio s b p hG, hammett_relation]

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- First-order rate after substituent correction relative to the parent. -/
noncomputable def substitutedRate (ρ σ : ℝ)
    (parent : Quantity Frequency) : Quantity Frequency :=
  Quantity.cast (by dim_eq) ((⟨rateRatio ρ σ⟩ : Quantity Dimensionless) * parent)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem substitutedRate_value (ρ σ : ℝ)
    (parent : Quantity Frequency) :
    (substitutedRate ρ σ parent).value = (rateRatio ρ σ) * parent.value := by
  simp only [substitutedRate, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem substitutedRate_toUnits (u : UnitScale) (ρ σ : ℝ)
    (parent : Quantity Frequency) :
    toUnits u (substitutedRate ρ σ parent) =
      (rateRatio ρ σ) * toUnits u parent := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [substitutedRate_value]
  chemlib_units

open Chemlib.Foundations.Premises Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

/-- The Hammett slope constraint for activated channels fixes their free-energy difference. -/
theorem activated_hammett_iff {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (b : β) (s : ThermalState) (ρ σ : ℝ) :
    log10 (selectivityRatio a b (s.R * s.T)) = ρ * σ ↔
      freeEnergyDifference s.R s.T (rate a (s.R * s.T)) (rate b (s.R * s.T)) =
        deltaG s.R s.T ρ σ :=
  hammett_iff_freeEnergy s.R_pos s.T_pos (rate_pos a (mul_pos s.R_pos s.T_pos))
    (rate_pos b (mul_pos s.R_pos s.T_pos))

end Chemlib.OrganicAndInorganic.HammettEquation
