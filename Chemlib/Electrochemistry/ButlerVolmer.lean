/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Electrochemistry.ElectrochemicalPotential
public import Chemlib.Kinetics.TransitionStateTheory
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Chemlib.Bridges.StoichiometricSystemInterface
public import Chemlib.Foundations.QuantityBridge

/-!
# Butler–Volmer current and overpotential

A single charge-transfer step has a common equilibrium barrier and Eyring prefactor.
The transition state responds linearly to overpotential. Its effective charge relative to
the initial state is `-alpha * n` for oxidation and `(1 - alpha) * n` for reduction.
The common reactive amount per area `Γ` converts each rate constant into a molar flux.
Multiplying the flux difference by `n F` gives anodic-positive current density.

For positive electrode and thermal parameters, `f = n F / (R T)` is an inverse voltage.
The physical range is `0 < alpha < 1`, although the factorization holds for all real
coefficients. The logarithmic slopes use natural logarithms of current magnitudes.
The limits describe charge-transfer control with fixed activities and no transport losses.

## Physical scope

- **Physical idealizations**: Single charge-transfer step at an electrode with a common
  equilibrium barrier and Eyring prefactor, linear transition-state response to
  overpotential, transfer coefficient `alpha`, and anodic-positive current density
  `bvCurrent = bvForward - bvReverse`.
- **Validity regime**: Positive electrode and thermal parameters give `f = n F / (R T) > 0`;
  the physical range is `0 < alpha < 1`, with fixed activities and no transport losses.
- **Failure modes**: Mass-transport limitation, multistep mechanisms, a changing transfer
  coefficient and nonpositive `n`, `F`, `R`, `T` lie outside the model; strict monotonicity
  requires `0 < alpha < 1` and positive exchange current and `f`.
- **Regime-independent results**: `bv_ratio`, `bvCurrent_eq_zero_iff`,
  `hasDerivAt_bvCurrent_zero` (small-signal conductance independent of `alpha`),
  `bvEyringCurrent_eq`, `bv_barriers_eq_iff`, `bvCurrent_resistance` and the anodic and
  cathodic logarithmic-slope limits.
-/

@[expose] public section

namespace Chemlib.Electrochemistry

noncomputable section

/-- Forward Butler–Volmer rate coefficient at overpotential `eta`. -/
def bvForward (k0 alpha f eta : ℝ) := k0 * Real.exp (alpha * f * eta)

/-- Reverse Butler–Volmer rate coefficient at overpotential `eta`. -/
def bvReverse (k0 alpha f eta : ℝ) := k0 * Real.exp (-(1 - alpha) * f * eta)

/-- At zero overpotential the forward branch equals its reference rate. -/
@[simp, chemlib_simp]
theorem bvForward_zero_eta (k0 alpha f : ℝ) : bvForward k0 alpha f 0 = k0 := by simp [bvForward]

/-- At zero overpotential the reverse branch equals its reference rate. -/
@[simp, chemlib_simp]
theorem bvReverse_zero_eta (k0 alpha f : ℝ) : bvReverse k0 alpha f 0 = k0 := by simp [bvReverse]

/-- A zero forward prefactor suppresses the forward branch. -/
@[simp, chemlib_simp]
theorem bvForward_zero_k0 (alpha f eta : ℝ) : bvForward 0 alpha f eta = 0 := by simp [bvForward]

/-- A zero reverse prefactor suppresses the reverse branch. -/
@[simp, chemlib_simp]
theorem bvReverse_zero_k0 (alpha f eta : ℝ) : bvReverse 0 alpha f eta = 0 := by simp [bvReverse]

/-- The forward branch is nondecreasing in overpotential. -/
@[gcongr] theorem bvForward_le_bvForward_of_eta {k0 alpha f eta₁ eta₂ : ℝ}
    (hk : 0 ≤ k0) (haf : 0 ≤ alpha * f) (h : eta₁ ≤ eta₂) :
    bvForward k0 alpha f eta₁ ≤ bvForward k0 alpha f eta₂ :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h haf)) hk

/-- The reverse branch is nonincreasing in overpotential. -/
@[gcongr] theorem bvReverse_le_bvReverse_of_eta {k0 alpha f eta₁ eta₂ : ℝ}
    (hk : 0 ≤ k0) (haf : 0 ≤ (1 - alpha) * f) (h : eta₂ ≤ eta₁) :
    bvReverse k0 alpha f eta₁ ≤ bvReverse k0 alpha f eta₂ := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hk
  rw [neg_mul]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr haf)

/-- A positive forward prefactor gives a positive forward rate. -/
theorem bvForward_pos {k0 : ℝ} (hk : 0 < k0) (alpha f eta : ℝ) :
    0 < bvForward k0 alpha f eta := mul_pos hk (Real.exp_pos _)

/-- A positive reverse prefactor gives a positive reverse rate. -/
theorem bvReverse_pos {k0 : ℝ} (hk : 0 < k0) (alpha f eta : ℝ) :
    0 < bvReverse k0 alpha f eta := mul_pos hk (Real.exp_pos _)

/-- The branch ratio cancels the transfer coefficient. -/
theorem bv_ratio (kp km alpha f eta : ℝ) :
    bvForward kp alpha f eta / bvReverse km alpha f eta = (kp / km) * Real.exp (f * eta) := by
  unfold bvForward bvReverse
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Net current, positive in the anodic direction. -/
def bvCurrent (i0 alpha f eta : ℝ) : ℝ := bvForward i0 alpha f eta - bvReverse i0 alpha f eta

/-- Zero exchange current gives zero net current. -/
@[simp, chemlib_simp]
theorem bvCurrent_zero_i0 (alpha f eta : ℝ) : bvCurrent 0 alpha f eta = 0 := by simp [bvCurrent]

/-- The two branches balance at zero overpotential. -/
@[simp, chemlib_simp] theorem bvCurrent_zero (i0 alpha f : ℝ) : bvCurrent i0 alpha f 0 = 0 := by
  simp [bvCurrent]

/-- Net current increases strictly with overpotential. -/
theorem bvCurrent_strictMono {i0 alpha f : ℝ} (hi : 0 < i0) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hf : 0 < f) : StrictMono (bvCurrent i0 alpha f) := by
  intro x y hxy
  exact sub_lt_sub
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hxy (mul_pos ha hf))) hi)
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left hxy
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr ha1)) hf))) hi)

/-- Ordered overpotentials give ordered currents. -/
@[gcongr] theorem bvCurrent_le_bvCurrent_of_eta {i0 alpha f eta₁ eta₂ : ℝ}
    (hi : 0 < i0) (ha : 0 < alpha) (ha1 : alpha < 1) (hf : 0 < f) (h : eta₁ ≤ eta₂) :
    bvCurrent i0 alpha f eta₁ ≤ bvCurrent i0 alpha f eta₂ :=
  (bvCurrent_strictMono hi ha ha1 hf).monotone h

/-- A strict increase in overpotential raises the current. -/
@[gcongr] theorem bvCurrent_lt_bvCurrent_of_eta {i0 alpha f eta₁ eta₂ : ℝ}
    (hi : 0 < i0) (ha : 0 < alpha) (ha1 : alpha < 1) (hf : 0 < f) (h : eta₁ < eta₂) :
    bvCurrent i0 alpha f eta₁ < bvCurrent i0 alpha f eta₂ :=
  bvCurrent_strictMono hi ha ha1 hf h

/-- Only zero overpotential yields zero net current. -/
theorem bvCurrent_eq_zero_iff {i0 alpha f eta : ℝ} (hi : 0 < i0) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hf : 0 < f) : bvCurrent i0 alpha f eta = 0 ↔ eta = 0 := by
  simpa only [bvCurrent_zero] using
    (bvCurrent_strictMono hi ha ha1 hf).injective.eq_iff (a := eta) (b := 0)

/-- The small-signal conductance at equilibrium is independent of the transfer coefficient. -/
theorem hasDerivAt_bvCurrent_zero (i0 alpha f : ℝ) :
    HasDerivAt (bvCurrent i0 alpha f) (i0 * f) 0 := by
  have branch (a : ℝ) :
      HasDerivAt (fun eta => i0 * Real.exp (a * eta)) (i0 * a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).exp.const_mul i0)
  apply ((branch (alpha * f)).fun_sub (branch (-(1 - alpha) * f))).congr_deriv
  ring

/-- Exact relative error with the anodic Tafel branch as the reference current. -/
theorem bvCurrent_anodic_rel_error {i0 : ℝ} (hi : 0 < i0) (alpha f eta : ℝ) :
    |bvCurrent i0 alpha f eta / bvForward i0 alpha f eta - 1| = Real.exp (-f * eta) := by
  have hp := bvForward_pos hi alpha f eta
  rw [bvCurrent, sub_div, div_self hp.ne', sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_pos (div_pos (bvReverse_pos hi alpha f eta) hp)]
  unfold bvForward bvReverse
  rw [mul_div_mul_left _ _ hi.ne', ← Real.exp_sub]
  congr 1
  ring

open Chemlib.Kinetics.TransitionStateTheory (eyringRate)
open ElectrochemicalPotential (electrochem)
open Filter Topology

/-- Anodic and cathodic barriers coincide exactly at zero bias. -/
theorem bv_barriers_eq_iff {n F : ℝ} (hn : 0 < n) (hF : 0 < F) (G alpha eta : ℝ) :
    electrochem G (-alpha * n) F eta = electrochem G ((1 - alpha) * n) F eta ↔
      eta = 0 := by
  rw [← sub_eq_zero, show electrochem G (-alpha * n) F eta -
      electrochem G ((1 - alpha) * n) F eta = -(n * F) * eta by unfold electrochem; ring]
  exact mul_eq_zero.trans (or_iff_right (neg_ne_zero.mpr (mul_pos hn hF).ne'))

/-- Electrical work shifts the Eyring exponent by the reduced overpotential. -/
theorem bv_eyring_shift (trans kB planck R T G a n F eta : ℝ) :
    eyringRate trans kB planck R T (electrochem G (-a * n) F eta) =
      eyringRate trans kB planck R T G * Real.exp (a * (n * F / (R * T)) * eta) := by
  unfold eyringRate electrochem
  rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  congr 2
  ring

/-- Equality of the two Eyring rates characterizes equilibrium for a nonzero prefactor. -/
theorem bv_eyring_rates_eq_iff {trans kB planck R T n F : ℝ}
    (hp : 0 < trans * kB / planck * T) (hRT : 0 < R * T) (hn : 0 < n) (hF : 0 < F)
    (G alpha eta : ℝ) :
    eyringRate trans kB planck R T (electrochem G (-alpha * n) F eta) =
      eyringRate trans kB planck R T (electrochem G ((1 - alpha) * n) F eta) ↔
      eta = 0 := by
  rw [eyringRate, eyringRate, mul_right_inj' hp.ne', Real.exp_eq_exp, neg_inj,
    div_left_inj₀ hRT.ne', bv_barriers_eq_iff hn hF]

/-- The one-way equilibrium current density for a reactive amount per area `Γ`. -/
def bvExchangeCurrent (trans kB planck R T G n F Γ : ℝ) : ℝ :=
  n * F * Γ * eyringRate trans kB planck R T G

/-- Faradaic current density obtained directly from the two transition-state fluxes. -/
def bvEyringCurrent (trans kB planck R T G n F Γ alpha eta : ℝ) : ℝ :=
  n * F * Γ * (eyringRate trans kB planck R T (electrochem G (-alpha * n) F eta) -
    eyringRate trans kB planck R T (electrochem G ((1 - alpha) * n) F eta))

/-- The single-step law for arbitrary transfer coefficient. -/
theorem bvEyringCurrent_eq (trans kB planck R T G n F Γ alpha eta : ℝ) :
    bvEyringCurrent trans kB planck R T G n F Γ alpha eta =
      bvCurrent (bvExchangeCurrent trans kB planck R T G n F Γ) alpha (n * F / (R * T)) eta := by
  unfold bvEyringCurrent bvCurrent bvExchangeCurrent bvForward bvReverse
  have hc := bv_eyring_shift trans kB planck R T G (-(1 - alpha)) n F eta
  rw [neg_neg] at hc
  rw [bv_eyring_shift, hc, mul_sub, ← mul_assoc, ← mul_assoc]

/-- Equal sharing of electrical work gives symmetric Butler–Volmer kinetics. -/
theorem bvEyringCurrent_symmetric (trans kB planck R T G n F Γ eta : ℝ) :
    bvEyringCurrent trans kB planck R T G n F Γ (1 / 2) eta =
      bvCurrent (bvExchangeCurrent trans kB planck R T G n F Γ) (1 / 2) (n * F / (R * T)) eta :=
  bvEyringCurrent_eq ..

/-- With positive reactive loading and prefactor, only zero bias gives zero current. -/
theorem bvEyringCurrent_eq_zero_iff {trans kB planck R T n F Γ : ℝ}
    (hp : 0 < trans * kB / planck * T) (hRT : 0 < R * T) (hn : 0 < n) (hF : 0 < F)
    (hΓ : 0 < Γ) (G alpha eta : ℝ) :
    bvEyringCurrent trans kB planck R T G n F Γ alpha eta = 0 ↔ eta = 0 := by
  rw [bvEyringCurrent, mul_eq_zero, or_iff_right (mul_pos (mul_pos hn hF) hΓ).ne',
    sub_eq_zero, bv_eyring_rates_eq_iff hp hRT hn hF]

/-- Polarization resistance as the limiting ratio of overpotential to current density. -/
theorem bvCurrent_resistance {i0 n F R T : ℝ} (hi : 0 < i0) (hn : 0 < n) (hF : 0 < F)
    (hRT : 0 < R * T) (alpha : ℝ) :
    Tendsto (fun eta => eta / bvCurrent i0 alpha (n * F / (R * T)) eta)
      (𝓝[≠] 0) (𝓝 (R * T / (n * F * i0))) := by
  have h := (hasDerivAt_bvCurrent_zero i0 alpha (n * F / (R * T))).tendsto_slope_zero
  have hp := mul_pos hi (div_pos (mul_pos hn hF) hRT)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.inv₀ hp.ne'
/-- The dominant exponential determines the logarithmic slope of a difference. -/
private theorem logSlope_limit {l : Filter ℝ} {i a b : ℝ} (hi : 0 < i)
    (ht : Tendsto (fun x => Real.exp ((b - a) * x)) l (𝓝 0)) :
    Tendsto (deriv (fun x => Real.log (i * Real.exp (a * x) - i * Real.exp (b * x))))
      l (𝓝 a) := by
  have h := ((ht.const_mul b).const_sub a).div (ht.const_sub 1) (by norm_num)
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with x hx
  have he : Real.exp (b * x) = Real.exp (a * x) * Real.exp ((b - a) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hne : 1 - Real.exp ((b - a) * x) ≠ 0 := (sub_pos.mpr hx).ne'
  have hj : i * Real.exp (a * x) - i * Real.exp (b * x) ≠ 0 := by
    rw [he, ← mul_assoc, ← mul_one_sub]
    exact mul_ne_zero (mul_pos hi (Real.exp_pos _)).ne' hne
  have hd (c : ℝ) := ((hasDerivAt_const_mul (x := x) c).exp.const_mul i)
  rw [((hd a).fun_sub (hd b) |>.log hj).deriv]
  dsimp
  rw [he]
  field_simp

/-- Natural-log slope of the current magnitude at large positive overpotential. -/
theorem bvCurrent_anodic_logSlope {i0 f : ℝ} (hi : 0 < i0) (hf : 0 < f) (alpha : ℝ) :
    Tendsto (deriv (fun eta => Real.log |bvCurrent i0 alpha f eta|)) atTop
      (𝓝 (alpha * f)) := by
  simp only [Real.log_abs, bvCurrent, bvForward, bvReverse]
  apply logSlope_limit hi
  rw [show -(1 - alpha) * f - alpha * f = -f by ring]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hf))

/-- Natural-log slope of the current magnitude at large negative overpotential. -/
theorem bvCurrent_cathodic_logSlope {i0 f : ℝ} (hi : 0 < i0) (hf : 0 < f) (alpha : ℝ) :
    Tendsto (deriv (fun eta => Real.log |bvCurrent i0 alpha f eta|)) atBot
      (𝓝 (-(1 - alpha) * f)) := by
  have swap (x y : ℝ) : Real.log |x - y| = Real.log (y - x) := by
    rw [abs_sub_comm, Real.log_abs]
  simp only [bvCurrent, swap, bvForward, bvReverse]
  apply logSlope_limit hi
  rw [show alpha * f - -(1 - alpha) * f = f by ring]
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hf).mpr tendsto_id)

open Chemlib.Foundations.Premises

/-- At a positive thermal voltage the only current zero is equilibrium. -/
theorem bvCurrent_thermal_eq_zero_iff (s : ThermalState) (f : FaradayConstant)
    {i alpha n eta : ℝ} (hi : 0 < i) (ha : 0 < alpha) (ha' : alpha < 1) (hn : 0 < n) :
    bvCurrent i alpha (n * f.F / (s.R * s.T)) eta = 0 ↔ eta = 0 :=
  bvCurrent_eq_zero_iff hi ha ha' (div_pos (mul_pos hn f.F_pos) (mul_pos s.R_pos s.T_pos))

/-- At equilibrium the two Eyring fluxes cancel. -/
@[chemlib_simp] theorem bvEyringCurrent_zero (s : ThermalState) (f : FaradayConstant)
    (k : BoltzmannConstant) (h : PlanckConstant) (trans G n Γ alpha : ℝ) :
    bvEyringCurrent trans k.kB h.h s.R s.T G n f.F Γ alpha 0 = 0 := by
  rw [bvEyringCurrent_eq, bvCurrent_zero]

open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

/-- Equal prefactors and a barrier gap of nFη give the Butler–Volmer branch ratio. -/
theorem bv_ratio_of_barrier_gap {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (c : β) (n F η : ℝ) {rt : ℝ} (hrt : 0 < rt)
    (hk : prefactor a = prefactor c) (hg : barrier c - barrier a = n * F * η) :
    rate a rt / rate c rt = Real.exp (n * F / rt * η) := by
  change selectivityRatio a c rt = _
  rw [selectivityRatio_eq_exp a c hrt, hk, div_self (prefactor_pos c).ne', one_mul,
    neg_sub, hg, div_mul_eq_mul_div]

open Chemlib.Foundations

/-- A single electrode step converts current to molar extent rate by Faraday's law.
The resulting source is the unit reaction column scaled by the signed turnover. -/
theorem bv_species_source {M S : Type*} [StoichiometricSystem M S Unit] (m : M)
    (s : ThermalState) (f : FaradayConstant) (i₀ α η : ℝ) {n : ℝ} (hn : 0 < n) :
    let i := bvCurrent i₀ α (n * f.F / (s.R * s.T)) η
    (n * f.F) • StoichiometricSystem.change m (fun _ : Unit => i / (n * f.F)) =
      i • StoichiometricSystem.change m (fun _ : Unit => 1) := by
  intro i
  rw [← StoichiometricSystem.change_smul, ← StoichiometricSystem.change_smul]
  congr 1
  funext r
  simp [mul_div_cancel₀ _ (mul_pos hn f.F_pos).ne']

/-- With nonzero exchange current and voltage scale, the branch ratio alone fixes
the current zero, even without bounds on the transfer coefficient. -/
theorem bvCurrent_zero_iff_of_pos {i₀ f : ℝ} (hi : 0 < i₀) (hf : 0 < f) (α η : ℝ) :
    bvCurrent i₀ α f η = 0 ↔ η = 0 := by
  rw [bvCurrent, sub_eq_zero, ← div_eq_one_iff_eq (bvReverse_pos hi α f η).ne',
    bv_ratio, div_self hi.ne', one_mul, Real.exp_eq_one_iff, mul_eq_zero,
    or_iff_right hf.ne']

open Units

/-- The product of molar charge and overpotential is a molar energy. -/
@[chemlib_simp] theorem bvBias_value (n : ℝ) (F : Quantity MolarCharge)
    (η : Quantity ElectricPotential) :
    (Quantity.cast (e := MolarEnergy) (by dim_eq) ((n • F) * η)).value =
      n * F.value * η.value := rfl

end
end Chemlib.Electrochemistry
