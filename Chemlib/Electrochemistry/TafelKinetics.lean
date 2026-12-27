/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.Electrochemistry.InterfaceKinetics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units

/-!
# Tafel asymptotics of electrode kinetics

At large anodic overpotential the reverse branch of the Butler-Volmer current becomes negligible,
so the net current approaches the forward branch and the logarithm of the current measured against
a positive reference current is affine in the overpotential, with the logarithm of the exchange
current over the reference current as the intercept. The slope of the Tafel line is the
overpotential increment that multiplies the current by ten, and it is the only such increment: the
forward branch is multiplied by ten if and only if the increment equals that slope. The slope
equals the gas constant times temperature times the natural logarithm of ten divided by the
transfer coefficient and the Faraday constant; it decreases with the transfer coefficient and
increases with temperature. The exchange current is recovered from the intercept because that
intercept is the logarithm of the exchange current over the positive reference current, and the
reverse branch decreases strictly with the overpotential once the transfer coefficient is below
one. The relative error of the asymptotic branch is bounded by an explicit exponential at every
overpotential above a stated threshold. One-electron single-step kinetics with a constant transfer
coefficient and no mass transport is assumed; multistep mechanisms with a shifting
rate-determining step, porous electrodes and bubble coverage are excluded, and the current is
written in arbitrary units so that only dimensionless current ratios are used.

## Physical scope

- **Physical idealizations**: One-electron single-step Butler–Volmer kinetics with a
  constant transfer coefficient `alpha` and exchange current `k0`; current is written in
  arbitrary units so only dimensionless current ratios appear.
- **Validity regime**: Positive exchange current and `F`, `R`, `T`; the anodic Tafel
  approximation applies as `f * η` tends to positive infinity, and at equilibrium the two
  current branches cancel. The reverse branch decreases strictly with overpotential when
  `0 < alpha < 1`.
- **Failure modes**: Multistep mechanisms with a shifting rate-determining step, mass
  transport, porous electrodes, bubble coverage, and `alpha = 0` (degenerate slope) or
  `alpha ≥ 1` lie outside the stated assumptions.
- **Regime-independent results**: `bvCurrent_eq_forward_scaled`, `bvCurrent_ratio_tendsto_one`,
  `reverse_branch_negligible`, `branches_intersect_at_zero`, `tafelLog_eq_affine`,
  `tafelSlope_eq`, `tafelLine_decade_shift`, `tafelLine_decade_shift_iff`,
  `exchangeCurrentFromIntercept_eq` and `tafelRelativeError_le`.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.TafelKinetics

noncomputable section
open Filter Topology

/-- Logarithm of a current ratio against a positive reference current; the argument is
dimensionless, so no dimensionful current is ever passed to a logarithm. -/
noncomputable def tafelLog (i iRef : ℝ) : ℝ := Real.log (i / iRef)

/-- Tafel slope in volts per decade: the overpotential increment that multiplies the forward
branch by ten. -/
noncomputable def tafelSlope (alpha f : ℝ) : ℝ := Real.log 10 / (alpha * f)

/-- Exchange current recovered from the intercept of the Tafel line at zero overpotential. -/
noncomputable def exchangeCurrentFromIntercept (iRef b : ℝ) : ℝ := iRef * Real.exp b

private theorem reverse_eq_forward_mul_decay (k0 alpha f eta : ℝ) :
    bvReverse k0 alpha f eta = bvForward k0 alpha f eta * Real.exp (-(f * eta)) := by
  unfold bvReverse bvForward
  rw [mul_assoc k0, ← Real.exp_add]
  congr 2
  ring

private theorem decay_tendsto_zero {f : ℝ} (hf : 0 < f) :
    Tendsto (fun eta : ℝ => Real.exp (-(f * eta))) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hf)

/-- Factor the forward branch out of the Butler–Volmer current. -/
theorem bvCurrent_eq_forward_scaled {k0 alpha f eta : ℝ} :
    bvCurrent k0 alpha f eta =
      Chemlib.Electrochemistry.bvForward k0 alpha f eta * (1 - Real.exp (-(f * eta))) := by
  rw [bvCurrent, reverse_eq_forward_mul_decay, mul_sub, mul_one]

/-- Positive overpotential drives a positive current. -/
theorem bvCurrent_pos {k0 alpha f eta : ℝ} (hk0 : 0 < k0) (hf : 0 < f) (heta : 0 < eta) :
    0 < bvCurrent k0 alpha f eta := by
  rw [bvCurrent_eq_forward_scaled]
  exact mul_pos (bvForward_pos hk0 _ _ _)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hf heta))))

private theorem net_div_forward {k0 alpha f eta : ℝ} (hk0 : 0 < k0) :
    bvCurrent k0 alpha f eta / bvForward k0 alpha f eta = 1 - Real.exp (-(f * eta)) := by
  rw [bvCurrent_eq_forward_scaled, mul_div_cancel_left₀ _ (bvForward_pos hk0 _ _ _).ne']

/-- The current approaches the forward branch in relative terms at high bias. -/
theorem bvCurrent_ratio_tendsto_one {k0 alpha f : ℝ} (hk0 : 0 < k0) (hf : 0 < f) :
    Tendsto
      (fun eta => bvCurrent k0 alpha f eta /
          Chemlib.Electrochemistry.bvForward k0 alpha f eta)
      atTop (nhds 1) := by
  simp only [net_div_forward hk0]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (decay_tendsto_zero hf)

/-- The reverse branch becomes negligible compared with the forward branch. -/
theorem reverse_branch_negligible {k0 alpha f : ℝ} (hf : 0 < f) :
    Tendsto
      (fun eta => Chemlib.Electrochemistry.bvReverse k0 alpha f eta /
        Chemlib.Electrochemistry.bvForward k0 alpha f eta) atTop (nhds 0) := by
  by_cases hk : k0 = 0
  · simp [hk, bvReverse, bvForward]
  · have hforward (eta : ℝ) : bvForward k0 alpha f eta ≠ 0 :=
      mul_ne_zero hk (Real.exp_ne_zero _)
    simp only [reverse_eq_forward_mul_decay, mul_div_cancel_left₀ _ (hforward _)]
    exact decay_tendsto_zero hf

/-- The reverse branch decreases strictly with the overpotential: the transfer coefficient below
one makes `1 - alpha` positive, which is exactly what turns the reverse-branch exponential into a
decreasing function of `eta`. -/
theorem reverse_branch_strictAnti_overpotential {k0 alpha f : ℝ} (hk0 : 0 < k0) (ha : alpha < 1)
    (hf : 0 < f) :
    StrictAnti (fun eta => Chemlib.Electrochemistry.bvReverse k0 alpha f eta) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hxy (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr ha)) hf))) hk0

/-- The anodic and cathodic branches meet at zero overpotential. -/
theorem branches_intersect_at_zero {k0 alpha f : ℝ} :
    Chemlib.Electrochemistry.bvForward k0 alpha f 0 =
      Chemlib.Electrochemistry.bvReverse k0 alpha f 0 := by simp [bvForward, bvReverse]

/-- The Tafel logarithm against an independent positive reference current is affine in the
overpotential, with the logarithm of the exchange current over the reference current as intercept.
-/
theorem tafelLog_eq_affine {k0 iRef alpha f eta : ℝ} (hk0 : 0 < k0) (hRef : 0 < iRef) :
    tafelLog (Chemlib.Electrochemistry.bvForward k0 alpha f eta) iRef =
      Real.log (k0 / iRef) + alpha * f * eta := by
  unfold tafelLog bvForward
  rw [mul_div_right_comm, Real.log_mul (div_pos hk0 hRef).ne' (Real.exp_ne_zero _), Real.log_exp]

/-- Restore the thermal voltage in the single-electron Tafel slope. -/
theorem tafelSlope_eq {alpha F R T : ℝ} (ha : 0 < alpha) (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    tafelSlope alpha (InterfaceKinetics.inverseThermalVoltage 1 F R T) =
      Real.log 10 * R * T / (alpha * F) := by
  rw [tafelSlope, InterfaceKinetics.inverseThermalVoltage, one_mul]
  field_simp

/-- Positive transfer and inverse voltage scales give a positive slope. -/
theorem tafelSlope_pos {alpha f : ℝ} (ha : 0 < alpha) (hf : 0 < f) : 0 < tafelSlope alpha f := by
  exact div_pos (Real.log_pos (by norm_num)) (mul_pos ha hf)

/-- Increasing the transfer coefficient lowers the Tafel slope. -/
theorem tafelSlope_strictAnti_transfer {f alpha1 alpha2 : ℝ} (hf : 0 < f) (h1 : 0 < alpha1)
    (h : alpha1 < alpha2) :
    tafelSlope alpha2 f < tafelSlope alpha1 f := by
  exact div_lt_div_of_pos_left (Real.log_pos (by norm_num)) (mul_pos h1 hf)
    (mul_lt_mul_of_pos_right h hf)

/-- Increasing the temperature raises the Tafel slope. -/
theorem tafelSlope_strictMono_temperature {alpha F R T1 T2 : ℝ} (ha : 0 < alpha) (hF : 0 < F)
    (hR : 0 < R) (hT1 : 0 < T1) (hT : T1 < T2) :
    tafelSlope alpha (InterfaceKinetics.inverseThermalVoltage 1 F R T1) <
      tafelSlope alpha (InterfaceKinetics.inverseThermalVoltage 1 F R T2) := by
  rw [tafelSlope_eq ha hF hR hT1, tafelSlope_eq ha hF hR (hT1.trans hT)]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hT (mul_pos (Real.log_pos (by norm_num)) hR)) (mul_pos ha hF)

/-- The forward branch is multiplied by ten after the overpotential increment equal to the Tafel
slope. The hypotheses `0 < alpha` and `0 < f` are the physical domain: with either coefficient
vanishing the slope degenerates and the ratio is one rather than ten. -/
theorem tafelLine_decade_shift {k0 alpha f eta : ℝ} (ha : 0 < alpha) (hf : 0 < f) :
    Chemlib.Electrochemistry.bvForward k0 alpha f (eta + tafelSlope alpha f) =
      10 * Chemlib.Electrochemistry.bvForward k0 alpha f eta := by
  unfold bvForward tafelSlope
  rw [mul_add, mul_div_cancel₀ _ (mul_pos ha hf).ne', Real.exp_add, Real.exp_log (by norm_num)]
  ring

/-- The decade shift is unique: for a nonzero exchange current the forward branch is multiplied by
ten if and only if the increment is the Tafel slope. -/
theorem tafelLine_decade_shift_iff {k0 alpha f eta b : ℝ} (hk0 : k0 ≠ 0) (ha : 0 < alpha)
    (hf : 0 < f) :
    (Chemlib.Electrochemistry.bvForward k0 alpha f (eta + b) =
        10 * Chemlib.Electrochemistry.bvForward k0 alpha f eta) ↔
      b = tafelSlope alpha f := by
  constructor
  · intro h
    unfold bvForward at h
    rw [mul_add, Real.exp_add, ← mul_assoc, mul_comm 10] at h
    have hb := mul_left_cancel₀ (mul_ne_zero hk0 (Real.exp_ne_zero _)) h
    have hlog := congrArg Real.log hb
    rw [Real.log_exp] at hlog
    exact (eq_div_iff (mul_pos ha hf).ne').mpr (by rwa [mul_comm])
  · rintro rfl
    exact tafelLine_decade_shift ha hf

/-- Intercept restoration with an independent positive reference current: the intercept is the
logarithm of the exchange current over the reference, so exponentiating and rescaling returns the
exchange current. Using the unknown `k0` itself as the reference would force a vanishing intercept
and prove nothing. -/
theorem exchangeCurrentFromIntercept_eq {k0 iRef alpha f : ℝ} (hk0 : 0 < k0) (hRef : 0 < iRef) :
    exchangeCurrentFromIntercept iRef
        (tafelLog (Chemlib.Electrochemistry.bvForward k0 alpha f 0) iRef) = k0 := by
  rw [exchangeCurrentFromIntercept, tafelLog_eq_affine hk0 hRef, mul_zero, add_zero,
    Real.exp_log (div_pos hk0 hRef), mul_div_cancel₀ _ hRef.ne']

/-- Explicit truncation bound: above the overpotential where the reverse branch has decayed below
`eps`, the net current differs from the forward branch by at most a relative error `eps`. -/
theorem tafelRelativeError_le {k0 alpha f eta eps : ℝ} (hk0 : 0 < k0) (hf : 0 < f)
    (heps : 0 < eps) (heta : Real.log (1 / eps) ≤ f * eta) :
    |bvCurrent k0 alpha f eta /
        Chemlib.Electrochemistry.bvForward k0 alpha f eta - 1| ≤ eps := by
  rw [net_div_forward hk0, sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hthreshold : Real.log (1 / eps) / f ≤ eta :=
    (div_le_iff₀ hf).mpr (by simpa only [mul_comm eta] using heta)
  calc
    Real.exp (-(f * eta)) ≤ Real.exp (-(f * (Real.log (1 / eps) / f))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hthreshold hf.le))
    _ = eps := by
      rw [mul_div_cancel₀ _ hf.ne', one_div, Real.log_inv, neg_neg, Real.exp_log heps]

open Chemlib.Foundations.Premises Chemlib.Kinetics.ActivatedRateClass

/-- An anodic branch with physical transfer coefficient and positive charge scale. -/
structure TafelBranch extends ButlerVolmerAnodic where
  /-- The anodic transfer coefficient is positive. -/
  alpha_pos : 0 < α
  /-- The complementary transfer coefficient is positive. -/
  alpha_lt_one : α < 1
  /-- The transferred electron count is positive. -/
  n_pos : 0 < n
  /-- The Faraday constant is positive. -/
  F_pos : 0 < F

/-- Symmetric transfer of one electron gives an admissible branch. -/
theorem tafelBranch_nonempty : Nonempty TafelBranch :=
  ⟨⟨⟨1, 1 / 2, 1, 1, 1, one_pos⟩, by norm_num, by norm_num, one_pos, one_pos⟩⟩

/-- The generic molar rate gives the linear anodic Tafel ordinate. -/
theorem TafelBranch.log_molarRate (m : TafelBranch) (s : ThermalState)
    {ref : ℝ} (hr : 0 < ref) :
    tafelLog (molarRate m.toButlerVolmerAnodic s.toGasConstant s.toPositiveTemperature) ref =
      Real.log (m.k0 / ref) + m.α * (m.n * m.F / (s.R * s.T)) * m.η :=
  tafelLog_eq_affine m.k0_pos hr

/-- Referencing a positive current to itself sets the ordinate to zero. -/
@[chemlib_simp] theorem tafelLog_self {i : ℝ} (hi : 0 < i) : tafelLog i i = 0 := by
  rw [tafelLog, div_self hi.ne', Real.log_one]

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- The overpotential at which the reverse branch is a specified fraction of the
forward branch, for a charge transfer of n electrons. -/
def errorVoltage (θ : ThermalState) (f : FaradayConstant) (n : ℝ)
    (ε : Quantity Dimensionless) : Quantity ElectricPotential :=
  let rt := (⟨θ.R⟩ : Quantity MolarEntropy) * (⟨θ.T⟩ : Quantity (base .temperature))
  let charge := n • (⟨f.F⟩ : Quantity MolarCharge)
  Quantity.cast (by dim_eq) (Quantity.log (⟨1 / ε.value⟩ : Quantity Dimensionless) / (charge / rt))

/-- The threshold voltage is the logarithmic tolerance divided by inverse thermal voltage. -/
@[chemlib_simp] theorem errorVoltage_value (θ : ThermalState) (f : FaradayConstant)
    (n : ℝ) (ε : Quantity Dimensionless) :
    (errorVoltage θ f n ε).value =
      Real.log (1 / ε.value) / InterfaceKinetics.inverseThermalVoltage n f.F θ.R θ.T := rfl

/-- The relative error criterion is necessary and sufficient at finite bias.
The transfer coefficient cancels and the electron number need only be positive. -/
theorem tafelRelativeError_iff (θ : ThermalState) (f : FaradayConstant) {n i₀ : ℝ}
    (hn : 0 < n) (hi : 0 < i₀) (α : ℝ) (η : Quantity ElectricPotential)
    (ε : Quantity Dimensionless) (hε : 0 < ε.value) :
    let v := InterfaceKinetics.inverseThermalVoltage n f.F θ.R θ.T
    |bvCurrent i₀ α v η.value / bvForward i₀ α v η.value - 1| ≤ ε.value ↔
      errorVoltage θ f n ε ≤ η := by
  have hv := InterfaceKinetics.inverseThermalVoltage_pos hn f.F_pos θ.R_pos θ.T_pos
  dsimp only
  rw [net_div_forward hi, sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _),
    ← Real.le_log_iff_exp_le hε, Quantity.le_iff, errorVoltage_value,
    div_le_iff₀ hv, one_div, Real.log_inv, mul_comm η.value]
  constructor <;> intro h <;> linarith

end
/-- Put the inverse thermal voltage first in the denominator, as in local slope data. -/
theorem tafelSlope_of_f_alpha (f alpha : ℝ) : tafelSlope alpha f = Real.log 10 / (f * alpha) := by
  rw [tafelSlope, mul_comm]

/-- Divide the unit-transfer decade voltage by the apparent coefficient. -/
theorem tafelSlope_eq_decade_div (f alpha : ℝ) :
    tafelSlope alpha f = Real.log 10 / f / alpha := by rw [tafelSlope_of_f_alpha, div_div]

/-- The order convention is immaterial after multiplying the two scalar inputs. -/
theorem tafelSlope_comm (f alpha : ℝ) :
    tafelSlope alpha f = tafelSlope f alpha :=
  tafelSlope_of_f_alpha f alpha

end Chemlib.Electrochemistry.TafelKinetics
