/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.Premises
public import Chemlib.Kinetics.ActivatedRateClass
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Chemlib.Bridges.StoichiometricSystemInterface
public import Chemlib.Kinetics.ReversibleInterface
public import Chemlib.Foundations.QuantityBridge
/-!
# Ideal reactor space times and Semenov steady states

## ModelAssumptions

- **Premise structure**: `IsSteadyCSTRBalance` equates net inflow to consumption at the outlet
  concentration. `IsSteadyPFRProfile` specifies the axial balance `v C′ = -r(C)`, inlet and
  outlet values, and the concentration range. The first-order models take a rate constant
  `k > 0`, a conversion `X ∈ (0,1)` and a positive tank count `N`.
- **Physical idealizations**: Isothermal operation at constant volumetric flow with no pressure drop
  and no temperature gradients, ideal plug flow in the PFR, complete mixing in the CSTR and equal
  volumes for the tanks in series. The Semenov model lumps the heat capacity, uses one zero-order
  exothermic Arrhenius source with positive heat-release parameter `ψ` and linear Newton cooling,
  and the Frank–Kamenetskii step linearizes only the Arrhenius exponent while keeping the factor
  `exp θ`, giving the dimensionless residual `ψ * exp θ - θ`.
- **Validity regime**: The CSTR requires positive flow, volume and outlet rate. The PFR requires
  positive velocity and length, a concentration drop and a continuous positive rate throughout
  the operating interval. The first-order inlet concentration is normalized to one and the
  conversion lies strictly between zero and one.
- **Failure modes**: A non-positive rate makes the reciprocal-rate integral or the outlet-rate
  quotient meaningless, and a non-monotone rate removes the strict-monotonicity hypothesis under
  which the residence-time comparison is proved, so that argument no longer applies to it; the
  failure does not by itself decide the inequality either way. A vanishing rate constant leaves the
  first-order expressions undefined.
- **Regime-independent results**: Each balance yields its space time without monotonicity.
  The strict comparison at a common nonnegative outlet concentration uses strict increase of
  the positive rate. The balances alone allow equality for a constant rate. The Semenov
  residual `ψ * exp θ - θ` is affine in `ψ` at every temperature.
-/
@[expose] public section
namespace Chemlib.ChemicalEngineering.Reactors

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- Plug-flow residence time from the reciprocal rate integral. -/
def tauPFR (r : ℝ → ℝ) (Cout Cin : ℝ) : ℝ := ∫ c in Cout..Cin, (r c)⁻¹

/-- Stirred-tank residence time at the outlet rate. -/
def tauCSTR (r : ℝ → ℝ) (Cout Cin : ℝ) : ℝ := (Cin - Cout) / r Cout

/-- First-order plug-flow residence time at conversion `X`. -/
def tauPFRFirstOrder (k X : ℝ) : ℝ := -(1 / k) * Real.log (1 - X)

/-- Total residence time for `N` equal first-order stirred tanks in series. -/
def tauNCSTRFirstOrder (k : ℝ) (N : ℕ) (X : ℝ) : ℝ :=
  (N / k) * ((1 - X) ^ (-(1 / (N : ℝ))) - 1)

/-- Critical Semenov parameter at unit dimensionless temperature rise. -/
def semenovCrit : ℝ := (Real.exp 1)⁻¹

/-- Dimensionless heat production minus linear heat loss. -/
def semenovResidual (ψ θ : ℝ) : ℝ := ψ * Real.exp θ - θ

/-- A positive increasing rate requires less space time in plug flow than in a stirred tank. -/
theorem tauPFR_lt_tauCSTR {r : ℝ → ℝ} {a b : ℝ} (_ha : 0 ≤ a) (hab : a < b)
    (hp : ∀ c ∈ Icc a b, 0 < r c) (hm : StrictMonoOn r (Icc a b))
    (hc : ContinuousOn r (Icc a b)) : tauPFR r a b < tauCSTR r a b := by
  have ha := left_mem_Icc.mpr hab.le
  have strict {c : ℝ} (hx : c ∈ Ioc a b) : (r c)⁻¹ < (r a)⁻¹ := by
    have hc' : c ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    exact (inv_lt_inv₀ (hp c hc') (hp a ha)).2 (hm ha hc' hx.1)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab (hc.inv₀ fun c hx => (hp c hx).ne') (g := fun _ => (r a)⁻¹) continuousOn_const
    (fun _ hx => (strict hx).le) ⟨b, right_mem_Icc.mpr hab.le, strict ⟨hab, le_rfl⟩⟩
  simpa [tauPFR, tauCSTR, div_eq_mul_inv] using h

/-- Plug-flow space time increases strictly with conversion. -/
theorem tauPFR_conversion_strictMonoOn {r : ℝ → ℝ}
    (hp : ∀ c ∈ Ioc 0 1, 0 < r c) (hc : ContinuousOn r (Ioc 0 1)) :
    StrictMonoOn (fun X => tauPFR r (1 - X) 1) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hleft : 1 - y < 1 - x := by linarith
  have hright : 1 - x ≤ 1 := by linarith [hx.1]
  have hs : Icc (1 - y) (1 - x) ⊆ Ioc 0 1 := fun c h =>
    ⟨(sub_pos.mpr hy.2).trans_le h.1, h.2.trans hright⟩
  have ht : Icc (1 - x) 1 ⊆ Ioc 0 1 := fun c h => ⟨(sub_pos.mpr hx.2).trans_le h.1, h.2⟩
  have hi := hc.inv₀ fun c h => (hp c h).ne'
  have hpos := intervalIntegral.integral_pos hleft (hi.mono hs)
    (fun c h => (inv_pos.mpr (hp c (hs ⟨h.1.le, h.2⟩))).le)
    ⟨_, left_mem_Icc.mpr hleft.le, inv_pos.mpr (hp _ (hs (left_mem_Icc.mpr hleft.le)))⟩
  change (∫ c in (1 - x)..1, r⁻¹ c) < ∫ c in (1 - y)..1, r⁻¹ c
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hi.mono hs).intervalIntegrable_of_Icc hleft.le)
    ((hi.mono ht).intervalIntegrable_of_Icc hright)]
  exact lt_add_of_pos_left _ hpos

/-- Stirred-tank space time increases strictly with conversion for increasing rates. -/
theorem tauCSTR_conversion_strictMonoOn {r : ℝ → ℝ}
    (hp : ∀ c ∈ Ioc 0 1, 0 < r c) (hm : StrictMonoOn r (Ioc 0 1)) :
    StrictMonoOn (fun X => tauCSTR r (1 - X) 1) (Ioo 0 1) := by
  intro x hx y hy hxy
  have mem {t : ℝ} (ht : t ∈ Ioo 0 1) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩
  have hden := hm (mem hy) (mem hx) (sub_lt_sub_left hxy 1)
  simp only [tauCSTR, sub_sub_cancel]
  exact (div_lt_div_of_pos_right hxy (hp _ (mem hx))).trans
    (div_lt_div_of_pos_left hy.1 (hp _ (mem hy)) hden)

/-- Compare two attained conversions at a common space time. -/
theorem conversion_PFR_gt_CSTR {r : ℝ → ℝ} {τ XPFR XCSTR : ℝ} (_hτ : 0 < τ)
    (hp : ∀ c ∈ Ioc 0 1, 0 < r c) (hm : StrictMonoOn r (Ioc 0 1))
    (hc : ContinuousOn r (Ioc 0 1)) (hx : XPFR ∈ Ioo 0 1) (hy : XCSTR ∈ Ioo 0 1)
    (hP : tauPFR r (1 - XPFR) 1 = τ) (hC : tauCSTR r (1 - XCSTR) 1 = τ) :
    XCSTR < XPFR := by
  have hl := sub_pos.mpr hy.2
  have hs : Icc (1 - XCSTR) 1 ⊆ Ioc 0 1 := fun c h => ⟨hl.trans_le h.1, h.2⟩
  apply (tauPFR_conversion_strictMonoOn hp hc).lt_iff_lt hy hx |>.mp
  rw [hP, ← hC]
  exact tauPFR_lt_tauCSTR hl.le (sub_lt_self 1 hy.1) (fun c h => hp c (hs h))
    (hm.mono hs) (hc.mono hs)

/-- The logarithmic first-order formula evaluates the plug-flow integral. -/
theorem tauPFRFirstOrder_eq {k X : ℝ} (_hk : 0 < k) (hX : X ∈ Ioo 0 1) :
    tauPFRFirstOrder k X = tauPFR (fun c => k * c) (1 - X) 1 := by
  have h : (0 : ℝ) ∉ [[1 - X, 1]] := by
    rw [uIcc_of_le (sub_le_self _ hX.1.le)]
    exact fun hz => (sub_pos.mpr hX.2).not_ge hz.1
  simp only [tauPFR, mul_inv, intervalIntegral.integral_const_mul, integral_inv h,
    one_div, Real.log_inv, tauPFRFirstOrder]
  ring

private theorem stages_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) := by
  exact_mod_cast (show 0 < N from hN)

/-- The closed form is the unique positive space time solving the cascade balance. -/
theorem tauNCSTRFirstOrder_eq {k X : ℝ} {N : ℕ} (hk : 0 < k) (hX : X ∈ Ioo 0 1)
    (hN : 1 ≤ N) (τ : ℝ) :
    (0 < τ ∧ 1 - X = (1 + k * (τ / N)) ^ (-(N : ℝ))) ↔
      τ = tauNCSTRFirstOrder k N X := by
  have hn := stages_pos hN
  have hx := sub_pos.mpr hX.2
  have hpow : 1 < (1 - X) ^ (-(1 / (N : ℝ))) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx (sub_lt_self 1 hX.1)
        (neg_lt_zero.mpr (one_div_pos.mpr hn))
  constructor
  · rintro ⟨ht, he⟩
    have hh := congrArg (fun t : ℝ => t ^ (-(1 / (N : ℝ)))) he
    change (1 - X) ^ (-(1 / (N : ℝ))) = _ at hh
    rw [← Real.rpow_mul (by positivity), show -(N : ℝ) * -(1 / (N : ℝ)) = 1 by
      field_simp, Real.rpow_one] at hh
    unfold tauNCSTRFirstOrder
    rw [hh]
    field_simp
    ring
  · rintro rfl
    refine ⟨mul_pos (div_pos hn hk) (sub_pos.mpr hpow), ?_⟩
    have hb : 1 + k * (tauNCSTRFirstOrder k N X / N) = (1 - X) ^ (-(1 / (N : ℝ))) := by
      unfold tauNCSTRFirstOrder
      field_simp
      ring
    rw [hb, ← Real.rpow_mul hx.le, show -(1 / (N : ℝ)) * -(N : ℝ) = 1 by
      field_simp, Real.rpow_one]

private theorem cascade_secant {k X : ℝ} {N : ℕ} (hk : 0 < k) (hX : X ∈ Ioo 0 1)
    (hN : 1 ≤ N) :
    let b := -Real.log (1 - X)
    tauNCSTRFirstOrder k N X = (b / k) * ((Real.exp (b / N) - 1) / (b / N)) := by
  dsimp only
  have _hn := stages_pos hN
  have hb := Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1)
  rw [tauNCSTRFirstOrder, Real.rpow_def_of_pos (sub_pos.mpr hX.2)]
  rw [show Real.log (1 - X) * -(1 / (N : ℝ)) = -Real.log (1 - X) / N by ring]
  field_simp [ne_of_lt hb]

/-- Every finite first-order tank cascade requires more space time than plug flow. -/
theorem tauPFRFirstOrder_lt_tauNCSTRFirstOrder {k X : ℝ} {N : ℕ}
    (hk : 0 < k) (hX : X ∈ Ioo 0 1) (hN : 1 ≤ N) :
    tauPFRFirstOrder k X < tauNCSTRFirstOrder k N X := by
  let b := -Real.log (1 - X)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1))
  have hz := div_pos hb (stages_pos hN)
  have h : 1 < (Real.exp (b / N) - 1) / (b / N) := by
    apply (lt_div_iff₀ hz).mpr
    linarith [Real.add_one_lt_exp hz.ne']
  rw [cascade_secant hk hX hN]
  calc
    tauPFRFirstOrder k X = b / k * 1 := by unfold tauPFRFirstOrder b; ring
    _ < _ := mul_lt_mul_of_pos_left h (div_pos hb hk)

/-- Adding stages strictly decreases the space time of an equal-tank cascade. -/
theorem tauNCSTRFirstOrder_strictAnti {k X : ℝ} (hk : 0 < k) (hX : X ∈ Ioo 0 1) :
    StrictAntiOn (fun N : ℕ => tauNCSTRFirstOrder k N X) (Ici 1) := by
  intro m hm n hn hmn
  let b := -Real.log (1 - X)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1))
  have hnm : b / n < b / m :=
    div_lt_div_of_pos_left hb (stages_pos hm) (by exact_mod_cast hmn)
  change tauNCSTRFirstOrder k n X < tauNCSTRFirstOrder k m X
  rw [cascade_secant hk hX hn, cascade_secant hk hX hm]
  apply mul_lt_mul_of_pos_left _ (div_pos hb hk)
  simpa using strictConvexOn_exp.secant_strict_mono (mem_univ (0 : ℝ))
    (mem_univ (b / n)) (mem_univ (b / m)) (div_pos hb (stages_pos hn)).ne'
    (div_pos hb (stages_pos hm)).ne' hnm

/-- The cascade space time converges to the plug-flow value as the stage count grows. -/
theorem tendsto_tauNCSTRFirstOrder_atTop {k X : ℝ} (hk : 0 < k) (hX : X ∈ Ioo 0 1) :
    Tendsto (fun N : ℕ => tauNCSTRFirstOrder k N X) atTop (𝓝 (tauPFRFirstOrder k X)) := by
  let b := -Real.log (1 - X)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hX.2) (sub_lt_self 1 hX.1))
  have hz : Tendsto (fun n : ℕ => b / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat b,
      (eventually_ge_atTop 1).mono fun n hn => div_pos hb (stages_pos hn)⟩
  have hs : Tendsto (fun z : ℝ => (Real.exp z - 1) / z) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have hlim := (hs.comp hz).const_mul (b / k)
  have he : b / k * 1 = tauPFRFirstOrder k X := by unfold b tauPFRFirstOrder; ring
  rw [← he]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn using (cascade_secant hk hX hn).symm

/-! The residual has the sign of the distance from the level `ψ` to the
curve `θ ↦ θ exp (-θ)`. The latter is strictly monotone on each side of one. -/

private def equilibriumCurve (θ : ℝ) : ℝ := θ * Real.exp (-θ)

private theorem curve_continuous : Continuous equilibriumCurve :=
  continuous_id.mul (Real.continuous_exp.comp continuous_neg)

private theorem curve_deriv (θ : ℝ) :
    HasDerivAt equilibriumCurve ((1 - θ) * Real.exp (-θ)) θ := by
  apply ((hasDerivAt_id θ).mul ((hasDerivAt_id θ).neg.exp)).congr_deriv
  dsimp
  ring

private theorem curve_increasing : StrictMonoOn equilibriumCurve (Iic 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) curve_continuous.continuousOn
  intro θ hθ
  rw [interior_Iic] at hθ
  rw [(curve_deriv θ).deriv]
  exact mul_pos (sub_pos.mpr hθ) (Real.exp_pos _)

private theorem curve_decreasing : StrictAntiOn equilibriumCurve (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) curve_continuous.continuousOn
  intro θ hθ
  rw [interior_Ici] at hθ
  rw [(curve_deriv θ).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hθ) (Real.exp_pos _)

private theorem curve_one : equilibriumCurve 1 = semenovCrit := by
  simp [equilibriumCurve, semenovCrit, Real.exp_neg]

private theorem residual_factor (ψ θ : ℝ) :
    semenovResidual ψ θ = (ψ - equilibriumCurve θ) * Real.exp θ := by
  simp [semenovResidual, equilibriumCurve, Real.exp_neg, sub_mul]

/-- The Semenov critical value bounds the heat-balance function from above. -/
theorem semenov_mul_exp_le (θ : ℝ) : θ * Real.exp (-θ) ≤ semenovCrit := by
  rw [← curve_one]
  rcases le_total θ 1 with h | h
  · exact curve_increasing.monotoneOn h self_mem_Iic h
  · exact curve_decreasing.antitoneOn self_mem_Ici h h

/-- Only unit dimensionless temperature attains the Semenov critical value. -/
theorem semenov_eq_iff (θ : ℝ) : θ * Real.exp (-θ) = semenovCrit ↔ θ = 1 := by
  rw [← curve_one]
  rcases le_total θ 1 with h | h
  · exact curve_increasing.eq_iff_eq h self_mem_Iic
  · exact (curve_decreasing.eq_iff_eq h self_mem_Ici).trans eq_comm

/-- Above the critical parameter heat production exceeds removal at every temperature. -/
theorem semenov_no_steady_of_gt {ψ : ℝ} (hψ : semenovCrit < ψ) (θ : ℝ) :
    θ < ψ * Real.exp θ := by
  apply sub_pos.mp
  change 0 < semenovResidual ψ θ
  rw [residual_factor]
  exact mul_pos (sub_pos.mpr ((semenov_mul_exp_le θ).trans_lt hψ)) (Real.exp_pos _)

/-- At the critical parameter the residual attains its minimum zero only at one,
where it is tangent to the horizontal axis. -/
theorem semenov_unique_steady_of_eq {ψ : ℝ} (hψ : ψ = semenovCrit) :
    (∀ θ, 0 ≤ semenovResidual ψ θ) ∧
    (∀ θ, ψ * Real.exp θ = θ ↔ θ = 1) ∧ HasDerivAt (semenovResidual ψ) 0 1 := by
  subst ψ
  refine ⟨fun θ => ?_, fun θ => ?_, ?_⟩
  · rw [residual_factor]
    exact mul_nonneg (sub_nonneg.mpr (semenov_mul_exp_le θ)) (Real.exp_pos _).le
  · rw [← sub_eq_zero, ← semenovResidual, residual_factor, mul_eq_zero]
    simp only [Real.exp_ne_zero, or_false, sub_eq_zero]
    rw [eq_comm (a := semenovCrit)]
    exact semenov_eq_iff θ
  · apply (((Real.hasDerivAt_exp 1).const_mul semenovCrit).sub (hasDerivAt_id 1)).congr_deriv
    simp [semenovCrit]

/-- The subcritical residual has exactly two zeros. Their locations separate
the positive and negative regions on the whole real line. -/
theorem semenov_two_steady_of_lt {ψ : ℝ} (hψ : 0 < ψ) (hc : ψ < semenovCrit) :
    ∃ lo ∈ Ioo (0 : ℝ) 1, ∃ hi ∈ Ioi (1 : ℝ), ∀ θ : ℝ,
      (semenovResidual ψ θ = 0 ↔ θ = lo ∨ θ = hi) ∧
      (0 < semenovResidual ψ θ ↔ θ < lo ∨ hi < θ) ∧
      (semenovResidual ψ θ < 0 ↔ lo < θ ∧ θ < hi) := by
  have hzero : equilibriumCurve 0 = 0 := by simp [equilibriumCurve]
  have hlevel : ψ < equilibriumCurve 1 := curve_one ▸ hc
  obtain ⟨lo, hlo, hfl⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    curve_continuous.continuousOn (show ψ ∈ Icc (equilibriumCurve 0) (equilibriumCurve 1)
      from ⟨hzero.trans_le hψ.le, hlevel.le⟩)
  have hlow : lo ∈ Ioo (0 : ℝ) 1 :=
    ⟨hlo.1.lt_of_ne (fun he =>
        hψ.ne' (hfl.symm.trans ((congrArg equilibriumCurve he.symm).trans hzero))),
     hlo.2.lt_of_ne (fun he => hlevel.ne (hfl.symm.trans (congrArg equilibriumCurve he)))⟩
  have hlim : Tendsto equilibriumCurve atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0)
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hψ))).exists
  obtain ⟨hi, hhi, hfh⟩ := intermediate_value_Icc' hR.le curve_continuous.continuousOn
    (show ψ ∈ Icc (equilibriumCurve R) (equilibriumCurve 1) from ⟨hsmall.le, hlevel.le⟩)
  have hhigh : 1 < hi := hhi.1.lt_of_ne fun he =>
      hlevel.ne (hfh.symm.trans (congrArg equilibriumCurve he.symm))
  refine ⟨lo, hlow, hi, hhigh, fun θ => ?_⟩
  rw [residual_factor, mul_eq_zero, mul_pos_iff_of_pos_right (Real.exp_pos θ),
    mul_neg_iff]
  simp only [Real.exp_ne_zero, or_false, sub_eq_zero, sub_pos, sub_neg,
    (Real.exp_pos θ).not_gt, Real.exp_pos, and_false, and_true, false_or]
  rcases le_total θ 1 with ht | ht
  · have hsep : θ < hi := ht.trans_lt hhigh
    rw [← hfl, eq_comm (a := equilibriumCurve lo), curve_increasing.eq_iff_eq ht hlo.2,
      curve_increasing.lt_iff_lt ht hlo.2, curve_increasing.lt_iff_lt hlo.2 ht]
    simp [hsep, hsep.not_gt, hsep.ne]
  · have hsep : lo < θ := hlow.2.trans_le ht
    rw [← hfh, curve_decreasing.eq_iff_eq hhi.1 ht,
      curve_decreasing.lt_iff_gt ht hhi.1, curve_decreasing.lt_iff_gt hhi.1 ht]
    simp [hsep, hsep.not_gt, hsep.ne']

/-- Steady material balance for a well-mixed tank with volumetric flow `Q` and volume `V`. -/
structure IsSteadyCSTRBalance (Q V Cin Cout : ℝ) (r : ℝ → ℝ) : Prop where
  /-- The volumetric flow is positive. -/
  Q_pos : 0 < Q
  /-- The tank has positive volume. -/
  V_pos : 0 < V
  /-- Reactant is consumed at the outlet concentration. -/
  rate_pos : 0 < r Cout
  /-- Net inflow balances consumption at steady state. -/
  balance : Q * Cin - Q * Cout - V * r Cout = 0

/-- Steady axial material balance for plug flow at velocity `v` over length `L`. -/
structure IsSteadyPFRProfile (v L Cin Cout : ℝ) (r C : ℝ → ℝ) : Prop where
  /-- The flow has positive axial speed. -/
  v_pos : 0 < v
  /-- The reactor has positive length. -/
  L_pos : 0 < L
  /-- Consumption reduces the outlet concentration. -/
  inlet_gt_outlet : Cout < Cin
  /-- The inlet concentration fixes the initial value. -/
  inlet_value : C 0 = Cin
  /-- The outlet concentration fixes the terminal value. -/
  outlet_value : C L = Cout
  /-- The rate is continuous between the outlet and inlet concentrations. -/
  rate_continuous : ContinuousOn r (Icc Cout Cin)
  /-- Consumption stays positive along the concentration interval. -/
  rate_pos : ∀ c ∈ Icc Cout Cin, 0 < r c
  /-- The concentration profile stays within the endpoint range. -/
  profile_in_range : ∀ z ∈ Icc 0 L, C z ∈ Icc Cout Cin
  /-- Axial convection balances local consumption. -/
  ode : ∀ z ∈ Icc 0 L, HasDerivAt C (-(r (C z)) / v) z

/-- Solving the steady tank balance for volume per unit flow gives the CSTR space time. -/
theorem cstr_spaceTime_eq_tauCSTR {Q V Cin Cout : ℝ} {r : ℝ → ℝ}
    (h : IsSteadyCSTRBalance Q V Cin Cout r) : V / Q = tauCSTR r Cout Cin := by
  rw [tauCSTR, div_eq_div_iff h.Q_pos.ne' h.rate_pos.ne']
  linarith only [h.balance]

/-- Integrating the reciprocal rate along the axial profile gives the fluid travel time. -/
theorem pfr_spaceTime_eq_tauPFR {v L Cin Cout : ℝ} {r C : ℝ → ℝ}
    (h : IsSteadyPFRProfile v L Cin Cout r C) : L / v = tauPFR r Cout Cin := by
  let F (z : ℝ) := ∫ c in C z..Cin, (r c)⁻¹
  have hi : ContinuousOn (fun c => (r c)⁻¹) (Icc Cout Cin) :=
    h.rate_continuous.inv₀ fun c hc => (h.rate_pos c hc).ne'
  have hd (z : ℝ) (hz : z ∈ Icc 0 L) : HasDerivWithinAt F (1 / v) (Icc 0 L) z := by
    have hc := h.profile_in_range z hz
    have : Fact (C z ∈ Icc Cout Cin) := ⟨hc⟩
    have hint := (hi.mono (Icc_subset_Icc hc.1 le_rfl)).intervalIntegrable_of_Icc
      (μ := volume) hc.2
    have hf := intervalIntegral.integral_hasDerivWithinAt_left (s := Icc Cout Cin) hint
      (hi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hi _ hc)
    have hmap : MapsTo C (Icc 0 L) (Icc Cout Cin) := fun _ hx => h.profile_in_range _ hx
    apply (hf.comp z (h.ode z hz).hasDerivWithinAt hmap).congr_deriv
    field_simp [(h.rate_pos _ hc).ne', h.v_pos.ne']
  have hF : ContinuousOn F (Icc 0 L) := fun z hz => (hd z hz).continuousWithinAt
  have hd' (z : ℝ) (hz : z ∈ Ioo 0 L) : HasDerivAt F (1 / v) z :=
    (hd z (mem_Icc_of_Ioo hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.L_pos.le hF
    (f' := fun _ => 1 / v) hd' intervalIntegrable_const
  simpa [F, h.inlet_value, h.outlet_value, tauPFR, div_eq_mul_inv] using hftc

/-- Strict increase of the positive rate supplies the strict comparison of the two space times. -/
theorem steadyPFR_lt_steadyCSTR_of_balance_and_monotone_rate {v L Q V Cin Cout : ℝ}
    {r C : ℝ → ℝ} (hp : IsSteadyPFRProfile v L Cin Cout r C)
    (hc : IsSteadyCSTRBalance Q V Cin Cout r) (hout : 0 ≤ Cout)
    (hm : StrictMonoOn r (Icc Cout Cin)) : L / v < V / Q := by
  rw [pfr_spaceTime_eq_tauPFR hp, cstr_spaceTime_eq_tauCSTR hc]
  exact tauPFR_lt_tauCSTR hout hp.inlet_gt_outlet hp.rate_pos hm hp.rate_continuous

/-- A unit tank with unit flow and first-order kinetics. -/
theorem isSteadyCSTRBalance_witness : ∃ Q V Cin Cout r, IsSteadyCSTRBalance Q V Cin Cout r :=
  ⟨1, 1, 2, 1, fun c => c, one_pos, one_pos, one_pos, by norm_num⟩

/-- First-order consumption at unit velocity gives an exponential profile. -/
theorem isSteadyPFRProfile_witness : ∃ v L Cin Cout r C, IsSteadyPFRProfile v L Cin Cout r C := by
  refine ⟨1, 1, 1, Real.exp (-1), fun c => c, fun z => Real.exp (-z), one_pos, one_pos,
    Real.exp_lt_one_iff.mpr (by norm_num), by simp, rfl, continuousOn_id, ?_, ?_, ?_⟩
  · exact fun _ hc => (Real.exp_pos _).trans_le hc.1
  · intro z hz
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg hz.2), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.1)⟩
  · intro z _
    simpa using (hasDerivAt_id z).neg.exp

open Chemlib.Kinetics.ActivatedRateClass Chemlib.Foundations.Premises

/-- Half conversion in plug flow requires exactly one half-life. -/
theorem tauPFR_half (m : ArrheniusProcess) (gas : GasConstant)
    (t : PositiveTemperature) :
    tauPFRFirstOrder (molarRate m gas t) (1 / 2) = halfLife m (gas.R * t.T) := by
  rw [tauPFRFirstOrder, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, halfLife,
    molarRate]
  ring

/-- The residence time needed for half conversion is positive. -/
theorem tauPFR_half_pos (m : ArrheniusProcess) (gas : GasConstant)
    (t : PositiveTemperature) : 0 < tauPFRFirstOrder (molarRate m gas t) (1 / 2) := by
  rw [tauPFR_half]
  exact halfLife_pos m (mul_pos gas.R_pos t.T_pos)

open Chemlib.Foundations StoichiometricSystem Chemlib.Kinetics

/-- Parallel volumetric rates scaled by tank volume give the two outlet product flows. -/
theorem parallel_cstr_outlet (feed V desired other : ℝ) :
    ![feed, 0, 0] + V • StoichiometricSystem.change ReactorStoich.parallel ![desired, other] =
      ![feed - (V * desired + V * other), V * desired, V * other] := by
  rw [← StoichiometricSystem.change_smul, parallel_outlet]
  have hv : V • ![desired, other] = ![V * desired, V * other] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, ConversionSelectivity.parallel_outlet_from_extents]

/-- Net consumption in a steady stirred tank requires positive outlet affinity.
Factoring the rate shows the dependence of space time on the reverse branch. -/
theorem reversible_cstr_spaceTime {M : Type*} [ReversibleInterface M ℝ]
    (m : M) {Q V Cin Cout : ℝ} (hx : Cout ∈ ReversibleInterface.domain m)
    (h : IsSteadyCSTRBalance Q V Cin Cout (ReversibleInterface.netFlux m)) :
    0 < ReversibleInterface.affinity m Cout ∧
      V / Q = (Cin - Cout) / (ReversibleInterface.rev m Cout *
        (Real.exp (ReversibleInterface.affinity m Cout) - 1)) := by
  refine ⟨(ReversibleInterface.netFlux_pos_iff m Cout hx).mp h.rate_pos, ?_⟩
  rw [cstr_spaceTime_eq_tauCSTR h, tauCSTR, ReversibleInterface.netFlux_eq m Cout hx]

open Units

/-- Dividing the concentration drop by the outlet volumetric rate gives a time. -/
@[chemlib_simp] theorem tauCSTR_value (r : ℝ → Quantity ReactionRate)
    (Cin Cout : Quantity Concentration) :
    (Quantity.cast (e := base .time) (by dim_eq) ((Cin - Cout) / r Cout.value)).value =
      tauCSTR (fun c => (r c).value) Cout.value Cin.value := rfl

end

end Chemlib.ChemicalEngineering.Reactors
