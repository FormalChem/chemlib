/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.ChemicalEngineering.ConsecutiveReactions
public import Chemlib.Foundations.LinearTransportClass

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.StoichTactics
public import Chemlib.Foundations.Stoichiometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Conversion, yield and fractional selectivity

## Physical scope

Steady single-pass balances use reactant-equivalent molar flows. The three
pools are unreacted feed, desired product and all other products. Only the
first pool is fed. Extents are rates of reaction progress. Selectivity is the
fraction of consumed feed recovered as desired product. Conversion and yield
require `0 < feed`, overall selectivity requires `0 < spent`, and local
selectivity requires `0 < consume`. The plug-flow weight is the local rate
of disappearance per unit reactor volume. The reactor models assume steady,
ideal single-pass kinetics with no recycle, intermediate removal, accumulation
or catalyst deactivation.

Reference: H. S. Fogler, Elements of Chemical Reaction Engineering, 5th ed.,
Ch. 8, Multiple Reactions (2016).

## ModelAssumptions

- **Feed**: Only reactant enters, with flows measured in feed equivalents.
- **Operation**: The reactor runs at steady state without recycle.
- **Plug flow**: Consumption is positive and both local rates are continuous.
- **Mixing**: Tank rates are evaluated at the uniform outlet composition.
- **Series kinetics**: The tank converts A to P and P to B by first-order reactions.
-/

@[expose] public section

namespace Chemlib.ChemicalEngineering.ConversionSelectivity

open Chemlib.Foundations.Stoichiometry
open Set MeasureTheory
open scoped BigOperators

noncomputable section

variable {R : Type*} [Fintype R]

/-- Feed and outlet use the pool order A, desired P, other B. -/
def outlet (feed : ℝ) (nu : StoichMatrix (Fin 3) R) (xi : R → ℝ) : Fin 3 → ℝ :=
  ![feed, 0, 0] + (castReal nu).mulVec xi

/-- Each pool carries one unit of the tracked feed equivalent. -/
def equivalents : ElementMatrix Unit (Fin 3) := Matrix.of fun _ _ => 1

/-- Fraction of the feed consumed. -/
def conversion (feed spent : ℝ) : ℝ := spent / feed

/-- Fraction of the feed recovered as desired product. -/
def productYield (feed made : ℝ) : ℝ := made / feed

/-- Fraction of consumed feed recovered as desired product. -/
def selectivity (spent made : ℝ) : ℝ := made / spent

/-- Conservation along the extent displacement accounts for all consumed feed. -/
theorem consumption_eq_product_sum (feed : ℝ) (nu : StoichMatrix (Fin 3) R) (xi : R → ℝ)
    (h : ElementBalanced equivalents nu) :
    feed - outlet feed nu xi 0 = outlet feed nu xi 1 + outlet feed nu xi 2 := by
  let inlet : Fin 3 → ℝ := ![feed, 0, 0]
  have hx : outlet feed nu xi - inlet ∈ stoichSubspace (castReal nu) := by
    refine ⟨xi, ?_⟩
    change _ = (inlet + (castReal nu).mulVec xi) - inlet
    rw [add_sub_cancel_left]
    rfl
  have he := congrFun (element_conservation_on_compatClass h hx) ()
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, equivalents, castReal, inlet] at he
  linarith

theorem yield_eq_conversion_mul_selectivity {feed spent made : ℝ}
    (hf : 0 < feed) (hs : 0 < spent) (_hm : 0 ≤ made) (_hb : made ≤ spent) :
    productYield feed made = conversion feed spent * selectivity spent made := by
  unfold productYield conversion selectivity
  field_simp

theorem fractions_mem_unitInterval {feed spent made : ℝ} (hf : 0 < feed) (hs_pos : 0 < spent)
    (hm : 0 ≤ made) (hb : made ≤ spent) (hs : spent ≤ feed) :
    conversion feed spent ∈ Icc 0 1 ∧ productYield feed made ∈ Icc 0 1 ∧
      selectivity spent made ∈ Icc 0 1 := by
  exact ⟨⟨div_nonneg hs_pos.le hf.le, (div_le_one hf).mpr hs⟩,
    ⟨div_nonneg hm hf.le, (div_le_one hf).mpr (hb.trans hs)⟩,
    ⟨div_nonneg hm hs_pos.le, (div_le_one hs_pos).mpr hb⟩⟩

theorem yield_le_conversion {feed spent made : ℝ} (hf : 0 < feed) (hb : made ≤ spent) :
    productYield feed made ≤ conversion feed spent ∧
      (productYield feed made = conversion feed spent ↔ made = spent) := by
  exact ⟨div_le_div_of_nonneg_right hb hf.le, div_left_inj₀ hf.ne'⟩

/-- Both steady tank balances use the same volume and rates at the mixed exit. -/
theorem cstr_selectivity_eq_exit {spent made vol consume form : ℝ} (hv : 0 < vol)
    (hc : 0 < consume) (ha : spent = vol * consume) (hp : made = vol * form) :
    selectivity spent made = selectivity consume form := by
  rw [ha, hp]
  unfold selectivity
  field_simp

/-- Differential molar-flow balances in the cumulative reactor-volume coordinate. -/
structure PlugFlowBalance (v : ℝ) (a p consume form : ℝ → ℝ) : Prop where
  /-- The reactor has positive volume. -/
  volume_pos : 0 < v
  /-- Reactant disappears at a positive rate throughout the reactor. -/
  consume_pos : ∀ z ∈ Icc 0 v, 0 < consume z
  /-- Reactant consumption varies continuously with cumulative volume. -/
  consume_cont : ContinuousOn consume (Icc 0 v)
  /-- Product formation varies continuously with cumulative volume. -/
  form_cont : ContinuousOn form (Icc 0 v)
  /-- Reactant flow decreases at the local consumption rate. -/
  reactant_balance : ∀ z ∈ Icc 0 v, HasDerivAt a (-(consume z)) z
  /-- Product flow changes at the local formation rate. -/
  product_balance : ∀ z ∈ Icc 0 v, HasDerivAt p (form z) z

private theorem flow_integrals {v : ℝ} {a p w r : ℝ → ℝ} (h : PlugFlowBalance v a p w r) :
    a 0 - a v = ∫ z in 0..v, w z ∧ p v - p 0 = ∫ z in 0..v, r z := by
  have hi : IntervalIntegrable w volume 0 v :=
      h.consume_cont.intervalIntegrable_of_Icc h.volume_pos.le
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun z => -(w z))
    (by simpa [uIcc_of_le h.volume_pos.le] using h.reactant_balance) hi.neg
  rw [intervalIntegral.integral_neg] at ha
  refine ⟨by linarith, Eq.symm ?_⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa [uIcc_of_le h.volume_pos.le] using h.product_balance)
    (h.form_cont.intervalIntegrable_of_Icc h.volume_pos.le)

/-- The overall selectivity weights the local fraction by feed disappearance. -/
theorem pfr_selectivity_eq_weightedAverage {v : ℝ} {a p w r : ℝ → ℝ}
    (h : PlugFlowBalance v a p w r) :
    selectivity (a 0 - a v) (p v - p 0) =
      (∫ z in 0..v, selectivity (w z) (r z) * w z) / (∫ z in 0..v, w z) := by
  obtain ⟨ha, hp⟩ := flow_integrals h
  rw [selectivity, ha, hp]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le h.volume_pos.le] at hz
  simp [selectivity, (h.consume_pos z hz).ne']

/-- Either direction of monotonicity gives bounds by the two endpoint fractions. -/
theorem pfr_selectivity_between_endpoints {v : ℝ} {a p w r : ℝ → ℝ}
    (h : PlugFlowBalance v a p w r)
    (hm : MonotoneOn (fun z => selectivity (w z) (r z)) (Icc 0 v) ∨
      AntitoneOn (fun z => selectivity (w z) (r z)) (Icc 0 v)) :
    selectivity (a 0 - a v) (p v - p 0) ∈
      uIcc (selectivity (w 0) (r 0)) (selectivity (w v) (r v)) := by
  let s := fun z => selectivity (w z) (r z)
  have h0 := left_mem_Icc.mpr h.volume_pos.le
  have hv := right_mem_Icc.mpr h.volume_pos.le
  have hb (z : ℝ) (hz : z ∈ Icc 0 v) : s z ∈ uIcc (s 0) (s v) := by
    rcases hm with inc | dec
    · exact mem_uIcc_of_le (inc h0 hz hz.1) (inc hz hv hz.2)
    · exact mem_uIcc_of_ge (dec hz hv hz.2) (dec h0 hz hz.1)
  have hw : IntervalIntegrable w volume 0 v :=
      h.consume_cont.intervalIntegrable_of_Icc h.volume_pos.le
  have hr : IntervalIntegrable r volume 0 v := h.form_cont.intervalIntegrable_of_Icc h.volume_pos.le
  have hsum : 0 < ∫ z in 0..v, w z := intervalIntegral.integral_pos h.volume_pos h.consume_cont
    (fun z hz => (h.consume_pos z ⟨hz.1.le, hz.2⟩).le) ⟨0, h0, h.consume_pos 0 h0⟩
  have he z (hz : z ∈ Icc 0 v) : s z * w z = r z := div_mul_cancel₀ _ (h.consume_pos z hz).ne'
  obtain ⟨ha, hp⟩ := flow_integrals h
  rw [selectivity, ha, hp]
  change min (s 0) (s v) ≤ _ ∧ _ ≤ max (s 0) (s v)
  constructor
  · apply (le_div_iff₀ hsum).mpr
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h.volume_pos.le (hw.const_mul _) hr
      fun z hz => (mul_le_mul_of_nonneg_right
          (hb z hz).1 (h.consume_pos z hz).le).trans_eq (he z hz)
  · apply (div_le_iff₀ hsum).mpr
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h.volume_pos.le hr (hw.const_mul _)
      fun z hz => (he z hz).symm.le.trans
        (mul_le_mul_of_nonneg_right (hb z hz).2 (h.consume_pos z hz).le)

/-- Stoichiometry of the competing steps A → P and A → B. -/
def parallelStoich : StoichMatrix (Fin 3) (Fin 2) := !![-1, -1; 1, 0; 0, 1]

/-- Stoichiometry of the consecutive steps A → P and P → B. -/
def seriesStoich : StoichMatrix (Fin 3) (Fin 2) := !![-1, 0; 1, -1; 0, 1]

/-- The two independent paths A -> P and A -> B share the reactant pool. -/
theorem parallel_outlet_from_extents (feed desired other : ℝ) :
    outlet feed parallelStoich ![desired, other] = ![feed - (desired + other), desired, other] := by
  ext i
  fin_cases i <;> simp [outlet, parallelStoich, castReal, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- Local fraction for competing rates of orders two (desired) and one (other). -/
def parallelSelectivity (kd ku c : ℝ) : ℝ :=
  selectivity (kd * c ^ 2 + ku * c) (kd * c ^ 2)

theorem parallel_selectivity_strictMono {kd ku : ℝ} (hd : 0 < kd) (hu : 0 < ku) :
    StrictMonoOn (parallelSelectivity kd ku) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  unfold parallelSelectivity selectivity
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos hd hu) hx) hy) (sub_pos.mpr hxy)]

/-- With a positive bounded concentration the highest concentration uniquely maximizes
the desired fraction, hence also yield at fixed positive conversion. -/
theorem parallel_optimum_at_upper_endpoint {kd ku lo hi c x : ℝ}
    (hd : 0 < kd) (hu : 0 < ku) (hl : 0 < lo) (hc : c ∈ Icc lo hi) (hx : 0 < x) :
    x * parallelSelectivity kd ku c ≤ x * parallelSelectivity kd ku hi ∧
      (x * parallelSelectivity kd ku c = x * parallelSelectivity kd ku hi ↔ c = hi) := by
  have hm := parallel_selectivity_strictMono hd hu
  have hc' : c ∈ Ioi 0 := hl.trans_le hc.1
  have hh : hi ∈ Ioi 0 := (hl.trans_le hc.1).trans_le hc.2
  exact ⟨mul_le_mul_of_nonneg_left (hm.monotoneOn hc' hh hc.2) hx.le,
    (mul_right_inj' hx.ne').trans (hm.injOn.eq_iff hc' hh)⟩

/-- In A -> P -> B, the second extent removes desired intermediate. -/
theorem series_outlet_from_extents (feed first second : ℝ) :
    outlet feed seriesStoich ![first, second] = ![feed - first, first - second, second] := by
  ext i
  fin_cases i <;> simp [outlet, seriesStoich, castReal, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ] <;> ring

theorem series_yield_bound {feed first second : ℝ} (hf : 0 < feed) (hs : 0 ≤ second)
    (ho : second ≤ first) (_hfirst : first ≤ feed) :
    productYield feed (outlet feed seriesStoich ![first, second] 1) ∈
      Icc 0 (conversion feed first) ∧
    (productYield feed (outlet feed seriesStoich ![first, second] 1) = conversion feed first ↔
      second = 0) := by
  rw [series_outlet_from_extents]
  change (0 ≤ (first - second) / feed ∧ _ ≤ _) ∧
      ((first - second) / feed = first / feed ↔ second = 0)
  exact ⟨⟨div_nonneg (sub_nonneg.mpr ho) hf.le,
    div_le_div_of_nonneg_right (sub_le_self _ hs) hf.le⟩,
    (div_left_inj₀ hf.ne').trans (by constructor <;> intro h <;> linarith)⟩

/-- First-order series kinetics in a steady tank, with residence time t.
The fresh feed and outlet concentrations use the same volumetric flow. -/
structure SeriesTank (feed k₁ k₂ t a p : ℝ) : Prop where
  /-- Feed depletion equals residence time times the first reaction rate. -/
  reactant : feed - a = t * (k₁ * a)
  /-- Intermediate concentration equals residence time times net formation rate. -/
  intermediate : p = t * (k₁ * a - k₂ * p)

private theorem tank_elimination {feed k₁ k₂ t a p : ℝ} (h : SeriesTank feed k₁ k₂ t a p) :
    p * ((1 + k₁ * t) * (1 + k₂ * t)) = feed * (k₁ * t) := by
  linear_combination (1 + k₁ * t) * h.intermediate - (k₁ * t) * h.reactant

theorem series_tank_yield_from_balances {feed k₁ k₂ t a p : ℝ} (hf : 0 < feed)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (ht : 0 ≤ t) (h : SeriesTank feed k₁ k₂ t a p) :
    productYield feed p = k₁ * t / ((1 + k₁ * t) * (1 + k₂ * t)) := by
  unfold productYield
  apply (div_eq_div_iff hf.ne' (by positivity)).mpr
  rw [tank_elimination h, mul_comm]

theorem series_tank_selectivity_from_balances {feed k₁ k₂ t a p : ℝ}
    (hf : 0 < feed) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (ht : 0 < t)
    (h : SeriesTank feed k₁ k₂ t a p) :
    selectivity (feed - a) p = 1 / (1 + k₂ * t) := by
  have hbal : a * (1 + k₁ * t) = feed := by linarith only [h.reactant]
  have ha : a ≠ 0 := fun hz => by rw [hz, zero_mul] at hbal; exact hf.ne hbal
  have hsp : feed - a ≠ 0 := h.reactant.trans_ne (mul_ne_zero ht.ne' (mul_ne_zero h₁.ne' ha))
  apply (div_eq_div_iff hsp (by positivity : (1 + k₂ * t : ℝ) ≠ 0)).mpr
  linear_combination h.intermediate - h.reactant

/-- The intermediate yield peaks at the reciprocal geometric mean of the rate
constants, uniquely among all nonnegative steady residence times. -/
theorem series_tank_optimal_residence {feed k₁ k₂ : ℝ}
    (hf : 0 < feed) (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    ∃ aPeak pPeak, SeriesTank feed k₁ k₂ (1 / Real.sqrt (k₁ * k₂)) aPeak pPeak ∧
      ∀ t a p, 0 ≤ t → SeriesTank feed k₁ k₂ t a p →
        productYield feed p ≤ productYield feed pPeak ∧
          (productYield feed p = productYield feed pPeak ↔ t = 1 / Real.sqrt (k₁ * k₂)) := by
  let v := 1 / Real.sqrt (k₁ * k₂)
  have hv : 0 < v := by dsimp [v]; positivity
  let aPeak := feed / (1 + k₁ * v)
  let pPeak := v * (k₁ * aPeak) / (1 + k₂ * v)
  have hPeak : SeriesTank feed k₁ k₂ v aPeak pPeak := by
    have ha : aPeak * (1 + k₁ * v) = feed := div_mul_cancel₀ _ (by positivity)
    have hp : pPeak * (1 + k₂ * v) = v * (k₁ * aPeak) := div_mul_cancel₀ _ (by positivity)
    exact ⟨by linarith only [ha], by linarith only [hp]⟩
  refine ⟨aPeak, pPeak, hPeak, ?_⟩
  intro t a p ht h
  have hsq : k₁ * k₂ * v ^ 2 = 1 := by
    rw [show v ^ 2 = 1 / (Real.sqrt (k₁ * k₂)) ^ 2 by simp [v], Real.sq_sqrt (by positivity)]
    field_simp
  let d := fun u : ℝ => (1 + k₁ * u) * (1 + k₂ * u)
  have hd (u : ℝ) (hu : 0 ≤ u) : 0 < d u := by dsimp [d]; positivity
  have hdiff : v * (k₁ * v * d t - k₁ * t * d v) = k₁ * (v - t) ^ 2 := by
    dsimp [d]
    linear_combination k₁ * t * (t - v) * hsq
  rw [series_tank_yield_from_balances hf h₁ h₂ ht h,
    series_tank_yield_from_balances hf h₁ h₂ hv.le hPeak]
  change k₁ * t / d t ≤ k₁ * v / d v ∧ (k₁ * t / d t = k₁ * v / d v ↔ t = v)
  refine ⟨(div_le_div_iff₀ (hd t ht) (hd v hv.le)).mpr ?_, ?_⟩
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hv).mp
      (hdiff.trans_ge (mul_nonneg h₁.le (sq_nonneg _))))
  · constructor
    · intro he
      have heq := (div_eq_div_iff (hd t ht).ne' (hd v hv.le).ne').mp he
      rw [heq, sub_self, mul_zero] at hdiff
      have hz := (mul_eq_zero.mp hdiff.symm).resolve_left h₁.ne'
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).symm
    · rintro rfl
      rfl

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Conversion calculated from molar flow rates. -/
noncomputable def flowConversion
    (spent : Quantity (base .amount - base .time))
    (feed : Quantity (base .amount - base .time)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (spent / feed)

/-- SI reading of conversion calculated from molar flow rates. -/
@[chemlib_simp] theorem flowConversion_value
    (spent : Quantity (base .amount - base .time))
    (feed : Quantity (base .amount - base .time)) :
    (flowConversion spent feed).value =
      spent.value / feed.value := by
  unfold flowConversion
  chemlib_units

/-- Coherent unit conversion for conversion calculated from molar flow rates. -/
@[chemlib_simp] theorem flowConversion_toUnits (u : UnitScale)
    (spent : Quantity (base .amount - base .time))
    (feed : Quantity (base .amount - base .time)) :
    toUnits u (flowConversion spent feed) =
      toUnits u spent / toUnits u feed := by
  simp only [flowConversion, toUnits_cast, toUnits_div]

/-- Unreacted and consumed molar flow together account for the feed. -/
theorem feed_balance (feed spent : Quantity (base .amount - base .time)) :
    (feed - spent).value + spent.value = feed.value := by
  chemlib_stoich

/-- Changing the molar flow unit preserves conversion. -/
theorem conversion_in_units (u : UnitScale) (feed spent : Quantity (base .amount - base .time)) :
    conversion (toUnits u feed) (toUnits u spent) = (flowConversion spent feed).value := by
  unfold conversion
  chemlib_simp_all

open Chemlib.Foundations

/-- With fixed feed the conversion readout preserves the order of consumption. -/
theorem conversion_readout_mono {A : Type*} [LinearTransportLaw A] (a : A)
    {feed x y : ℝ} (hf : 0 < feed) (h : x ≤ y) :
    LinearTransportLaw.J a (conversion feed x) ≤ LinearTransportLaw.J a (conversion feed y) :=
  LinearTransportLaw.flux_mono a (div_le_div_of_nonneg_right h hf.le)

/-- At equal consecutive rates the best intermediate recovery on unit feed is 1/e. -/
theorem equal_rate_recovery :
    productYield 1 (ConsecutiveReactions.peakYield 1) = Real.exp (-1) := by
  rw [productYield, div_one, ConsecutiveReactions.peakYield_equal]

end Chemlib.ChemicalEngineering.ConversionSelectivity
