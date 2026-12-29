/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.SurfaceAndCatalysis.CatalyticCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Christiansen turnover for a reversible ring

Each edge connects state i to state i + 1 modulo m. Rates are pseudo-first-order
at fixed activities. Dividing the tree weights by the product of forward rates
gives residence times. No division by the net driving force is needed at equilibrium.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.UnicyclicCatalyticCycle

noncomputable section

section UnicyclicCore
open CatalyticCycle Finset
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] (f b : Fin m → ℝ)

/-- Product of backward to forward rate ratios along an oriented path. -/
def pathRatio (i : Fin m) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, b (i + (↑j : Fin m)) / f (i + (↑j : Fin m))

/-- Residence-time contribution from the path of length n starting at i. -/
def christiansenTerm (i : Fin m) (n : ℕ) : ℝ :=
  pathRatio f b i n / f (i + (↑n : Fin m))

/-- Total tree weight for state i, normalized by the product of forward rates. -/
def stateWeight (i : Fin m) : ℝ :=
  ∑ n ∈ range m, christiansenTerm f b i n

/-- Sum of the normalized Christiansen weights. -/
def christiansenDenom : ℝ := ∑ i, stateWeight f b i

/-- Signed turnover frequency at unit total loading. -/
def unicyclicNetFlux : ℝ :=
  (1 - (∏ i, b i) / ∏ i, f i) / christiansenDenom f b

theorem pathRatio_cycle (i : Fin m) :
    pathRatio f b i m = (∏ j, b j) / ∏ j, f j := by
  unfold pathRatio
  rw [← Fin.prod_univ_eq_prod_range, ← prod_div_distrib]
  simpa using Equiv.prod_comp (Equiv.addLeft i) (fun j => b j / f j)

variable {f b} (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)

include hf hb in
theorem stateWeight_pos (i : Fin m) : 0 < stateWeight f b i :=
  sum_pos (fun _ _ => div_pos (prod_pos (fun _ _ => div_pos (hb _) (hf _))) (hf _))
    (nonempty_range_iff.mpr (NeZero.ne m))

include hf hb in
theorem christiansenDenom_pos : 0 < christiansenDenom f b :=
  sum_pos (fun i _ => stateWeight_pos hf hb i) univ_nonempty

include hf in
private theorem path_balance {x : Fin m → ℝ} {r : ℝ}
    (hs : ∀ i, f i * x i - b i * x (i + 1) = r) (i : Fin m) :
    r * stateWeight f b i = (1 - (∏ j, b j) / ∏ j, f j) * x i := by
  let y := fun n : ℕ => pathRatio f b i n * x (i + (↑n : Fin m))
  have step (n : ℕ) : r * christiansenTerm f b i n = y n - y (n + 1) := by
    rw [← hs (i + (↑n : Fin m))]
    simp only [y, christiansenTerm, pathRatio, prod_range_succ, Nat.cast_add, Nat.cast_one,
      ← add_assoc]
    field_simp [(hf (i + (↑n : Fin m))).ne']
  rw [stateWeight, mul_sum, sum_congr rfl (fun n _ => step n), sum_range_sub']
  simp only [y, pathRatio_cycle, Fin.natCast_self, Nat.cast_zero, add_zero, sub_mul, one_mul]
  simp [pathRatio]

/-- A constant edge flux and total loading force the Christiansen formula. -/
theorem christiansen_steady_state (_hm : 2 ≤ m) (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)
    {x : Fin m → ℝ} {r L : ℝ} (hL : ∑ i, x i = L)
    (hs : ∀ i, f i * x i - b i * x (i + 1) = r) :
    r = L * unicyclicNetFlux f b := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => path_balance hf hs i)
  rw [← mul_sum, ← mul_sum, hL, mul_comm _ L] at h
  rw [unicyclicNetFlux, ← mul_div_assoc, eq_div_iff (christiansenDenom_pos hf hb).ne']
  exact h

include hf in
private theorem stateWeight_balance (i : Fin m) :
    f i * stateWeight f b i - b i * stateWeight f b (i + 1) =
      1 - (∏ j, b j) / ∏ j, f j := by
  have step (n : ℕ) :
      f i * christiansenTerm f b i (n + 1) = b i * christiansenTerm f b (i + 1) n := by
    simp only [christiansenTerm, pathRatio, prod_range_succ', Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, add_zero, add_assoc, add_comm (1 : Fin m)]
    field_simp [(hf i).ne']
  have h := sum_range_sub' (fun n => f i * christiansenTerm f b i n) m
  simp only [step, sum_sub_distrib, ← mul_sum] at h
  rw [stateWeight, stateWeight, h, christiansenTerm, christiansenTerm, pathRatio_cycle]
  simp [pathRatio, (hf i).ne', mul_div_cancel₀ _ (hf i).ne']

/-- The normalized tree weights realize the steady flux even at detailed balance. -/
theorem exists_steady_state (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i) :
    ∃ x : Fin m → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧
      ∀ i, f i * x i - b i * x (i + 1) = unicyclicNetFlux f b := by
  have hd := christiansenDenom_pos hf hb
  refine ⟨fun i => stateWeight f b i / christiansenDenom f b,
    fun i => div_pos (stateWeight_pos hf hb i) hd, ?_, ?_⟩
  · rw [← sum_div]
    exact div_self hd.ne'
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, stateWeight_balance hf, unicyclicNetFlux]

/-- Local detailed balance determines the full thermodynamic cycle and its stall point. -/
theorem thermodynamic_cycle (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)
    {g : Fin m → ℝ} (h : ∀ i, f i / b i = Real.exp (-g i)) :
    (∏ i, f i) / (∏ i, b i) = equilibriumConstant g ∧
      (unicyclicNetFlux f b = 0 ↔ equilibriumConstant g = 1) := by
  refine ⟨equilibrium_constant_product h, ?_⟩
  have hF := prod_pos (s := univ) (fun i _ => hf i)
  have hB := prod_pos (s := univ) (fun i _ => hb i)
  rw [← equilibrium_constant_product h, unicyclicNetFlux, div_eq_zero_iff,
    or_iff_left (christiansenDenom_pos hf hb).ne', sub_eq_zero, eq_div_iff hF.ne',
    div_eq_iff hB.ne', one_mul, one_mul]

/-- Multiplying both rates of each edge by s leaves every path ratio fixed. -/
def scaledFlux (f b s : Fin m → ℝ) : ℝ :=
  (1 - (∏ i, b i) / ∏ i, f i) /
    ∑ i, ∑ n ∈ range m, christiansenTerm f b i n / s (i + (↑n : Fin m))

theorem scaledFlux_eq (f b s : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    scaledFlux f b s = unicyclicNetFlux (s * f) (s * b) := by
  have hp := prod_pos (s := univ) (fun i _ => hs i)
  simp only [scaledFlux, unicyclicNetFlux, christiansenDenom, stateWeight, christiansenTerm,
    pathRatio, Pi.mul_apply, prod_mul_distrib, mul_div_mul_left _ _ hp.ne',
    mul_div_mul_left _ _ (hs _).ne']
  simp only [div_div, mul_comm (s _) (f _)]

private theorem scaledFlux_one (f b : Fin m → ℝ) :
    scaledFlux f b 1 = unicyclicNetFlux f b := by
  simp [scaledFlux, unicyclicNetFlux, christiansenDenom, stateWeight]

include hf hb in
private theorem scaledFlux_diff : DifferentiableAt ℝ (scaledFlux f b) 1 := by
  have hd := (christiansenDenom_pos hf hb).ne'
  unfold scaledFlux
  fun_prop (disch := simp_all [christiansenDenom, stateWeight])

/-- Campbell control is d log |TOF| / dt at t = 0 when both rates of edge i are
multiplied by exp t and all other edges are unchanged. -/
@[nolint defsWithUnderscore]
def X_RC (f b : Fin m → ℝ) (i : Fin m) : ℝ :=
  deriv (fun t => Real.log |scaledFlux f b (1 + (Real.exp t - 1) • Pi.single i 1)|) 0

theorem X_RC_eq (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)
    (hn : unicyclicNetFlux f b ≠ 0) (i : Fin m) :
    X_RC f b i = rateControl (scaledFlux f b) i := by
  have h : HasDerivAt (fun t => (1 : Fin m → ℝ) + (Real.exp t - 1) • Pi.single i 1)
      (Pi.single i 1) 0 := by
    simpa using (((Real.hasDerivAt_exp 0).sub_const 1).smul_const
      (Pi.single i (1 : ℝ))).const_add (1 : Fin m → ℝ)
  have hc := (scaledFlux_diff hf hb).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have hl := hc.log (by simpa [scaledFlux_one] using hn)
  simpa [X_RC, rateControl, Function.comp_def, Real.log_abs] using hl.deriv

/-- Equivalently evaluate the derivative directly on the perturbed elementary rates. -/
theorem X_RC_log_perturbation (f b : Fin m → ℝ) (i : Fin m) :
    let s := fun (t : ℝ) (j : Fin m) => if i = j then Real.exp t else 1
    X_RC f b i = deriv (fun t =>
      Real.log |unicyclicNetFlux (s t * f) (s t * b)|) 0 := by
  intro s
  have he (t : ℝ) : (1 : Fin m → ℝ) + (Real.exp t - 1) • Pi.single i 1 = s t := by
    ext j
    by_cases h : i = j <;> simp [s, h]
  have hp (t : ℝ) (j : Fin m) : 0 < s t j := by
    unfold s
    split <;> positivity
  simp only [X_RC, he, fun t => scaledFlux_eq f b (s t) (hp t)]

/-- Euler's identity for simultaneous scaling, excluding stall. -/
theorem campbell_sum (hf : ∀ i, 0 < f i) (hb : ∀ i, 0 < b i)
    (hn : unicyclicNetFlux f b ≠ 0) : ∑ i, X_RC f b i = 1 := by
  simp only [X_RC_eq hf hb hn]
  apply campbell_sum_of_homogeneous (scaledFlux_diff hf hb) (by rwa [scaledFlux_one])
  intro t _
  simp only [scaledFlux, Pi.one_apply, div_one, ← sum_div, div_div_eq_mul_div, mul_div_assoc,
    mul_comm]

/-- Bell–Evans–Polanyi rate with intercept and reaction energy already divided by RT. -/
def bepRateDimensionless (A intercept slope reaction : ℝ) : ℝ :=
  A * Real.exp (-(intercept + slope * reaction))

theorem bepRate_scaled (A E α G invRT : ℝ) :
    bepRateDimensionless A (invRT * E) α (invRT * G) =
      A * Real.exp (-invRT * (E + α * G)) := by
  unfold bepRateDimensionless
  ring_nf

open Chemlib.Foundations.Units

/-- Signed turnover in the same frequency units as the elementary rates. -/
def turnoverFrequency (kf kr : Fin m → Quantity Frequency) : Quantity Frequency :=
  ⟨unicyclicNetFlux (fun i => (kf i).value) (fun i => (kr i).value)⟩

theorem turnoverFrequency_steady (hm : 2 ≤ m) (kf kr : Fin m → Quantity Frequency)
    (hF : ∀ i, 0 < (kf i).value) (hB : ∀ i, 0 < (kr i).value)
    {x : Fin m → ℝ} (hx : ∑ i, x i = 1) (r : Quantity Frequency)
    (hs : ∀ i, x i • kf i - x (i + 1) • kr i = r) :
    r = turnoverFrequency kf kr := by
  apply Quantity.ext
  simpa only [one_mul, turnoverFrequency] using christiansen_steady_state hm hF hB hx (r := r.value)
    (fun i => by rw [← hs i, mul_comm, mul_comm (kr i).value]; rfl)

end UnicyclicCore

end

noncomputable section

section UnicyclicQuantity

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics.ActivatedRateClass

/-- One Brønsted–Evans–Polanyi step with fixed reaction energy. -/
structure BarrierStep where
  /-- Attempt frequency. -/
  A : ℝ
  /-- Zero-driving barrier. -/
  E : ℝ
  /-- Barrier response to reaction free energy. -/
  α : ℝ
  /-- Free energy of reaction. -/
  G : ℝ
  positive : 0 < A

/-- The barrier varies affinely with reaction free energy. -/
instance bepLaw : ActivatedRateLaw BarrierStep where
  prefactor m := m.A
  barrier m := m.E + m.α * m.G
  prefactor_pos m := m.positive
  rate m rt := bepRateDimensionless m.A (rt⁻¹ * m.E) m.α (rt⁻¹ * m.G)
  rate_eq m rt _ := by
    rw [bepRate_scaled, div_eq_mul_inv]
    ring_nf

/-- Effective barrier in energy coordinates. -/
@[chemlib_simp] theorem bep_barrier (m : BarrierStep) :
    ActivatedRateLaw.barrier m = m.E + m.α * m.G := rfl

/-- Amount produced by a fixed site inventory over a steady interval. -/
def turnoverAmount
    (n : Quantity (base .amount)) (r : Quantity Frequency) (dt : Quantity (base .time)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((n * r) * dt)

/-- SI value of the amount produced by a fixed site inventory over a steady interval. -/
@[chemlib_simp] theorem turnoverAmount_value
    (n : Quantity (base .amount)) (r : Quantity Frequency) (dt : Quantity (base .time)) :
    (turnoverAmount n r dt).value =
      n.value * r.value * dt.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_turnoverAmount (u : UnitScale)
    (n : Quantity (base .amount)) (r : Quantity Frequency) (dt : Quantity (base .time)) :
    toUnits u (turnoverAmount n r dt) =
      toUnits u n * toUnits u r * toUnits u dt := by
  unfold turnoverAmount
  chemlib_units

end UnicyclicQuantity

end

end Chemlib.SurfaceAndCatalysis.UnicyclicCatalyticCycle
