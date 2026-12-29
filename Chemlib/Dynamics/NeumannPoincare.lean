/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Basic
public import Chemlib.Foundations.LinearTransportClass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sharp Neumann inequality for finite cosine expansions

The normalized integral is taken on the closed interval. Frequencies in the
finite sum start at one, so the constant coefficient is always the mean.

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

noncomputable section

namespace Chemlib.Dynamics.NeumannPoincare

open MeasureTheory Real

/-- The spatial domain, including both reflecting endpoints. -/
abbrev Segment (L : ℝ) := Set.Icc (0 : ℝ) L

/-- Lebesgue measure divided by the length. -/
def law (L : ℝ) : Measure (Segment L) :=
  ENNReal.ofReal L⁻¹ • Measure.comap Subtype.val (volume : Measure ℝ)

/-- Normalized volume for local use. -/
@[instance_reducible] def space (L : ℝ) : MeasureSpace (Segment L) where
  volume := law L

variable {L : ℝ}

/-- Normalization for positive lengths. -/
theorem probability (h : 0 < L) : IsProbabilityMeasure (law L) := by
  constructor
  rw [law, smul_apply, smul_eq_mul,
    ← volume_set_subtypeVal_def,
    ← volume_image_subtypeVal measurableSet_Icc, Set.image_univ, Subtype.range_coe,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h.ne',
    ENNReal.ofReal_one]

/-- Convert normalized averages to ordinary interval integrals.
This change of variables is unconditional under Bochner totalization. -/
theorem average (h : 0 < L) (f : ℝ → ℝ) :
    (∫ x, f x ∂law L) = L⁻¹ * ∫ x in (0 : ℝ)..L, f x := by
  rw [law, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_subtype_comap measurableSet_Icc f, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le h.le]

/-- Transfer integrability to the unnormalized interval for the fundamental theorem. -/
theorem interval (h : 0 < L) {f : ℝ → ℝ} (hf : Integrable (fun x : Segment L => f x) (law L)) :
    IntervalIntegrable f volume 0 L := by
  rw [law, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hf
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.le,
    integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  exact hf

/-- Cosine with signed integer mode index. -/
def C (L : ℝ) (k : ℤ) (x : ℝ) := cos (k * (π / L) * x)

/-- Sine with signed integer mode index. -/
def S (L : ℝ) (k : ℤ) (x : ℝ) := sin (k * (π / L) * x)

/-- The zero mode is the only cosine with nonzero mean. -/
theorem mean_cos (h : 0 < L) (k : ℤ) :
    (∫ x, C L k x ∂law L) = if k = 0 then 1 else 0 := by
  have := probability h
  by_cases hk : k = 0
  · simp [hk, C]
  rw [ite_eq_right hk, average h (C L k)]
  let w := (k : ℝ) * (π / L)
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hk) (by positivity)
  have hd (x : ℝ) : HasDerivAt (fun y => sin (w * y) / w) (C L k x) x := by
    simpa [C, w, mul_div_cancel_right₀ _ hw] using
      (((hasDerivAt_id' x).const_mul w).sin.div_const w)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (C L k) by unfold C; fun_prop).intervalIntegrable _ _),
    show w * L = k * π by unfold w; field_simp, sin_int_mul_pi]
  simp

private theorem pair (h : 0 < L) (m n : ℕ) (e : ℝ) :
    (∫ x, (C L (m - (n : ℤ)) x + e * C L (m + (n : ℤ)) x) / 2 ∂law L) =
      ((if m = n then 1 else 0) + e * (if m + n = 0 then 1 else 0)) / 2 := by
  have := probability h
  have hi (k : ℤ) : Integrable (fun x : Segment L => C L k x) (law L) :=
    (show Continuous (fun x : Segment L => C L k x) by
      unfold C; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_div, integral_add (hi _) ((hi _).const_mul _), integral_const_mul,
    mean_cos h, mean_cos h]
  simp [sub_eq_zero, show (m : ℤ) + n = 0 ↔ m + n = 0 by omega]

/-- Cosine Gram matrix, including the constant. -/
theorem cos_orthogonal (h : 0 < L) (m n : ℕ) :
    (∫ x, C L m x * C L n x ∂law L) =
      ((if m = n then 1 else 0) + (if m + n = 0 then 1 else 0)) / 2 := by
  rw [← one_mul (if m + n = 0 then (1 : ℝ) else 0), ← pair h m n 1]
  apply integral_congr_ae
  filter_upwards with x
  simp only [C, Int.cast_sub, Int.cast_add, sub_mul, add_mul, cos_sub, cos_add]
  ring

/-- Sine Gram matrix, including the vanishing zeroth sine. -/
theorem sin_orthogonal (h : 0 < L) (m n : ℕ) :
    (∫ x, S L m x * S L n x ∂law L) =
      ((if m = n then 1 else 0) + -1 * (if m + n = 0 then 1 else 0)) / 2 := by
  rw [← pair h m n (-1)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [C, S, Int.cast_sub, Int.cast_add, sub_mul, add_mul, cos_sub, cos_add]
  ring

open Finset

private theorem parseval (h : 0 < L) (N : ℕ) (a : ℕ → ℝ) (v : ℕ → ℝ → ℝ)
    (hc : ∀ k, Continuous (v k))
    (ho : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (∫ x, v m x * v n x ∂law L) = if m = n then 1 / 2 else 0) :
    (∫ x, (∑ k ∈ Icc 1 N, a k * v k x) ^ 2 ∂law L) =
      ∑ k ∈ Icc 1 N, a k ^ 2 / 2 := by
  have := probability h
  let b (k : ℕ) (x : Segment L) := a k * v k x
  have hi (m n : ℕ) : Integrable (fun x => b m x * b n x) (law L) :=
    (show Continuous (fun x => b m x * b n x) by
      unfold b; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [sq, sum_mul, mul_sum]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun n _ => hi m n)]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (fun n _ => hi m n)]
  have e (n : ℕ) (hn : n ∈ Icc 1 N) :
      (∫ x, a m * v m x * (a n * v n x) ∂law L) =
        a m * a n * (if m = n then 1 / 2 else 0) := by
    simp_rw [mul_mul_mul_comm (a m) _ (a n), integral_const_mul,
      ho m n (mem_Icc.mp hm).1 (mem_Icc.mp hn).1]
  rw [sum_eq_single_of_mem m hm]
  · rw [e m hm]
    simp [div_eq_mul_inv]
  · intro n hn hne
    rw [e n hn]
    simp [Ne.symm hne]

/-- Cosine expansion through degree N. -/
def poly (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  a 0 + ∑ k ∈ Icc 1 N, a k * C L k x

/-- Constant coefficient of a cosine expansion. -/
theorem mean_poly (h : 0 < L) (N : ℕ) (a : ℕ → ℝ) :
    (∫ x, poly L N a x ∂law L) = a 0 := by
  have := probability h
  have hi (k : ℕ) (_ : k ∈ Icc 1 N) :
      Integrable (fun x : Segment L => a k * C L k x) (law L) :=
    (show Continuous (fun x : Segment L => a k * C L k x) by
      unfold C; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold poly
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_finsetSum _ hi,
    integral_const, probReal_univ, one_smul, add_eq_left]
  refine sum_eq_zero fun k hk => ?_
  rw [integral_const_mul, mean_cos h]
  simp [show k ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hk).1]

/-- Exact squared fluctuation. -/
theorem centered (h : 0 < L) (N : ℕ) (a : ℕ → ℝ) :
    (∫ x, (poly L N a x - ∫ y, poly L N a y ∂law L) ^ 2 ∂law L) =
      ∑ k ∈ Icc 1 N, a k ^ 2 / 2 := by
  rw [mean_poly h]
  simp only [poly, add_sub_cancel_left]
  refine parseval h N a (fun k => C L k) (by intro k; unfold C; fun_prop) ?_
  intro m n hm _hn
  rw [cos_orthogonal h]
  split <;> simp [show m ≠ 0 by omega]

/-- Derivative of a finite cosine expansion. -/
theorem slope (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv (poly L N a) x =
      ∑ k ∈ Icc 1 N, (-(a k * k * (π / L))) * S L k x := by
  apply HasDerivAt.deriv
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro k _
  convert (((hasDerivAt_id' x).const_mul ((k : ℝ) * (π / L))).cos.const_mul (a k)) using 1
  · simp [C]
  · simp [S]
    ring

/-- Scaled Dirichlet integral. -/
theorem gradient (h : 0 < L) (N : ℕ) (a : ℕ → ℝ) :
    (L / π) ^ 2 * (∫ x, deriv (poly L N a) x ^ 2 ∂law L) =
      ∑ k ∈ Icc 1 N, a k ^ 2 / 2 * (k : ℝ) ^ 2 := by
  simp_rw [slope]
  rw [parseval h N _ (fun k => S L k) (by intro k; unfold S; fun_prop), mul_sum]
  · refine sum_congr rfl fun k _ => ?_
    field_simp
  · intro m n hm _hn
    rw [sin_orthogonal h]
    split <;> simp [show m ≠ 0 by omega]

/-- Sharp Neumann inequality and its complete equality criterion. -/
theorem wirtinger (h : 0 < L) (N : ℕ) (a : ℕ → ℝ) :
    let V := ∫ x, (poly L N a x - ∫ y, poly L N a y ∂law L) ^ 2 ∂law L
    let E := (L / π) ^ 2 * (∫ x, deriv (poly L N a) x ^ 2 ∂law L)
    V ≤ E ∧ (V = E ↔ ∀ k ∈ Icc 2 N, a k = 0) := by
  dsimp only
  rw [centered h, gradient h]
  have le (k : ℕ) (hk : k ∈ Icc 1 N) : a k ^ 2 / 2 ≤ a k ^ 2 / 2 * (k : ℝ) ^ 2 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk')
  refine ⟨sum_le_sum le, (sum_eq_sum_iff_of_le le).trans ⟨?_, ?_⟩⟩
  · intro he k hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hl
    by_contra ha
    apply (lt_irrefl (a k ^ 2 / 2))
    exact lt_of_lt_of_eq (lt_mul_of_one_lt_right (by positivity) (by nlinarith :
      1 < (k : ℝ) ^ 2)) (he k (mem_Icc.mpr ⟨by omega, hu⟩)).symm
  · intro ha k hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp hk
    by_cases hk1 : k = 1
    · simp [hk1]
    · simp [ha k (mem_Icc.mpr ⟨by omega, hu⟩)]

/-- Interval integral formulation with the ordinary spatial mean. -/
theorem wirtinger_interval (h : 0 < L) (N : ℕ) (a : ℕ → ℝ) :
    let u := poly L N a
    let b := L⁻¹ * ∫ x in (0 : ℝ)..L, u x
    let V := L⁻¹ * ∫ x in (0 : ℝ)..L, (u x - b) ^ 2
    let E := (L / π) ^ 2 * (L⁻¹ * ∫ x in (0 : ℝ)..L, deriv u x ^ 2)
    V ≤ E ∧ (V = E ↔ ∀ k ∈ Icc 2 N, a k = 0) := by
  dsimp only
  rw [← average h (poly L N a), ← average h (fun x => (poly L N a x -
    ∫ y, poly L N a y ∂law L) ^ 2), ← average h (fun x => deriv (poly L N a) x ^ 2)]
  exact wirtinger h N a

/-- The first mode saturates the spectral bound for every amplitude and offset. -/
theorem first_mode (h : 0 < L) (b a : ℝ) :
    (∫ x, b + a * cos (π / L * x) ∂law L) = b ∧
    (π / L) ^ 2 * (∫ x, (b + a * cos (π / L * x) - b) ^ 2 ∂law L) =
      ∫ x, (-a * (π / L) * sin (π / L * x)) ^ 2 ∂law L := by
  let c (k : ℕ) := if k = 0 then b else a
  have hm := mean_poly h 1 c
  have he := (wirtinger h 1 c).2.mpr (by simp)
  rw [hm] at he
  simp only [slope, poly, Finset.Icc_self, sum_singleton, C, S, c, Nat.cast_one,
    Int.cast_one, one_mul, mul_one, ite_true, Nat.one_ne_zero, ite_false, neg_mul] at hm he
  refine ⟨hm, ?_⟩
  simp only [neg_mul]
  rw [he, ← mul_assoc, ← mul_pow, div_mul_div_cancel₀ h.ne', div_self pi_ne_zero,
    one_pow, one_mul]


noncomputable section


open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations Real

/-- A reflecting interval with a nonnegative diffusion coefficient. -/
structure IntervalDiffusion where
  /-- Squared length per unit time. -/
  D : ℝ
  /-- Distance between reflecting endpoints. -/
  length : ℝ
  nonneg : 0 ≤ D
  positive : 0 < length

/-- The first cosine mode loses amplitude at the sharp Neumann rate. -/
instance firstModeLoss : LinearTransportLaw IntervalDiffusion where
  L m := m.D * (π / m.length) ^ 2
  J m a := m.D * ((π / m.length) ^ 2 * a)
  nonneg m := mul_nonneg m.nonneg (sq_nonneg _)
  linear _ _ := (mul_assoc _ _ _).symm

/-- Modal dissipation is nonnegative for either sign of the amplitude. -/
theorem firstMode_dissipation (m : IntervalDiffusion) (a : ℝ) :
    0 ≤ a * (m.D * ((π / m.length) ^ 2 * a)) :=
  LinearTransportLaw.dissipation_nonneg m a

/-- Diffusion time over a reduced length (interval length divided by π). -/
def mixingTime (l : Quantity (base .length))
    (D : Quantity (Area - base .time)) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) ((l * l) / D)

/-- SI value of the diffusion time over a reduced length (interval length divided by π). -/
@[chemlib_simp] theorem mixingTime_value (l : Quantity (base .length))
    (D : Quantity (Area - base .time)) :
    (mixingTime l D).value =
      l.value * l.value / D.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_mixingTime (u : UnitScale) (l : Quantity (base .length))
    (D : Quantity (Area - base .time)) :
    toUnits u (mixingTime l D) =
      toUnits u l * toUnits u l / toUnits u D := by
  unfold mixingTime
  chemlib_units

/-- At positive diffusivity the first mode loses one e-fold per mixing time. -/
theorem mixingTime_firstMode (m : IntervalDiffusion) (h : 0 < m.D) :
    (mixingTime ⟨m.length / π⟩ ⟨m.D⟩).value * LinearTransportLaw.L m = 1 := by
  change (m.length / π * (m.length / π) / m.D) * (m.D * (π / m.length) ^ 2) = 1
  have hl := m.positive
  field_simp

end

end Chemlib.Dynamics.NeumannPoincare
