/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Dynamics.BoxNeumannPoincare
public import Chemlib.Dynamics.Brusselator
public import Chemlib.Foundations.DimensionalChemistry
public import Chemlib.Foundations.QuantityBridge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stationary diffusion-driven instability

The spectral variable q is the squared angular wavenumber. The vertex of the
determinant parabola locates the deepest negative determinant. Inside an open
unstable band it generally differs from the fastest growing mode.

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

namespace Chemlib.Dynamics.TuringInstability

open Real

/-- Entries of the homogeneous kinetic Jacobian and positive diagonal diffusivities. -/
structure Model where
  /-- Activator self-response. -/
  a : ℝ
  /-- Inhibitor effect on activator. -/
  b : ℝ
  /-- Activator effect on inhibitor. -/
  c : ℝ
  /-- Inhibitor self-response. -/
  d : ℝ
  /-- Activator diffusivity. -/
  Du : ℝ
  /-- Inhibitor diffusivity. -/
  Dv : ℝ
  /-- Strict diffusion of the first species. -/
  hu : 0 < Du
  /-- Strict diffusion of the second species. -/
  hv : 0 < Dv

namespace Model

variable (m : Model)

/-- Modal Jacobian, reducing at zero to the homogeneous matrix. -/
def matrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![m.a - q * m.Du, m.b; m.c, m.d - q * m.Dv]

/-- Homogeneous determinant. -/
def det : ℝ := m.a * m.d - m.b * m.c

/-- Hurwitz criterion for the well-mixed state. -/
def Stable : Prop := m.a + m.d < 0 ∧ 0 < m.det

/-- Negative linear coefficient of the dispersion determinant, with sign reversed. -/
def slope : ℝ := m.a * m.Dv + m.d * m.Du

/-- Quadratic coefficient of the determinant. -/
def leading : ℝ := m.Du * m.Dv

/-- Discriminant in squared wavenumber. -/
def disc : ℝ := m.slope ^ 2 - 4 * m.leading * m.det

/-- Squared wavenumber at the determinant minimum. -/
def vertex : ℝ := m.slope / (2 * m.leading)

/-- Lower squared wavenumber at marginal stability. -/
def lower : ℝ := (m.slope - √m.disc) / (2 * m.leading)

/-- Upper squared wavenumber at marginal stability. -/
def upper : ℝ := (m.slope + √m.disc) / (2 * m.leading)

private theorem pos : 0 < m.leading := mul_pos m.hu m.hv

/-- Trace and determinant at zero coincide with the kinetic stability test. -/
theorem homogeneous :
    m.Stable ↔ (m.matrix 0).trace < 0 ∧ 0 < (m.matrix 0).det := by
  simp [Stable, matrix, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, det]

/-- Diffusion makes the trace more negative, excluding a Hopf crossing. -/
theorem trace_neg (h : m.Stable) {q : ℝ} (hq : 0 ≤ q) : (m.matrix q).trace < 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  change m.a - q * m.Du + (m.d - q * m.Dv) < 0
  linarith [h.1, mul_nonneg hq m.hu.le, mul_nonneg hq m.hv.le]

/-- Modal determinant as a quadratic in the Laplacian eigenvalue. -/
theorem dispersion (q : ℝ) :
    (m.matrix q).det = m.leading * q ^ 2 - m.slope * q + m.det := by
  rw [Matrix.det_fin_two, leading, det, slope]
  change (m.a - q * m.Du) * (m.d - q * m.Dv) - m.b * m.c = _
  ring

/-- Negative determinant is exactly the existence of a growing real characteristic root. -/
theorem growing (h : m.Stable) {q : ℝ} (hq : 0 ≤ q) :
    (m.matrix q).det < 0 ↔
      ∃ r : ℝ, 0 < r ∧ r ^ 2 - (m.matrix q).trace * r + (m.matrix q).det = 0 := by
  have ht := m.trace_neg h hq
  constructor
  · intro hd
    let t := (m.matrix q).trace
    let D := t ^ 2 - 4 * (m.matrix q).det
    have e : (-t) ^ 2 < D := by unfold D; linarith
    refine ⟨(t + √D) / 2, by linarith [Real.lt_sqrt_of_sq_lt e], ?_⟩
    have hs := Real.sq_sqrt ((sq_nonneg _).trans e.le)
    unfold D t at *
    linarith
  · rintro ⟨r, hr, he⟩
    linarith [sq_nonneg r, mul_neg_of_neg_of_pos ht hr]

private theorem square (q : ℝ) :
    4 * m.leading * (m.matrix q).det = (2 * m.leading * q - m.slope) ^ 2 - m.disc := by
  rw [dispersion, disc]
  ring

private theorem at_vertex : 2 * m.leading * m.vertex = m.slope :=
  mul_div_cancel₀ _ (mul_pos two_pos m.pos).ne'

/-- The determinant minimum is unique. -/
theorem minimum {q : ℝ} (hq : q ≠ m.vertex) :
    (m.matrix m.vertex).det < (m.matrix q).det := by
  apply lt_of_mul_lt_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 4) m.pos).le
  rw [square, square, at_vertex, sub_self, zero_pow (by decide : 2 ≠ 0)]
  rw [sub_lt_sub_iff_right]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun e =>
    hq (mul_left_cancel₀ (mul_pos two_pos m.pos).ne' (e.trans m.at_vertex.symm)))

/-- Exact criterion for continuous stationary instability of a stable homogeneous state. -/
theorem continuous_iff (h : m.Stable) :
    (∃ q : ℝ, 0 < q ∧ (m.matrix q).det < 0) ↔
      0 < m.slope ∧ m.slope ^ 2 > 4 * m.Du * m.Dv * m.det := by
  have hp := m.pos
  constructor
  · rintro ⟨q, hq, hd⟩
    have hs := m.square q
    have hn := mul_neg_of_pos_of_neg (show 0 < 4 * m.leading by positivity) hd
    constructor
    · by_contra! he
      rw [dispersion] at hd
      linarith [mul_nonpos_of_nonpos_of_nonneg he hq.le, mul_pos hp (pow_pos hq 2), h.2]
    · unfold disc leading at hs
      unfold leading at hn
      linarith [sq_nonneg (2 * (m.Du * m.Dv) * q - m.slope)]
  · rintro ⟨hs, hd⟩
    refine ⟨m.vertex, div_pos hs (mul_pos two_pos hp), ?_⟩
    have e := m.square m.vertex
    rw [at_vertex, sub_self, disc] at e
    have hd' : 4 * m.leading * m.det < m.slope ^ 2 := by
      unfold leading
      linarith
    exact neg_of_mul_neg_right (by linarith : 4 * m.leading * (m.matrix m.vertex).det < 0)
      (by positivity)

/-- The strict unstable band excludes both neutral endpoints, even at a double root. -/
theorem band (q : ℝ) :
    (m.matrix q).det < 0 ↔ m.lower < q ∧ q < m.upper := by
  have hp := m.pos
  have h2 : 0 < 2 * m.leading := by positivity
  rw [← mul_lt_mul_iff_right₀ (show 0 < 4 * m.leading by positivity), mul_zero,
    square, sub_neg, Real.sq_lt, lower, upper, div_lt_iff₀ h2, lt_div_iff₀ h2]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- A supplied nonzero Neumann spectrum selects exactly the modes inside the open band. -/
theorem neumann (h : m.Stable) (s : Set ℝ) (hs : ∀ q ∈ s, 0 < q) :
    (∃ q ∈ s, ∃ r : ℝ, 0 < r ∧
      r ^ 2 - (m.matrix q).trace * r + (m.matrix q).det = 0) ↔
    ∃ q ∈ s, m.lower < q ∧ q < m.upper := by
  exact exists_congr fun q => and_congr_right fun hq =>
    (m.growing h (hs q hq).le).symm.trans (m.band q)

/-- Every unstable discrete mode witnesses continuous instability. -/
theorem necessary (h : m.Stable) (s : Set ℝ) (hs : ∀ q ∈ s, 0 < q)
    (hit : ∃ q ∈ s, m.lower < q ∧ q < m.upper) :
    0 < m.slope ∧ m.slope ^ 2 > 4 * m.Du * m.Dv * m.det := by
  obtain ⟨q, hq, he⟩ := hit
  exact (m.continuous_iff h).mp ⟨q, hs q hq, (m.band q).mpr he⟩



/-- A small interval can miss the entire continuous band. Here the eigenvalues
are n² times the first eigenvalue, as for the one-dimensional Neumann problem. -/
theorem missed_band (h : m.Stable) (hs : 0 < m.slope)
    (hd : m.slope ^ 2 > 4 * m.Du * m.Dv * m.det) {μ : ℝ} (hp : 0 < μ)
    (hm : m.upper ≤ μ) :
    (∃ q : ℝ, 0 < q ∧ (m.matrix q).det < 0) ∧
      ∀ n : ℕ, 0 < n → 0 ≤ (m.matrix ((n : ℝ) ^ 2 * μ)).det := by
  refine ⟨(m.continuous_iff h).mpr ⟨hs, hd⟩, fun n hn => le_of_not_gt fun e => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (m.band _ |>.mp e).2.not_ge
    (hm.trans (le_mul_of_one_le_left hp.le (one_le_pow₀ hn')))

/-- Critical inhibitor-to-activator diffusivity ratio for positive activation. -/
def threshold : ℝ := ((√m.det + √(-(m.b * m.c))) / m.a) ^ 2

private theorem scaled (h : m.Stable) :
    (0 < m.slope ∧ m.slope ^ 2 > 4 * m.Du * m.Dv * m.det) ↔
      2 * √m.det * √(m.Dv / m.Du) < m.a * (m.Dv / m.Du) + m.d := by
  have hu := m.hu
  have hv := m.hv
  have he := h.2
  let x := 2 * √m.det * √(m.Dv / m.Du) * m.Du
  have hx : 0 < x := by unfold x; positivity
  have e : x ^ 2 = 4 * m.Du * m.Dv * m.det := by
    unfold x
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [← e]
  conv_rhs => rw [← mul_lt_mul_iff_left₀ hu]
  rw [show (m.a * (m.Dv / m.Du) + m.d) * m.Du = m.slope by
      unfold slope
      field_simp]
  change (0 < m.slope ∧ x ^ 2 < m.slope ^ 2) ↔ x < m.slope
  exact ⟨fun p => (sq_lt_sq₀ hx.le p.1.le).mp p.2,
    fun p => ⟨hx.trans p, (sq_lt_sq₀ hx.le (hx.trans p).le).mpr p⟩⟩

/-- Exact ratio threshold, with the smaller quadratic branch excluded by the sign test. -/
theorem ratio_iff (h : m.Stable) (ha : 0 < m.a) (hd : m.d < 0) (hc : m.b * m.c < 0) :
    (∃ q : ℝ, 0 < q ∧ (m.matrix q).det < 0) ↔ m.threshold < m.Dv / m.Du := by
  have hu := m.hu
  have hv := m.hv
  have he := h.2
  have hn := neg_pos.mpr hc
  have hs : √m.det < √(-(m.b * m.c)) := by
    apply Real.sqrt_lt_sqrt he.le
    unfold det
    linarith [mul_neg_of_pos_of_neg ha hd]
  let x := √(m.Dv / m.Du)
  let s := √m.det
  let t := √(-(m.b * m.c))
  have hp : 0 < m.a * x - s + t := by
    have hx : 0 < x := by unfold x; positivity
    change s < t at hs
    linarith [mul_pos ha hx]
  have eq : (m.a * x - s - t) * (m.a * x - s + t) =
      m.a * (m.a * (m.Dv / m.Du) + m.d - 2 * s * x) := by
    have h₁ : x ^ 2 = m.Dv / m.Du := Real.sq_sqrt (by positivity)
    have h₂ : s ^ 2 = m.a * m.d - m.b * m.c := Real.sq_sqrt he.le
    have h₃ : t ^ 2 = -(m.b * m.c) := Real.sq_sqrt hn.le
    rw [← h₁]
    linarith
  rw [continuous_iff m h, scaled m h, threshold, ← Real.lt_sqrt (by positivity),
    div_lt_iff₀ ha, ← sub_pos, ← mul_pos_iff_of_pos_left ha, ← eq,
    mul_pos_iff_of_pos_right hp]
  change 0 < m.a * x - s - t ↔ s + t < x * m.a
  constructor <;> intro e <;> linarith

/-- Characteristic polynomial at squared wavenumber q and real growth rate r. -/
def characteristic (q r : ℝ) : ℝ :=
  r ^ 2 - (m.matrix q).trace * r + (m.matrix q).det

private theorem polynomial (q r : ℝ) :
    m.characteristic q r = r ^ 2 - (m.a + m.d - (m.Du + m.Dv) * q) * r +
      (m.leading * q ^ 2 - m.slope * q + m.det) := by
  rw [characteristic, dispersion, Matrix.trace, Fin.sum_univ_two]
  change r ^ 2 - (m.a - q * m.Du + (m.d - q * m.Dv)) * r + _ = _
  ring

private theorem peak_bound (h : m.Stable) {q r : ℝ} (hr : 0 < r)
    (he : m.characteristic q r = 0)
    (hs : (m.Du + m.Dv) * r = m.slope - 2 * m.leading * q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : m.characteristic x y = 0) (hne : x ≠ q) :
    y < r := by
  have hp : 0 < m.characteristic x r := by
    rw [polynomial] at he ⊢
    linarith only [he, congrArg (fun z => z * (x - q)) hs,
      mul_pos m.pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  by_contra! hab
  have ht := m.trace_neg h hx
  unfold characteristic at hy hp
  linarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ y + r - (m.matrix x).trace by linarith)]

/-- The unique fastest growing squared wavenumber lies strictly below the determinant
vertex. Its shift from that vertex is proportional to the positive peak growth rate. -/
theorem fastest (h : m.Stable) (hs : 0 < m.slope)
    (hd : 4 * m.Du * m.Dv * m.det < m.slope ^ 2) :
    ∃ q r : ℝ, 0 < q ∧ q < m.vertex ∧ 0 < r ∧ m.characteristic q r = 0 ∧
      (m.Du + m.Dv) * r = m.slope - 2 * m.leading * q ∧
      ∀ x y, 0 ≤ x → m.characteristic x y = 0 → x ≠ q → y < r := by
  let f := fun x => (m.slope - 2 * m.leading * x) / (m.Du + m.Dv)
  let g := fun x => m.characteristic x (f x)
  have hp := add_pos m.hu m.hv
  have hv : 0 < m.vertex := div_pos hs (mul_pos two_pos m.pos)
  have h0 : 0 < g 0 := by
    have hf : 0 < f 0 := by simpa [f] using div_pos hs hp
    unfold g
    rw [polynomial]
    linarith [h.2, mul_neg_of_neg_of_pos h.1 hf, sq_nonneg (f 0)]
  have hv' : g m.vertex < 0 := by
    have hf : f m.vertex = 0 := by simp [f, m.at_vertex]
    unfold g characteristic
    rw [hf, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add]
    obtain ⟨x, _, hx⟩ := (m.continuous_iff h).mpr ⟨hs, hd⟩
    by_cases eq : x = m.vertex
    · exact eq ▸ hx
    exact (m.minimum eq).trans hx
  have hc : Continuous g := by
    unfold g
    simp_rw [polynomial]
    unfold f
    fun_prop
  obtain ⟨q, ⟨hq, hq'⟩, he⟩ := intermediate_value_Icc' hv.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g m.vertex) (g 0) from ⟨hv'.le, h0.le⟩)
  have hl := hq.lt_of_ne (fun e => h0.ne (he.symm.trans (congrArg g e.symm)))
  have hu := hq'.lt_of_ne (fun e => hv'.ne ((congrArg g e.symm).trans he))
  have hr : 0 < f q := div_pos (sub_pos.mpr
    ((mul_lt_mul_of_pos_left hu (mul_pos two_pos m.pos)).trans_eq m.at_vertex)) hp
  have eq : (m.Du + m.Dv) * f q = m.slope - 2 * m.leading * q := mul_div_cancel₀ _ hp.ne'
  exact ⟨q, f q, hl, hu, hr, he, eq, fun _ _ => m.peak_bound h hr he eq⟩

end Model

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.DimensionalChemistry Chemlib.Foundations.QuantityBridge

/-- The diffusivity ratio used by the threshold is dimensionless. -/
theorem ratio_units (u : UnitScale) (v w : Quantity Diffusivity) :
    (sameDimRatio v w).value = toUnits u v / toUnits u w :=
  sameDimRatio_in_units u v w

/-- Spatial period for angular wavenumber k, physically used for k positive. -/
def wavelength (k : Quantity (-Length)) : Quantity Length :=
  Quantity.cast (by dim_eq) ((⟨2 * π⟩ : Quantity Dimensionless) / k)

/-- Coherent length readings of a Turing wavelength. -/
theorem wavelength_units (u : UnitScale) (k : Quantity (-Length)) :
    toUnits u (wavelength k) = 2 * π / toUnits u k := by
  rw [wavelength, toUnits_cast, toUnits_div]
  congr 1
  rw [Chemlib.Foundations.UnitSystems.toUnits, Dimensionless, dimScale_zero, div_one]

/-- At the determinant minimum the spatial period is 2π divided by the square
root of the squared wavenumber. The model entries use canonical units. -/
theorem vertex_wavelength (m : Model) (hs : 0 < m.slope) :
    let k : Quantity (-Length) := ⟨√m.vertex⟩
    0 < (wavelength k).value ∧
      (wavelength k).value ^ 2 * m.vertex = (2 * π) ^ 2 := by
  have hv : 0 < m.vertex := div_pos hs (mul_pos two_pos (mul_pos m.hu m.hv))
  change 0 < 2 * π / √m.vertex ∧ (2 * π / √m.vertex) ^ 2 * m.vertex = _
  exact ⟨by positivity, by rw [div_pow, Real.sq_sqrt hv.le, div_mul_cancel₀ _ hv.ne']⟩


noncomputable section


open BoxNeumannPoincare

/-- A box too small for the unstable band has no growing nonconstant mode. -/
theorem Model.box_exclusion (m : Model) (h : m.Stable) {d : ℕ} [NeZero d]
    {L : Fin d → ℝ} (hp : ∀ j, 0 < L j) (hu : m.upper ≤ gap L)
    {n : Mode d} (hn : n ≠ 0) :
    ¬ ∃ r : ℝ, 0 < r ∧ r ^ 2 - (m.matrix (eigenvalue L n)).trace * r +
      (m.matrix (eigenvalue L n)).det = 0 := by
  have hq := gap_le_eigenvalue L hn
  have he := (gap_pos hp).trans_le hq
  intro hr
  obtain ⟨q, hq', _, ht⟩ := (m.neumann h {eigenvalue L n}
    (by simpa using he)).mp ⟨_, rfl, hr⟩
  exact (hu.trans hq).not_gt (Set.mem_singleton_iff.mp hq' ▸ ht)

/-- Below the feed threshold the homogeneous Brusselator meets both Hurwitz conditions. -/
theorem brusselator_hurwitz {A B : ℝ} (hA : 0 < A) (hB : B < 1 + A ^ 2) :
    (Brusselator.jacobian A B).trace < 0 ∧ 0 < (Brusselator.jacobian A B).det := by
  rw [Brusselator.jacobian_trace, Brusselator.jacobian_det]
  exact ⟨sub_neg.mpr hB, by chemlib_pos⟩

end

end Chemlib.Dynamics.TuringInstability
