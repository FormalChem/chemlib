/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.FinEnum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.Topology.MetricSpace.Contracting
public import Chemlib.QuantumChemistry.AngularMomentum
/-!
# Nondegenerate Rayleigh–Schrödinger perturbation series

In an orthonormal eigenbasis split off the selected state. The normalized
wavefunction is then the column (1,w). The two block rows of the eigenvalue
equation give a fixed point problem with an analytic local solution.
Reference: Szabo and Ostlund, Modern Quantum Chemistry (1996), Chapter 6.

## ModelAssumptions

- **Dimensions and positivity**: Unperturbed reference energy `base`, complementary eigenvalues
  `level i`, and Hermitian perturbation blocks `diagonal`, `coupling i`, and `block i j` all carry
  energy units (`J` or Hartree `E_h`), while the complex coupling parameter `t` and amplitudes
  `w i` are dimensionless; there are no `*_pos` fields—spectral isolation is encoded by
  `simple : ∀ i, level i ≠ base` (with `hg : ∀ i, M.base < M.level i` added for
  `ground_second_order`).
- **Model choices**: Assumes finite-dimensional (`n + 1`-state) Hermitian operators
  `unperturbedMatrix` and `perturbation` (`unperturbed_hermitian`, `perturbation_hermitian`, making
  `unperturbedMatrix + t • perturbation` Hermitian for real `t`) in an orthonormal eigenbasis of
  the unperturbed operator and a simple reference level. Intermediate normalization
  `state w = (1, w)` fixes the reference coefficient. Local analyticity follows from
  the eigenvalue equation.
- **Validity window**: For any positive lower bound `δ` on the absolute gaps and positive
  upper bound `B` on the perturbation operator norm induced by the coordinate sup norm,
  `convergent_series_on_ball` proves convergence for `‖t‖ < δ / (8 * B)`. The fixed point
  iteration contracts on the unit amplitude ball for `6 * B * ‖t‖ ≤ δ`.
  `amplitude_iteration_converges` bounds the error after `k` steps from zero by
  `(1 / 2) ^ k` throughout the open disk of radius `δ / (6 * B)`. The smaller disk
  places the Cauchy contour inside the holomorphic domain. `series_radius_lower_bound`
  applies to both series of any local branch through the reference. For `n = 0` the gap
  condition is vacuous and the energy is affine for every complex parameter.
- **Failure modes**: Degeneracy precludes division by the affected gap. The simple-level
  argument then gives no guarantee of the branch or its coefficients. An excited reference
  need not have a nonpositive quadratic shift.
  For any `M : ModelAssumptions n`, the algebraic identities `unperturbed`,
  `perturbation_hermitian`, `unperturbed_hermitian`, and `matrix_eigenpair_iff` hold for all
  complex `t` without small-`t` restrictions (their proofs do not invoke `M.simple`, though
  `ModelAssumptions` bundles `simple` as a field), and `first_order` and `second_order` still hold
  for non-ground simple levels without `hg`.
- **Prerequisite structure**: `ModelAssumptions` (7 local fields; no parent).
-/
@[expose] public section
namespace Chemlib.QuantumChemistry.PerturbationSeries
noncomputable section

open Filter Complex
open scoped Topology BigOperators

/-- Spectral coordinates of the unperturbed Hamiltonian and the four blocks
of the Hermitian perturbation. The row coupling is the adjoint of the column. -/
structure ModelAssumptions (n : ℕ) where
  /-- Unperturbed reference energy. -/
  base : ℝ
  /-- Unperturbed energies outside the reference state. -/
  level : Fin n → ℝ
  /-- The reference energy differs from every complementary level. -/
  simple : ∀ i, level i ≠ base
  /-- Diagonal perturbation of the reference level. -/
  diagonal : ℝ
  /-- Perturbation matrix elements from the reference to the other levels. -/
  coupling : Fin n → ℂ
  /-- Perturbation restricted to the complementary states. -/
  block : Matrix (Fin n) (Fin n) ℂ
  /-- The complementary block is Hermitian. -/
  hermitian : block.IsHermitian

variable {n : ℕ} (M : ModelAssumptions n)

/-- A diagonal reference model exists for any number of complementary levels. -/
theorem model_nonempty (n : ℕ) : Nonempty (ModelAssumptions n) :=
  ⟨⟨0, fun _ => 1, fun _ => one_ne_zero, 0, 0, 0, Matrix.isHermitian_zero⟩⟩

namespace ModelAssumptions

/-- Reference row of the perturbation applied to (1,w). -/
def row (w : Fin n → ℂ) : ℂ := M.diagonal + ∑ i, star (M.coupling i) * w i

/-- Complementary rows of the perturbation applied to (1,w). -/
def rows (w : Fin n → ℂ) (i : Fin n) : ℂ := M.coupling i + ∑ j, M.block i j * w j

/-- Both block rows of the full eigenvalue equation in intermediate normalization. -/
def Eigenpair (t e : ℂ) (w : Fin n → ℂ) : Prop :=
  M.base + t * M.row w = e ∧
  ∀ i, M.level i * w i + t * M.rows w i = e * w i

/-- At zero complementary amplitude the reference row gives the diagonal perturbation. -/
theorem row_zero : M.row 0 = M.diagonal := by simp [row]
/-- At zero amplitude the other rows give the coupling vector. -/
theorem rows_zero (i : Fin n) : M.rows 0 i = M.coupling i := by simp [rows]
/-- The reference state is an eigenstate at zero perturbation. -/
theorem unperturbed : M.Eigenpair 0 M.base 0 := by simp [Eigenpair]

/-- Every complementary level has a nonzero gap from the reference energy. -/
theorem gap_ne_zero (i : Fin n) : (M.level i : ℂ) - M.base ≠ 0 := by
  exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (M.simple i))

/-- Hamiltonian matrices in an orthonormal basis with reference index none. -/
def unperturbedMatrix : Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
  Matrix.diagonal (fun i => ((i.elim M.base M.level : ℝ) : ℂ))

/-- Full perturbation matrix with the reference indexed by `none`. -/
def perturbation : Matrix (Option (Fin n)) (Option (Fin n)) ℂ
  | none, none => M.diagonal
  | none, some j => star (M.coupling j)
  | some i, none => M.coupling i
  | some i, some j => M.block i j

/-- State with reference coefficient one and remaining amplitudes `w`. -/
def state (w : Fin n → ℂ) (i : Option (Fin n)) : ℂ := i.elim 1 w

/-- Intermediate normalization fixes the reference amplitude at one. -/
@[chemlib_simp] theorem state_none (w : Fin n → ℂ) : state w none = 1 := rfl

/-- A complementary component returns its expansion coefficient. -/
@[chemlib_simp] theorem state_some (w : Fin n → ℂ) (i : Fin n) : state w (some i) = w i := rfl

/-- The perturbation matrix is Hermitian. -/
theorem perturbation_hermitian : M.perturbation.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [perturbation, M.hermitian.apply]

/-- The diagonal reference Hamiltonian is Hermitian. -/
theorem unperturbed_hermitian : M.unperturbedMatrix.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  simp [Pi.star_apply]

/-- The matrix eigenvalue equation agrees with the block equations. -/
theorem matrix_eigenpair_iff (t e : ℂ) (w : Fin n → ℂ) :
    (M.unperturbedMatrix + t • M.perturbation).mulVec (state w) = e • state w ↔
      M.Eigenpair t e w := by
  rw [funext_iff]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    unperturbedMatrix, Matrix.mulVec_diagonal, smul_eq_mul]
  constructor
  · intro h
    exact ⟨by simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, row]
                using h none,
      fun i => by simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, rows]
                    using h (some i)⟩
  · rintro ⟨h, hw⟩ (_ | i)
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, row] using h
    · simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, rows] using hw i

private def rhs (w : Fin n → ℂ) (i : Fin n) : ℂ :=
  (M.row w * w i - M.rows w i) / (M.level i - (M.base : ℂ))

/-- Resolve the block equations into energy and complementary amplitude equations. -/
theorem eigenpair_iff (t e : ℂ) (w : Fin n → ℂ) :
    M.Eigenpair t e w ↔ e = M.base + t * M.row w ∧
      ∀ i, w i = t * ((M.row w * w i - M.rows w i) / (M.level i - (M.base : ℂ))) := by
  constructor <;> rintro ⟨h, hw⟩ <;> refine ⟨h.symm, fun i => ?_⟩
  · rw [← h] at hw
    field_simp [M.gap_ne_zero i]
    linear_combination hw i
  · rw [h]
    specialize hw i
    field_simp [M.gap_ne_zero i] at hw
    linear_combination hw

private theorem analytic_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E → E) (hf : AnalyticAt ℂ f 0) :
    ∃ w : ℂ → E, AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, w t = t • f (w t) := by
  let F (p : ℂ × E) := (p.1, p.2 - p.1 • (f p.2 - f 0))
  have hF : AnalyticAt ℂ F 0 :=
    analyticAt_fst.prod (analyticAt_snd.sub
      (analyticAt_fst.smul ((hf.comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const)))
  let I := ContinuousLinearEquiv.refl ℂ (ℂ × E)
  have hd : HasStrictFDerivAt F I.toContinuousLinearMap 0 := by
    have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × E))).prodMk
      ((hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × E))).sub
      ((hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × E))).smul
      ((hf.hasStrictFDerivAt.comp 0 (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × E)))).sub
        (hasStrictFDerivAt_const (f 0) 0))))
    convert h using 1
    ext p <;> simp [I]
  let R := hd.toOpenPartialHomeomorph F
  have hx := hd.mem_toOpenPartialHomeomorph_source
  have h0 : F 0 = 0 := by simp [F]
  have ha : AnalyticAt ℂ R.symm 0 := h0 ▸ R.analyticAt_symm' hx hF hd.hasFDerivAt.fderiv
  let g (t : ℂ) : ℂ × E := (t, t • f 0)
  have hg : AnalyticAt ℂ g 0 := analyticAt_id.prod (analyticAt_id.smul analyticAt_const)
  have hg0 : g 0 = 0 := by simp [g]
  refine ⟨fun t => (R.symm (g t)).2,
    analyticAt_snd.comp ((hg0.symm ▸ ha : AnalyticAt ℂ R.symm (g 0)).comp hg), ?_, ?_⟩
  · change (R.symm (g 0)).2 = 0
    rw [hg0, ← h0]; exact congrArg Prod.snd (R.left_inv hx)
  · have ht : Tendsto g (𝓝 0) (𝓝 (F 0)) := by simpa [h0, hg0] using hg.continuousAt.tendsto
    filter_upwards [ht.eventually (hd.eventually_right_inverse)] with t h
    change F (R.symm (g t)) = g t at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (R.symm (g t)).1 = t at h₁
    change (R.symm (g t)).2 - (R.symm (g t)).1 • _ = t • f 0 at h₂
    rw [h₁, smul_sub] at h₂
    exact (sub_eq_iff_eq_add.mp h₂).trans (by abel)

private theorem analytic_rhs_at (x : Fin n → ℂ) : AnalyticAt ℂ M.rhs x := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun w => (M.row w * w i - M.rows w i) /
    (M.level i - (M.base : ℂ))) x
  have ev (j : Fin n) : AnalyticAt ℂ (fun w : Fin n → ℂ => w j) x :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _
  apply AnalyticAt.div_const
  apply AnalyticAt.sub
  · exact (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (ev j))).mul (ev i)
  · exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (ev j))

private theorem analytic_rhs : AnalyticAt ℂ M.rhs 0 := M.analytic_rhs_at 0

/-- A holomorphic normalized eigenpair through the selected simple eigenvalue. -/
theorem analytic_eigenpair :
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ), AnalyticAt ℂ e 0 ∧ AnalyticAt ℂ w 0 ∧
      e 0 = M.base ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t) := by
  obtain ⟨w, hw, h0, h⟩ := analytic_fixed M.rhs M.analytic_rhs
  refine ⟨fun t => M.base + t * M.row (w t), w, ?_, hw, by simp, h0, ?_⟩
  · exact analyticAt_const.add (analyticAt_id.mul (analyticAt_const.add
      (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp hw j))))
  · filter_upwards [h] with t ht
    exact (M.eigenpair_iff ..).2 ⟨rfl, fun i => congrFun ht i⟩

/-- The two local series converge to an eigenpair on a common neighborhood. -/
theorem convergent_series :
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
      (q : FormalMultilinearSeries ℂ ℂ (Fin n → ℂ)),
      HasFPowerSeriesAt e p 0 ∧ HasFPowerSeriesAt w q 0 ∧ e 0 = M.base ∧ w 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t) := by
  obtain ⟨e, w, ⟨p, hp⟩, ⟨q, hq⟩, he, hw, h⟩ := M.analytic_eigenpair
  exact ⟨e, w, p, q, hp, hq, he, hw, h⟩

/-- Operator norm of the perturbation for the coordinate sup norm on the full state. -/
def perturbationNorm : ℝ := ‖M.perturbation.mulVecLin.toContinuousLinearMap‖

private theorem applied_row (w : Fin n → ℂ) (i : Option (Fin n)) :
    M.perturbation.mulVec (state w) i = i.elim (M.row w) (M.rows w) := by
  cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_option, perturbation, state, row, rows]

private theorem row_bounds {B : ℝ} (hB : M.perturbationNorm ≤ B)
    {w v : Fin n → ℂ} (hw : ‖w‖ ≤ 1) :
    ‖M.row w‖ ≤ B ∧ (∀ i, ‖M.rows w i‖ ≤ B) ∧
    ‖M.row w - M.row v‖ ≤ B * ‖w - v‖ ∧
    ∀ i, ‖M.rows w i - M.rows v i‖ ≤ B * ‖w - v‖ := by
  let L := M.perturbation.mulVecLin.toContinuousLinearMap
  have hb : 0 ≤ B := (norm_nonneg L).trans hB
  have hs : ‖state w‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (_ | i)
    · simp [state]
    · exact (norm_le_pi_norm w i).trans hw
  have hd : ‖state w - state v‖ ≤ ‖w - v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    rintro (_ | i)
    · simp [state]
    · exact norm_le_pi_norm (w - v) i
  have a (i) : ‖(i : Option (Fin n)).elim (M.row w) (M.rows w)‖ ≤ B := by
    rw [← M.applied_row]
    exact (norm_le_pi_norm (L (state w)) i).trans ((L.le_opNorm _).trans
      ((mul_le_mul hB hs (norm_nonneg _) hb).trans (mul_one B).le))
  have b (i) : ‖(i : Option (Fin n)).elim (M.row w) (M.rows w) -
      i.elim (M.row v) (M.rows v)‖ ≤ B * ‖w - v‖ := by
    rw [← M.applied_row, ← M.applied_row]
    have he := (L.le_opNorm (state w - state v)).trans (mul_le_mul hB hd (norm_nonneg _) hb)
    rw [map_sub] at he
    exact (norm_le_pi_norm _ i).trans he
  exact ⟨a none, fun i => a (some i), b none, fun i => b (some i)⟩

/-- Fixed point update for the complementary amplitudes after eliminating the energy
via the reference row of the eigenvalue equation. -/
@[no_expose] def amplitudeStep (t : ℂ) (w : Fin n → ℂ) : Fin n → ℂ := t • M.rhs w

private theorem step_bounds {δ B : ℝ} (hδ : 0 < δ) (hb : 0 < B)
    (hgap : ∀ i, δ ≤ |M.level i - M.base|) (hB : M.perturbationNorm ≤ B)
    {t : ℂ} (ht : ‖t‖ * (6 * B) ≤ δ) {w v : Fin n → ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖M.amplitudeStep t w‖ ≤ 1 ∧
      ‖M.amplitudeStep t w - M.amplitudeStep t v‖ ≤ 1 / 2 * ‖w - v‖ := by
  obtain ⟨hr, hs, hdr, hds⟩ := M.row_bounds (v := v) hB hw
  have gap (i) : δ ≤ ‖(M.level i : ℂ) - M.base‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hgap i
  have bound (i) (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (hz : ‖z‖ ≤ 6 * B * c) :
      ‖t * (z / ((M.level i : ℂ) - M.base))‖ ≤ c := by
    rw [norm_mul, norm_div, ← mul_div_assoc, div_le_iff₀ (hδ.trans_le (gap i))]
    calc
      _ ≤ ‖t‖ * (6 * B * c) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = c * (‖t‖ * (6 * B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht.trans (gap i)) hc
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply bound i _ _ zero_le_one
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hi := mul_le_mul hr ((norm_le_pi_norm w i).trans hw) (norm_nonneg _) hb.le
    linarith [hs i]
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / 2 * ‖w - v‖)).mpr
    intro i
    simp only [amplitudeStep, rhs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← sub_div]
    apply bound i _ _ (by positivity)
    rw [show M.row w * w i - M.rows w i - (M.row v * v i - M.rows v i) =
      M.row w * (w i - v i) + (M.row w - M.row v) * v i -
        (M.rows w i - M.rows v i) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hds i)).trans ?_)
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul hr (norm_le_pi_norm (w - v) i) (norm_nonneg _) hb.le
    have h₂ := mul_le_mul hdr ((norm_le_pi_norm v i).trans hv) (norm_nonneg _) (by positivity)
    rw [Pi.sub_apply] at h₁
    linarith

/-- Starting at zero, the amplitude iterates converge uniformly to a holomorphic
fixed point on the parameter disk. The error bound is independent of the parameter. -/
theorem amplitude_iteration_converges {δ B : ℝ} (hδ : 0 < δ) (hb : 0 < B)
    (hgap : ∀ i, δ ≤ |M.level i - M.base|) (hB : M.perturbationNorm ≤ B) :
    ∃ w : ℂ → Fin n → ℂ, DifferentiableOn ℂ w (Metric.ball 0 (δ / (6 * B))) ∧
      TendstoUniformlyOn (fun k t => (M.amplitudeStep t)^[k] 0) w atTop
        (Metric.ball 0 (δ / (6 * B))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (δ / (6 * B)), M.amplitudeStep t (w t) = w t ∧ ‖w t‖ ≤ 1 ∧
        ∀ k : ℕ, dist (w t) ((M.amplitudeStep t)^[k] 0) ≤ (1 / 2 : ℝ) ^ k := by
  let D := Metric.ball (0 : ℂ) (δ / (6 * B))
  let S := Metric.closedBall (0 : Fin n → ℂ) 1
  have mem (x) : x ∈ S ↔ ‖x‖ ≤ 1 := by simp [S]
  have hzero : (0 : Fin n → ℂ) ∈ S := Metric.mem_closedBall_self zero_le_one
  have bounds (t) (ht : t ∈ D) {w v : Fin n → ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :=
    M.step_bounds hδ hb hgap hB (t := t) (by
      rw [← le_div_iff₀ (by positivity : 0 < 6 * B)]
      simpa only [dist_zero_right] using (Metric.mem_ball.mp ht).le) hw hv
  have maps (t) (ht : t ∈ D) : Set.MapsTo (M.amplitudeStep t) S S :=
    fun x hx => (mem _).mpr ((bounds t ht ((mem x).mp hx) ((mem x).mp hx)).1)
  have lip (t) (ht : t ∈ D) (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      dist (M.amplitudeStep t x) (M.amplitudeStep t y) ≤ 1 / 2 * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (bounds t ht ((mem x).mp hx) ((mem y).mp hy)).2
  have hex (t) (ht : t ∈ D) : ∃ x ∈ S, M.amplitudeStep t x = x := by
    have hc : ContractingWith (1 / 2 : NNReal) ((maps t ht).restrict _ _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      push_cast
      exact lip t ht x x.property y y.property
    obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete (maps t ht) hc hzero (edist_ne_top _ _)
    exact ⟨x, hx, hfix⟩
  choose! w hw hfix using hex
  let u (k : ℕ) (t : ℂ) := (M.amplitudeStep t)^[k] 0
  have succ (k : ℕ) (t : ℂ) : u (k + 1) t = M.amplitudeStep t (u k t) :=
    Function.iterate_succ_apply' _ _ _
  have err (t) (ht : t ∈ D) (k : ℕ) :
      u k t ∈ S ∧ dist (w t) (u k t) ≤ (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero =>
      refine ⟨hzero, ?_⟩
      simpa [u] using (mem _).mp (hw t ht)
    | succ k ih =>
      rw [succ]
      refine ⟨maps t ht ih.1, ?_⟩
      have h := lip t ht _ (hw t ht) _ ih.1
      rw [hfix t ht] at h
      rw [pow_succ']
      exact h.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))
  have hu : TendstoUniformlyOn u w atTop D := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk t ht
    exact (err t ht k).2.trans_lt hk
  have ha (k : ℕ) (t : ℂ) : AnalyticAt ℂ (u k) t := by
    induction k with
    | zero => exact analyticAt_const
    | succ k ih =>
      rw [funext (succ k)]
      exact analyticAt_id.smul ((M.analytic_rhs_at _).comp ih)
  exact ⟨w, hu.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun k t _ => (ha k t).differentiableAt.differentiableWithinAt) Metric.isOpen_ball,
    hu, fun t ht => ⟨hfix t ht, (mem _).mp (hw t ht), fun k => (err t ht k).2⟩⟩

/-- A common convergence disk for the energy and amplitudes. Any positive lower bound
`δ` on the absolute gaps and positive upper bound `B` on the sup-norm operator norm give
radius at least `δ / (8 * B)`. For an empty complement the gap condition is vacuous and
`δ` is arbitrary. -/
theorem convergent_series_on_ball {δ B : ℝ} (hδ : 0 < δ) (hb : 0 < B)
    (hgap : ∀ i, δ ≤ |M.level i - M.base|) (hB : M.perturbationNorm ≤ B) :
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
      (q : FormalMultilinearSeries ℂ ℂ (Fin n → ℂ)),
      HasFPowerSeriesOnBall e p 0 (ENNReal.ofReal (δ / (8 * B))) ∧
      HasFPowerSeriesOnBall w q 0 (ENNReal.ofReal (δ / (8 * B))) ∧
      e 0 = M.base ∧ w 0 = 0 ∧
      ∀ t : ℂ, ‖t‖ < δ / (8 * B) → M.Eigenpair t (e t) (w t) ∧ ‖w t‖ ≤ 1 := by
  obtain ⟨w, hw, _, hfix⟩ := M.amplitude_iteration_converges hδ hb hgap hB
  let e (t : ℂ) := M.base + t * M.row (w t)
  have he : DifferentiableOn ℂ e (Metric.ball 0 (δ / (6 * B))) := by
    intro t ht
    have ha := hw.analyticAt (Metric.isOpen_ball.mem_nhds ht)
    have h : AnalyticAt ℂ e t := analyticAt_const.add (analyticAt_id.mul (analyticAt_const.add
      (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp ha j))))
    exact h.differentiableAt.differentiableWithinAt
  let R : NNReal := ⟨δ / (8 * B), by positivity⟩
  have hR : 0 < R := show 0 < δ / (8 * B) by positivity
  have hsub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.ball 0 (δ / (6 * B)) :=
    Metric.closedBall_subset_ball (div_lt_div_of_pos_left hδ (by positivity) (by linarith))
  have hrad : ENNReal.ofReal (δ / (8 * B)) = R := by
    change ENNReal.ofReal (R : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [hrad]
  refine ⟨e, w, _, _, (he.mono hsub).hasFPowerSeriesOnBall hR,
    (hw.mono hsub).hasFPowerSeriesOnBall hR, by simp [e], ?_, ?_⟩
  · simpa [amplitudeStep] using (hfix 0 (Metric.mem_ball_self (by positivity))).1.symm
  · intro t ht
    obtain ⟨hf, hn, _⟩ := hfix t (hsub (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact ht.le)))
    exact ⟨(M.eigenpair_iff ..).mpr ⟨rfl, fun i => congrFun hf.symm i⟩, hn⟩

variable {e : ℂ → ℂ} {w : ℂ → Fin n → ℂ}
  (hw : AnalyticAt ℂ w 0) (h0 : w 0 = 0)
  (h : ∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t))

/-- The empty complementary spectrum gives a single affine level for every parameter. -/
theorem empty_complement_eigenpair (A : ModelAssumptions 0) (t : ℂ) :
    A.Eigenpair t (A.base + t * A.diagonal) 0 := by simp [Eigenpair, row]

include h h0 in
/-- The power series of any local intermediate-normalized branch, in particular those
from `convergent_series`, have the same coefficients as the branch on the explicit disk. -/
theorem series_radius_lower_bound {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {q : FormalMultilinearSeries ℂ ℂ (Fin n → ℂ)}
    (hp : HasFPowerSeriesAt e p 0) (hq : HasFPowerSeriesAt w q 0)
    {δ B : ℝ} (hδ : 0 < δ) (hb : 0 < B)
    (hgap : ∀ i, δ ≤ |M.level i - M.base|) (hB : M.perturbationNorm ≤ B) :
    ENNReal.ofReal (δ / (8 * B)) ≤ p.radius ∧ ENNReal.ofReal (δ / (8 * B)) ≤ q.radius := by
  obtain ⟨e', w', p', q', hp', hq', _, _, h'⟩ := M.convergent_series_on_ball hδ hb hgap hB
  have hw₁ : ∀ᶠ t in 𝓝 0, ‖w t‖ < 1 :=
    hq.analyticAt.continuousAt.norm.eventually (gt_mem_nhds (by simp [h0]))
  have ht₁ : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ < δ / (8 * B) :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simp only [id_eq, norm_zero]; positivity))
  have heq : ∀ᶠ t in 𝓝 0, e t = e' t ∧ w t = w' t := by
    filter_upwards [h, hw₁, ht₁] with t ht hwt hrt
    obtain ⟨ht', hwt'⟩ := h' t hrt
    have small : ‖t‖ * (6 * B) ≤ δ := by
      apply (le_div_iff₀ (by positivity : 0 < 6 * B)).mp
      exact hrt.le.trans (div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith))
    have hd := (M.step_bounds hδ hb hgap hB small hwt.le hwt').2
    have f : w t = M.amplitudeStep t (w t) := funext ((M.eigenpair_iff ..).mp ht).2
    have f' : w' t = M.amplitudeStep t (w' t) := funext ((M.eigenpair_iff ..).mp ht').2
    rw [← f, ← f'] at hd
    have he : w t = w' t := sub_eq_zero.mp (norm_eq_zero.mp
      (by linarith [norm_nonneg (w t - w' t)]))
    exact ⟨by rw [← ht.1, ← ht'.1, he], he⟩
  rw [hp.eq_formalMultilinearSeries_of_eventually hp'.hasFPowerSeriesAt (heq.mono fun _ a => a.1),
    hq.eq_formalMultilinearSeries_of_eventually hq'.hasFPowerSeriesAt (heq.mono fun _ a => a.2)]
  exact ⟨hp'.r_le, hq'.r_le⟩

include h in
/-- Near zero the reference row determines the perturbed energy. -/
theorem energy_row : e =ᶠ[𝓝 0] fun t => M.base + t * M.row (w t) := h.mono fun _ ht => ht.1.symm

include hw h0 h

/-- The diagonal matrix element is the first energy derivative. -/
theorem first_order : HasDerivAt e (M.diagonal : ℂ) 0 := by
  have hr : AnalyticAt ℂ (fun t => M.row (w t)) 0 := analyticAt_const.add
    (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp hw j))
  simpa [h0, M.row_zero] using
    (((hasDerivAt_id (0 : ℂ)).mul hr.differentiableAt.hasDerivAt).const_add
    (M.base : ℂ)).congr_of_eventuallyEq (M.energy_row h)

/-- Hellmann–Feynman in the original matrix coordinates at zero coupling. -/
theorem first_order_expectation : deriv e 0 =
    dotProduct (star (state (0 : Fin n → ℂ))) (M.perturbation.mulVec (state 0)) := by
  rw [(M.first_order hw h0 h).deriv]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_option, perturbation, state]

/-- The first amplitude derivative divides the negative coupling by the level gap. -/
theorem complementary_amplitude (i : Fin n) :
    HasDerivAt (fun t => w t i) (-M.coupling i / (M.level i - (M.base : ℂ))) 0 := by
  have ha := M.analytic_rhs
  rw [← h0] at ha
  have hi : AnalyticAt ℂ (fun t => M.rhs (w t) i) 0 :=
    analyticAt_pi_iff.mp (ha.comp hw) i
  have heq : (fun t => w t i) =ᶠ[𝓝 0] fun t => t * M.rhs (w t) i :=
    h.mono fun t ht => ((M.eigenpair_iff ..).1 ht).2 i
  simpa [h0, rhs, M.rows_zero] using
    ((hasDerivAt_id (0 : ℂ)).mul hi.differentiableAt.hasDerivAt).congr_of_eventuallyEq heq

/-- After removing the constant and linear terms, the energy is t² times
an analytic function. Its value at zero is the quadratic Taylor coefficient. -/
theorem quadratic_remainder :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
      (e =ᶠ[𝓝 0] fun t => M.base + t * M.diagonal + t ^ 2 * r t) ∧
      r 0 = -∑ i, (normSq (M.coupling i) : ℂ) / (M.level i - (M.base : ℂ)) := by
  let r (t : ℂ) := ∑ i, star (M.coupling i) * M.rhs (w t) i
  have ha := M.analytic_rhs
  rw [← h0] at ha
  refine ⟨r, Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul
    (analyticAt_pi_iff.mp (ha.comp hw) i)), ?_, ?_⟩
  · filter_upwards [h] with t ht
    obtain ⟨he, hs⟩ := (M.eigenpair_iff ..).1 ht
    rw [he]
    unfold row r
    rw [mul_add, pow_two, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change t * (star (M.coupling i) * w t i) = _
    rw [hs i]
    unfold rhs
    ring
  · simp only [r, h0, rhs, Pi.zero_apply, mul_zero, zero_sub, M.rows_zero,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_assoc', mul_neg, neg_div, mul_comm, Complex.star_def, Complex.mul_conj]

/-- The quadratic energy correction sums squared couplings over signed energy gaps. -/
theorem second_order :
    iteratedDeriv 2 e 0 / 2 =
      -∑ i, (normSq (M.coupling i) : ℂ) / (M.level i - (M.base : ℂ)) := by
  obtain ⟨r, hr, he, hc⟩ := M.quadratic_remainder hw h0 h
  rw [← hc, he.iteratedDeriv_eq 2]
  change iteratedDeriv 2 ((fun t : ℂ => M.base + t * M.diagonal) +
    (fun t : ℂ => t ^ 2) * r) 0 / 2 = r 0
  have hs : ContDiffAt ℂ 2 ((fun t : ℂ => t ^ 2) * r) 0 :=
    (by fun_prop : ContDiffAt ℂ 2 (fun t : ℂ => t ^ 2) 0).mul hr.contDiffAt
  rw [iteratedDeriv_add (f := fun t : ℂ => M.base + t * M.diagonal) (by fun_prop) hs,
    iteratedDeriv_mul (f := fun t : ℂ => t ^ 2) (by fun_prop) hr.contDiffAt]
  rw [iteratedDeriv_const_add (by decide : 0 < 2)]
  have hi : iteratedDeriv 2 (fun t : ℂ => t) 0 = 0 := by
    change iteratedDeriv 2 id (0 : ℂ) = 0
    simp [iteratedDeriv_id]
  norm_num [Finset.sum_range_succ, iteratedDeriv_mul_const_field, hi,
    Nat.choose, Nat.descFactorial]

omit hw h0 h in
/-- Positive excitation gaps make the quadratic correction nonpositive. -/
theorem ground_quadratic_nonpositive (hg : ∀ i, M.base < M.level i) :
    -(∑ i, normSq (M.coupling i) / (M.level i - M.base)) ≤ 0 := by
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
    div_nonneg (normSq_nonneg _) (sub_nonneg.mpr (hg i).le))

/-- The ground-state energy has nonpositive second-order shift. -/
theorem ground_second_order (hg : ∀ i, M.base < M.level i) :
    (iteratedDeriv 2 e 0 / 2).re ≤ 0 := by
  rw [M.second_order hw h0 h]
  exact_mod_cast (show (-(∑ i, normSq (M.coupling i) / (M.level i - M.base)) : ℝ) ≤ 0
    from M.ground_quadratic_nonpositive hg)

end ModelAssumptions

/-- For levels 0 and 1 with unit off-diagonal coupling, the normalized analytic
ground-state branch has quadratic energy coefficient −1. -/
theorem nontrivial_secondOrder_witness :
    ∃ (M : ModelAssumptions 1) (e : ℂ → ℂ) (w : ℂ → Fin 1 → ℂ),
      M.base = 0 ∧ M.level 0 = 1 ∧ M.coupling 0 = 1 ∧ M.diagonal = 0 ∧ M.block = 0 ∧
      AnalyticAt ℂ e 0 ∧ AnalyticAt ℂ w 0 ∧ e 0 = 0 ∧ w 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t)) ∧ iteratedDeriv 2 e 0 / 2 = -1 := by
  let M : ModelAssumptions 1 :=
    ⟨0, fun _ => 1, fun _ => one_ne_zero, 0, fun _ => 1, 0, Matrix.isHermitian_zero⟩
  obtain ⟨e, w, he, hw, he₀, hw₀, h⟩ := M.analytic_eigenpair
  refine ⟨M, e, w, rfl, rfl, rfl, rfl, rfl, he, hw, he₀, hw₀, h, ?_⟩
  rw [M.second_order hw hw₀ h]
  simp [M]

/-- In the angular momentum projection spectrum the highest weight has
complementary gaps exactly −1, …, −n in units of ħ. -/
theorem projection_complement {V : Type*} [AddCommGroup V] [Module ℂ V]
    {X Y Z : Module.End ℂ V} (hc : AngularMomentum.Cartesian X Y Z)
    (b : AngularMomentum.LadderBasis X Y Z n) (z : ℂ) :
    (Z.HasEigenvalue z ∧ z ≠ (n : ℂ) / 2) ↔
      ∃ i : Fin n, z - (n : ℂ) / 2 = -(i.val + 1 : ℂ) := by
  rw [AngularMomentum.projection_spectrum hc b]
  constructor
  · rintro ⟨⟨j, rfl⟩, hj⟩
    cases j using Fin.cases with
    | zero => simp at hj
    | succ i => exact ⟨i, by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.succ, ?_⟩, ?_⟩
    · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linear_combination -hi
    · intro he
      rw [he, sub_self] at hi
      have hp : (i.val : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
      exact hp (by linear_combination hi)

end

/-- One complementary level suffices to realize the model. -/
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1) := model_nonempty 1

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

variable {n : ℕ} (M : ModelAssumptions n) (i : Fin n)

/-- Energy denominator measured from the unperturbed reference. -/
def excitation : Quantity Energy := ⟨M.level i - M.base⟩

/-- A positive spectral separation gives a positive energy denominator. -/
@[chemlib_simp] theorem excitation_pos (h : M.base < M.level i) (u : UnitScale) :
    0 < toUnits u (excitation M i : Quantity Energy) := by
  apply toUnits_pos
  change 0 < M.level i - M.base
  chemlib_pos

end

end Chemlib.QuantumChemistry.PerturbationSeries
