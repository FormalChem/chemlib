/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.CourantFischer
public import Chemlib.Foundations.PerronFrobenius
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Finite reversible generators

## Physical Scope

A generator is a finite-state continuous-time model. Its invariant weights are strictly
positive, off-diagonal rates are nonnegative, and detailed balance supplies a weighted
self-adjoint operator and its Dirichlet form. Spectral-gap data controls differentiable
trajectories in the centered subspace.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Foundations.ReversibleGenerator

open Chemlib.Foundations.CourantFischer
open Chemlib.Foundations.PerronFrobenius
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The invariant-weighted inner product on finite functions. -/
def weightedInner (π x y : ι → ℝ) : ℝ :=
  ∑ i, π i * x i * y i

/-- The square of the invariant-weighted norm. -/
def weightedNormSq (π x : ι → ℝ) : ℝ := weightedInner π x x

/-- A real eigenvalue witness for a finite generator. -/
def IsEigenvalue (Q : Matrix ι ι ℝ) (eigen : ℝ) : Prop :=
  ∃ x, x ≠ 0 ∧ Q *ᵥ x = eigen • x

/-- A finite generator with only physical rate and balance data. -/
structure Generator (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The transition-rate matrix. -/
  Q : Matrix ι ι ℝ
  /-- The invariant state weight. -/
  π : ι → ℝ
  /-- Every invariant weight is strictly positive. -/
  pi_pos : ∀ i, 0 < π i
  /-- Rows sum to zero. -/
  row_sum_zero : ∀ i, ∑ j, Q i j = 0
  /-- Off-diagonal transition rates are nonnegative. -/
  offdiag_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j
  /-- Detailed balance for every pair of states. -/
  detailed_balance : ∀ i j, π i * Q i j = π j * Q j i

/-- Detailed balance makes the generator self-adjoint in the π-weighted product. -/
theorem weighted_self_adjoint (G : Generator ι) (x y : ι → ℝ) :
    weightedInner G.π x (G.Q *ᵥ y) = weightedInner G.π (G.Q *ᵥ x) y := by
  simp only [weightedInner, Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hbal := G.detailed_balance j i
  calc
    G.π j * x j * (G.Q j i * y i) = G.π j * G.Q j i * x j * y i := by ring
    _ = G.π i * G.Q i j * x j * y i := by rw [hbal]
    _ = G.π i * (G.Q i j * x j) * y i := by ring

/-- The Dirichlet-form identity follows from balance and zero row sums. -/
theorem dirichlet_form (G : Generator ι) (x : ι → ℝ) :
    weightedInner G.π (G.Q *ᵥ x) x =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, G.π i * G.Q i j * (x i - x j) ^ 2 := by
  let w (i j : ι) := G.π i * G.Q i j
  have row : (∑ i, ∑ j, w i j * (x i) ^ 2) = 0 := by
    simp [w, ← Finset.sum_mul, ← Finset.mul_sum, G.row_sum_zero]
  have col : (∑ i, ∑ j, w i j * (x j) ^ 2) = 0 := by
    rw [Finset.sum_comm]
    simpa only [show ∀ i j, w i j = w j i from fun i j => G.detailed_balance i j] using row
  have cross : weightedInner G.π x (G.Q *ᵥ x) =
      ∑ i, ∑ j, w i j * (x i * x j) := by
    simp [weightedInner, Matrix.mulVec, dotProduct, Finset.mul_sum, w, mul_left_comm,
      mul_comm]
    ring
  have expand (i j : ι) : G.π i * G.Q i j * (x i - x j) ^ 2 =
      w i j * (x i) ^ 2 + w i j * (x j) ^ 2 - 2 * (w i j * (x i * x j)) := by
    dsimp [w]
    ring
  rw [← weighted_self_adjoint G x x]
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    row, col, ← cross]
  ring

/-- A nonzero vector has strictly positive weighted norm. -/
theorem weightedInner_self_pos (G : Generator ι) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < weightedInner G.π x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := hi
  have hterm : 0 < G.π i * x i * x i := by
    have hs : 0 < x i * x i := by simpa [pow_two] using sq_pos_of_ne_zero hxi
    simpa [mul_assoc] using mul_pos (G.pi_pos i) hs
  exact Finset.sum_pos' (fun j _ => by
    simpa [mul_assoc] using mul_nonneg (G.pi_pos j).le (mul_self_nonneg (x j)))
    ⟨i, Finset.mem_univ _, hterm⟩

/-- Detailed balance and the rate signs imply dissipativity. -/
theorem dissipative (G : Generator ι) (x : ι → ℝ) :
    weightedInner G.π (G.Q *ᵥ x) x ≤ 0 := by
  rw [dirichlet_form]
  apply mul_nonpos_of_nonpos_of_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  by_cases hij : i = j
  · simp [hij]
  · exact mul_nonneg (mul_nonneg (G.pi_pos i).le (G.offdiag_nonneg i j hij))
      (sq_nonneg _)

/-- Every real eigenvalue of a reversible generator is non-positive. -/
theorem eigenvalue_nonpos (G : Generator ι) {eigen : ℝ} (hEig : IsEigenvalue G.Q eigen) :
    eigen ≤ 0 := by
  obtain ⟨x, hx, he⟩ := hEig
  have hnorm : 0 < weightedInner G.π x x := weightedInner_self_pos G hx
  have hdiss := dissipative G x
  have heval : weightedInner G.π (G.Q *ᵥ x) x =
      eigen * weightedInner G.π x x := by
    rw [he]
    simp only [weightedInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heval] at hdiss
  nlinarith

/-- A certified spectral gap on the centered subspace. -/
structure GapCertificate (G : Generator ι) where
  /-- The strictly positive gap. -/
  gap : ℝ
  /-- Positivity of the gap. -/
  gap_pos : 0 < gap
  /-- The centered Rayleigh quotient bound. -/
  spectral_gap : ∀ x, weightedInner G.π x (fun _ => 1) = 0 →
    weightedInner G.π (G.Q *ᵥ x) x ≤ -gap * weightedNormSq G.π x

private theorem trajectory_energy_deriv (G : Generator ι) {u : ℝ → (ι → ℝ)}
    (hu : ∀ t, HasDerivAt u (G.Q *ᵥ u t) t) (t : ℝ) :
    HasDerivAt (fun s => weightedNormSq G.π (u s))
      (2 * weightedInner G.π (G.Q *ᵥ u t) (u t)) t := by
  let hterm : ∀ i, HasDerivAt (fun s => G.π i * u s i * u s i)
      (2 * (G.π i * (G.Q *ᵥ u t) i * u t i)) t := by
    intro i
    have hcoord : HasDerivAt (fun s => u s i) ((G.Q *ᵥ u t) i) t := by
      have h := (hasDerivAt_const t (ContinuousLinearMap.proj i)).clm_apply (hu t)
      simpa [ContinuousLinearMap.proj_apply] using h
    have hleft := hcoord.const_mul (G.π i)
    convert hleft.mul hcoord using 1
    ring
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset ι))
    (fun i hi => hterm i)
  convert hsum using 1
  · funext s
    simp [weightedNormSq, weightedInner]
  · simp only [weightedInner, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- A centered differentiable trajectory obeys exponential relaxation. -/
theorem trajectory_relaxation (G : Generator ι) (C : GapCertificate G)
    {u : ℝ → (ι → ℝ)} (hu : ∀ t, HasDerivAt u (G.Q *ᵥ u t) t)
    (hcenter : ∀ t, weightedInner G.π (u t) (fun _ => 1) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedNormSq G.π (u t) ≤ Real.exp (-2 * C.gap * t) *
      weightedNormSq G.π (u 0) := by
  let energy : ℝ → ℝ := fun s => Real.exp (2 * C.gap * s) *
    weightedNormSq G.π (u s)
  have henergy : ∀ s, HasDerivAt energy
      (Real.exp (2 * C.gap * s) *
        (2 * C.gap * weightedNormSq G.π (u s) +
          2 * weightedInner G.π (G.Q *ᵥ u s) (u s))) s := by
    intro s
    have hscale : HasDerivAt (fun z : ℝ => 2 * C.gap * z) (2 * C.gap) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * C.gap)
    have he := (Real.hasDerivAt_exp (2 * C.gap * s)).comp s hscale
    have hn := trajectory_energy_deriv G hu s
    convert he.mul hn using 1
    · funext z
      simp [energy, Function.comp_def]
    · simp
      ring
  have hderiv : ∀ s, (2 * C.gap * weightedNormSq G.π (u s) +
      2 * weightedInner G.π (G.Q *ᵥ u s) (u s)) ≤ 0 := by
    intro s
    have hs := C.spectral_gap (u s) (hcenter s)
    nlinarith
  have hanti : Antitone energy := antitone_of_hasDerivAt_nonpos
    (f := energy) (f' := fun s => Real.exp (2 * C.gap * s) *
      (2 * C.gap * weightedNormSq G.π (u s) +
        2 * weightedInner G.π (G.Q *ᵥ u s) (u s)))
    (fun s => henergy s) (fun s =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hderiv s))
  have hle : Real.exp (2 * C.gap * t) * weightedNormSq G.π (u t) ≤
      weightedNormSq G.π (u 0) := by
    simpa [energy] using hanti ht
  have hmul := mul_le_mul_of_nonneg_left hle
    (Real.exp_pos (-2 * C.gap * t)).le
  calc
    weightedNormSq G.π (u t) = Real.exp (-2 * C.gap * t) *
        (Real.exp (2 * C.gap * t) * weightedNormSq G.π (u t)) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-2 * C.gap * t) * weightedNormSq G.π (u 0) := hmul

/-- A diagonal shift of a generator has a positive Perron root. -/
theorem shifted_perron_root (G : Generator ι) [Nonempty ι] (c : ℝ)
    (hc : ∀ i, |G.Q i i| ≤ c)
    (hI : PerronFrobenius.Irreducible (G.Q + c • (1 : Matrix ι ι ℝ)))
    (hshift : G.Q + c • (1 : Matrix ι ι ℝ) ≠ 0) :
    ∃ r : ℝ, ∃ v : ι → ℝ, 0 < r ∧ (∀ i, 0 < v i) ∧
      (G.Q + c • (1 : Matrix ι ι ℝ)) *ᵥ v = r • v := by
  let A := G.Q + c • (1 : Matrix ι ι ℝ)
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [A]
      linarith [neg_le_of_abs_le (hc i)]
    · simpa [A, Matrix.one_apply, hij] using G.offdiag_nonneg i j hij
  obtain ⟨r, v, _hr, hv, hs, he, _hdom⟩ := PerronFrobenius.exists_perron hA
  have hn : v ≠ 0 := by
    intro h
    simp [h] at hs
  have hpos := PerronFrobenius.irreducible_root_pos hA hI hshift hv hn he
  have hvpos := PerronFrobenius.irreducible_vector_pos hA hI hv hn he
  exact ⟨r, v, hpos, hvpos, he⟩

/-- A reversible generator has a symmetric similarity representative. -/
def symmetricSimilarity (G : Generator ι) : Matrix ι ι ℝ := fun i j =>
  Real.sqrt (G.π i) * G.Q i j / Real.sqrt (G.π j)

theorem symmetricSimilarity_isSymm (G : Generator ι) :
    (symmetricSimilarity G).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [symmetricSimilarity]
  have hpi : 0 < G.π i := G.pi_pos i
  have hpj : 0 < G.π j := G.pi_pos j
  field_simp [Real.sqrt_ne_zero'.mpr hpi, Real.sqrt_ne_zero'.mpr hpj]
  calc
    Real.sqrt (G.π j) ^ 2 * G.Q j i =
        G.π j * G.Q j i := by rw [Real.sq_sqrt hpj.le]
    _ = G.π i * G.Q i j := (G.detailed_balance i j).symm
    _ = Real.sqrt (G.π i) ^ 2 * G.Q i j := by
      rw [Real.sq_sqrt hpi.le]

/-- Courant--Fischer applies to every finite symmetric similarity representative. -/
theorem similarity_rayleigh_at_eigenvector (G : Generator ι)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {eigen : ℝ}
    (he : (symmetricSimilarity G).toEuclideanLin x = eigen • x) :
    rayleigh (symmetricSimilarity G) x = eigen := by
  exact rayleigh_at_eigenvector hx he

/-- The concrete reversible two-state chain has nonzero rates and gap data. -/
def twoStateGenerator : Generator (Fin 2) where
  Q := !![-1, 1; 1, -1]
  π := ![1 / 2, 1 / 2]
  pi_pos := by
    intro i
    fin_cases i <;> norm_num
  row_sum_zero := by
    intro i
    fin_cases i <;> norm_num
  offdiag_nonneg := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two] at *
  detailed_balance := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem twoStateGenerator_Q_ne_zero : twoStateGenerator.Q ≠ 0 := by
  intro h
  have hentry := congrFun (congrFun h 0) 1
  norm_num [twoStateGenerator] at hentry

theorem twoStateGenerator_dirichlet (x : Fin 2 → ℝ) :
    weightedInner twoStateGenerator.π (twoStateGenerator.Q *ᵥ x) x =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, twoStateGenerator.π i * twoStateGenerator.Q i j *
        (x i - x j) ^ 2 := dirichlet_form twoStateGenerator x

theorem twoStateGenerator_gap :
    ∀ x, weightedInner twoStateGenerator.π x (fun _ => 1) = 0 →
      weightedInner twoStateGenerator.π (twoStateGenerator.Q *ᵥ x) x ≤
        -2 * weightedNormSq twoStateGenerator.π x := by
  intro x hcenter
  have hrel : x 1 = -x 0 := by
    simp [twoStateGenerator, weightedInner] at hcenter
    linarith
  simp [twoStateGenerator, weightedInner, weightedNormSq, Matrix.mulVec, dotProduct, hrel]
  ring_nf
  norm_num

/-- The concrete two-state spectral-gap certificate. -/
def twoStateGapCertificate : GapCertificate twoStateGenerator where
  gap := 2
  gap_pos := by norm_num
  spectral_gap := twoStateGenerator_gap

end Chemlib.Foundations.ReversibleGenerator
