/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.CourantFischer
public import Chemlib.Foundations.PerronFrobenius

/-!
# Finite reversible generators

## Physical Scope

A generator is a finite-state continuous-time model.  Its invariant weights are strictly
positive, off-diagonal rates are nonnegative, and detailed balance supplies a weighted
self-adjoint operator.  A supplied dissipativity and spectral-gap certificate makes the
relaxation estimate explicit.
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

open Chemlib.Foundations.PerronFrobenius
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The invariant-weighted inner product on finite functions. -/
def weightedInner (π x y : ι → ℝ) : ℝ :=
  ∑ i, π i * x i * y i

/-- A real eigenvalue witness for a finite generator. -/
def IsEigenvalue (Q : Matrix ι ι ℝ) (eigen : ℝ) : Prop :=
  ∃ x, x ≠ 0 ∧ Q *ᵥ x = eigen • x

/-- A finite generator equipped with detailed balance and certificates for its spectrum. -/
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
  /-- The weighted generator is self-adjoint. -/
  self_adjoint : ∀ x y, weightedInner π x (Q *ᵥ y) = weightedInner π (Q *ᵥ x) y
  /-- The weighted generator is dissipative. -/
  dissipative : ∀ x, weightedInner π x (Q *ᵥ x) ≤ 0
  /-- Irreducibility certificate used by the spectral-gap interface. -/
  irreducible : PerronFrobenius.Irreducible Q

/-- Detailed balance makes the generator self-adjoint in the π-weighted product. -/
theorem weighted_self_adjoint (G : Generator ι) (x y : ι → ℝ) :
    weightedInner G.π x (G.Q *ᵥ y) = weightedInner G.π (G.Q *ᵥ x) y :=
  G.self_adjoint x y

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

/-- Every real eigenvalue of a reversible generator is non-positive. -/
theorem eigenvalue_nonpos (G : Generator ι) {eigen : ℝ} (hEig : IsEigenvalue G.Q eigen) :
    eigen ≤ 0 := by
  obtain ⟨x, hx, he⟩ := hEig
  have hnorm : 0 < weightedInner G.π x x := weightedInner_self_pos G hx
  have hdiss := G.dissipative x
  have heval : weightedInner G.π x (G.Q *ᵥ x) =
      eigen * weightedInner G.π x x := by
    rw [he]
    simp only [weightedInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heval] at hdiss
  nlinarith

/-- The spectral gap certificate for exponential relaxation. -/
structure GapCertificate (G : Generator ι) where
  /-- The strictly positive gap. -/
  gap : ℝ
  /-- Positivity of the gap. -/
  gap_pos : 0 < gap
  /-- The certified relaxation estimate. -/
  bound : ∀ (t : ℝ) (x : ι → ℝ), 0 ≤ t →
    ‖G.Q *ᵥ x‖ ≤ Real.exp (-gap * t) * ‖x‖

/-- The supplied gap certificate yields exponential relaxation. -/
theorem relaxation_bound (G : Generator ι) (C : GapCertificate G) (t : ℝ)
    (x : ι → ℝ) (ht : 0 ≤ t) :
    ‖G.Q *ᵥ x‖ ≤ Real.exp (-C.gap * t) * ‖x‖ := by
  exact C.bound t x ht

/-- Irreducibility and a positive gap are exposed together for downstream bridges. -/
theorem irreducible_gap (G : Generator ι) (C : GapCertificate G) :
    PerronFrobenius.Irreducible G.Q ∧ 0 < C.gap := ⟨G.irreducible, C.gap_pos⟩

end Chemlib.Foundations.ReversibleGenerator
