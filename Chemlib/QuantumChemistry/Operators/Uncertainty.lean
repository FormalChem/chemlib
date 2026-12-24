/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.Symmetric

/-!
# Uncertainty relations on the common domain

## Physical scope

For a unit state, the variance is the squared norm of a fluctuation vector. This needs
one application of each observable. Only the commutator and anticommutator formulas
require the two mixed products to be defined. Units are chosen so that ℏ = 1.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Cauchy–Schwarz with the real and imaginary parts kept separate. -/
theorem inner_quadratic_le (u v : H) :
    (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
  rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
    ← sq, ← sq] at h

/-- Fluctuation of an observable with image `u` at the unit vector `ψ`. -/
def centered (ψ u : H) : H := u - ((⟪ψ, u⟫_ℂ).re : ℂ) • ψ

/-- Standard deviation at a unit vector, given the image of that vector. -/
def stdDev (ψ u : H) : ℝ := ‖centered ψ u‖

/-- Subtract the expectation at a reference state without changing the operator domain. -/
def centeredOperator (A : H →ₗ.[ℂ] H) (x : A.domain) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := A.toFun - ((⟪(x : H), A x⟫_ℂ).re : ℂ) • A.domain.subtype

/-- The centered operator evaluated at the reference state is its fluctuation vector. -/
theorem centeredOperator_apply (A : H →ₗ.[ℂ] H) (x : A.domain) :
    centeredOperator A x x = centered (x : H) (A x) := rfl

/-- Variance of a partial observable without a domain condition on its square. -/
def variance (A : H →ₗ.[ℂ] H) (x : A.domain) : ℝ := ‖centeredOperator A x x‖ ^ 2

private theorem centered_inner {ψ u v : H} (hψ : ‖ψ‖ = 1)
    (hu : (⟪ψ, u⟫_ℂ).im = 0) (hv : (⟪ψ, v⟫_ℂ).im = 0) :
    ⟪centered ψ u, centered ψ v⟫_ℂ =
      ⟪u, v⟫_ℂ - ↑((⟪ψ, u⟫_ℂ).re * (⟪ψ, v⟫_ℂ).re) := by
  have horth : ⟪ψ, centered ψ v⟫_ℂ = 0 := by
    rw [centered, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hψ, Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hv)]
    simp
  change ⟪u - ((⟪ψ, u⟫_ℂ).re : ℂ) • ψ, centered ψ v⟫_ℂ = _
  rw [inner_sub_left, inner_smul_left, horth, mul_zero, sub_zero,
    centered, inner_sub_right, inner_smul_right, ← inner_conj_symm u ψ,
    Complex.conj_eq_iff_im.mpr hu, Complex.ofReal_mul,
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hu), mul_comm]

section Partial

variable {A B : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B)
  {ψ : H} (hψ : ‖ψ‖ = 1) (ha : ψ ∈ A.domain) (hb : ψ ∈ B.domain)

include hA hB hψ

/-- Quadratic form of Robertson–Schrödinger. Both images exist on the common domain. -/
theorem uncertainty_form :
    ((⟪A ⟨ψ, ha⟩, B ⟨ψ, hb⟩⟫_ℂ).re -
      (⟪ψ, A ⟨ψ, ha⟩⟫_ℂ).re * (⟪ψ, B ⟨ψ, hb⟩⟫_ℂ).re) ^ 2 +
      (⟪A ⟨ψ, ha⟩, B ⟨ψ, hb⟩⟫_ℂ).im ^ 2 ≤
      variance A ⟨ψ, ha⟩ * variance B ⟨ψ, hb⟩ := by
  have h := inner_quadratic_le (centered ψ (A ⟨ψ, ha⟩)) (centered ψ (B ⟨ψ, hb⟩))
  rw [centered_inner hψ (expectation_im hA ⟨ψ, ha⟩) (expectation_im hB ⟨ψ, hb⟩),
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
  exact h

/-- The real covariance and half the imaginary commutator expectation give the two
terms of the bound when both mixed products exist. -/
theorem uncertainty_products (hab : B ⟨ψ, hb⟩ ∈ A.domain) (hba : A ⟨ψ, ha⟩ ∈ B.domain) :
    ((⟪ψ, A ⟨_, hab⟩ + B ⟨_, hba⟩⟫_ℂ).re / 2 -
      (⟪ψ, A ⟨ψ, ha⟩⟫_ℂ).re * (⟪ψ, B ⟨ψ, hb⟩⟫_ℂ).re) ^ 2 +
      ((⟪ψ, A ⟨_, hab⟩ - B ⟨_, hba⟩⟫_ℂ).im / 2) ^ 2 ≤
      variance A ⟨ψ, ha⟩ * variance B ⟨ψ, hb⟩ := by
  have h₁ : ⟪ψ, A ⟨_, hab⟩⟫_ℂ = ⟪A ⟨ψ, ha⟩, B ⟨ψ, hb⟩⟫_ℂ :=
    (hA ⟨ψ, ha⟩ ⟨_, hab⟩).symm
  have h₂ : ⟪ψ, B ⟨_, hba⟩⟫_ℂ = starRingEnd ℂ ⟪A ⟨ψ, ha⟩, B ⟨ψ, hb⟩⟫_ℂ :=
    (hB ⟨ψ, hb⟩ ⟨_, hba⟩).symm.trans (inner_conj_symm _ _).symm
  rw [inner_add_right, inner_sub_right, h₁, h₂, Complex.add_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, sub_neg_eq_add, add_self_div_two, add_self_div_two]
  exact uncertainty_form hA hB hψ ha hb

end Partial

section Total

variable {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
  {ψ : H} (hψ : ‖ψ‖ = 1)
include hA hB hψ

/-- Robertson–Schrödinger for two everywhere-defined symmetric observables. -/
theorem robertson_schrodinger :
    ((⟪ψ, A (B ψ) + B (A ψ)⟫_ℂ).re / 2 -
      (⟪ψ, A ψ⟫_ℂ).re * (⟪ψ, B ψ⟫_ℂ).re) ^ 2 +
      ((⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ).im / 2) ^ 2 ≤
      stdDev ψ (A ψ) ^ 2 * stdDev ψ (B ψ) ^ 2 := by
  have ha : (A.toPMap ⊤).IsFormalAdjoint (A.toPMap ⊤) := fun x y => hA x y
  have hb : (B.toPMap ⊤).IsFormalAdjoint (B.toPMap ⊤) := fun x y => hB x y
  exact uncertainty_products ha hb hψ Submodule.mem_top Submodule.mem_top
    Submodule.mem_top Submodule.mem_top

/-- Heisenberg bound in terms of the expected commutator and standard deviations. -/
theorem heisenberg :
    |(⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ).im| / 2 ≤ stdDev ψ (A ψ) * stdDev ψ (B ψ) := by
  have h := (le_add_of_nonneg_left (sq_nonneg _)).trans (robertson_schrodinger hA hB hψ)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rwa [mul_pow, div_pow, sq_abs, ← div_pow]

end Total

end Chemlib.QuantumChemistry.Operators
