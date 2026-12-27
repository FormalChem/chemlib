/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.CoulombSelfAdjointL2
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.SpinHalf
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

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

open QuantumHamiltonianSystem
open scoped InnerProductSpace

variable {Q V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [QuantumHamiltonianSystem Q V] (q : Q) (x : (op q).domain)

/-- Standard deviation of energy on normalized domain states. -/
def energySpread : Quantity Energy := ⟨stdDev x.val ((op q).op x)⟩

/-- A normalized energy eigenstate has no energy spread. -/
@[chemlib_simp] theorem eigenstateSpread (hx : ‖x.val‖ = 1) (e : Quantity Energy)
    (he : (op q).op x = (e.value : ℂ) • x.val) : energySpread q x = 0 := by
  apply Quantity.ext
  change ‖centered x.val ((op q).op x)‖ = 0
  rw [centered, he, inner_smul_right, inner_self_eq_one_of_norm_eq_one hx, mul_one,
    Complex.ofReal_re, sub_self, norm_zero]

/-- Momentum dimension in mechanical base units. -/
abbrev Momentum := base .mass + base .length - base .time

/-- The uncertainty product has the dimensions of action. -/
theorem uncertaintyDimension :
    base .length + Momentum = Chemlib.Foundations.Units.Action := by
  unfold Momentum
  dim_eq

/-- Position and momentum widths obey the half-quantum bound when the expected
commutator has magnitude ħ. The commutator hypothesis is local to the given state. -/
theorem positionMomentum {A B : V →ₗ[ℂ] V} (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hx : ‖x.val‖ = 1) (p : PlanckConstant)
    (hc : |(⟪x.val, A (B x.val) - B (A x.val)⟫_ℂ).im| = (SpinHalf.hbar p).value) :
    (1 / 2 : ℝ) • SpinHalf.hbar p ≤ Quantity.cast uncertaintyDimension
      ((⟨stdDev x.val (A x.val)⟩ : Quantity (base .length)) *
       (⟨stdDev x.val (B x.val)⟩ : Quantity Momentum)) := by
  have h := heisenberg ha hb hx
  rw [hc, div_eq_inv_mul] at h
  change 1 / 2 * (SpinHalf.hbar p).value ≤ _
  rw [one_div]
  exact h

/-- Converting the two widths separately gives the same action reading. -/
@[chemlib_simp] theorem uncertainty_units (u : UnitScale) (dx : Quantity (base .length))
    (dp : Quantity Momentum) :
    toUnits u (Quantity.cast uncertaintyDimension (dx * dp)) = toUnits u dx * toUnits u dp := by
  rw [toUnits_cast]
  chemlib_units

/-- The Heisenberg bound holds for the readings of both widths in any coherent system. -/
theorem positionMomentum_units (u : UnitScale) {A B : V →ₗ[ℂ] V}
    (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hx : ‖x.val‖ = 1) (p : PlanckConstant)
    (hc : |(⟪x.val, A (B x.val) - B (A x.val)⟫_ℂ).im| = (SpinHalf.hbar p).value) :
    toUnits u (SpinHalf.hbar p) / 2 ≤
      toUnits u (⟨stdDev x.val (A x.val)⟩ : Quantity (base .length)) *
      toUnits u (⟨stdDev x.val (B x.val)⟩ : Quantity Momentum) := by
  have h := toUnits_le_toUnits u (positionMomentum q x ha hb hx p hc)
  rw [toUnits_smul, uncertainty_units, one_div, inv_mul_eq_div] at h
  exact h

/-- For a Pauli pair, the commutator controls the product of spin spreads. -/
theorem pauli_uncertainty (i j : Fin 3) (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1) :
    let A := Matrix.toEuclideanLin (SpinHalf.pauli i)
    let B := Matrix.toEuclideanLin (SpinHalf.pauli j)
    |(⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ).im| / 2 ≤ stdDev ψ (A ψ) * stdDev ψ (B ψ) :=
  heisenberg (pauli_symmetric i) (pauli_symmetric j) hψ

/-- A normalized Coulomb eigenstate has sharp energy above the explicit lower bound. -/
theorem coulomb_sharp_bound (Z : ℝ) (u : freeLaplacianDom 3)
    (hu : ‖u.val‖ = 1) (e : Quantity Energy)
    (he : (coulombHamiltonianL2 Z).op u = (e.value : ℂ) • u.val) :
    (⟨stdDev u.val ((coulombHamiltonianL2 Z).op u)⟩ : Quantity Energy) = 0 ∧
      coulombEnergyBound Z ≤ e.value := by
  have h := coulombHamiltonianL2.rayleigh_bound Z u
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  rw [he, inner_smul_right, inner_self_eq_one_of_norm_eq_one hu, mul_one,
    Complex.ofReal_re, hu, one_pow, div_one] at h
  refine ⟨Quantity.ext ?_, h⟩
  change ‖centered u.val ((coulombHamiltonianL2 Z).op u)‖ = 0
  rw [centered, he, inner_smul_right, inner_self_eq_one_of_norm_eq_one hu, mul_one,
    Complex.ofReal_re, sub_self, norm_zero]

end Chemlib.QuantumChemistry.Operators
