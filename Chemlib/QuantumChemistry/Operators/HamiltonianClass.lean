/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.QuantumChemistry.Operators.SymmetricCore
public import Chemlib.QuantumChemistry.Operators.Unbounded
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets

/-!
# Lower-bounded quantum Hamiltonians

## Physical scope

Symmetry on a dense domain suffices for the variational bound. The bound need not
be attained. Frequencies are signed, with positive values for upward transitions.
Only nonzero eigenstates give spectral lines via their Rayleigh quotients.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- A family of symmetric Hamiltonians with a specified lower energy bound. -/
class QuantumHamiltonianSystem (Q : Type*) (H : outParam Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Hamiltonian including its domain of admissible states. -/
  op : Q → DenselyDefinedSymmetricOp H
  /-- Ground energy estimate, without an assumption of attainment. -/
  groundEnergy : Q → ℝ
  /-- Quadratic form bound on the whole domain. -/
  lowerBound : ∀ q (x : (op q).domain),
    groundEnergy q * ‖x.val‖ ^ 2 ≤ (⟪(op q).op x, x.val⟫_ℂ).re

namespace QuantumHamiltonianSystem

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- Symmetry makes the energy expectation real. -/
theorem expectation_real : (⟪(op q).op x, x.val⟫_ℂ).im = 0 := by
  rw [(op q).symmetric x x]
  exact (op q).expectation_real x

/-- Rayleigh quotient on admissible trial states. -/
def rayleigh := (⟪x.val, (op q).op x⟫_ℂ).re / ‖x.val‖ ^ 2

/-- Every nonzero trial state bounds the ground estimate from above. -/
theorem rayleigh_lower_bound (hx : x.val ≠ 0) : groundEnergy q ≤ rayleigh q x := by
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
  rw [← (op q).symmetric x x]
  exact lowerBound q x

/-- Normalization removes the denominator. -/
theorem rayleigh_of_unit (hx : ‖x.val‖ = 1) :
    rayleigh q x = (⟪x.val, (op q).op x⟫_ℂ).re := by
  simp [rayleigh, hx]

/-- Eigenvalues of nonzero domain states are real. -/
theorem eigenvalue_real {a : ℂ} (hx : x.val ≠ 0) (ha : (op q).op x = a • x.val) :
    a.im = 0 := (op q).eigenvalue_real hx ha

/-- Different eigenvalues give orthogonal states. -/
theorem orthogonal {a b : ℂ} (ha : (op q).op x = a • x.val)
    (hb : (op q).op y = b • y.val) (hne : a ≠ b) : ⟪x.val, y.val⟫_ℂ = 0 :=
  (op q).orthogonal ha hb hne

/-- A nonzero eigenstate gives its eigenvalue as trial energy. -/
theorem rayleigh_of_eigen {a : ℝ} (hx : x.val ≠ 0) (ha : (op q).op x = (a : ℂ) • x.val) :
    rayleigh q x = a := by
  unfold rayleigh
  rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((a : ℂ) * (↑‖x.val‖ : ℂ) ^ 2).re / ‖x.val‖ ^ 2 = a
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_pow]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

/-- No witnessed eigenvalue lies below the quadratic form bound. -/
theorem groundEnergy_le_eigen {a : ℝ} (hx : x.val ≠ 0)
    (ha : (op q).op x = (a : ℂ) • x.val) : groundEnergy q ≤ a :=
  (rayleigh_lower_bound q x hx).trans_eq (rayleigh_of_eigen q x hx ha)

/-- A domain-preserving commuting map carries each eigenspace into itself. -/
theorem eigen_of_commute (U : H →ₗ[ℂ] H)
    (hd : ∀ z : (op q).domain, U z.val ∈ (op q).domain)
    (hc : ∀ z : (op q).domain, (op q).op ⟨U z.val, hd z⟩ = U ((op q).op z))
    {a : ℂ} (ha : (op q).op x = a • x.val) :
    (op q).op ⟨U x.val, hd x⟩ = a • U x.val := by
  rw [hc, ha, map_smul]

/-- Signed energy change from the initial to the final trial state. -/
def transitionEnergy : Quantity Energy := ⟨rayleigh q y - rayleigh q x⟩

/-- On eigenstates the transition energy is the spectral gap with orientation. -/
theorem transitionEnergy_of_eigen {a b : ℝ} (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (ha : (op q).op x = (a : ℂ) • x.val) (hb : (op q).op y = (b : ℂ) • y.val) :
    transitionEnergy q x y = (⟨b - a⟩ : Quantity Energy) := by
  rw [transitionEnergy, rayleigh_of_eigen q x hx ha, rayleigh_of_eigen q y hy hb]

/-- Reversing a transition reverses its energy change. -/
theorem transitionEnergy_reverse : transitionEnergy q y x = -transitionEnergy q x y := by
  apply Quantity.ext
  exact (neg_sub _ _).symm

/-- Energy changes add along successive transitions. -/
theorem transitionEnergy_add (z : (op q).domain) :
    transitionEnergy q x y + transitionEnergy q y z = transitionEnergy q x z := by
  apply Quantity.ext
  change rayleigh q y - rayleigh q x + (rayleigh q z - rayleigh q y) = _
  rw [add_comm, sub_add_sub_cancel]
  rfl

/-- Signed ordinary frequency corresponding to the gap. -/
def bohrFrequency (h : PlanckConstant) : Quantity Frequency :=
  ⟨(transitionEnergy q x y).value / h.h⟩

/-- Planck's constant converts frequency into energy. -/
theorem action_frequency_dim : Chemlib.Foundations.Units.Action + Frequency = Energy := by
  dim_eq

/-- Bohr's relation in coherent physical quantities. -/
theorem bohr_relation (h : PlanckConstant) : transitionEnergy q x y =
    Quantity.cast action_frequency_dim (planckQuantity h * bohrFrequency q x y h) := by
  apply Quantity.ext
  exact (mul_div_cancel₀ _ h.h_pos.ne').symm

/-- Bohr's relation survives a simultaneous change of units. -/
theorem toUnits_bohr (u : UnitScale) (h : PlanckConstant) :
    toUnits u (transitionEnergy q x y) =
      toUnits u (planckQuantity h) * toUnits u (bohrFrequency q x y h) := by
  rw [bohr_relation q x y h, toUnits_cast, toUnits_mul]

/-- Positive frequency corresponds exactly to an upward energy change. -/
theorem bohrFrequency_pos_iff (h : PlanckConstant) :
    0 < (bohrFrequency q x y h).value ↔ rayleigh q x < rayleigh q y :=
  (div_pos_iff_of_pos_right h.h_pos).trans sub_pos

end QuantumHamiltonianSystem

end Chemlib.QuantumChemistry.Operators
