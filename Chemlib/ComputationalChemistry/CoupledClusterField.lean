/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass

public import Chemlib.ComputationalChemistry.CoupledClusterExponential
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Coupled-cluster similarity over a field of characteristic zero

## Physical scope

A nilpotent cluster operator on a finite determinant basis gives an exact polynomial
exponential. Commuting left and right multiplication give the BCH expansion up to
order `2 * n` when `T ^ (n + 1) = 0`. This bound uses only nilpotence.
For real matrices the polynomial agrees with the analytic matrix exponential.
The reference projection uses a real energy scale and dimensionless amplitudes.
-/

@[expose] public section

noncomputable section

namespace Chemlib.ComputationalChemistry.CoupledClusterField

open IsNilpotent (exp exp_eq_sum exp_add_of_commute)

/-- An operator on the determinant basis over the scalar field `K`. -/
abbrev Op (K ι : Type*) := Matrix ι ι K

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Iterated right commutator with the cluster operator. -/
def nested (T H : Op K ι) : ℕ → Op K ι
  | 0 => H
  | k + 1 => nested T H k * T - T * nested T H k

private abbrev left (T : Op K ι) := LinearMap.mulLeft K T
private abbrev right (T : Op K ι) := LinearMap.mulRight K T

private theorem left_pow (T H : Op K ι) (k : ℕ) : (left T ^ k) H = T ^ k * H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]
    rfl

private theorem right_pow (T H : Op K ι) (k : ℕ) : (right T ^ k) H = H * T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]
    rfl

private theorem commute (T : Op K ι) : Commute (left (-T)) (right T) := by
  apply LinearMap.ext
  intro H
  exact (mul_assoc (-T) H T).symm

private theorem left_zero {T : Op K ι} {k : ℕ} (ht : T ^ k = 0) : left (-T) ^ k = 0 := by
  apply LinearMap.ext
  intro H
  rw [left_pow, neg_pow, ht, mul_zero, zero_mul, LinearMap.zero_apply]

private theorem right_zero {T : Op K ι} {k : ℕ} (ht : T ^ k = 0) : right T ^ k = 0 := by
  apply LinearMap.ext
  intro H
  rw [right_pow, ht, mul_zero, LinearMap.zero_apply]

private theorem generator_zero {T : Op K ι} {n : ℕ} (ht : T ^ (n + 1) = 0) :
    (left (-T) + right T) ^ (2 * n + 1) = 0 :=
  (commute T).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
    (left_zero ht) (right_zero ht) (by omega)

private theorem generator_pow (T H : Op K ι) (k : ℕ) :
    ((left (-T) + right T) ^ k) H = nested T H k := by
  induction k with
  | zero => simp [nested]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.add_apply, nested]
    simp [left, right, sub_eq_add_neg, add_comm]

/-- All commutators above order `2 * n` vanish, even in positive characteristic. -/
theorem bch_tail_zero {T : Op K ι} (H : Op K ι) {n k : ℕ}
    (ht : T ^ (n + 1) = 0) (hk : 2 * n < k) : nested T H k = 0 := by
  rw [← generator_pow, pow_eq_zero_of_le hk (generator_zero ht), LinearMap.zero_apply]

variable [CharZero K]

/-- Algebraic similarity transform, used for nilpotent `T`. -/
def similarity (H T : Op K ι) : Op K ι := exp (-T) * H * exp T

/-- A nilpotence bound provides a finite exponential with coefficients in `K`. -/
theorem exponential_terminates {T : Op K ι} {k : ℕ} (ht : T ^ k = 0) :
    exp T = ∑ j ∈ Finset.range k, (j.factorial : K)⁻¹ • T ^ j := by
  rw [exp_eq_sum ht]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Rat.cast_smul_eq_qsmul K, Rat.cast_inv, Rat.cast_natCast]

private theorem exp_generator {T : Op K ι} (H : Op K ι) {k : ℕ} (ht : T ^ k = 0) :
    exp (left (-T) + right T) H = similarity H T := by
  have hl (X : Op K ι) : exp (left (-T)) X = exp (-T) * X := by
    have hn : (-T) ^ k = 0 := by rw [neg_pow, ht, mul_zero]
    rw [exp_eq_sum (left_zero ht), exp_eq_sum hn, LinearMap.sum_apply, Finset.sum_mul]
    simp only [LinearMap.smul_apply, left_pow, smul_mul_assoc]
  have hr : exp (right T) H = H * exp T := by
    rw [exp_eq_sum (right_zero ht), exp_eq_sum ht, LinearMap.sum_apply, Finset.mul_sum]
    simp only [LinearMap.smul_apply, right_pow, mul_smul_comm]
  rw [exp_add_of_commute (commute T) ⟨k, left_zero ht⟩ ⟨k, right_zero ht⟩,
    mul_apply_eq_comp, hl, hr, similarity, mul_assoc]

/-- Exact finite BCH expansion with no norm or convergence hypotheses on the field. -/
theorem bch_exact {T : Op K ι} (H : Op K ι) {n : ℕ} (ht : T ^ (n + 1) = 0) :
    similarity H T = ∑ k ∈ Finset.range (2 * n + 1), (k.factorial : K)⁻¹ • nested T H k := by
  rw [← exp_generator H ht, exp_eq_sum (generator_zero ht), LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.smul_apply, generator_pow, ← Rat.cast_smul_eq_qsmul K,
    Rat.cast_inv, Rat.cast_natCast]

omit [Fintype ι] [DecidableEq ι] in
/-- Over the reals the determinant basis uses the original operator type. -/
theorem op_real : Op ℝ ι = CoupledClusterExponential.Op ι := rfl

/-- Agreement of the algebraic and analytic exponentials on real nilpotent operators. -/
theorem exp_real {T : Op ℝ ι} (ht : IsNilpotent T) : exp T = NormedSpace.exp T := by
  obtain ⟨k, hk⟩ := ht
  rw [exponential_terminates hk, CoupledClusterExponential.exponential_terminates hk]

omit [DecidableEq ι] in
/-- Real commutators use the same sign and order at every depth. -/
theorem nested_real (T H : Op ℝ ι) (k : ℕ) :
    nested T H k = CoupledClusterExponential.nested T H k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nested, CoupledClusterExponential.nested, ih]

/-- Real nilpotent clusters recover the analytic similarity transform exactly. -/
theorem similarity_real {T : Op ℝ ι} (H : Op ℝ ι) (ht : IsNilpotent T) :
    similarity H T = CoupledClusterExponential.similarity H T := by
  rw [similarity, exp_real ht.neg, exp_real ht, CoupledClusterExponential.similarity]

/-- Specializing the field identity recovers the original real BCH statement. -/
theorem bch_exact_real {T : Op ℝ ι} (H : Op ℝ ι) {n : ℕ} (ht : T ^ (n + 1) = 0) :
    CoupledClusterExponential.similarity H T = ∑ k ∈ Finset.range (2 * n + 1),
      (k.factorial : ℝ)⁻¹ • CoupledClusterExponential.nested T H k := by
  rw [← similarity_real H ⟨_, ht⟩, bch_exact H ht]
  simp_rw [nested_real]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- The scaled real reference energy is the diagonal projection of the finite BCH sum. -/
theorem clusterEnergy_bch {T : Op ℝ ι} (H : Op ℝ ι) {n : ℕ} (ht : T ^ (n + 1) = 0)
    (r : ι) (scale : Quantity Energy) :
    CoupledClusterExponential.clusterEnergy H T r scale =
      (∑ k ∈ Finset.range (2 * n + 1), (k.factorial : ℝ)⁻¹ * nested T H k r r) • scale := by
  apply Quantity.value_injective
  rw [CoupledClusterExponential.clusterEnergy_value, CoupledClusterExponential.energy,
    ← similarity_real H ⟨_, ht⟩, bch_exact H ht, Quantity.smul_value]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The same dimensionless coefficients apply in any coherent energy unit. -/
theorem toUnits_clusterEnergy_bch (u : UnitScale) {T : Op ℝ ι} (H : Op ℝ ι)
    {n : ℕ} (ht : T ^ (n + 1) = 0) (r : ι) (scale : Quantity Energy) :
    toUnits u (CoupledClusterExponential.clusterEnergy H T r scale) =
      (∑ k ∈ Finset.range (2 * n + 1), (k.factorial : ℝ)⁻¹ * nested T H k r r) *
        toUnits u scale := by
  rw [clusterEnergy_bch H ht, toUnits_smul]

end Chemlib.ComputationalChemistry.CoupledClusterField

namespace Chemlib.ComputationalChemistry.CoupledClusterField

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A projected cluster energy gives a variational bound only with a Rayleigh witness. -/
theorem witnessed_cluster_bound
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x : (op q).domain) (hx : x.val ≠ 0) (A T : Op ℝ ι) (r : ι) (e : Quantity Energy)
    (h : (CoupledClusterExponential.clusterEnergy A T r e).value = rayleigh q x) :
    energyLowerBound q ≤ CoupledClusterExponential.energy A T r * e.value := by
  rw [← CoupledClusterExponential.clusterEnergy_value, h]
  exact rayleigh_lower_bound q x hx

/-- Dimensionless phase in cycles from a constant cluster energy. -/
noncomputable def clusterCycles (A T : Op ℝ ι) (r : ι) (e : Quantity Energy)
    (t : Quantity (base .time)) (p : PlanckConstant) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq)
    (CoupledClusterExponential.clusterEnergy A T r e * t / planckQuantity p)

/-- The time and action scales cancel in the phase reading. -/
@[chemlib_simp] theorem clusterCycles_units (s : UnitScale) (A T : Op ℝ ι) (r : ι)
    (e : Quantity Energy) (t : Quantity (base .time)) (p : PlanckConstant) :
    toUnits s (clusterCycles A T r e t p) =
      toUnits s (CoupledClusterExponential.clusterEnergy A T r e) * toUnits s t /
        toUnits s (planckQuantity p) := by
  unfold clusterCycles
  rw [toUnits_cast, toUnits_div]
  chemlib_units

end Chemlib.ComputationalChemistry.CoupledClusterField
