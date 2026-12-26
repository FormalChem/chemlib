/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Dynamics.FlowClass
public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.QuantumChemistry.Operators.SymmetricCore
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Schrödinger evolution for bounded and diagonal generators

## Physical scope

For a bounded self-adjoint Hamiltonian, the operator exponential solves the Schrödinger
equation in operator norm, with ℏ = 1. On ℓ² a real sequence instead gives a concrete
diagonal model, including unbounded oscillator energies. Its unitary group is constructed
coordinate by coordinate. No general Stone theorem for unbounded operators is claimed.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Bounded

variable [CompleteSpace H] (A : selfAdjoint (H →L[ℂ] H))

/-- Unitary propagator for a bounded, time-independent Hamiltonian. -/
def evolve (t : ℝ) : unitary (H →L[ℂ] H) := selfAdjoint.expUnitary ((-t) • A)

/-- The propagator starts at the identity. -/
theorem evolve_zero : evolve A 0 = 1 := by
  have h : (-(0 : ℝ)) • A = 0 := by
    apply Subtype.ext
    change (-(0 : ℝ)) • A.val = 0
    rw [neg_zero, zero_smul]
  rw [evolve, h, selfAdjoint.expUnitary_zero]

/-- Successive time intervals compose by addition. -/
theorem evolve_add (s t : ℝ) : evolve A (s + t) = evolve A s * evolve A t := by
  have hs : (-(s + t)) • A = (-s) • A + (-t) • A := by
    apply Subtype.ext
    change (-(s + t)) • A.val = (-s) • A.val + (-t) • A.val
    rw [neg_add, add_smul]
  unfold evolve
  rw [hs]
  exact Commute.expUnitary_add (((Commute.refl A.val).smul_left (-s)).smul_right (-t))

/-- Backward propagation inverts forward propagation. -/
theorem evolve_neg (t : ℝ) : evolve A (-t) = (evolve A t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (a := evolve A (-t)) (b := evolve A t) ?_
  rw [← evolve_add, neg_add_cancel, evolve_zero]

/-- Evolution preserves state norms. -/
theorem norm_evolve (t : ℝ) (ψ : H) : ‖(evolve A t).val ψ‖ = ‖ψ‖ :=
  Unitary.norm_map (evolve A t) ψ

/-- Any bounded operator commuting with the Hamiltonian has constant expectation. -/
theorem expectation_evolve {B : H →L[ℂ] H} (h : Commute B A.val) (t : ℝ) (ψ : H) :
    ⟪(evolve A t).val ψ, B ((evolve A t).val ψ)⟫_ℂ = ⟪ψ, B ψ⟫_ℂ := by
  have hc : Commute B (evolve A t).val :=
    ((h.smul_right (-t)).smul_right Complex.I).exp_right
  have he : B ((evolve A t).val ψ) = (evolve A t).val (B ψ) :=
    DFunLike.congr_fun hc.eq ψ
  rw [he]
  exact Unitary.inner_map_map (evolve A t) ψ (B ψ)

/-- The operator-norm derivative of the propagator is `-i A U(t)`. -/
theorem hasDerivAt_evolve (t : ℝ) :
    HasDerivAt (fun s : ℝ => (evolve A s).val)
      ((-Complex.I • A.val) * (evolve A t).val) t := by
  have he (s : ℝ) : (evolve A s).val = NormedSpace.exp (s • (-Complex.I • A.val)) := by
    change NormedSpace.exp (Complex.I • ((-s) • A.val)) = _
    rw [neg_smul, smul_neg, neg_smul, smul_neg, smul_comm Complex.I s]
  simp_rw [he]
  exact hasDerivAt_exp_smul_const' (-Complex.I • A.val) t

open Chemlib.Dynamics

/-- Schrödinger evolution conserves the quadratic energy on the whole Hilbert space. -/
instance boundedFlow : DynamicalFlowSystem (selfAdjoint (H →L[ℂ] H)) H where
  flow B t x := (evolve B t).val x
  invariantSet _ := Set.univ
  energy B x := (⟪x, B.val x⟫_ℂ).re
  flow_zero B x _ := by rw [evolve_zero]; rfl
  flow_add B s t _ _ x _ := by rw [evolve_add]; rfl
  forward_invariant _ _ _ _ _ := Set.mem_univ _
  energy_nonincreasing B s t _ _ x _ := by
    rw [expectation_evolve B (Commute.refl _), expectation_evolve B (Commute.refl _)]

/-- A fixed time step iterated on a wavefunction equals one long propagation. -/
theorem evolve_iterate (ψ : H) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (⇑(evolve A t).val)^[n] ψ = (evolve A (n * t)).val ψ :=
  DynamicalFlowSystem.flow_iterate A (x := ψ) (Set.mem_univ _) ht n

end Bounded

namespace Diagonal

/-- Complex square-summable sequences indexed from zero. -/
abbrev Space := lp (fun _ : ℕ => ℂ) 2

/-- The coordinate Hilbert basis is an infinite linearly independent family. -/
theorem infinite_dimensional : ¬FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  let b : HilbertBasis ℕ ℂ Space := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  exact @not_finite ℕ _ b.orthonormal.linearIndependent.finite

variable (w : ℕ → ℝ)

private def weighted : Space →ₗ[ℂ] (ℕ → ℂ) where
  toFun ψ n := (w n : ℂ) * ψ n
  map_add' x y := by funext n; exact mul_add _ _ _
  map_smul' c x := by funext n; exact mul_left_comm _ _ _

/-- Maximal domain on which multiplication by the energy sequence stays in ℓ². -/
def domain : Submodule ℂ Space where
  carrier := {ψ | Memℓp (fun n => (w n : ℂ) * ψ n) 2}
  zero_mem' := by
    change Memℓp (weighted w 0) 2
    rw [map_zero]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    change Memℓp (weighted w (x + y)) 2
    rw [map_add]
    exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    change Memℓp (weighted w (c • x)) 2
    rw [map_smul]
    exact Memℓp.const_smul hx c

/-- Partial Hamiltonian acting by multiplication by real energies. -/
def multiplier : Space →ₗ.[ℂ] Space where
  domain := domain w
  toFun :=
    { toFun := fun x => ⟨fun n => (w n : ℂ) * x.val n, x.property⟩
      map_add' := by exact fun x y => lp.ext (map_add (weighted w) x.val y.val)
      map_smul' := by exact fun c x => lp.ext (map_smul (weighted w) c x.val) }

/-- Membership is precisely square summability of the weighted sequence. -/
theorem mem_domain_iff (ψ : Space) :
    ψ ∈ (multiplier w).domain ↔ Memℓp (fun n => (w n : ℂ) * ψ n) 2 := Iff.rfl

/-- Coordinate action of the diagonal Hamiltonian. -/
theorem multiplier_apply (x : (multiplier w).domain) (n : ℕ) :
    multiplier w x n = (w n : ℂ) * x.val n := rfl

/-- Moving the real multiplier across the inner product preserves every summand. -/
theorem multiplier_symmetric : (multiplier w).IsFormalAdjoint (multiplier w) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change ⟪(w n : ℂ) • x.val n, y.val n⟫_ℂ = ⟪x.val n, (w n : ℂ) • y.val n⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- A normalized eigenstate supported on one energy level. -/
theorem level (n : ℕ) :
    ∃ x : (multiplier w).domain, ‖(x : Space)‖ = 1 ∧
      multiplier w x = (w n : ℂ) • (x : Space) := by
  let e : Space := lp.single 2 n (1 : ℂ)
  have he : (fun k => (w k : ℂ) * e k) = ⇑((w n : ℂ) • e) := by
    funext k
    change (w k : ℂ) * e k = (w n : ℂ) * e k
    by_cases hk : k = n
    · rw [hk]
    · have hz : e k = 0 := lp.single_apply_ne 2 n _ hk
      rw [hz, mul_zero, mul_zero]
  have hm : e ∈ (multiplier w).domain := by
    rw [mem_domain_iff, he]
    exact lp.memℓp _
  refine ⟨⟨e, hm⟩, ?_, lp.ext he⟩
  change ‖e‖ = 1
  rw [show e = lp.single 2 n (1 : ℂ) from rfl, lp.norm_single (by norm_num), norm_one]

/-- Oscillator spectrum in units where ℏω = 1. -/
def oscillator (n : ℕ) : ℝ := n + 1 / 2

/-- The oscillator has arbitrarily large output norms on its unit domain sphere. -/
theorem oscillator_unbounded (C : ℝ) :
    ∃ x : (multiplier oscillator).domain, ‖(x : Space)‖ = 1 ∧
      C < ‖multiplier oscillator x‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨x, hx, he⟩ := level oscillator n
  refine ⟨x, hx, ?_⟩
  rw [he, norm_smul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (hn.trans (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1 / 2))).trans_le
    (le_abs_self _)

private def phase (t : ℝ) (n : ℕ) : ℂ := Complex.exp (Complex.I * ↑(-t * w n))

private theorem phase_norm (t : ℝ) (n : ℕ) : ‖phase w t n‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private def propagate (t : ℝ) (ψ : Space) : Space :=
  ⟨fun n => phase w t n * ψ n, by
    apply (lp.memℓp ψ).mono'
    intro n
    rw [norm_mul, phase_norm, one_mul]⟩

private theorem propagate_zero (ψ : Space) : propagate w 0 ψ = ψ := by
  apply lp.ext
  funext n
  change phase w 0 n * ψ n = ψ n
  simp [phase]

private theorem propagate_add (s t : ℝ) (ψ : Space) :
    propagate w (s + t) ψ = propagate w s (propagate w t ψ) := by
  apply lp.ext
  funext n
  change phase w (s + t) n * ψ n = phase w s n * (phase w t n * ψ n)
  simp only [phase, neg_add, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

private theorem propagate_norm (t : ℝ) (ψ : Space) : ‖propagate w t ψ‖ = ‖ψ‖ := by
  have h (n : ℕ) : ‖propagate w t ψ n‖ = ‖ψ n‖ := by
    change ‖phase w t n * ψ n‖ = _
    rw [norm_mul, phase_norm, one_mul]
  exact le_antisymm (lp.norm_mono (by norm_num) fun n => (h n).le)
    (lp.norm_mono (by norm_num) fun n => (h n).ge)

/-- The unitary time evolution on all states, including those outside the domain. -/
@[no_expose] def evolve (t : ℝ) : Space ≃ₗᵢ[ℂ] Space where
  toFun := propagate w t
  invFun := propagate w (-t)
  left_inv ψ := by rw [← propagate_add, neg_add_cancel, propagate_zero]
  right_inv ψ := by rw [← propagate_add, add_neg_cancel, propagate_zero]
  map_add' x y := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' c x := lp.ext (funext fun _ => mul_left_comm _ _ _)
  norm_map' := propagate_norm w t

/-- Each coordinate acquires the phase exp(-i t wₙ). -/
theorem evolve_apply (t : ℝ) (ψ : Space) (n : ℕ) :
    evolve w t ψ n = Complex.exp (Complex.I * ↑(-t * w n)) * ψ n := by rfl

/-- Diagonal time evolution preserves the ℓ² norm. -/
theorem norm_evolve (t : ℝ) (ψ : Space) : ‖evolve w t ψ‖ = ‖ψ‖ :=
  (evolve w t).norm_map ψ

/-- At zero time the diagonal evolution fixes every state. -/
theorem evolve_zero (ψ : Space) : evolve w 0 ψ = ψ := propagate_zero w ψ

/-- Diagonal evolution is a one-parameter group. -/
theorem evolve_add (s t : ℝ) :
    ⇑(evolve w (s + t)) = evolve w s ∘ evolve w t :=
  funext (propagate_add w s t)

/-- The Hamiltonian and evolution commute on the weighted domain. -/
theorem evolve_domain (t : ℝ) (x : (multiplier w).domain) :
    ∃ y : (multiplier w).domain, (y : Space) = evolve w t x.val ∧
      multiplier w y = evolve w t (multiplier w x) := by
  have he : (fun n => (w n : ℂ) * evolve w t x.val n) = ⇑(evolve w t (multiplier w x)) := by
    funext n
    rw [evolve_apply, evolve_apply, multiplier_apply, mul_left_comm]
  have hm : evolve w t x.val ∈ (multiplier w).domain := by
    rw [mem_domain_iff, he]
    exact lp.memℓp _
  exact ⟨⟨_, hm⟩, rfl, lp.ext he⟩

end Diagonal

end Chemlib.QuantumChemistry.Operators

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (A : selfAdjoint (V →L[ℂ] V)) (x : V)

/-- Expected generator energy is conserved under its own evolution. -/
@[chemlib_simp] theorem evolvedEnergy (t : ℝ) (e : Quantity Energy) :
    quadraticEnergy A.val.toLinearMap ((evolve A t).val x) e =
      quadraticEnergy A.val.toLinearMap x e := by
  unfold quadraticEnergy
  simp only [ContinuousLinearMap.coe_coe, expectation_evolve A (Commute.refl A.val)]

/-- The conserved energy reading factors into scale and expectation. -/
@[chemlib_simp] theorem evolvedEnergy_units (t : ℝ) (u : UnitScale) (e : Quantity Energy) :
    toUnits u (quadraticEnergy A.val.toLinearMap ((evolve A t).val x) e) =
      (inner ℂ x (A.val x)).re * toUnits u e := by
  rw [evolvedEnergy, quadraticEnergy, ContinuousLinearMap.coe_coe]
  chemlib_units

end Chemlib.QuantumChemistry.Operators
