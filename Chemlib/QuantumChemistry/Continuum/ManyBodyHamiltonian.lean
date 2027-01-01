/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticForm

/-! # Many-body Coulomb Hamiltonian

## Physical Scope

This module provides the pure mathematical interface for continuum quantum chemistry.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace ComplexConjugate

variable {N q n M : ℕ}
theorem manyBodyForm_lower_of_bound (v : FormBoundedPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (hb : v.RelBound η C) (u : H1As N q) :
    (1/2 - η) * u.val.gradNormSq - C * ‖H1As.toL2As u‖^2 ≤ (manyBodyForm v lam u u).re :=
  fixed_lower_of_bound (quarterBound v) hlam u ((oneBodyForm_abs_diag_re_le v u).trans (hb u))
theorem manyBodyForm_upper_of_bound (v : FormBoundedPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (hb : v.RelBound η C) (u : H1As N q) :
    (manyBodyForm v lam u u).re ≤
      (1/2 + η + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 :=
  fixed_upper_of_bound (quarterBound v) hlam u ((oneBodyForm_abs_diag_re_le v u).trans (hb u))
theorem manyBodyForm_bounds (v : FormBoundedPotential N q) {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 <
  η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q,
      (1/2 - η) * u.val.gradNormSq - C * ‖H1As.toL2As u‖^2 ≤ (manyBodyForm v lam u u).re ∧
      (manyBodyForm v lam u u).re ≤
        (1/2 + η + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
        (C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 := by
  obtain ⟨C, hC, hb⟩ := v.infinitesimal_bound η hη
  exact ⟨C, hC, fun u => ⟨manyBodyForm_lower_of_bound v (η := η) (C := C) hlam hb u,
    manyBodyForm_upper_of_bound v (η := η) (C := C) hlam hb u⟩⟩
theorem manyBodyForm_quarter_lower (v : FormBoundedPotential N q) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q, (1/4 : ℝ) * u.val.gradNormSq -
      C * ‖H1As.toL2As u‖^2 ≤ (manyBodyForm v lam u u).re := by
  obtain ⟨C, hC, hb⟩ := v.infinitesimal_bound (1/4) (by norm_num)
  exact ⟨C, hC, fun u => by simpa only [show (1/2 - 1/4 : ℝ) = 1/4 by norm_num] using
    manyBodyForm_lower_of_bound v (η := 1/4) (C := C) hlam hb u⟩
theorem nuclearCoulombForm_quarter_lower (Z : Fin M → ℝ) (R : Fin M → Pos3)
    {lam : ℝ} (hlam : 0 ≤ lam) (u : H1As N q) :
    (1/4 : ℝ) * u.val.gradNormSq - (4 * N * (∑ a, |Z a|)^2) * ‖H1As.toL2As u‖^2 ≤
      (manyBodyForm (.nuclearCoulomb Z R) lam u u).re := by
  simpa only [show (1/2 - 1/4 : ℝ) = 1/4 by norm_num] using
    manyBodyForm_lower_of_bound _ hlam (FormBoundedPotential.nuclearCoulomb_quarter_bound Z R) u

/-- The unshifted Sobolev bound is independent of the chosen a.e. representative of the
  potential. -/
theorem potentialSpaceV_relBound_of_decomposition (h : PotentialSpaceV) {b d : Pos3 → ℝ}
    (hb : MemLp b (3/2) volume) (hd : MemLp d ⊤ volume) (he : ⇑h =ᵐ[volume] b + d) :
    (FormBoundedPotential.ofPotentialSpaceV n q h).RelBound
      (sobolevConst3D^2 * (eLpNorm b (3/2) volume).toReal) (((n+1 : ℕ) : ℝ) * (eLpNorm d ⊤
        volume).toReal) := by
  intro u
  apply le_trans _ (potential_L32_Linfty_form_bound hb hd u.val)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [(FormBoundedPotential.particle_quasi j).ae he] with X hX
  exact congrArg (fun t : ℝ => |t| * ‖u.val.toL2 X‖^2) hX
theorem shifted_upper_scalar {a d k p lam E g l V W : ℝ}
    (hlam : 0 ≤ lam) (hg : 0 ≤ g) (hl : 0 ≤ l) (hV : V ≤ a*g + d*l) (hW : W ≤ k*g + p*l) :
    1/2 * g + V + lam * W - E*l ≤ max (1/2 + a + lam*k) (d + lam*p + |E|) * (l+g) := by
  let A := 1/2 + a + lam*k
  let B := d + lam*p + |E|
  calc
    _ ≤ B*l + A*g := by
      dsimp [A, B]
      linarith only [hV, mul_le_mul_of_nonneg_left hW hlam, mul_le_mul_of_nonneg_right
        (neg_le_abs E) hl]
    _ ≤ max A B * l + max A B * g := add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) hl)
      (mul_le_mul_of_nonneg_right (le_max_left ..) hg)
    _ = _ := (mul_add ..).symm

/-- The exact shifted constant used in Theorem 4E(1), for every valid decomposition. -/
@[nolint defsWithUnderscore]
theorem manyBodyForm_shifted_le_Mk_4E1 (h : PotentialSpaceV) {b d : Pos3 → ℝ}
    (hb : MemLp b (3/2) volume) (hd : MemLp d ⊤ volume) (he : ⇑h =ᵐ[volume] b + d)
    {lam : ℝ} (hlam : 0 ≤ lam) (E : ℝ) (u : H1As (n+1) q) :
    (manyBodyForm (.ofPotentialSpaceV n q h) lam u u).re - E * ‖H1As.toL2As u‖^2 ≤
      Mk4E1 n (eLpNorm b (3/2) volume).toReal (eLpNorm d ⊤ volume).toReal lam E * ‖u‖^2 := by
  let v := FormBoundedPotential.ofPotentialSpaceV n q h
  let a := sobolevConst3D^2 * (eLpNorm b (3/2) volume).toReal
  let D := ((n+1 : ℕ) : ℝ) * (eLpNorm d ⊤ volume).toReal
  have hrel : v.RelBound a D := potentialSpaceV_relBound_of_decomposition h hb hd he
  have hV : (oneBodyForm v u u).re ≤ a * u.val.gradNormSq + D * ‖H1As.toL2As u‖^2 :=
    (le_abs_self _).trans ((oneBodyForm_abs_diag_re_le v u).trans (hrel u))
  have hW : (repulsionForm (n+1) q u u).re ≤ (n : ℝ) * u.val.gradNormSq +
      (((n : ℝ)+1)*n/2) * ‖H1As.toL2As u‖^2 := by
    simpa only [Nat.add_sub_cancel, Nat.cast_choose_two, Nat.cast_add_one, add_sub_cancel_right]
      using repulsionForm_diag_re_le u
  rw [manyBodyForm_diag_re, h1As_norm_sq u]
  exact shifted_upper_scalar hlam (quad_grad_nonneg u) (sq_nonneg _) hV hW

def manyBodyClosedFormOfFixedBound (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    ClosedSemiboundedForm (H1As N q) (L2As N q) := by
  letI : SeminormedAddCommGroup (H1As N q) :=
    (H1AsSubmodule N q).normedAddCommGroup.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (H1As N q) := {
    norm_smul_le := fun c x => norm_smul_le c (x : SobolevH1 N q)
  }
  refine {
    emb := H1As.toL2As
    emb_injective := H1As.toL2As_injective
    emb_dense := dense_H1As_in_L2As
    form := manyBodyFormOfFixedBound v lam
    form_symm := manyBodyFormOfFixedBound_symm v lam
    gamma := v.C + (1/2 - v.a)
    cLow := 1/2 - v.a
    hcLow := sub_pos.mpr v.ha_lt
    cHigh := ‖manyBodyFormOfFixedBound v lam‖ + 1
    hcHigh := by positivity
    coercive := fun u => by
      have h := manyBodyFormOfFixedBound_lower v hlam u
      rw [h1As_norm_sq]
      linarith
    bounded := fun u z =>
      ((manyBodyFormOfFixedBound v lam u).le_opNorm z).trans
        ((mul_le_mul_of_nonneg_right ((manyBodyFormOfFixedBound v lam).le_opNorm u)
          (norm_nonneg z)).trans (by
            gcongr
            exact le_add_of_nonneg_right zero_le_one)) }
def coulombHamiltonianOfFixedBound (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0
  ≤ lam) :
    L2As N q →ₗ.[ℂ] L2As N q := (manyBodyClosedFormOfFixedBound v lam hlam).associatedOp
theorem coulombHamiltonianOfFixedBound_isSelfAdjoint (v : FixedRelBoundPotential N q) (lam : ℝ)
  (hlam : 0 ≤ lam) :
    IsSelfAdjoint (coulombHamiltonianOfFixedBound v lam hlam) :=
  (manyBodyClosedFormOfFixedBound v lam hlam).associatedOp_isSelfAdjoint
theorem coulombHamiltonianOfFixedBound_form_eq (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam :
  0 ≤ lam)
    (x : (coulombHamiltonianOfFixedBound v lam hlam).domain) (u : H1As N q) :
    ⟪coulombHamiltonianOfFixedBound v lam hlam x, H1As.toL2As u⟫_ℂ =
      manyBodyFormOfFixedBound v lam ((manyBodyClosedFormOfFixedBound v lam hlam).domainToV x) u :=
  (manyBodyClosedFormOfFixedBound v lam hlam).associatedOp_form_eq x u

def manyBodyClosedForm (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    ClosedSemiboundedForm (H1As N q) (L2As N q) :=
  manyBodyClosedFormOfFixedBound (quarterBound v) lam hlam
theorem manyBodyClosedForm_emb (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    (manyBodyClosedForm v lam hlam).emb = H1As.toL2As := by rfl
theorem manyBodyClosedForm_form (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    (manyBodyClosedForm v lam hlam).form = manyBodyForm v lam := by rfl

def coulombHamiltonian (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    L2As N q →ₗ.[ℂ] L2As N q := (manyBodyClosedForm v lam hlam).associatedOp

/-- At relative bound one quarter the two constructions give the same operator. -/
theorem coulombHamiltonian_eq_ofFixedBound (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤
  lam) :
    coulombHamiltonian v lam hlam =
      coulombHamiltonianOfFixedBound (v.toFixedRelBound (a := 1/4) (by norm_num) (by norm_num))
        lam hlam :=
  ClosedSemiboundedForm.associatedOp_eq_of_same_form
    (q₁ := manyBodyClosedForm v lam hlam)
    (q₂ := manyBodyClosedFormOfFixedBound (quarterBound v) lam hlam) rfl rfl
theorem coulombHamiltonian_isSelfAdjoint (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsSelfAdjoint (coulombHamiltonian v lam hlam) := (manyBodyClosedForm v lam
      hlam).associatedOp_isSelfAdjoint
theorem coulombHamiltonian_isClosed (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsClosed ((coulombHamiltonian v lam hlam).graph : Set (L2As N q × L2As N q)) :=
  (manyBodyClosedForm v lam hlam).associatedOp_isClosed
theorem coulombHamiltonian_dense_domain (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    Dense ((coulombHamiltonian v lam hlam).domain : Set (L2As N q)) :=
  (manyBodyClosedForm v lam hlam).associatedOp_dense_domain
theorem coulombHamiltonian_form_eq (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonian v lam hlam).domain) (u : H1As N q) :
    ⟪coulombHamiltonian v lam hlam x, H1As.toL2As u⟫_ℂ =
      manyBodyForm v lam ((manyBodyClosedForm v lam hlam).domainToV x) u :=
  (manyBodyClosedForm v lam hlam).associatedOp_form_eq x u
theorem coulombHamiltonian_semibounded (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonian v lam hlam).domain) :
    -(manyBodyClosedForm v lam hlam).gamma * ‖(x : L2As N q)‖^2 ≤
      (⟪(x : L2As N q), coulombHamiltonian v lam hlam x⟫_ℂ).re :=
  (manyBodyClosedForm v lam hlam).associatedOp_semibounded x
theorem nuclearCoulombHamiltonian_isSelfAdjoint (Z : Fin M → ℝ) (R : Fin M → Pos3)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let H := coulombHamiltonian (FormBoundedPotential.nuclearCoulomb (N := N) (q := q) Z R) lam hlam
    IsSelfAdjoint H ∧ ∀ x : H.domain,
      -4 * N * (∑ a, |Z a|)^2 * ‖(x : L2As N q)‖^2 ≤ (⟪(x : L2As N q), H x⟫_ℂ).re := by
  dsimp only
  refine ⟨coulombHamiltonian_isSelfAdjoint _ _ _, fun x => ?_⟩
  let Q := manyBodyClosedForm (FormBoundedPotential.nuclearCoulomb (N := N) (q := q) Z R) lam hlam
  let u := Q.domainToV x
  have hx : H1As.toL2As u = (x : L2As N q) := Q.emb_domainToV x
  have he := Q.associatedOp_form_eq' x u
  change ⟪H1As.toL2As u, coulombHamiltonian _ lam hlam x⟫_ℂ = manyBodyForm _ lam u u at he
  rw [hx] at he
  rw [he, ← hx]
  linarith [nuclearCoulombForm_quarter_lower Z R hlam u, quad_grad_nonneg u]
theorem potentialSpaceV_hamiltonian_isSelfAdjoint (n q : ℕ) (h : PotentialSpaceV)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    IsSelfAdjoint (coulombHamiltonian (.ofPotentialSpaceV n q h) lam hlam) :=
  coulombHamiltonian_isSelfAdjoint _ _ _
theorem groundState_weak_eigenvalue_equation (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤
  lam)
    (Ψ : H1As N q) (E : ℝ)
    (hmin : ∀ Φ : H1As N q, E * ‖H1As.toL2As Φ‖^2 ≤ (manyBodyForm v lam Φ Φ).re)
    (hΨ : (manyBodyForm v lam Ψ Ψ).re = E * ‖H1As.toL2As Ψ‖^2) (Φ : H1As N q) :
    manyBodyForm v lam Ψ Φ = (E : ℂ) * ⟪H1As.toL2As Ψ, H1As.toL2As Φ⟫_ℂ := by
  let Q := manyBodyClosedForm v lam hlam
  have h := Q.shifted_eq_of_minimizer Ψ E hmin hΨ Φ
  rw [Q.shifted_apply, add_mul] at h
  exact add_right_cancel h
theorem groundState_is_eigenstate (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (Ψ : H1As N q) (E : ℝ)
    (hmin : ∀ Φ : H1As N q, E * ‖H1As.toL2As Φ‖^2 ≤ (manyBodyForm v lam Φ Φ).re)
    (hΨ : (manyBodyForm v lam Ψ Ψ).re = E * ‖H1As.toL2As Ψ‖^2) :
    H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain ∧
    ∀ h : H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain,
      coulombHamiltonian v lam hlam ⟨H1As.toL2As Ψ, h⟩ = (E : ℂ) • H1As.toL2As Ψ :=
  (manyBodyClosedForm v lam hlam).variational_minimizer_is_eigenstate Ψ E hmin hΨ

end Chemlib.QuantumChemistry.Continuum

attribute [nolint docBlame]
  Chemlib.QuantumChemistry.Continuum.manyBodyClosedFormOfFixedBound
  Chemlib.QuantumChemistry.Continuum.coulombHamiltonianOfFixedBound
  Chemlib.QuantumChemistry.Continuum.manyBodyClosedForm
  Chemlib.QuantumChemistry.Continuum.coulombHamiltonian
