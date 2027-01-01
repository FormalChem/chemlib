/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticFormCore
/-! # Many-body Coulomb quadratic forms
## Physical Scope
This module provides the pure mathematical interface for continuum quantum chemistry.
-/
@[expose] public section
noncomputable section
namespace Chemlib.QuantumChemistry.Continuum
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace ComplexConjugate
variable {N q n M : ℕ}
attribute [local simp] H1As.toL2_apply H1As.toSobolevH1_apply Config.equivSplit_fst
def oneBodyFormOfFixedBound (v : FixedRelBoundPotential N q) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  ∑ j : Fin N, v.coordForm j
theorem oneBodyFormOfFixedBound_apply (v : FixedRelBoundPotential N q) (u z : H1As N q) :
    oneBodyFormOfFixedBound v u z = ∑ j : Fin N, ∫ X, (v.pot (particlePos j X) : ℂ) *
      ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ := by
  simp only [oneBodyFormOfFixedBound, sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact weightedForm_apply _ _ _ _ _ _
theorem oneBodyFormOfFixedBound_symm (v : FixedRelBoundPotential N q) (u z : H1As N q) :
    oneBodyFormOfFixedBound v z u = star (oneBodyFormOfFixedBound v u z) := by
  simp only [oneBodyFormOfFixedBound, sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hzu : (v.coordForm j) z u =
      ∫ X, (v.pot (particlePos j X) : ℂ) *
        ⟪z.val.toL2 X, u.val.toL2 X⟫_ℂ := by
    simpa [FixedRelBoundPotential.coordForm, mixedTerm, value] using
      (weightedForm_apply (N := N) (q := q)
        (fun X => v.pot (particlePos j X))
        (fun a b => v.integrable_inner a b j)
        (fun a => v.integrable_norm_sq a j) (v.coord_bound j) z u)
  have huz : (v.coordForm j) u z =
      ∫ X, (v.pot (particlePos j X) : ℂ) *
        ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ := by
    simpa [FixedRelBoundPotential.coordForm, mixedTerm, value] using
      (weightedForm_apply (N := N) (q := q)
        (fun X => v.pot (particlePos j X))
        (fun a b => v.integrable_inner a b j)
        (fun a => v.integrable_norm_sq a j) (v.coord_bound j) u z)
  rw [hzu, huz]
  exact integral_symm _ u z
theorem oneBodyFormOfFixedBound_diag_re (v : FixedRelBoundPotential N q) (u : H1As N q) :
    (oneBodyFormOfFixedBound v u u).re = ∑ j : Fin N, ∫ X, v.pot (particlePos j X) * ‖u.val.toL2
      X‖^2 := by
  rw [oneBodyFormOfFixedBound_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (integral_diag (fun X => v.pot
    (particlePos j X)) u)
def oneBodyForm (v : FormBoundedPotential N q) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  oneBodyFormOfFixedBound (quarterBound v)
theorem oneBodyForm_apply (v : FormBoundedPotential N q) (u z : H1As N q) :
    oneBodyForm v u z = ∑ j : Fin N, ∫ X, (v.pot (particlePos j X) : ℂ) *
      ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ :=
  oneBodyFormOfFixedBound_apply (quarterBound v) u z
theorem oneBodyForm_symm (v : FormBoundedPotential N q) (u z : H1As N q) :
    oneBodyForm v z u = star (oneBodyForm v u z) :=
  oneBodyFormOfFixedBound_symm (quarterBound v) u z
theorem oneBodyForm_diag_re (v : FormBoundedPotential N q) (u : H1As N q) :
    (oneBodyForm v u u).re = ∑ j : Fin N, ∫ X, v.pot (particlePos j X) * ‖u.val.toL2 X‖^2 :=
  oneBodyFormOfFixedBound_diag_re (quarterBound v) u
theorem oneBodyForm_density_pairing (v : FormBoundedPotential (n+1) q) (u : H1As (n+1) q) :
    (oneBodyForm v u u).re = ∫ x, v.pot x * marginalDensityFun (H1As.toL2As u) x := by
  rw [oneBodyForm_diag_re]
  exact (oneBodyPotential_pairing_eq_density_integral (H1As.toL2As u) v.pot v.measurable
    (v.integrable_signed u)).2
section
open FormBoundedPotential
theorem FormBoundedPotential.abs_integrable {w : Config N → ℝ} {u : H1As N q}
    (hi : Integrable (mixedTerm w u u)) : Integrable (densityTerm (fun X => |w X|) u) := by
  apply hi.norm.congr
  exact .of_forall fun X => by simp [mixedTerm, densityTerm, inner_self_eq_norm_sq_to_K]
def FormBoundedPotential.ofMixed (p : Pos3 → ℝ) (hm : Measurable p)
    (hi : ∀ (u z : H1As N q) (j : Fin N), Integrable (mixedTerm (p ∘ particlePos j) u z))
    (hb : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q,
      (∑ j : Fin N, ∫ X, |p (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2) ≤
        η * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2) : FormBoundedPotential N q where
  pot := p
  measurable := hm
  integrable_inner := hi
  integrable_norm_sq := fun u j => abs_integrable (hi u u j)
  infinitesimal_bound := hb
def FormBoundedPotential.ofPotentialSpaceV (n q : ℕ) (h : PotentialSpaceV) :
    FormBoundedPotential (n+1) q :=
  ofMixed h h.val.stronglyMeasurable.measurable
    (fun u z j => integrable_potential_inner h u.val z.val j) fun η hη => by
      obtain ⟨C, hC, hb⟩ := potential_L32_Linfty_infinitesimal_form_bound n q h hη
      exact ⟨C, hC, fun u => hb u.val⟩
theorem FormBoundedPotential.ofPotentialSpaceV_pot (h : PotentialSpaceV) (x : Pos3) :
    (ofPotentialSpaceV n q h).pot x = h x := by rfl
/-- Pulling one-body potentials back along a particle coordinate preserves a.e. equality. -/
theorem FormBoundedPotential.particle_quasi (j : Fin N) :
    QuasiMeasurePreserving (particlePos j) volume volume := by
  cases N with
  | zero => exact j.elim0
  | succ n =>
    simpa [Function.comp_def, Config.equivSplit_fst] using Measure.quasiMeasurePreserving_fst.comp
      (Config.volume_preserving_equivSplit j).quasiMeasurePreserving
theorem FormBoundedPotential.bound_top_coord {d : Pos3 → ℝ}
    (hm : Measurable d) (hd : MemLp d ⊤ volume)
    (u : H1As N q) (j : Fin N) :
    Integrable (densityTerm (fun X => |d (particlePos j X)|) u) ∧
      (∫ X, |d (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤ lpNorm d ⊤ volume * ‖H1As.toL2As u‖^2 := by
  have hdom := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (value u))).mp
    (Lp.memLp (value u))).const_mul (lpNorm d ⊤ volume)
  have hle : ∀ᵐ X ∂volume, |d (particlePos j X)| * ‖value u X‖^2 ≤
      lpNorm d ⊤ volume * ‖value u X‖^2 :=
    ((particle_quasi j).ae (ae_le_lpNorm_exponent_top hd)).mono fun X hx =>
      mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hi : Integrable (densityTerm (fun X => |d (particlePos j X)|) u) :=
    hdom.mono' ((hm.comp (particlePos j).measurable).norm.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (value u)).norm.pow 2)) (by simpa [densityTerm, Real.norm_eq_abs]
        using hle)
  refine ⟨hi, (integral_mono_ae hi hdom hle).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  change (∫ X, ‖value u X‖^2) = ‖value u‖^2
  rw [← real_inner_self_eq_norm_sq (value u), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
def FormBoundedPotential.ofBounded (N q : ℕ) (d : Pos3 → ℝ)
    (hm : Measurable d) (hd : MemLp d ⊤ volume) :
    FormBoundedPotential N q :=
  ofMixed d hm (fun u z j => mixed_integrable (hm.comp (particlePos j).measurable)
    (fun y => (bound_top_coord hm hd y j).1) u z) fun η hη => by
      refine ⟨N * lpNorm d ⊤ volume, mul_nonneg (Nat.cast_nonneg _) lpNorm_nonneg, fun u => ?_⟩
      have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => (bound_top_coord hm hd u j).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        at h
      linarith [mul_nonneg hη.le (quad_grad_nonneg u)]
theorem FormBoundedPotential.ofBounded_pot (N q : ℕ) (d : Pos3 → ℝ) (hm hd) :
    (ofBounded N q d hm hd).pot = d := by rfl
theorem FormBoundedPotential.ofBounded_relBound_zero (N q : ℕ) (d : Pos3 → ℝ)
    (hm : Measurable d) (hd : MemLp d ⊤
  volume) :
    (ofBounded N q d hm hd).RelBound 0 (N * lpNorm d ⊤ volume) := by
  intro u
  simpa only [absMass, ofBounded_pot, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => (bound_top_coord hm hd u j).2)
def FormBoundedPotential.add (v w : FormBoundedPotential N q) : FormBoundedPotential N q := by
  let p := fun x => v.pot x + w.pot x
  have hi (u z : H1As N q) (j : Fin N) : Integrable (mixedTerm (p ∘ particlePos j) u z) := by
    apply ((v.integrable_inner u z j).add (w.integrable_inner u z j)).congr
    exact .of_forall fun X => by simp [p, mixedTerm, value, add_mul]
  refine ofMixed p (v.measurable.add w.measurable) hi fun η hη => ?_
  obtain ⟨A, hA, ha⟩ := v.infinitesimal_bound (η/2) (half_pos hη)
  obtain ⟨B, hB, hb⟩ := w.infinitesimal_bound (η/2) (half_pos hη)
  refine ⟨A+B, add_nonneg hA hB, fun u => ?_⟩
  have hj (j : Fin N) : (∫ X, |p (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤
      (∫ X, |v.pot (particlePos j X)| * ‖u.val.toL2 X‖^2) +
      ∫ X, |w.pot (particlePos j X)| * ‖u.val.toL2 X‖^2 := by
    rw [← integral_add (v.integrable_norm_sq u j) (w.integrable_norm_sq u j)]
    apply integral_mono (abs_integrable (hi u u j)) ((v.integrable_norm_sq u j).add
      (w.integrable_norm_sq u j))
    intro X
    simp only [densityTerm, Function.comp_apply, value, H1As.toL2_apply, Pi.add_apply, p, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (sq_nonneg _)
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
  rw [Finset.sum_add_distrib] at H
  linarith [ha u, hb u]
theorem FormBoundedPotential.add_pot (v w : FormBoundedPotential N q) (x : Pos3) :
    (v.add w).pot x = v.pot x + w.pot x := by rfl
def FormBoundedPotential.smul (c : ℝ) (v : FormBoundedPotential N q) : FormBoundedPotential N q :=
  ofMixed (fun x => c * v.pot x) (measurable_const.mul v.measurable)
    (fun u z j => by
      apply ((v.integrable_inner u z j).const_mul (c : ℂ)).congr
      exact .of_forall fun X => by simp [mixedTerm, value, mul_assoc]) fun η hη => by
      by_cases hc : c = 0
      · subst c
        exact ⟨0, le_rfl, fun u => by simp [mul_nonneg hη.le (quad_grad_nonneg u)]⟩
      have hp := abs_pos.mpr hc
      obtain ⟨C, hC, h⟩ := v.infinitesimal_bound (η / |c|) (div_pos hη hp)
      refine ⟨|c| * C, mul_nonneg hp.le hC, fun u => ?_⟩
      simp only [abs_mul, mul_assoc, integral_const_mul, ← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (h u) hp.le).trans_eq
      rw [mul_add, ← mul_assoc, show |c| * (η / |c|) = η by field_simp]
theorem FormBoundedPotential.smul_pot (c : ℝ) (v : FormBoundedPotential N q) (x : Pos3) :
    (v.smul c).pot x = c * v.pot x := by rfl
/-- The pointwise multi-center potential, with Lean's totalized inverse at the nuclei. -/
def nuclearPotential (Z : Fin M → ℝ) (R : Fin M → Pos3) (x : Pos3) : ℝ :=
  -(∑ a, Z a * ‖x - R a‖⁻¹)
theorem FormBoundedPotential.nuclear_mixed (Z : Fin M → ℝ) (R : Fin M → Pos3)
    (u z : H1As N q) (j : Fin N) :
    Integrable (mixedTerm (nuclearPotential Z R ∘ particlePos j) u z) := by
  have hi (a : Fin M) := (coulomb_single_inner_integrable u.val z.val j (R a)).const_mul (Z a : ℂ)
  apply (integrable_finsetSum Finset.univ (fun a _ => hi a)).neg.congr
  exact .of_forall fun X => by
    simp [mixedTerm, nuclearPotential, Finset.sum_mul, mul_assoc, Complex.real_smul, value]
theorem FormBoundedPotential.nuclear_abs_bound (Z : Fin M → ℝ) (R : Fin M → Pos3)
    (u : H1As N q) (j : Fin N) :
    (∫ X, |nuclearPotential Z R (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤
      ∑ a, |Z a| * ∫ X, ‖particlePos j X - R a‖⁻¹ * ‖u.val.toL2 X‖^2 := by
  have hi (a : Fin M) := (coulomb_single_integrable u.val j (R a)).const_mul |Z a|
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun a _ => hi a)]
  apply integral_mono (abs_integrable (nuclear_mixed Z R u u j))
    (integrable_finsetSum Finset.univ (fun a _ => hi a))
  intro X
  simp only [densityTerm, Function.comp_apply, value, H1As.toL2_apply, nuclearPotential, abs_neg]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [abs_mul, abs_inv, abs_norm] using
    Finset.abs_sum_le_sum_abs (fun a => Z a * ‖particlePos j X - R a‖⁻¹) Finset.univ
def FormBoundedPotential.nuclearCoulomb (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    FormBoundedPotential N q :=
  ofMixed (nuclearPotential Z R) (by unfold nuclearPotential; fun_prop) (nuclear_mixed Z R)
    fun η hη => ⟨N * (∑ a, |Z a|)^2 / η, by positivity, fun u =>
      (Finset.sum_le_sum (fun j _ => nuclear_abs_bound Z R u j)).trans
        (nuclear_attraction_eps_bound u.val Z R hη)⟩
theorem FormBoundedPotential.nuclearCoulomb_pot (Z : Fin M → ℝ) (R : Fin M → Pos3) (x : Pos3) :
    (nuclearCoulomb (N := N) (q := q) Z R).pot x = -(∑ a, Z a * ‖x-R a‖⁻¹) := by rfl
theorem FormBoundedPotential.nuclearCoulomb_relBound (Z : Fin M → ℝ)
    (R : Fin M → Pos3) {η : ℝ} (hη : 0 < η) :
    (nuclearCoulomb (N := N) (q := q) Z R).RelBound η (N * (∑ a, |Z a|)^2 / η) :=
  fun u => (Finset.sum_le_sum (fun j _ => nuclear_abs_bound Z R u j)).trans
    (nuclear_attraction_eps_bound u.val Z R hη)
theorem FormBoundedPotential.nuclearCoulomb_quarter_bound (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    (nuclearCoulomb (N := N) (q := q) Z R).RelBound (1/4) (4 * N * (∑ a, |Z a|)^2) :=
  fun u => (Finset.sum_le_sum (fun j _ => nuclear_abs_bound Z R u j)).trans
    (nuclear_attraction_quarter_bound u.val Z R)
end
/-- The sharp diagonal repulsion estimate also controls mixed matrix elements. -/
theorem repulsionForm_cauchy_schwarz (u z : H1As N q) :
    ‖repulsionForm N q u z‖ ^ 2 ≤ (repulsionForm N q u u).re * (repulsionForm N q z z).re := by
  let B := repulsionForm N q
  let core : PreInnerProductSpace.Core ℂ (H1As N q) := {
    inner := fun u z => B u z
    conj_inner_symm := fun u z => (repulsionForm_symm z u).symm
    re_inner_nonneg := repulsionForm_diag_re_nonneg
    add_left := fun u z t => by simp
    smul_left := fun u z r => by simp }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (H1As N q) _ _ _ core u z
  change ‖B u z‖ * ‖B z u‖ ≤ (B u u).re * (B z z).re at h
  simpa only [B, repulsionForm_symm u z, norm_star, sq] using h
theorem repulsionForm_norm_le (u z : H1As N q) :
    ‖repulsionForm N q u z‖ ≤ max (((N - 1 : ℕ) : ℝ) / 2) (Nat.choose N 2 : ℝ) * ‖u‖ * ‖z‖ := by
  let : SeminormedAddCommGroup (H1As N q) :=
    (H1AsSubmodule N q).normedAddCommGroup.toSeminormedAddCommGroup
  let : NormedSpace ℂ (H1As N q) := {
    norm_smul_le := fun c x => norm_smul_le c (x : SobolevH1 N q)
  }
  let K := max (((N - 1 : ℕ) : ℝ) / 2) (Nat.choose N 2 : ℝ)
  have hk : 0 ≤ K := le_trans (by positivity : (0:ℝ) ≤ (Nat.choose N 2 : ℝ)) (le_max_right _ _)
  have hd (x : H1As N q) : (repulsionForm N q x x).re ≤ K * ‖x‖^2 := by
    apply (repulsionForm_diag_re_le_sharp x).trans
    rw [h1As_norm_sq, add_comm (‖H1As.toL2As x‖^2), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (quad_grad_nonneg x))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hk (norm_nonneg _)) (norm_nonneg _))).mp
  apply (repulsionForm_cauchy_schwarz u z).trans
  apply (mul_le_mul (hd u) (hd z) (repulsionForm_diag_re_nonneg z) (mul_nonneg hk (sq_nonneg
    _))).trans_eq
  ring
theorem oneBodyFormOfFixedBound_abs_diag_re_le (v : FixedRelBoundPotential N q) (u : H1As N q) :
    |(oneBodyFormOfFixedBound v u u).re| ≤ ∑ j : Fin N, ∫ X, |v.pot (particlePos j X)| *
      ‖H1As.toL2 u X‖^2 := by
  rw [oneBodyFormOfFixedBound_diag_re]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  apply (abs_integral_le_integral_abs (μ := volume)
    (f := fun X => v.pot (particlePos j X) * ‖u.val.toL2 X‖^2)).trans_eq
  apply integral_congr_ae
  have habs (a r : ℝ) : |a * r^2| = |a| * r^2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact .of_forall fun X => habs (v.pot (particlePos j X)) ‖u.val.toL2 X‖
def manyBodyFormOfFixedBound (v : FixedRelBoundPotential N q) (lam : ℝ) :
    H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  kineticForm N q + oneBodyFormOfFixedBound v + (lam : ℂ) • repulsionForm N q
theorem manyBodyFormOfFixedBound_apply (v : FixedRelBoundPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyFormOfFixedBound v lam u z = kineticForm N q u z + oneBodyFormOfFixedBound v u z +
      (lam : ℂ) * repulsionForm N q u z := by
  rfl
theorem manyBodyFormOfFixedBound_symm (v : FixedRelBoundPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyFormOfFixedBound v lam z u = star (manyBodyFormOfFixedBound v lam u z) := by
  simp only [manyBodyFormOfFixedBound_apply, kineticForm_symm u z, oneBodyFormOfFixedBound_symm v
    u z,
    repulsionForm_symm u z]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
theorem manyBodyFormOfFixedBound_diag_re (v : FixedRelBoundPotential N q) (lam : ℝ) (u : H1As N q) :
    (manyBodyFormOfFixedBound v lam u u).re = (1/2 : ℝ) * u.val.gradNormSq +
      (oneBodyFormOfFixedBound v u u).re + lam * (repulsionForm N q u u).re := by
  simp [manyBodyFormOfFixedBound_apply, kineticForm_diag_re]
theorem fixed_lower_of_bound (v : FixedRelBoundPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q)
    (hb : |(oneBodyFormOfFixedBound v u u).re| ≤ η * u.val.gradNormSq + C * ‖H1As.toL2As u‖^2) :
    (1/2 - η) * u.val.gradNormSq - C * ‖H1As.toL2As u‖^2 ≤ (manyBodyFormOfFixedBound v lam u
      u).re := by
  rw [manyBodyFormOfFixedBound_diag_re]
  linarith [(abs_le.mp hb).1,
    mul_nonneg hlam (repulsionForm_diag_re_nonneg u)]
theorem manyBodyFormOfFixedBound_lower (v : FixedRelBoundPotential N q) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q) :
    (1/2 - v.a) * u.val.gradNormSq - v.C * ‖H1As.toL2As u‖^2 ≤ (manyBodyFormOfFixedBound v lam u
      u).re :=
  fixed_lower_of_bound v hlam u ((oneBodyFormOfFixedBound_abs_diag_re_le v u).trans (v.relBound u))
theorem fixed_upper_of_bound (v : FixedRelBoundPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q)
    (hb : |(oneBodyFormOfFixedBound v u u).re| ≤ η * u.val.gradNormSq + C * ‖H1As.toL2As u‖^2) :
    (manyBodyFormOfFixedBound v lam u u).re ≤
      (1/2 + η + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 := by
  rw [manyBodyFormOfFixedBound_diag_re]
  linarith [(abs_le.mp hb).2,
    mul_le_mul_of_nonneg_left (repulsionForm_diag_re_le_sharp u) hlam]
theorem manyBodyFormOfFixedBound_upper (v : FixedRelBoundPotential N q) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q) :
    (manyBodyFormOfFixedBound v lam u u).re ≤
      (1/2 + v.a + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (v.C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 :=
  fixed_upper_of_bound v hlam u ((oneBodyFormOfFixedBound_abs_diag_re_le v u).trans (v.relBound u))
theorem oneBodyForm_abs_diag_re_le (v : FormBoundedPotential N q) (u : H1As N q) :
    |(oneBodyForm v u u).re| ≤ v.absMass u :=
  oneBodyFormOfFixedBound_abs_diag_re_le (quarterBound v) u
def manyBodyForm (v : FormBoundedPotential N q) (lam : ℝ) :
    H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  kineticForm N q + oneBodyForm v + (lam : ℂ) • repulsionForm N q
abbrev manyBodyCoulombForm (v : FormBoundedPotential N q) (lam : ℝ) := manyBodyForm v lam
theorem manyBodyForm_apply (v : FormBoundedPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyForm v lam u z = kineticForm N q u z + oneBodyForm v u z + (lam : ℂ) * repulsionForm
      N q u z :=
  manyBodyFormOfFixedBound_apply (quarterBound v) lam u z
theorem manyBodyForm_symm (v : FormBoundedPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyForm v lam z u = star (manyBodyForm v lam u z) :=
  manyBodyFormOfFixedBound_symm (quarterBound v) lam u z
theorem manyBodyForm_diag_re (v : FormBoundedPotential N q) (lam : ℝ) (u : H1As N q) :
    (manyBodyForm v lam u u).re = (1/2 : ℝ) * u.val.gradNormSq +
      (oneBodyForm v u u).re + lam * (repulsionForm N q u u).re :=
  manyBodyFormOfFixedBound_diag_re (quarterBound v) lam u
end Chemlib.QuantumChemistry.Continuum
attribute [nolint docBlame]
  Chemlib.QuantumChemistry.Continuum.oneBodyFormOfFixedBound
  Chemlib.QuantumChemistry.Continuum.oneBodyForm
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.ofMixed
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.ofPotentialSpaceV
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.ofBounded
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.add
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.smul
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.nuclearCoulomb
  Chemlib.QuantumChemistry.Continuum.manyBodyFormOfFixedBound
  Chemlib.QuantumChemistry.Continuum.manyBodyForm
  Chemlib.QuantumChemistry.Continuum.manyBodyCoulombForm
