/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevL6
public import Mathlib.Data.Nat.Choose.Cast
public import Chemlib.QuantumChemistry.Continuum.CoulombHardy3D
public import Chemlib.QuantumChemistry.Continuum.ClosedSemiboundedForm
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
abbrev Form (N q : ℕ) := H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ
noncomputable instance instH1AsDualAddCommGroup :
    AddCommGroup (H1As N q →L[ℂ] ℂ) := ContinuousLinearMap.addCommGroup
noncomputable instance instH1AsDualContinuousAdd :
    ContinuousAdd (H1As N q →L[ℂ] ℂ) := IsTopologicalAddGroup.toContinuousAdd
theorem h1As_norm_sq (u : H1As N q) :
    ‖u‖ ^ 2 = ‖H1As.toL2As u‖ ^ 2 + u.val.gradNormSq := u.val.norm_sq
theorem quad_grad_nonneg (u : H1As N q) : 0 ≤ u.val.gradNormSq :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
def kineticForm (N q : ℕ) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  letI : SeminormedAddCommGroup (H1As N q) :=
    (H1AsSubmodule N q).normedAddCommGroup.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (H1As N q) := {
    norm_smul_le := fun c x => norm_smul_le c (x : SobolevH1 N q)
  }
  (1 / 2 : ℂ) • ∑ k : Fin N × Fin 3,
    let D : H1As N q →L[ℂ] L2ManyBody N q :=
      (SobolevH1.weakDeriv k).comp (H1As.toSobolevH1 (q := q))
    let S : L2ManyBody N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
      (ContinuousLinearMap.toSesqForm (𝕜 := ℂ) (E := H1As N q)
        (E' := L2ManyBody N q)) D
    S.comp D
theorem kineticForm_apply (u v : H1As N q) :
    kineticForm N q u v = (1 / 2 : ℂ) * ∑ k : Fin N × Fin 3,
      ⟪SobolevH1.weakDeriv k u.val, SobolevH1.weakDeriv k v.val⟫_ℂ := by
  let term : Fin N × Fin 3 → Form N q := fun k =>
    let D : H1As N q →L[ℂ] L2ManyBody N q :=
      (SobolevH1.weakDeriv k).comp (H1As.toSobolevH1 (q := q))
    let S : L2ManyBody N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
      (ContinuousLinearMap.toSesqForm (𝕜 := ℂ) (E := H1As N q)
        (E' := L2ManyBody N q)) D
    S.comp D
  change (1 / 2 : ℂ) * ((∑ k, term k) u v) = _
  rw [_root_.sum_apply]
  change (1 / 2 : ℂ) *
      ((∑ k, term k u) v) = _
  rw [_root_.sum_apply]
  congr 1
theorem kineticForm_symm (u v : H1As N q) :
    kineticForm N q v u = star (kineticForm N q u v) := by
  simp [kineticForm_apply, star_sum, inner_conj_symm]
theorem kineticForm_diag_re (u : H1As N q) :
    (kineticForm N q u u).re = (1 / 2 : ℝ) * u.val.gradNormSq := by
  simp [kineticForm_apply, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.re_sum,
    ← Complex.ofReal_pow, SobolevH1.gradNormSq]
abbrev value (u : H1As N q) := H1As.toL2 u
abbrev densityTerm (w : Config N → ℝ) (u : H1As N q) (X : Config N) :=
  w X * ‖value u X‖ ^ 2
abbrev mixedTerm (w : Config N → ℝ) (u v : H1As N q) (X : Config N) :=
  (w X : ℂ) * ⟪value u X, value v X⟫_ℂ
theorem mixed_le (w : Config N → ℝ) (u v : H1As N q) (X : Config N) :
    ‖mixedTerm w u v X‖ ≤ densityTerm (fun x => |w x|) u X +
      densityTerm (fun x => |w x|) v X := by
  simp only [mixedTerm, densityTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_inner_le_norm ..).trans ?_
  nlinarith [sq_nonneg (‖value u X‖ - ‖value v X‖), sq_nonneg ‖value u X‖, sq_nonneg ‖value v X‖]
theorem mixed_integrable {w : Config N → ℝ} (hw : Measurable w)
    (hi : ∀ u : H1As N q, Integrable (densityTerm (fun x => |w x|) u)) (u v : H1As N q) :
    Integrable (mixedTerm w u v) := by
  apply ((hi u).add (hi v)).mono'
    ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (value u)).inner (Lp.aestronglyMeasurable (value v))))
  exact .of_forall (mixed_le w u v)
theorem integral_symm (w : Config N → ℝ) (u v : H1As N q) :
    (∫ X, mixedTerm w v u X) = star (∫ X, mixedTerm w u v X) := by
  rw [Complex.star_def, ← integral_conj]
  simp only [mixedTerm, map_mul, Complex.conj_ofReal, inner_conj_symm]
def weightedLinear (w : Config N → ℝ)
    (hi : ∀ u v : H1As N q, Integrable (mixedTerm w u v)) :
    H1As N q →ₗ⋆[ℂ] H1As N q →ₗ[ℂ] ℂ := by
  let F := fun u v : H1As N q => ∫ X, mixedTerm w u v X
  have hadd (u v z : H1As N q) : F u (v + z) = F u v + F u z := by
    change (∫ X, mixedTerm w u (v+z) X) = _
    rw [← integral_add (hi u v) (hi u z)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (value v) (value z)] with X hX
    simp only [mixedTerm, value, map_add, hX, Pi.add_apply, inner_add_right, mul_add]
  have hsmul (c : ℂ) (u v : H1As N q) : F u (c • v) = c * F u v := by
    change (∫ X, mixedTerm w u (c • v) X) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (value v)] with X hX
    simp only [mixedTerm, value, map_smul, hX, Pi.smul_apply, inner_smul_right]
    ring
  refine LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) F ?_ ?_ hadd hsmul
  · intro u v z
    calc F (u+v) z = star (F z (u+v)) := integral_symm ..
         _ = F u z + F v z := by rw [hadd, star_add, ← integral_symm w z u, ← integral_symm w z v]
  · intro c u v
    calc F (c • u) v = star (F v (c • u)) := integral_symm ..
         _ = (starRingEnd ℂ) c • F u v := by
           rw [hsmul, star_mul', ← integral_symm w v u]; rfl
def weightedForm (w : Config N → ℝ)
    (hi : ∀ u v : H1As N q, Integrable (mixedTerm w u v))
    (hd : ∀ u : H1As N q, Integrable (densityTerm (fun X => |w X|) u))
    {C : ℝ} (hb : ∀ u : H1As N q, (∫ X, densityTerm (fun X => |w X|) u X) ≤ C * ‖u‖^2) :
    Form N q := by
  letI : SeminormedAddCommGroup (H1As N q) :=
    (H1AsSubmodule N q).normedAddCommGroup.toSeminormedAddCommGroup
  letI : NormedSpace ℂ (H1As N q) := {
    norm_smul_le := fun c x => norm_smul_le c (x : SobolevH1 N q)
  }
  let B := weightedLinear w hi
  apply B.mkContinuous₂ (2 * C)
  intro u v
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  let a : ℂ := (‖u‖⁻¹ : ℝ)
  let b : ℂ := (‖v‖⁻¹ : ℝ)
  have hunit (y z : H1As N q) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) : ‖B y z‖ ≤ 2*C := by
    calc ‖B y z‖ ≤ ∫ X, ‖mixedTerm w y z X‖ := norm_integral_le_integral_norm _
         _ ≤ _ := integral_mono (hi y z).norm ((hd y).add (hd z)) (mixed_le w y z)
         _ = _ := integral_add (hd y) (hd z)
         _ ≤ 2*C := by simpa only [hy, hz, one_pow, mul_one, two_mul] using add_le_add (hb y) (hb z)
  have h := hunit (a • u) (b • v) (by simp [a, norm_smul, hu]) (by simp [b, norm_smul, hv])
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, norm_smul, RCLike.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, a, b] at h
  have hup := norm_pos_iff.mpr hu
  have hvp := norm_pos_iff.mpr hv
  field_simp [hup.ne', hvp.ne'] at h
  linarith
theorem weightedForm_apply (w : Config N → ℝ) (hi hd) {C : ℝ} (hb) (u v : H1As N q) :
    weightedForm w hi hd (C := C) hb u v = ∫ X, mixedTerm w u v X := by
  simp only [weightedForm, LinearMap.mkContinuous₂_apply]
  rfl
theorem integral_diag (w : Config N → ℝ) (u : H1As N q) :
    (∫ X, mixedTerm w u u X) = ((∫ X, densityTerm w u X : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun X => by
    simp [mixedTerm, densityTerm, inner_self_eq_norm_sq_to_K]
abbrev pairWeight (i j : Fin N) (X : Config N) := ‖particlePos i X - particlePos j X‖⁻¹
theorem particleGrad_le (u : H1As N q) (i : Fin N) :
    u.val.particleGradNormSq i ≤ u.val.gradNormSq := by
  rw [SobolevH1.gradNormSq_eq_sum_particleGradNormSq]
  apply Finset.single_le_sum (f := fun j => u.val.particleGradNormSq j) _ (Finset.mem_univ i)
  exact fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
def pairForm (i j : Fin N) : Form N q :=
  if h : i = j then 0 else
    weightedForm (pairWeight i j)
      (fun u v => by
        change Integrable (fun X => (↑(‖particlePos i X - particlePos j X‖⁻¹) : ℂ) * ⟪u.val.toL2
          X, v.val.toL2 X⟫_ℂ)
        simpa only [Complex.real_smul] using coulomb_pair_inner_integrable u.val v.val h)
      (fun u => by
        change Integrable (fun X => |‖particlePos i X - particlePos j X‖⁻¹| * ‖u.val.toL2 X‖^2)
        simpa only [abs_inv, abs_norm] using coulomb_pair_integrable u.val h)
      (C := 1) (fun u => by
        simp only [densityTerm, pairWeight, abs_inv, abs_norm, value, H1As.toL2_apply, one_mul]
        have hpair := coulomb_pair_eps_bound u.val h (ε := 1) zero_lt_one
        rw [h1As_norm_sq]
        change _ ≤ ‖SobolevH1.toL2 u.val‖ ^ 2 + _
        simp only [inv_one, one_mul] at hpair
        linarith [particleGrad_le u i, particleGrad_le u j])
theorem pairForm_apply (i j : Fin N) (u v : H1As N q) :
    pairForm i j u v = ∫ X, mixedTerm (pairWeight i j) u v X := by
  by_cases h : i = j
  · subst j
    simp [pairForm, mixedTerm, pairWeight]
  · simp only [pairForm, dite_eq_right h, weightedForm_apply]
def repulsionForm (N q : ℕ) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairForm i j
theorem repulsionForm_apply (u v : H1As N q) :
    repulsionForm N q u v = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, (↑(‖particlePos i X - particlePos j X‖⁻¹) : ℂ) *
        ⟪u.val.toL2 X, v.val.toL2 X⟫_ℂ := by
  simp [repulsionForm, pairForm_apply, mixedTerm, pairWeight, value]
theorem repulsionForm_symm (u v : H1As N q) :
    repulsionForm N q v u = star (repulsionForm N q u v) := by
  simp only [repulsionForm, sum_apply, pairForm_apply, star_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => integral_symm _ u v
theorem repulsionForm_diag_re (u : H1As N q) :
    (repulsionForm N q u u).re = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.val.toL2 X‖^2 := by
  simp only [repulsionForm, sum_apply, pairForm_apply, integral_diag, Complex.re_sum,
    Complex.ofReal_re, densityTerm, pairWeight, value, H1As.toL2_apply]
theorem repulsionForm_diag_re_nonneg (u : H1As N q) : 0 ≤ (repulsionForm N q u u).re := by
  rw [repulsionForm_diag_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by
    positivity
theorem repulsionForm_diag_re_le_sharp (u : H1As N q) :
    (repulsionForm N q u u).re ≤ (((N - 1 : ℕ) : ℝ) / 2) * u.val.gradNormSq +
      (Nat.choose N 2 : ℝ) * ‖H1As.toL2As u‖ ^ 2 := by
  rw [repulsionForm_diag_re]
  exact coulomb_repulsion_form_bound_sharp u.val
theorem repulsionForm_diag_re_le (u : H1As N q) :
    (repulsionForm N q u u).re ≤ ((N - 1 : ℕ) : ℝ) * u.val.gradNormSq +
      (Nat.choose N 2 : ℝ) * ‖H1As.toL2As u‖ ^ 2 := by
  rw [repulsionForm_diag_re]
  exact coulomb_repulsion_form_bound u.val
/-- Infinitesimally form-bounded real one-body potentials. -/
structure FormBoundedPotential (N q : ℕ) where
  pot : Pos3 → ℝ
  measurable : Measurable pot
  integrable_inner : ∀ (u v : H1As N q) (j : Fin N), Integrable
    (fun X => (pot (particlePos j X) : ℂ) * ⟪u.val.toL2 X, v.val.toL2 X⟫_ℂ) volume
  integrable_norm_sq : ∀ (u : H1As N q) (j : Fin N), Integrable
    (fun X => |pot (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2) volume
  infinitesimal_bound : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q,
    (∑ j : Fin N, ∫ X, |pot (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2) ≤
      η * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2
/-- A single relative bound below the kinetic coefficient suffices for closedness. -/
structure FixedRelBoundPotential (N q : ℕ) where
  pot : Pos3 → ℝ
  integrable_inner : ∀ (u v : H1As N q) (j : Fin N), Integrable
    (fun X => (pot (particlePos j X) : ℂ) * ⟪H1As.toL2 u X, H1As.toL2 v X⟫_ℂ) volume
  integrable_norm_sq : ∀ (u : H1As N q) (j : Fin N), Integrable
    (fun X => |pot (particlePos j X)| * ‖H1As.toL2 u X‖ ^ 2) volume
  a : ℝ
  ha_nonneg : 0 ≤ a
  ha_lt : a < 1 / 2
  C : ℝ
  hC_nonneg : 0 ≤ C
  relBound : ∀ u : H1As N q,
    (∑ j : Fin N, ∫ X, |pot (particlePos j X)| * ‖H1As.toL2 u X‖ ^ 2) ≤
      a * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2
def FormBoundedPotential.toFixedRelBound (v : FormBoundedPotential N q) {a : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < 1 / 2) : FixedRelBoundPotential N q where
  pot := v.pot
  integrable_inner := v.integrable_inner
  integrable_norm_sq := v.integrable_norm_sq
  a := a
  ha_nonneg := ha_pos.le
  ha_lt := ha_lt
  C := (v.infinitesimal_bound a ha_pos).choose
  hC_nonneg := (v.infinitesimal_bound a ha_pos).choose_spec.1
  relBound := (v.infinitesimal_bound a ha_pos).choose_spec.2
abbrev quarterBound (v : FormBoundedPotential N q) :=
  v.toFixedRelBound (a := 1/4) (by norm_num) (by norm_num)
section
open FormBoundedPotential
variable (v : FormBoundedPotential N q)
/-- The diagonal integral with absolute values controls the signed potential. -/
def FormBoundedPotential.absMass (u : H1As N q) : ℝ :=
  ∑ j : Fin N, ∫ X, |v.pot (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2
def FormBoundedPotential.RelBound (η C : ℝ) : Prop := ∀ u : H1As N q,
  v.absMass u ≤ η * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2
theorem FormBoundedPotential.integrable_signed (u : H1As N q) (j : Fin N) :
    Integrable (fun X => v.pot (particlePos j X) * ‖u.val.toL2 X‖ ^ 2) := by
  apply (v.integrable_norm_sq u j).mono'
    ((v.measurable.comp (particlePos j).measurable).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.val.toL2).norm.pow 2))
  exact .of_forall fun X => by simp [Real.norm_eq_abs]
end
namespace FixedRelBoundPotential
variable (v : FixedRelBoundPotential N q)
theorem coord_bound (j : Fin N) (u : H1As N q) :
    (∫ X, |v.pot (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤ max v.a v.C * ‖u‖^2 := by
  apply (Finset.single_le_sum (f := fun i : Fin N => ∫ X, |v.pot (particlePos i X)| * ‖u.val.toL2
    X‖^2)
    (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ j)).trans
  apply (v.relBound u).trans
  rw [h1As_norm_sq, mul_add, add_comm (max v.a v.C * ‖H1As.toL2As u‖^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (quad_grad_nonneg u))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
def coordForm (j : Fin N) : Form N q :=
  weightedForm (fun X => v.pot (particlePos j X)) (fun u z => v.integrable_inner u z j)
    (fun u => v.integrable_norm_sq u j) (v.coord_bound j)
end FixedRelBoundPotential
end Chemlib.QuantumChemistry.Continuum

attribute [nolint docBlame]
  Chemlib.QuantumChemistry.Continuum.Form
  Chemlib.QuantumChemistry.Continuum.kineticForm
  Chemlib.QuantumChemistry.Continuum.value
  Chemlib.QuantumChemistry.Continuum.densityTerm
  Chemlib.QuantumChemistry.Continuum.mixedTerm
  Chemlib.QuantumChemistry.Continuum.weightedLinear
  Chemlib.QuantumChemistry.Continuum.weightedForm
  Chemlib.QuantumChemistry.Continuum.pairWeight
  Chemlib.QuantumChemistry.Continuum.pairForm
  Chemlib.QuantumChemistry.Continuum.repulsionForm
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.pot
  Chemlib.QuantumChemistry.Continuum.FixedRelBoundPotential.pot
  Chemlib.QuantumChemistry.Continuum.FixedRelBoundPotential.a
  Chemlib.QuantumChemistry.Continuum.FixedRelBoundPotential.C
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.toFixedRelBound
  Chemlib.QuantumChemistry.Continuum.quarterBound
  Chemlib.QuantumChemistry.Continuum.FormBoundedPotential.RelBound
  Chemlib.QuantumChemistry.Continuum.FixedRelBoundPotential.coordForm
