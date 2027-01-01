/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Chemlib.QuantumChemistry.Continuum.AbstractTwoStateHK
public import Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian
public import Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevH1
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevL6
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! # Two-state Hohenberg–Kohn stability on the full continuum potential space
Continuum uniqueness up to an a.e. constant is UCP-conditional. The uniqueness
results take `HasUniqueContinuation` as an explicit hypothesis.
## Physical Scope
This module provides the pure mathematical interface for continuum quantum chemistry.
-/
public section
noncomputable section
namespace Chemlib.QuantumChemistry.Continuum
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
attribute [-instance] Submodule.innerProductSpace
attribute [-instance] Submodule.seminormedAddCommGroup
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (H1As N q →L[ℂ] L2As N q) (fun _ => H1As N q → L2As N q) := inferInstance
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (H1As N q →L[ℂ] L2ManyBody N q) (fun _ => H1As N q → L2ManyBody N q) := inferInstance
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (StrongDual ℂ (H1As N q)) (fun _ => H1As N q → ℂ) := inferInstance
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (H1As N q →L⋆[ℂ] StrongDual ℂ (H1As N q))
      (fun _ => H1As N q → StrongDual ℂ (H1As N q)) := inferInstance
private local instance (priority := 2000) {N q : ℕ} : Norm (L2As N q) := inferInstance
private local instance (priority := 2000) {N q : ℕ} : Norm (H1As N q) := inferInstance
variable {N n qSpin : ℕ}
@[expose, nolint docBlame] def IsGroundState (form : H1As N qSpin →L⋆[ℂ] H1As N qSpin →L[ℂ] ℂ)
    (Ψ : H1As N qSpin) (E : ℝ) : Prop := ‖H1As.toL2As Ψ‖ = 1 ∧
    (∀ Φ, E * ‖H1As.toL2As Φ‖ ^ 2 ≤ (form Φ Φ).re) ∧ (form Ψ Ψ).re = E
theorem IsGroundState.weak_eigenvalue_equation {v : FormBoundedPotential N qSpin} {lam E : ℝ}
    {Ψ : H1As N qSpin} (hg : IsGroundState (manyBodyForm v lam) Ψ E) (hlam : 0 ≤ lam)
    (Φ : H1As N qSpin) : manyBodyForm v lam Ψ Φ = (E : ℂ) * ⟪H1As.toL2As Ψ, H1As.toL2As Φ⟫_ℂ :=
  groundState_weak_eigenvalue_equation v lam hlam Ψ E hg.2.1 (by simp [hg.1, hg.2.2]) Φ
theorem IsGroundState.is_eigenstate {v : FormBoundedPotential N qSpin} {lam E : ℝ}
    {Ψ : H1As N qSpin} (hg : IsGroundState (manyBodyForm v lam) Ψ E) (hlam : 0 ≤ lam) :
    H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain ∧
    ∀ h : H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain,
      coulombHamiltonian v lam hlam ⟨H1As.toL2As Ψ, h⟩ = (E : ℂ) • H1As.toL2As Ψ :=
  groundState_is_eigenstate v lam hlam Ψ E hg.2.1 (by simp [hg.1, hg.2.2])
@[expose, nolint docBlame] def HasUniqueContinuation (Ψ : H1As N qSpin) : Prop :=
  ∃ σ : Fin N → Fin qSpin, ∀ᵐ X : Config N ∂volume, H1As.toL2 Ψ X σ ≠ 0
theorem HasUniqueContinuation_congr_ae {Ψ : H1As N qSpin} {f : Config N → SpinSpace N qSpin}
    (hf : ⇑(H1As.toL2 Ψ) =ᵐ[volume] f) :
    HasUniqueContinuation Ψ ↔ ∃ σ, ∀ᵐ X ∂volume, f X σ ≠ 0 := by
  apply exists_congr
  intro σ
  exact eventually_congr (hf.mono fun X hx => by rw [hx])
private theorem coord_quasi (j : Fin (n+1)) :
    QuasiMeasurePreserving (particlePos j) volume volume := by
  simpa only [Function.comp_def, Config.equivSplit_fst] using
    Measure.quasiMeasurePreserving_fst.comp
    (Config.volume_preserving_equivSplit j).quasiMeasurePreserving
private abbrev coordTerm (u z : H1As (n+1) qSpin) (h : PotentialSpaceV) (j : Fin (n+1)) (X :
  Config (n+1)) :=
  (h (particlePos j X) : ℂ) * ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ
private theorem pair_add (u z : H1As (n+1) qSpin) (h k : PotentialSpaceV) :
    oneBodyForm (.ofPotentialSpaceV n qSpin (h+k)) u z =
      oneBodyForm (.ofPotentialSpaceV n qSpin h) u z + oneBodyForm (.ofPotentialSpaceV n qSpin k)
        u z := by
  have hc (j : Fin (n+1)) : (∫ X, coordTerm u z (h+k) j X) =
      (∫ X, coordTerm u z h j X) + ∫ X, coordTerm u z k j X := by
    calc
      _ = ∫ X, coordTerm u z h j X + coordTerm u z k j X := by
        apply integral_congr_ae
        filter_upwards [(coord_quasi j).ae (AEEqFun.coeFn_add h.val k.val)] with X hx
        change (h + k : PotentialSpaceV) (particlePos j X) = h (particlePos j X) + k (particlePos
          j X) at hx
        simp only [coordTerm, hx, Complex.ofReal_add, add_mul]
      _ = _ := integral_add (integrable_potential_inner h u.val z.val j)
        (integrable_potential_inner k u.val z.val j)
  simp only [oneBodyForm_apply, FormBoundedPotential.ofPotentialSpaceV_pot]
  exact (Finset.sum_congr rfl fun j _ => hc j).trans Finset.sum_add_distrib
private theorem pair_smul (u z : H1As (n+1) qSpin) (r : ℝ) (h : PotentialSpaceV) :
    oneBodyForm (.ofPotentialSpaceV n qSpin (r • h)) u z =
      (r : ℂ) * oneBodyForm (.ofPotentialSpaceV n qSpin h) u z := by
  have hc (j : Fin (n+1)) : (∫ X, coordTerm u z (r • h) j X) = (r : ℂ) * ∫ X, coordTerm u z h j X
    := by
    calc
      _ = ∫ X, (r : ℂ) * coordTerm u z h j X := by
        apply integral_congr_ae
        filter_upwards [(coord_quasi j).ae (AEEqFun.coeFn_smul r h.val)] with X hx
        change (r • h : PotentialSpaceV) (particlePos j X) = r * h (particlePos j X) at hx
        simp only [coordTerm, hx, Complex.ofReal_mul, mul_assoc]
      _ = _ := integral_const_mul _ _
  simp only [oneBodyForm_apply, FormBoundedPotential.ofPotentialSpaceV_pot]
  exact (Finset.sum_congr rfl fun j _ => hc j).trans (Finset.mul_sum ..).symm
@[expose, nolint docBlame] def potentialDualPairing (n qSpin : ℕ) (Ψ : H1As (n+1) qSpin) :
    PotentialSpaceV →ₗ[ℝ] StrongDual ℂ (H1As (n+1) qSpin) where
  toFun h := oneBodyForm (.ofPotentialSpaceV n qSpin h) Ψ
  map_add' h k := by ext1 Φ; exact pair_add Ψ Φ h k
  map_smul' r h := by ext1 Φ; exact pair_smul Ψ Φ r h
theorem potentialDualPairing_apply (Ψ Φ : H1As (n+1) qSpin) (h : PotentialSpaceV) :
    potentialDualPairing n qSpin Ψ h Φ = ∑ j : Fin (n+1), ∫ X,
      (h (particlePos j X) : ℂ) * ⟪H1As.toL2 Ψ X, H1As.toL2 Φ X⟫_ℂ :=
  by
    change oneBodyForm (.ofPotentialSpaceV n qSpin h) Ψ Φ = _
    simpa only [H1As.toL2_apply, FormBoundedPotential.ofPotentialSpaceV_pot] using
      oneBodyForm_apply (.ofPotentialSpaceV n qSpin h) Ψ Φ
@[expose] def densityDiffFunctional (Ψ₁ Ψ₂ : H1As (n+1) qSpin) : PotentialSpaceV →ₗ[ℝ] ℝ where
  toFun h := (potentialDualPairing n qSpin Ψ₁ h Ψ₁).re - (potentialDualPairing n qSpin Ψ₂ h Ψ₂).re
  map_add' h k := by simp; ring
  map_smul' r h := by simp [Complex.real_smul, mul_sub]
theorem densityDiffFunctional_pairing (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h : PotentialSpaceV) :
    densityDiffFunctional Ψ₁ Ψ₂ h =
      (potentialDualPairing n qSpin Ψ₁ h Ψ₁).re - (potentialDualPairing n qSpin Ψ₂ h Ψ₂).re := by
        rfl
theorem densityDiffFunctional_integral (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h : PotentialSpaceV) :
    densityDiffFunctional Ψ₁ Ψ₂ h = ∫ x, h x *
      (marginalDensityFun (H1As.toL2As Ψ₁) x - marginalDensityFun (H1As.toL2As Ψ₂) x) := by
  let v := FormBoundedPotential.ofPotentialSpaceV n qSpin h
  have hi (Ψ : H1As (n+1) qSpin) :=
    (oneBodyPotential_pairing_eq_density_integral (H1As.toL2As Ψ) v.pot v.measurable
      (fun j => by
        simpa only [H1As.toL2As_val, H1As.toL2_apply] using v.integrable_signed Ψ j)).1
  change (oneBodyForm v Ψ₁ Ψ₁).re - (oneBodyForm v Ψ₂ Ψ₂).re = _
  simp only [oneBodyForm_density_pairing]
  refine (integral_sub (hi Ψ₁) (hi Ψ₂)).symm.trans ?_
  apply integral_congr_ae
  exact .of_forall fun x => by simp [v, FormBoundedPotential.ofPotentialSpaceV_pot, mul_sub]
@[expose] def continuumTwoStatePairing (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) :
    TwoStatePairing (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV :=
  ⟨H1As.toL2As, Ψ₁, Ψ₂, h₁, h₂, potentialDualPairing n qSpin Ψ₁, potentialDualPairing n qSpin Ψ₂⟩
@[expose] def X12SeminormContinuum (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ h₂) :=
  X12Seminorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂)
@[expose] def X12DualNormContinuum (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ h₂) :=
  X12DualNorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂)
@[expose] def HKBregmanDivergence (v₁ v₂ : PotentialSpaceV) (Ψ₁ Ψ₂ : H1As (n+1) qSpin) : ℝ :=
  ∫ x, (v₁ - v₂ : PotentialSpaceV) x *
    (marginalDensityFun (H1As.toL2As Ψ₂) x - marginalDensityFun (H1As.toL2As Ψ₁) x)
theorem HKBregmanDivergence_eq (v₁ v₂ : PotentialSpaceV) (Ψ₁ Ψ₂ : H1As (n+1) qSpin) :
    HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ = -densityDiffFunctional Ψ₁ Ψ₂ (v₁ - v₂) := by
  calc
    _ = densityDiffFunctional Ψ₂ Ψ₁ (v₁ - v₂) := (densityDiffFunctional_integral _ _ _).symm
    _ = _ := (neg_sub _ _).symm
def shiftForm {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (emb : V →L[ℂ] H)
    (form : V →L⋆[ℂ] StrongDual ℂ V) (E : ℝ) : V →L⋆[ℂ] StrongDual ℂ V :=
  form - (E : ℂ) • (innerSL ℂ (E := H)).bilinearComp emb emb
@[nolint docBlame] def continuumShiftedForm (v : FormBoundedPotential N qSpin) (lam E : ℝ) :
    H1As N qSpin →L⋆[ℂ] StrongDual ℂ (H1As N qSpin) :=
  shiftForm (V := H1As N qSpin) (H := L2As N qSpin) H1As.toL2As (manyBodyForm v lam) E
theorem continuumShiftedForm_apply (v : FormBoundedPotential N qSpin) (lam E : ℝ)
    (u z : H1As N qSpin) : continuumShiftedForm v lam E u z =
      manyBodyForm v lam u z - (E : ℂ) * ⟪H1As.toL2As u, H1As.toL2As z⟫_ℂ := by rfl
private theorem shifted_diag (v : FormBoundedPotential N qSpin) (lam E : ℝ)
    (u : H1As N qSpin) : (continuumShiftedForm v lam E u u).re =
      (manyBodyForm v lam u u).re - E * ‖H1As.toL2As u‖ ^ 2 := by
  simp [continuumShiftedForm_apply, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
    Complex.mul_re]
private theorem shifted_herm (v : FormBoundedPotential N qSpin) (lam E : ℝ)
    (u z : H1As N qSpin) : continuumShiftedForm v lam E z u =
      star (continuumShiftedForm v lam E u z) := by
  simp only [continuumShiftedForm_apply, manyBodyForm_symm v lam u z, Complex.star_def,
    map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm]
@[nolint docBlame] abbrev decompositionBound (n : ℕ) (b d : Pos3 → ℝ) (lam E : ℝ) :=
  Mk4E1 n (eLpNorm b (3/2) volume).toReal (eLpNorm d ⊤ volume).toReal lam E
private theorem bound_nonneg (b d : Pos3 → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (E : ℝ) :
    0 ≤ decompositionBound n b d lam E := by
  apply le_max_of_le_left
  positivity
private theorem weak_diff (v₁ v₂ : PotentialSpaceV) (lam : ℝ) (Ψ Φ : H1As (n+1) qSpin) :
    potentialDualPairing n qSpin Ψ (v₁ - v₂) Φ =
      manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam Ψ Φ -
      manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam Ψ Φ := by
  have he := congrArg (fun L : StrongDual ℂ (H1As (n+1) qSpin) => L Φ)
    ((potentialDualPairing n qSpin Ψ).map_sub v₁ v₂)
  refine he.trans ?_
  change oneBodyForm _ Ψ Φ - oneBodyForm _ Ψ Φ = _
  simp only [manyBodyForm_apply]
  abel
private theorem compare_right {w A B I : ℂ} (E₁ E₂ : ℝ) (hw : w = A - B) (hg : B = E₂ * I) :
    w - ((E₁-E₂ : ℝ) : ℂ) * I = A - E₁ * I := by rw [hw, hg, Complex.ofReal_sub]; ring
private theorem compare_left {w A B I : ℂ} (E₁ E₂ : ℝ) (hw : w = A - B) (hg : A = E₁ * I) :
    w - ((E₁-E₂ : ℝ) : ℂ) * I = -(B - E₂ * I) := by rw [hw, hg, Complex.ofReal_sub]; ring
section GroundPair
variable (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂)
include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam hg₁ hg₂ in
@[expose] def continuumTwoStateHKSystem :
    TwoStateHKSystem (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV where
  toTwoStatePairing := continuumTwoStatePairing Ψ₁ Ψ₂ hg₁.1 hg₂.1
  a₁ := continuumShiftedForm (.ofPotentialSpaceV n qSpin v₁) lam E₁
  a₂ := continuumShiftedForm (.ofPotentialSpaceV n qSpin v₂) lam E₂
  herm₁ := by exact shifted_herm (.ofPotentialSpaceV n qSpin v₁) lam E₁
  herm₂ := by exact shifted_herm (.ofPotentialSpaceV n qSpin v₂) lam E₂
  pos₁ x := by
    rw [shifted_diag (.ofPotentialSpaceV n qSpin v₁) lam E₁ x]
    exact sub_nonneg.mpr (hg₁.2.1 x)
  pos₂ x := by
    rw [shifted_diag (.ofPotentialSpaceV n qSpin v₂) lam E₂ x]
    exact sub_nonneg.mpr (hg₂.2.1 x)
  M₁ := decompositionBound n b₁ d₁ lam E₁
  M₂ := decompositionBound n b₂ d₂ lam E₂
  M₁_nonneg := by exact bound_nonneg _ _ hlam _
  M₂_nonneg := by exact bound_nonneg _ _ hlam _
  upper₁ x := by
    exact (shifted_diag (.ofPotentialSpaceV n qSpin v₁) lam E₁ x).le.trans
      (manyBodyForm_shifted_le_Mk_4E1 v₁ hb₁ hd₁ hv₁ hlam E₁ x)
  upper₂ x := by
    exact (shifted_diag (.ofPotentialSpaceV n qSpin v₂) lam E₂ x).le.trans
      (manyBodyForm_shifted_le_Mk_4E1 v₂ hb₂ hd₂ hv₂ hlam E₂ x)
  ground₁ := by change (continuumShiftedForm _ _ _ Ψ₁ Ψ₁).re = 0; simp [shifted_diag, hg₁.1,
    hg₁.2.2]
  ground₂ := by change (continuumShiftedForm _ _ _ Ψ₂ Ψ₂).re = 0; simp [shifted_diag, hg₂.1,
    hg₂.2.2]
  Δρ := densityDiffFunctional Ψ₁ Ψ₂
  re_cross_symm h := by
    change (oneBodyForm (.ofPotentialSpaceV n qSpin h) Ψ₁ Ψ₂).re = (oneBodyForm _ Ψ₂ Ψ₁).re
    simpa only [Complex.star_def, Complex.conj_re] using
      congrArg Complex.re (oneBodyForm_symm (.ofPotentialSpaceV n qSpin h) Ψ₂ Ψ₁)
  density_diff_eq _ := by rfl
  w := v₁ - v₂
  e := E₁ - E₂
  weak₂ Φ := by
    exact compare_right E₁ E₂ (weak_diff v₁ v₂ lam Ψ₂ Φ) (hg₂.weak_eigenvalue_equation hlam Φ)
  weak₁ Φ := by
    exact compare_left E₁ E₂ (weak_diff v₁ v₂ lam Ψ₁ Φ) (hg₁.weak_eigenvalue_equation hlam Φ)
local notation "S₁₂" => continuumTwoStateHKSystem v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
local notation "M₁₂" => max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam hg₁ hg₂
theorem continuum_bregman_identity :
    HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ =
      (continuumShiftedForm (.ofPotentialSpaceV n qSpin v₁) lam E₁ Ψ₂ Ψ₂).re +
      (continuumShiftedForm (.ofPotentialSpaceV n qSpin v₂) lam E₂ Ψ₁ Ψ₁).re ∧
    0 ≤ HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ := by
  have he := HKBregmanDivergence_eq v₁ v₂ Ψ₁ Ψ₂
  let S : TwoStateHKSystem (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV :=
    continuumTwoStateHKSystem v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
  have hid := bregman_identity S
  have hnon := bregman_nonneg S
  exact ⟨he.trans hid.symm, hnon.trans_eq he.symm⟩
theorem continuum_polarization_identity (h : PotentialSpaceV) (c : ℝ) :
    (∫ x, h x * (marginalDensityFun (H1As.toL2As Ψ₁) x - marginalDensityFun (H1As.toL2As Ψ₂) x)) =
    ((potentialDualPairing n qSpin Ψ₁ h - (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As
      (n+1) qSpin) H1As.toL2As Ψ₁ +
      (potentialDualPairing n qSpin Ψ₂ h - (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H :=
        L2As (n+1) qSpin) H1As.toL2As Ψ₂)) (Ψ₁ - Ψ₂)).re := by
  let S : TwoStateHKSystem (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV :=
    continuumTwoStateHKSystem v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
  exact (densityDiffFunctional_integral Ψ₁ Ψ₂ h).symm.trans (polarization_identity S h c)
theorem theorem_4E1_stability_impl :
    let p := X12SeminormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12DualNormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1 (densityDiffFunctional Ψ₁ Ψ₂)
    let M := M₁₂
    p (v₁ - v₂) ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧
    p (v₁ - v₂) ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
    ∀ h : PotentialSpaceV, |∫ x, h x * (marginalDensityFun (H1As.toL2As Ψ₁) x -
      marginalDensityFun (H1As.toL2As Ψ₂) x)| ≤ √2 * p h * ‖Ψ₁ - Ψ₂‖ := by
  let S : TwoStateHKSystem (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV :=
    continuumTwoStateHKSystem v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
  have hs := stability_sq_le_bregman S
  have hl := stability_le_dual_norm S
  have hd := density_dual_norm_le S
  refine ⟨hs.trans_eq (congrArg (M₁₂ * ·)
      (HKBregmanDivergence_eq v₁ v₂ Ψ₁ Ψ₂).symm), hl, hd, ?_⟩
  intro h
  exact (congrArg abs (densityDiffFunctional_integral Ψ₁ Ψ₂ h)).symm.le.trans
    (density_pairing_bound S h)
end GroundPair
end Chemlib.QuantumChemistry.Continuum
attribute [nolint docBlame]
  Chemlib.QuantumChemistry.Continuum.continuumTwoStatePairing
  Chemlib.QuantumChemistry.Continuum.X12SeminormContinuum
  Chemlib.QuantumChemistry.Continuum.X12DualNormContinuum
  Chemlib.QuantumChemistry.Continuum.densityDiffFunctional
  Chemlib.QuantumChemistry.Continuum.HKBregmanDivergence
  Chemlib.QuantumChemistry.Continuum.shiftForm
  Chemlib.QuantumChemistry.Continuum.continuumTwoStateHKSystem
