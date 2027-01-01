/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Continuum.HohenbergKohnPairing
/-! # Two-state Hohenberg–Kohn continuum helper lemmas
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
private theorem coord_quasi (j : Fin (n+1)) :
    QuasiMeasurePreserving (particlePos j) volume volume := by
  simpa only [Function.comp_def, Config.equivSplit_fst] using
    Measure.quasiMeasurePreserving_fst.comp
    (Config.volume_preserving_equivSplit j).quasiMeasurePreserving
theorem ae_eq_const_of_sum_ae_eq_const (h : Pos3 → ℝ) (c : ℝ)
    (hs : ∀ᵐ X : Config (n+1) ∂volume, ∑ j, h (particlePos j X) = c) :
    h =ᵐ[volume] fun _ => c / ((n+1 : ℕ) : ℝ) := by
  let e := Config.equivSplit (n := n) 0
  have he := (Config.volume_preserving_equivSplit (n := n) 0).symm.quasiMeasurePreserving.ae hs
  have split : ∀ᵐ z : Pos3 × Config n ∂volume.prod volume,
      h z.1 + ∑ j, h (particlePos j z.2) = c := by
    filter_upwards [he] with z hz
    change ∑ j, h (particlePos j (e.symm z)) = c at hz
    rw [Fin.sum_univ_succ] at hz
    have hfst : particlePos 0 (e.symm z) = z.1 := by
      rw [← Config.equivSplit_fst]; exact congrArg Prod.fst (e.apply_symm_apply z)
    have hsnd (j : Fin n) : particlePos j.succ (e.symm z) = particlePos j z.2 := by
      ext b
      have hx := congrArg (fun p : Pos3 × Config n => p.2 (j,b)) (e.apply_symm_apply z)
      simpa only [e, Config.equivSplit_snd_apply, Fin.succAbove_zero, particlePos_apply] using hx
    simpa only [hfst, hsnd] using hz
  obtain ⟨Y, hY⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae split)).exists
  let a := c - ∑ j, h (particlePos j Y)
  have ha : h =ᵐ[volume] fun _ => a := hY.mono fun x hx => eq_sub_of_add_eq hx
  have hc : ((n+1 : ℕ) : ℝ) * a = c := by
    obtain ⟨X, hX, hj⟩ := (hs.and (eventually_all.mpr
      (fun j : Fin (n+1) => (coord_quasi j).ae ha))).exists
    simpa only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hX
  have hc' : a = c / ((n+1 : ℕ) : ℝ) := (eq_div_iff (by positivity)).2 (by simpa only [mul_comm a]
    using hc)
  exact ha.trans (.of_forall fun _ => hc')
private abbrev residual (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (X : Config (n+1)) : SpinSpace (n+1) qSpin :=
  (((∑ j, h (particlePos j X)) - c : ℝ) : ℂ) • H1As.toL2 u X
private theorem residual_integral (h : PotentialSpaceV) (c : ℝ) (u z : H1As (n+1) qSpin) :
    (∫ X, ⟪residual h c u X, H1As.toL2 z X⟫_ℂ) =
      potentialDualPairing n qSpin u h z - (c : ℂ) * dualOfState (V := H1As (n+1) qSpin) (H :=
        L2As (n+1) qSpin) H1As.toL2As u z := by
  let B := fun X => ⟪H1As.toL2 u X, H1As.toL2 z X⟫_ℂ
  let T := fun (j : Fin (n+1)) (X : Config (n+1)) => (h (particlePos j X) : ℂ) * B X
  have hi (j) : Integrable (T j) := by
    simpa only [T, B, H1As.toL2_apply] using integrable_potential_inner h u.val z.val j
  have hp : dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As u z = ∫ X, B X
    := by
    rw [dualOfState_apply]
    change ⟪(H1As.toL2As u).val, (H1As.toL2As z).val⟫_ℂ = _
    rw [H1As.toL2As_val, H1As.toL2As_val, L2.inner_def]
  have hB : Integrable B := L2.integrable_inner (𝕜 := ℂ) (H1As.toL2 u) (H1As.toL2 z)
  calc
    _ = ∫ X, (∑ j, T j X) - (c : ℂ) * B X := by
      apply integral_congr_ae
      exact .of_forall fun X => by simp [residual, inner_smul_left, sub_mul, Finset.sum_mul, T, B]
    _ = (∑ j, ∫ X, T j X) - (c : ℂ) * ∫ X, B X := by
      rw [integral_sub (integrable_finsetSum _ (fun j _ => hi j)) (hB.const_mul _),
        integral_finsetSum _ (fun j _ => hi j), integral_const_mul]
    _ = _ := congrArg₂ (· - ·) (potentialDualPairing_apply u z h).symm (congrArg ((c : ℂ) * ·)
      hp.symm)
theorem pairing_const (u : H1As (n+1) qSpin) (a : ℝ) :
    potentialDualPairing n qSpin u (PotentialSpaceV.const a) =
      ((((n+1 : ℕ) : ℝ) * a : ℝ) : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1)
        qSpin) H1As.toL2As u := by
  let c := ((n+1 : ℕ) : ℝ) * a
  have hz : residual (PotentialSpaceV.const a) c u =ᵐ[volume] 0 := by
    filter_upwards [eventually_all.mpr fun j : Fin (n+1) => (coord_quasi j).ae
      (PotentialSpaceV.const_ae a)] with X hx
    change ∀ j, (PotentialSpaceV.const a) (particlePos j X) = a at hx
    simp [residual, hx, c]
  ext1 z
  apply sub_eq_zero.mp
  refine (residual_integral (PotentialSpaceV.const a) c u z).symm.trans ?_
  exact integral_eq_zero_of_ae (hz.mono fun X hx => by
    change residual (PotentialSpaceV.const a) c u X = 0 at hx
    simp [hx])
private theorem residual_antisymmetric (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (π : Equiv.Perm (Fin (n+1))) :
    permFn π (residual h c u) =ᵐ[volume] ((Equiv.Perm.sign π : ℤ) : ℂ) • residual h c u := by
  let s : ℂ := (Equiv.Perm.sign π : ℤ)
  have hp := (mem_L2AsSubmodule_iff _).mp (H1As.toL2As u).property π
  rw [H1As.toL2As_val] at hp
  have ha := (permL2_ae π (H1As.toL2 u)).symm
  rw [hp] at ha
  filter_upwards [ha.trans (Lp.coeFn_smul s (H1As.toL2 u))] with X hx
  have hpos (j : Fin (n+1)) : particlePos j (permConfig π⁻¹ X) = particlePos (π j) X := by
    ext b
    simp only [particlePos_apply, permConfig_apply, inv_inv]
  have hsum := Equiv.sum_comp π (fun j => h (particlePos j X))
  change permSpin π (H1As.toL2 u (permConfig π⁻¹ X)) = s • H1As.toL2 u X at hx
  change permSpin π (((((∑ j, h (particlePos j (permConfig π⁻¹ X))) - c : ℝ) : ℂ)) •
    H1As.toL2 u (permConfig π⁻¹ X)) = s • residual h c u X
  rw [map_smul, hx]
  simp only [residual, hpos, hsum, smul_comm s]
private theorem integrable_test_inner {F φ : Config N → SpinSpace N qSpin}
    (hF : LocallyIntegrable F volume) (hf : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun X => ⟪F X, φ X⟫_ℂ) := by
  have hn : LocallyIntegrable (fun X => ‖F X‖) volume :=
    hF.mono hF.aestronglyMeasurable.norm (.of_forall fun X => (norm_norm (F X)).le)
  have hm := hn.integrable_smul_left_of_hasCompactSupport hf.norm (hs.comp_left (norm_zero (E :=
    SpinSpace N qSpin)))
  apply hm.mono' (hF.aestronglyMeasurable.inner hf.aestronglyMeasurable)
  exact .of_forall fun X => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
private theorem integral_antisymFn {F φ : Config N → SpinSpace N qSpin}
    (hF : LocallyIntegrable F volume)
    (ha : ∀ π, permFn π F =ᵐ[volume] ((Equiv.Perm.sign π : ℤ) : ℂ) • F)
    (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ X, ⟪F X, antisymFn φ X⟫_ℂ) = ∫ X, ⟪F X, φ X⟫_ℂ := by
  classical
  let s (π : Equiv.Perm (Fin N)) : ℂ := (Equiv.Perm.sign π : ℤ)
  let term (π : Equiv.Perm (Fin N)) (X : Config N) := s π * ⟪F X, permFn π φ X⟫_ℂ
  have hi (π) : Integrable (term π) := (integrable_test_inner hF
    (permFn_smoothCompact π hf hs).1.continuous (permFn_smoothCompact π hf hs).2).const_mul _
  have he (π) : (∫ X, term π X) = ∫ X, ⟪F X, φ X⟫_ℂ := by
    let e := permConfig π⁻¹
    rw [← (volume_preserving_permConfig π⁻¹).integral_comp e.toHomeomorph.measurableEmbedding
      (fun X => ⟪F X, φ X⟫_ℂ)]
    apply integral_congr_ae
    filter_upwards [ha π] with X hx
    change permSpin π (F (e X)) = s π • F X at hx
    change s π * ⟪F X, permSpin π (φ (e X))⟫_ℂ = ⟪F (e X), φ (e X)⟫_ℂ
    rw [← (permSpin π).inner_map_map (F (e X)) (φ (e X)), hx, inner_smul_left]
    simp [s]
  calc
    _ = ∫ X, (N.factorial : ℂ)⁻¹ * ∑ π, term π X := by
      apply integral_congr_ae
      exact .of_forall fun X => by simp [antisymFn, inner_smul_right, inner_sum, s, term]
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
      simp [he, Fintype.card_perm, nsmul_eq_mul, Nat.factorial_ne_zero]
private theorem residual_zero_of_dual_eq (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (he : potentialDualPairing n qSpin u h = (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H :=
      L2As (n+1) qSpin) H1As.toL2As u) :
    residual h c u =ᵐ[volume] 0 := by
  let F := residual h c u
  have hF : LocallyIntegrable F volume := by
    change LocallyIntegrable (fun X => residual h c u X) volume
    simp only [residual, H1As.toL2_apply]
    exact potential_mul_H1_mem_L1loc h c u.val
  have test (φ : Config (n+1) → SpinSpace (n+1) qSpin) (hf : ContDiff ℝ ∞ φ)
      (hs : HasCompactSupport φ) : (∫ X, ⟪F X, φ X⟫_ℂ) = 0 := by
    let z := SobolevH1.ofSmoothCompact φ hf hs
    let Φ : H1As (n+1) qSpin := ⟨antisymProjH1 z, z, rfl⟩
    have hΦ : ⇑(H1As.toL2 Φ) =ᵐ[volume] antisymFn φ := by
      rw [H1As.toL2_apply]
      change ⇑(SobolevH1.toL2 (antisymProjH1 z)) =ᵐ[volume] _
      rw [← ofSmoothCompact_antisymFn φ hf hs]
      exact SobolevH1.ofSmoothCompact_toL2_ae _ _ _
    rw [← integral_antisymFn hF (residual_antisymmetric h c u) hf hs,
      ← integral_congr_ae (hΦ.mono fun X hx => congrArg (fun a => ⟪F X, a⟫_ℂ) hx),
      residual_integral, he, smul_apply, smul_eq_mul, sub_self]
  have hc (σ : Fin (n+1) → Fin qSpin) : ∀ᵐ X ∂volume, conj (F X σ) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply hF.mono
      · exact Complex.continuous_conj.comp_aestronglyMeasurable
          ((EuclideanSpace.proj σ).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      · exact .of_forall fun X => by simpa using PiLp.norm_apply_le (F X) σ
    · intro g hg hs
      let v : SpinSpace (n+1) qSpin := EuclideanSpace.single σ 1
      have hg' : ContDiff ℝ ∞ (fun X => (g X : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
      have H := test (fun X => (g X : ℂ) • v) (hg'.smul contDiff_const)
        (hs.comp_left (g := fun r : ℝ => (r : ℂ) • v) (by simp))
      refine Eq.trans (integral_congr_ae (.of_forall fun X => ?_)) H
      simp only [v, inner_smul_right, EuclideanSpace.inner_single_right, one_mul, Complex.real_smul]
  filter_upwards [eventually_all.mpr hc] with X hx
  apply (WithLp.ext_iff 2).2
  funext σ
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (hx σ)
theorem const_of_dual_eq (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (hu : HasUniqueContinuation u)
    (he : potentialDualPairing n qSpin u h = (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H :=
      L2As (n+1) qSpin) H1As.toL2As u) :
    h = PotentialSpaceV.const (c / ((n+1 : ℕ) : ℝ)) := by
  obtain ⟨σ, hσ⟩ := hu
  apply Subtype.ext
  apply AEEqFun.ext
  apply EventuallyEq.trans _ (PotentialSpaceV.const_ae _).symm
  apply ae_eq_const_of_sum_ae_eq_const (n := n)
  filter_upwards [residual_zero_of_dual_eq h c u he, hσ] with X hX hn
  have hx := congrArg (fun a : SpinSpace (n+1) qSpin => a σ) hX
  change (((∑ j, h (particlePos j X)) - c : ℝ) : ℂ) * H1As.toL2 u X σ = 0 at hx
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hn))
theorem smul_const_one (a : ℝ) : a • PotentialSpaceV.const 1 = PotentialSpaceV.const a := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul a (PotentialSpaceV.const 1).val,
    PotentialSpaceV.const_ae 1, PotentialSpaceV.const_ae a] with x hx h₁ h₂
  change (a • PotentialSpaceV.const 1 : PotentialSpaceV) x = a * (PotentialSpaceV.const 1) x at hx
  change (a • PotentialSpaceV.const 1 : PotentialSpaceV) x = (PotentialSpaceV.const a) x
  simp only [hx, h₁, h₂, mul_one]
theorem mem_const_line (h : PotentialSpaceV) :
    h ∈ ℝ ∙ PotentialSpaceV.const 1 ↔ ∃ a, h = PotentialSpaceV.const a := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun a => by rw [smul_const_one, eq_comm]
theorem density_const (Ψ : H1As (n+1) qSpin) (hΨ : ‖H1As.toL2As Ψ‖ = 1) (a : ℝ) :
    (potentialDualPairing n qSpin Ψ (PotentialSpaceV.const a) Ψ).re = ((n+1 : ℕ) : ℝ) * a := by
  have he := congrArg (fun L : StrongDual ℂ (H1As (n+1) qSpin) => (L Ψ).re) (pairing_const Ψ a)
  simp only [smul_apply, smul_eq_mul, dualOfState_apply, inner_self_eq_norm_sq_to_K, hΨ] at he
  refine he.trans ?_
  change (((((n+1 : ℕ) : ℝ) * a : ℝ) : ℂ) * ((1 : ℝ) : ℂ)^2).re = _
  norm_num
theorem seminorm_eq_of_quotient_eq_impl
    {V H Pot : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot]
    (Q : TwoStatePairing V H Pot) [CompleteSpace V] (S : Submodule ℝ Pot)
    (hzero : ∀ s ∈ S, X12Seminorm Q s = 0)
    {x y : Pot} (he : (Submodule.Quotient.mk x : Pot ⧸ S) = Submodule.Quotient.mk y) :
    X12Seminorm Q x = X12Seminorm Q y := by
  have vanishes (u v : Pot) (hh : (Submodule.Quotient.mk u : Pot ⧸ S) = Submodule.Quotient.mk v) :
      X12Seminorm Q (u - v) = 0 := hzero (u - v) ((Submodule.Quotient.eq S).mp hh)
  have bound (u v : Pot) (hz : X12Seminorm Q (u - v) = 0) : X12Seminorm Q u ≤ X12Seminorm Q v := by
    simpa only [sub_add_cancel, hz, zero_add] using X12Seminorm_add_le Q (u - v) v
  exact le_antisymm (bound x y (vanishes x y he)) (bound y x (vanishes y x he.symm))
theorem seminorm_eq_of_mk_eq_impl {n qSpin : ℕ}
    (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1)
    {x y : PotentialSpaceV}
    (he : (Submodule.Quotient.mk x : PotentialSpaceV ⧸ (ℝ ∙ PotentialSpaceV.const 1)) =
      Submodule.Quotient.mk y) :
    X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂ x = X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂ y := by
  apply seminorm_eq_of_quotient_eq_impl (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂)
    (ℝ ∙ PotentialSpaceV.const 1)
  · intro s hs
    obtain ⟨a, rfl⟩ := (mem_const_line s).mp hs
    let Q := continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂
    have hc : X12Seminorm Q (PotentialSpaceV.const a) = 0 := by
      rw [X12Seminorm_eq_zero_iff]
      exact ⟨((n+1 : ℕ) : ℝ) * a, pairing_const Ψ₁ a, pairing_const Ψ₂ a⟩
    exact hc
  · exact he
end Chemlib.QuantumChemistry.Continuum
