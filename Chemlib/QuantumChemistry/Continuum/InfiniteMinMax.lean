/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.ClosedSemiboundedForm
public import Chemlib.QuantumChemistry.Continuum.EssentialSpectrumWeyl
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Infinite-dimensional min-max quantities

## Physical Scope

This module records Rayleigh quotients and trial-subspace bounds for closed semibounded forms.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open Filter Set
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ClosedSemiboundedForm

/-- The lower bound furnished by the shifted coercivity inequality. -/
def lowerBound (q : ClosedSemiboundedForm V H) : ℝ := -q.gamma

/-- The Rayleigh quotient of a nonzero form-domain vector. -/
def formRayleigh (q : ClosedSemiboundedForm V H) (u : V) : ℝ :=
  (q.form u u).re / ‖q.emb u‖ ^ 2

/-- Rayleigh values obtained from vectors whose ambient image lies in a subspace. -/
def subspaceFormValues (q : ClosedSemiboundedForm V H) (W : Submodule ℂ H) : Set ℝ :=
  formRayleigh q '' {u : V | q.emb u ∈ W ∧ q.emb u ≠ 0}

/-- The bottom of the Rayleigh quotient. -/
def groundEnergy (q : ClosedSemiboundedForm V H) : ℝ :=
  sInf (formRayleigh q '' {u : V | q.emb u ≠ 0})

theorem formRayleigh_ge_lowerBound (q : ClosedSemiboundedForm V H) {u : V}
    (hu : q.emb u ≠ 0) : q.lowerBound ≤ formRayleigh q u := by
  have hnorm : 0 < ‖q.emb u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  have hco := q.coercive u
  have hnonneg : 0 ≤ q.cLow * ‖u‖ ^ 2 := mul_nonneg q.hcLow.le (sq_nonneg _)
  apply (le_div_iff₀ hnorm).mpr
  dsimp [lowerBound, formRayleigh]
  nlinarith

theorem bddBelow_subspaceFormValues (q : ClosedSemiboundedForm V H) (W : Submodule ℂ H) :
    BddBelow (subspaceFormValues q W) := by
  refine ⟨q.lowerBound, ?_⟩
  rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
  exact q.formRayleigh_ge_lowerBound hu

theorem formRayleigh_smul (q : ClosedSemiboundedForm V H) (c : ℂ) (u : V) (hc : c ≠ 0) :
    formRayleigh q (c • u) = formRayleigh q u := by
  by_cases hz : ‖q.emb u‖ = 0
  · simp [formRayleigh, norm_smul, hz]
  · unfold formRayleigh
    rw [q.form_smul_left, q.form_smul_right, map_smul, norm_smul]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im]
    rw [Complex.conj_re, Complex.conj_im]
    field_simp [hz, hc]
    have hcNorm : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hcNorm]
    ring
theorem groundEnergy_le_formRayleigh (q : ClosedSemiboundedForm V H) {u : V}
    (hu : q.emb u ≠ 0) : q.groundEnergy ≤ formRayleigh q u := by
  have hb : BddBelow (formRayleigh q '' {u : V | q.emb u ≠ 0}) := by
    refine ⟨q.lowerBound, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact q.formRayleigh_ge_lowerBound hv
  exact csInf_le hb ⟨u, hu, rfl⟩

theorem subspaceFormValues_mono (q : ClosedSemiboundedForm V H)
    {W₁ W₂ : Submodule ℂ H} (hW : W₁ ≤ W₂) :
    subspaceFormValues q W₁ ⊆ subspaceFormValues q W₂ := by
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, ⟨hW hu.1, hu.2⟩, rfl⟩

theorem subspace_inf_anti (q : ClosedSemiboundedForm V H)
    {W₁ W₂ : Submodule ℂ H} (hW : W₁ ≤ W₂)
    (hne : ∃ u : V, q.emb u ∈ W₁ ∧ q.emb u ≠ 0) :
    sInf (subspaceFormValues q W₂) ≤ sInf (subspaceFormValues q W₁) := by
  obtain ⟨u, huW, hu⟩ := hne
  apply le_csInf
  · exact ⟨formRayleigh q u, ⟨u, ⟨huW, hu⟩, rfl⟩⟩
  · intro x hx
    exact csInf_le (q.bddBelow_subspaceFormValues W₂) ((q.subspaceFormValues_mono hW) hx)

theorem groundEnergy_eq_sInf_top (q : ClosedSemiboundedForm V H) :
    q.groundEnergy = sInf (subspaceFormValues q (⊤ : Submodule ℂ H)) := by
  apply congrArg sInf
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, ⟨Set.mem_univ _, hu⟩, rfl⟩
  · rintro ⟨u, ⟨_, hu⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- The set of admissible finite-dimensional trial spaces at level `k`. -/
def admissibleSubspaces (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) : Set (Submodule ℂ H) :=
  {W | FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ k}

/-- The Courant--Fischer trial-space value. -/
def minMaxLevel (q : ClosedSemiboundedForm V H) (k : ℕ) : ℝ :=
  sSup ((fun W : Submodule ℂ H => sInf (subspaceFormValues q Wᗮ)) '' admissibleSubspaces H k)

theorem admissibleSubspaces_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (W : Submodule ℂ H) :
    W ∈ admissibleSubspaces H 0 ↔ W = ⊥ := by
  constructor
  · intro hW
    apply (Submodule.eq_bot_iff W).2
    intro x hx
    letI : FiniteDimensional ℂ W := hW.1
    have hdim : Module.finrank ℂ W = 0 := le_antisymm hW.2 (Nat.zero_le _)
    have hs : Subsingleton W := Module.finrank_zero_iff.mp hdim
    exact congrArg Subtype.val (hs.elim ⟨x, hx⟩ 0)
  · rintro rfl
    exact ⟨inferInstance, by simp⟩

theorem minMaxLevel_zero_eq_groundEnergy (q : ClosedSemiboundedForm V H) :
    minMaxLevel q 0 = q.groundEnergy := by
  rw [minMaxLevel]
  have hset : ((fun W : Submodule ℂ H => sInf (subspaceFormValues q Wᗮ)) ''
      admissibleSubspaces H 0) = {q.groundEnergy} := by
    ext x
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [(admissibleSubspaces_zero_iff W).1 hW]
      simpa [q.groundEnergy_eq_sInf_top]
    · intro hx
      have : x = q.groundEnergy := by simpa using hx
      subst x
      refine ⟨⊥, (admissibleSubspaces_zero_iff (⊥ : Submodule ℂ H)).mpr rfl, ?_⟩
      simpa [q.groundEnergy_eq_sInf_top]
  rw [hset, csSup_singleton]

theorem minMaxLevel_mono (q : ClosedSemiboundedForm V H) {k₁ k₂ : ℕ}
    (hkk : k₁ ≤ k₂)
    (hb₂ : BddAbove ((fun W : Submodule ℂ H => sInf (subspaceFormValues q Wᗮ)) ''
      admissibleSubspaces H k₂)) :
    minMaxLevel q k₁ ≤ minMaxLevel q k₂ := by
  apply csSup_le
  · refine ⟨sInf (subspaceFormValues q (⊥ : Submodule ℂ H)ᗮ), ?_⟩
    exact ⟨⊥, ⟨inferInstance, by simp [Nat.zero_le]⟩, rfl⟩
  · rintro _ ⟨W, hW, rfl⟩
    apply le_csSup hb₂
    refine ⟨W, ?_, rfl⟩
    exact ⟨hW.1, hW.2.trans hkk⟩

/-- The real threshold below which no essential spectral point can occur. -/
def essentialSpectrumThreshold (T : H →ₗ.[ℂ] H) : ℝ :=
  sInf {x : ℝ | (x : ℂ) ∈ essentialSpectrum T}

omit [CompleteSpace H] in
theorem not_mem_essentialSpectrum_of_lt_threshold (T : H →ₗ.[ℂ] H) {μ : ℝ}
    (hb : BddBelow {x : ℝ | (x : ℂ) ∈ essentialSpectrum T})
    (hμ : μ < essentialSpectrumThreshold T) :
    (μ : ℂ) ∉ essentialSpectrum T := by
  intro hmem
  have hle : essentialSpectrumThreshold T ≤ μ :=
    csInf_le hb (show μ ∈ {x : ℝ | (x : ℂ) ∈ essentialSpectrum T} from hmem)
  exact (not_le_of_gt hμ) hle

theorem discrete_eigenspace_finite_below_ess (q : ClosedSemiboundedForm V H) {μ : ℝ}
    (hb : BddBelow {x : ℝ | (x : ℂ) ∈ essentialSpectrum q.associatedOp})
    (hμ : μ < essentialSpectrumThreshold q.associatedOp) :
    ¬ ∃ e : ℕ → q.associatedOp.domain,
      IsOrthonormalEigenSeq q.associatedOp (μ : ℂ) e := by
  apply finite_dim_eigenspace_of_not_mem_essentialSpectrum
  exact not_mem_essentialSpectrum_of_lt_threshold _ hb hμ

end ClosedSemiboundedForm

end Chemlib.QuantumChemistry.Continuum
