/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.Uncertainty

public import Chemlib.QuantumChemistry.Operators.KatoRellich
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orthogonal symmetries of molecular wavefunctions

Pullback by the inverse matrix gives a left action on complex square-integrable states.
Preservation of the Hamiltonian domain and commutation are separate hypotheses.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.MolecularSymmetryAction
section

open MeasureTheory Operators
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open scoped InnerProductSpace

/-- Complex wavefunctions on Euclidean configuration space modulo almost-everywhere equality. -/
abbrev Wavefunction (d : ℕ) :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

variable {d : ℕ} (g h : Matrix.orthogonalGroup (Fin d) ℝ)

/-- The Jacobian has absolute determinant one for rotations and reflections alike. -/
theorem abs_det_ortho : |LinearMap.det g.val.toEuclideanLin| = 1 := by
  rw [Matrix.toEuclideanLin, LinearMap.det_toLpLin, ← Real.norm_eq_abs]
  exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary g.property)

/-- The orthogonal coordinate change preserves Euclidean volume. -/
theorem ortho_measurePreserving : MeasurePreserving g.val.toEuclideanLin volume volume := by
  have hm := g.val.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hd := abs_det_ortho g
  have hn := abs_pos.mp (hd.symm ▸ zero_lt_one : 0 < |LinearMap.det g.val.toEuclideanLin|)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.addHaar_preimage_linearMap volume hn, abs_inv,
    hd, inv_one, ENNReal.ofReal_one, one_mul]

/-- Pullback by the inverse orthogonal transformation as a complex linear isometry. -/
def orthoIsometry : Wavefunction d →ₗᵢ[ℂ] Wavefunction d :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (ortho_measurePreserving g⁻¹)

/-- The unitary action on wavefunctions, in continuous linear map form. -/
def orthoPullback : Wavefunction d →L[ℂ] Wavefunction d :=
  (orthoIsometry g).toContinuousLinearMap

/-- The representative of the transformed state is composition with the inverse a.e. -/
theorem orthoPullback_apply_ae (ψ : Wavefunction d) :
    orthoPullback g ψ =ᵐ[volume] ψ ∘ g⁻¹.val.toEuclideanLin :=
  Lp.coeFn_compMeasurePreserving ψ (ortho_measurePreserving g⁻¹)

private theorem pullback_congr {f k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MeasurePreserving f volume volume) (hk : MeasurePreserving k volume volume)
    (he : f = k) (ψ : Wavefunction d) :
    Lp.compMeasurePreserving f hf ψ = Lp.compMeasurePreserving k hk ψ := by
  subst k
  rfl

/-- The identity matrix fixes every wavefunction. -/
@[simp] theorem orthoPullback_one :
    orthoPullback (1 : Matrix.orthogonalGroup (Fin d) ℝ) =
      ContinuousLinearMap.id ℂ (Wavefunction d) := by
  apply ContinuousLinearMap.ext
  intro ψ
  refine (pullback_congr (ortho_measurePreserving (1 : Matrix.orthogonalGroup (Fin d) ℝ)⁻¹)
    (MeasurePreserving.id volume) ?_ ψ).trans (Lp.compMeasurePreserving_id_apply ψ)
  rw [inv_one, Submonoid.coe_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rfl

/-- Taking inverse coordinates cancels the order reversal in composition of pullbacks. -/
theorem orthoPullback_mul :
    orthoPullback (g * h) = (orthoPullback g).comp (orthoPullback h) := by
  apply ContinuousLinearMap.ext
  intro ψ
  have hg := ortho_measurePreserving g⁻¹
  have hh := ortho_measurePreserving h⁻¹
  refine (pullback_congr (ortho_measurePreserving (g * h)⁻¹) (hh.comp hg) ?_ ψ).trans
    (Lp.compMeasurePreserving_comp_apply ψ hh hg)
  rw [mul_inv_rev, Submonoid.coe_mul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rfl

/-- Pullback preserves the norm and hence normalization. -/
@[simp] theorem norm_orthoPullback (ψ : Wavefunction d) : ‖orthoPullback g ψ‖ = ‖ψ‖ :=
  (orthoIsometry g).norm_map ψ

/-- Pullback preserves complex probability amplitudes. -/
@[simp] theorem inner_orthoPullback (ψ φ : Wavefunction d) :
    ⟪orthoPullback g ψ, orthoPullback g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (orthoIsometry g).inner_map_map ψ φ

/-- Pullback by the inverse symmetry recovers the original state. -/
@[simp] theorem orthoPullback_inv_apply (ψ : Wavefunction d) :
    orthoPullback g⁻¹ (orthoPullback g ψ) = ψ := by
  rw [← ContinuousLinearMap.comp_apply, ← orthoPullback_mul, inv_mul_cancel,
    orthoPullback_one, ContinuousLinearMap.id_apply]

variable (A : DenselyDefinedSymmetricOp (Wavefunction d))

/-- The eigenspace at a physical energy, embedded into the ambient space of states. -/
def energyEigenspace (E : Quantity Energy) : Submodule ℂ (Wavefunction d) :=
  (LinearMap.ker (A.shift E.value)).map A.domain.subtype

/-- Membership records both the domain condition and the eigenvalue equation. -/
theorem mem_energyEigenspace_iff {E : Quantity Energy} {ψ : Wavefunction d} :
    ψ ∈ energyEigenspace A E ↔ ∃ x : A.domain, x.val = ψ ∧ A.op x = (E.value : ℂ) • x.val := by
  rw [energyEigenspace, Submodule.mem_map]
  simp only [LinearMap.mem_ker, DenselyDefinedSymmetricOp.shift, LinearMap.sub_apply,
    LinearMap.smul_apply, Submodule.subtype_apply, sub_eq_zero, and_comm]

/-- Different physical energies label orthogonal sectors. -/
theorem orthogonal_energy_sectors {E F : Quantity Energy} {ψ φ : Wavefunction d}
    (hψ : ψ ∈ energyEigenspace A E) (hφ : φ ∈ energyEigenspace A F)
    (hne : E ≠ F) : ⟪ψ, φ⟫_ℂ = 0 := by
  obtain ⟨x, rfl, hx⟩ := (mem_energyEigenspace_iff A).mp hψ
  obtain ⟨y, rfl, hy⟩ := (mem_energyEigenspace_iff A).mp hφ
  exact A.orthogonal hx hy (fun h => hne (Quantity.value_injective (Complex.ofReal_injective h)))

variable (hd : ∀ z : A.domain, orthoPullback g z.val ∈ A.domain)
  (hc : ∀ z : A.domain, A.op ⟨orthoPullback g z.val, hd z⟩ = orthoPullback g (A.op z))

include hd hc in
/-- A commuting symmetry preserves the eigenvalue on its invariant domain. -/
theorem eigen_of_commute_ortho {x : A.domain} {a : ℂ} (hx : A.op x = a • x.val) :
    A.op ⟨orthoPullback g x.val, hd x⟩ = a • orthoPullback g x.val := by
  rw [hc, hx, map_smul]

include hd hc in
/-- The transformed state belongs to the same physical energy sector. -/
theorem orthoPullback_mem_energyEigenspace {E : Quantity Energy} {ψ : Wavefunction d}
    (hψ : ψ ∈ energyEigenspace A E) : orthoPullback g ψ ∈ energyEigenspace A E := by
  obtain ⟨x, rfl, hx⟩ := (mem_energyEigenspace_iff A).mp hψ
  exact (mem_energyEigenspace_iff A).mpr
    ⟨⟨_, hd x⟩, rfl, eigen_of_commute_ortho g A hd hc hx⟩

include hd hc in
/-- Independent partners span a two-dimensional subspace even at infinite multiplicity. -/
theorem multiplet_span {E : Quantity Energy} {ψ : Wavefunction d}
    (hψ : ψ ∈ energyEigenspace A E) (hi : LinearIndependent ℂ ![ψ, orthoPullback g ψ]) :
    Submodule.span ℂ (Set.range ![ψ, orthoPullback g ψ]) ≤ energyEigenspace A E ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range ![ψ, orthoPullback g ψ])) = 2 := by
  refine ⟨Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_), ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨hψ, orthoPullback_mem_energyEigenspace g A hd hc hψ⟩
  · rw [finrank_span_eq_card hi, Fintype.card_fin]

include hd hc in
/-- Cardinal rank expresses the multiplicity bound without any finiteness assumption. -/
theorem multiplet_rank {E : Quantity Energy} {ψ : Wavefunction d}
    (hψ : ψ ∈ energyEigenspace A E) (hi : LinearIndependent ℂ ![ψ, orthoPullback g ψ]) :
    2 ≤ Module.rank ℂ (energyEigenspace A E) := by
  obtain ⟨hs, hr⟩ := multiplet_span g A hd hc hψ hi
  have := Module.finite_of_finrank_eq_succ hr
  have h := Submodule.rank_mono hs
  rw [← Module.finrank_eq_rank, hr] at h
  simpa using h

include hd hc in
/-- For a level of finite multiplicity, independent symmetry partners force degeneracy.
The ambient wavefunction space can be infinite-dimensional. -/
theorem multiplet_degeneracy {E : Quantity Energy} [FiniteDimensional ℂ (energyEigenspace A E)]
    {ψ : Wavefunction d} (hψ : ψ ∈ energyEigenspace A E)
    (hi : LinearIndependent ℂ ![ψ, orthoPullback g ψ]) :
    2 ≤ Module.finrank ℂ (energyEigenspace A E) := by
  obtain ⟨hs, hr⟩ := multiplet_span g A hd hc hψ hi
  exact hr.ge.trans (Submodule.finrank_mono hs)

/-- Energy expectation divided by the squared norm, used on nonzero domain vectors. -/
def levelEnergy (x : A.domain) : Quantity Energy :=
  ⟨(⟪x.val, A.op x⟫_ℂ).re / ‖x.val‖ ^ 2⟩

/-- A nonzero eigenvector has the energy of its sector. -/
theorem levelEnergy_of_eigen {x : A.domain} {E : Quantity Energy}
    (hx : x.val ≠ 0) (he : A.op x = (E.value : ℂ) • x.val) : levelEnergy A x = E := by
  apply Quantity.ext
  change (⟪x.val, A.op x⟫_ℂ).re / ‖x.val‖ ^ 2 = E.value
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((E.value : ℂ) * (‖x.val‖ : ℂ) ^ 2).re / ‖x.val‖ ^ 2 = E.value
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

include hd hc in
/-- The two partners carry the same energy, so their splitting vanishes. -/
theorem degenerate_level {x : A.domain} {E : Quantity Energy}
    (hx : x.val ≠ 0) (he : A.op x = (E.value : ℂ) • x.val) :
    levelEnergy A ⟨orthoPullback g x.val, hd x⟩ = E ∧
      levelEnergy A ⟨orthoPullback g x.val, hd x⟩ - levelEnergy A x = 0 := by
  have hn : orthoPullback g x.val ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_orthoPullback g x.val).trans_ne (norm_ne_zero_iff.mpr hx))
  have hp := levelEnergy_of_eigen A (x := ⟨_, hd x⟩) (E := E) hn
    (eigen_of_commute_ortho g A hd hc he)
  exact ⟨hp, sub_eq_zero.mpr (hp.trans (levelEnergy_of_eigen A hx he).symm)⟩

include hd hc in
/-- Degenerate partners have identical readings in every coherent unit system. -/
theorem toUnits_degenerate_level (s : UnitScale) {x : A.domain} {E : Quantity Energy}
    (hx : x.val ≠ 0) (he : A.op x = (E.value : ℂ) • x.val) :
    toUnits s (levelEnergy A ⟨orthoPullback g x.val, hd x⟩) = toUnits s (levelEnergy A x) :=
  congrArg (toUnits s) (sub_eq_zero.mp (degenerate_level g A hd hc hx he).2)

end

section

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- A symmetry sector with a sharp level has zero spread and lies above the form bound. -/
theorem sharp_sector {Q : Type*} {d : ℕ} [QuantumHamiltonianSystem Q (Wavefunction d)]
    (q : Q) (x : (op q).domain) (hx : ‖x.val‖ = 1) (E : Quantity Energy)
    (he : (op q).op x = (E.value : ℂ) • x.val) :
    energySpread q x = 0 ∧ energyLowerBound q ≤ E.value :=
  ⟨eigenstateSpread q x hx E he,
    energyLowerBound_le_eigen q x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) he⟩

/-- Integrated energy uncertainty over a free evolution interval. -/
noncomputable def spreadAction {Q : Type*} {d : ℕ}
    [QuantumHamiltonianSystem Q (Wavefunction d)] (q : Q) (x : (op q).domain)
    (t : Quantity (base .time)) : Quantity Action :=
  Quantity.cast (by dim_eq) (energySpread q x * t)

/-- Eigenstates accumulate no uncertainty in the dynamical phase. -/
@[chemlib_simp] theorem sharp_action {Q : Type*} {d : ℕ}
    [QuantumHamiltonianSystem Q (Wavefunction d)] (q : Q) (x : (op q).domain)
    (hx : ‖x.val‖ = 1) (E : Quantity Energy)
    (he : (op q).op x = (E.value : ℂ) • x.val) (t : Quantity (base .time)) :
    spreadAction q x t = 0 := by
  unfold spreadAction
  rw [(sharp_sector q x hx E he).1]
  chemlib_units

end
end Chemlib.QuantumChemistry.MolecularSymmetryAction
