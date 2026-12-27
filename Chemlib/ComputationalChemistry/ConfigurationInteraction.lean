/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.HylleraasUndheimMacDonald
public import Chemlib.QuantumChemistry.ElectronicStructureCore

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.VariationalPrinciple
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Configuration interaction in a fixed finite orbital basis

## Physical scope

Coordinates are orthonormal determinants (or spin-adapted configurations in a fixed
symmetry sector). The Hamiltonian matrix is Hermitian. Selecting configurations is
principal compression, with zero extension of the trial coefficients. Fragment
particle numbers and sectors are fixed; noninteracting fragments have the complete
product basis and the Kronecker-sum Hamiltonian. Spectral indices below run from the
highest energy to the lowest, following Mathlib.

In the example each fragment has two electrons and two spatial orbitals of opposite
parity. Its even sector consists of the two doubly occupied configurations. A single
excitation changes local parity. In the product of the two even sectors, CISD retains
the reference and either local double; exciting both fragments has total rank four.
-/

@[expose] public section

noncomputable section

namespace Chemlib.ComputationalChemistry.ConfigurationInteraction

open Matrix
open scoped BigOperators Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Complex coefficients in the determinant basis. -/
abbrev State (ι : Type*) := EuclideanSpace ℂ ι

/-- Rayleigh numerator in determinant coordinates. -/
def expectation (A : Matrix I I ℂ) (x : State I) : ℝ :=
  (inner ℂ x (A.toEuclideanLin x)).re

/-- Rayleigh quotient of the configuration interaction matrix. -/
def energy (A : Matrix I I ℂ) (x : State I) : ℝ := expectation A x / ‖x‖ ^ 2

/-- Lowest eigenvalue of the Hermitian matrix. -/
def ground [Nonempty I] {A : Matrix I I ℂ} (h : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty h.eigenvalues

/-- Lowest eigenvalue, including in a degenerate ground eigenspace. -/
theorem ground_isLeast_spectrum [Nonempty I] {A : Matrix I I ℂ} (h : A.IsHermitian) :
    IsLeast (spectrum ℝ A) (ground h) := by
  rw [h.spectrum_real_eq_range_eigenvalues]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h.eigenvalues
  exact ⟨⟨i, hi.symm⟩, fun _ ⟨j, hj⟩ => hj ▸ Finset.inf'_le _ (Finset.mem_univ j)⟩

private abbrev orderedBasis {A : Matrix I I ℂ} (h : A.IsHermitian) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).eigenvectorBasis finrank_euclideanSpace

private theorem weighted_expectation {A : Matrix I I ℂ} (h : A.IsHermitian) (x : State I) :
    expectation A x = ∑ i, h.eigenvalues₀ i * ‖(orderedBasis h).repr x i‖ ^ 2 := by
  let b := orderedBasis h
  rw [expectation, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd := (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).eigenvectorBasis_apply_self_apply
    finrank_euclideanSpace x i
  change (b.repr (A.toEuclideanLin x)) i = (h.eigenvalues₀ i : ℂ) * b.repr x i at hd
  change ((b.repr (A.toEuclideanLin x) i) * (starRingEnd ℂ) (b.repr x i)).re = _
  rw [hd, mul_assoc, Complex.mul_conj]
  simp [Complex.sq_norm, b]

private theorem weight_sum {A : Matrix I I ℂ} (h : A.IsHermitian) (x : State I) :
    ‖x‖ ^ 2 = ∑ i, ‖(orderedBasis h).repr x i‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]

private theorem ordered_mem {A : Matrix I I ℂ} (h : A.IsHermitian) (i) :
    h.eigenvalues₀ i ∈ spectrum ℝ A := by
  rw [h.spectrum_real_eq_range_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I) : _ = Fintype.card I)
  exact ⟨e i, by simp [Matrix.IsHermitian.eigenvalues, e]⟩

theorem ci_variational_upper_bound [Nonempty I] {A : Matrix I I ℂ} (h : A.IsHermitian)
    {x : State I} (hx : x ≠ 0) : ground h ≤ energy A x := by
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).2
  rw [weighted_expectation h, weight_sum h, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((ground_isLeast_spectrum h).2 (ordered_mem h i)) (sq_nonneg _)

theorem fullCI_ground_attained [Nonempty I] {A : Matrix I I ℂ} (h : A.IsHermitian) :
    ∃ x : State I, ‖x‖ = 1 ∧ A.toEuclideanLin x = (ground h : ℂ) • x ∧
      energy A x = ground h := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h.eigenvalues
  let i := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm j
  have hi : ground h = h.eigenvalues₀ i := hj
  let b := orderedBasis h
  have hx := b.orthonormal.1 i
  have he : A.toEuclideanLin (b i) = (ground h : ℂ) • b i := by
    rw [hi]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).apply_eigenvectorBasis _ i
  refine ⟨b i, hx, he, ?_⟩
  rw [energy, expectation, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp

theorem fullCI_rayleigh_minimum [Nonempty I] {A : Matrix I I ℂ} (h : A.IsHermitian) :
    IsLeast (energy A '' {x | ‖x‖ = 1}) (ground h) := by
  obtain ⟨x, hx, _, he⟩ := fullCI_ground_attained h
  refine ⟨⟨x, hx, he⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ci_variational_upper_bound h (norm_ne_zero_iff.mp (ne_of_eq_of_ne hy one_ne_zero))

/-- Extend determinant coefficients by zero along an embedding of bases. -/
abbrev extendState (f : I ↪ J) := LinearIsometry.piLpExtendByZero 2 ℂ ℂ f

omit [DecidableEq I] [DecidableEq J] in
private theorem extend_at (f : I ↪ J) (x : State I) (i : I) :
    extendState f x (f i) = x i := f.injective.extend_apply _ _ _

/-- Removing determinants keeps exactly their principal Hamiltonian block. -/
theorem compression_expectation (A : Matrix J J ℂ) (f : I ↪ J) (x : State I) :
    expectation (A.submatrix f f) x = expectation A (extendState f x) := by
  apply congrArg Complex.re
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct]
  apply Fintype.sum_of_injective f f.injective
  · intro j hj
    simp [LinearIsometry.piLpExtendByZero_apply_eq_zero hj, extendState]
  · intro i
    change _ * star (x i) = _ * star (extendState f x (f i))
    rw [extend_at]
    congr 1
    apply Fintype.sum_of_injective f f.injective
    · intro j hj
      simp [LinearIsometry.piLpExtendByZero_apply_eq_zero hj, extendState]
    · intro k
      change A (f i) (f k) * x k = A (f i) (f k) * extendState f x (f k)
      rw [extend_at]

theorem nested_ci_ground_mono [Nonempty I] [Nonempty J] {A : Matrix J J ℂ}
    (h : A.IsHermitian) (f : I ↪ J) : ground h ≤ ground (h.submatrix f) := by
  obtain ⟨x, hx, _, he⟩ := fullCI_ground_attained (h.submatrix f)
  have hn : ‖extendState f x‖ = 1 := ((extendState f).norm_map x).trans hx
  have hb := ci_variational_upper_bound h (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  simpa only [← he, energy, compression_expectation, LinearIsometry.norm_map] using hb

private def band {A : Matrix I I ℂ} (h : A.IsHermitian) (s : Finset (Fin (Fintype.card I))) :=
  Submodule.span ℂ ((orderedBasis h).toBasis '' (s : Set _))

private theorem band_dim {A : Matrix I I ℂ} (h : A.IsHermitian) (s) :
    Module.finrank ℂ (band h s) = s.card := by
  classical
  rw [band, finrank_span_set_eq_ncard ((orderedBasis h).toBasis.linearIndepOn _).id_image,
    Set.ncard_image_of_injective _ (orderedBasis h).toBasis.injective, Set.ncard_coe_finset]

private theorem outside_band {A : Matrix I I ℂ} (h : A.IsHermitian) {s x}
    (hx : x ∈ band h s) {i} (hi : i ∉ s) : (orderedBasis h).repr x i = 0 := by
  have hs := ((orderedBasis h).toBasis.mem_span_image.mp hx)
  rw [Finsupp.support_subset_iff] at hs
  exact ((orderedBasis h).coe_toBasis_repr_apply x i).symm.trans (hs i hi)

private theorem bounds_on_band {A : Matrix I I ℂ} (h : A.IsHermitian) {s x}
    (hx : x ∈ band h s) (v : ℝ) :
    ((∀ i ∈ s, v ≤ h.eigenvalues₀ i) → v * ‖x‖ ^ 2 ≤ expectation A x) ∧
    ((∀ i ∈ s, h.eigenvalues₀ i ≤ v) → expectation A x ≤ v * ‖x‖ ^ 2) := by
  rw [weighted_expectation h, weight_sum h, Finset.mul_sum]
  constructor <;> intro hv <;> apply Finset.sum_le_sum <;> intro i _ <;> by_cases hi : i ∈ s
  all_goals first | exact mul_le_mul_of_nonneg_right (hv i hi) (sq_nonneg _)
                  | simp [outside_band h hx hi]

private theorem overlapping_bands {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (f : I ↪ J) (s t)
    (hd : Fintype.card J < s.card + t.card) :
    ∃ x ∈ band ha s, extendState f x ∈ band hb t ∧ x ≠ 0 := by
  let U := (band ha s).map (extendState f).toLinearMap
  let V := band hb t
  have hu : Module.finrank ℂ U = s.card :=
    (Submodule.equivMapOfInjective _ (extendState f).injective _).finrank_eq.symm.trans
      (band_dim ha s)
  have hv := band_dim hb t
  have hn : U ⊓ V ≠ ⊥ := by
    intro hz
    have hh := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hle := (U ⊔ V).finrank_le
    rw [hz, finrank_bot, add_zero, hu, show Module.finrank ℂ V = t.card from hv] at hh
    rw [finrank_euclideanSpace] at hle
    omega
  obtain ⟨y, ⟨⟨x, hx, rfl⟩, hy⟩, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨x, hx, hy, fun hx0 => hn (hx0 ▸ map_zero _)⟩

/-- Two-sided HUM interlacing for arbitrary codimension, in decreasing order. -/
theorem hum_interlacing {A : Matrix J J ℂ} (h : A.IsHermitian) (f : I ↪ J)
    (i : Fin (Fintype.card I)) :
    let d := Fintype.card J - Fintype.card I
    let j : Fin (Fintype.card J) := ⟨i, lt_of_lt_of_le i.isLt (Fintype.card_le_of_embedding f)⟩
    let k : Fin (Fintype.card J) :=
      ⟨i.val + d, by dsimp [d]; have := Fintype.card_le_of_embedding f; omega⟩
    h.eigenvalues₀ k ≤ (h.submatrix f).eigenvalues₀ i ∧
      (h.submatrix f).eigenvalues₀ i ≤ h.eigenvalues₀ j := by
  intro d j k
  let g := h.submatrix f
  have hc := Fintype.card_le_of_embedding f
  constructor
  · obtain ⟨x, hx, hy, hn⟩ := overlapping_bands g h f (Finset.Ici i) (Finset.Iic k)
      (by rw [Fin.card_Ici, Fin.card_Iic]; dsimp [k, d]; omega)
    have hl := (bounds_on_band h hy _).1 fun l hl => h.eigenvalues₀_antitone (Finset.mem_Iic.mp hl)
    have hu := (bounds_on_band g hx _).2 fun l hl => g.eigenvalues₀_antitone (Finset.mem_Ici.mp hl)
    rw [← compression_expectation, LinearIsometry.norm_map] at hl
    exact le_of_mul_le_mul_right (hl.trans hu) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  · obtain ⟨x, hx, hy, hn⟩ := overlapping_bands g h f (Finset.Iic i) (Finset.Ici j)
      (by rw [Fin.card_Iic, Fin.card_Ici]; dsimp [j]; omega)
    have hl := (bounds_on_band g hx _).1 fun l hl => g.eigenvalues₀_antitone (Finset.mem_Iic.mp hl)
    have hu := (bounds_on_band h hy _).2 fun l hl => h.eigenvalues₀_antitone (Finset.mem_Ici.mp hl)
    rw [← compression_expectation, LinearIsometry.norm_map] at hu
    exact le_of_mul_le_mul_right (hl.trans hu) (sq_pos_of_pos (norm_pos_iff.mpr hn))

/-- Hamiltonian at infinite separation in the fixed fragment sectors. -/
def separated (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

omit [Fintype I] [Fintype J] in
private theorem separated_hermitian {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (separated A B).IsHermitian := by
  simp [IsHermitian, separated, conjTranspose_kronecker, ha.eq, hb.eq]

private def productUnitary (U : unitary (Matrix I I ℂ)) (V : unitary (Matrix J J ℂ)) :
    unitary (Matrix (I × J) (I × J) ℂ) :=
  ⟨(U : Matrix I I ℂ) ⊗ₖ (V : Matrix J J ℂ), Matrix.kronecker_mem_unitary U.2 V.2⟩

private theorem product_conjugation (U : unitary (Matrix I I ℂ)) (V : unitary (Matrix J J ℂ))
    (P : Matrix I I ℂ) (Q : Matrix J J ℂ) :
    Unitary.conjStarAlgAut ℂ _ (productUnitary U V) (P ⊗ₖ Q) =
      (Unitary.conjStarAlgAut ℂ _ U P) ⊗ₖ (Unitary.conjStarAlgAut ℂ _ V Q) := by
  simp only [Unitary.conjStarAlgAut_apply, productUnitary,
    star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]

/-- All separated-fragment levels are pairwise sums, also for correlated fragments. -/
theorem separated_spectrum {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    spectrum ℝ (separated A B) =
      Set.range (fun p : I × J => ha.eigenvalues p.1 + hb.eigenvalues p.2) := by
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : I → ℂ)
  let F := diagonal (RCLike.ofReal ∘ hb.eigenvalues : J → ℂ)
  let U := productUnitary ha.eigenvectorUnitary hb.eigenvectorUnitary
  have hc : Unitary.conjStarAlgAut ℂ _ U (separated D F) = separated A B := by
    simp only [separated, map_add, U, product_conjugation, map_one, D, F,
      ← ha.spectral_theorem, ← hb.spectral_theorem]
  have hd : separated D F = diagonal (fun p : I × J =>
      ((ha.eigenvalues p.1 + hb.eigenvalues p.2 : ℝ) : ℂ)) := by
    change diagonal _ ⊗ₖ diagonal (fun _ : J => (1 : ℂ)) +
      diagonal (fun _ : I => (1 : ℂ)) ⊗ₖ diagonal _ = _
    rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
    congr 1
    funext p
    simp
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ, ← hc, Unitary.conjStarAlgAut_apply,
    Unitary.spectrum_star_right_conjugate, hd, spectrum_diagonal]
  simp [-Complex.ofReal_add]

theorem fullCI_size_consistent [Nonempty I] [Nonempty J] {A : Matrix I I ℂ}
    {B : Matrix J J ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ground (A := separated A B) (by
      simp [IsHermitian, separated, conjTranspose_kronecker, ha.eq, hb.eq]) =
        ground ha + ground hb := by
  apply (ground_isLeast_spectrum (separated_hermitian ha hb)).unique
  rw [separated_spectrum ha hb]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ha.eigenvalues
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hb.eigenvalues
  refine ⟨⟨(i,j), by rw [ground, ground, hi, hj]⟩, ?_⟩
  rintro _ ⟨⟨k,l⟩, rfl⟩
  exact add_le_add (Finset.inf'_le _ (Finset.mem_univ k)) (Finset.inf'_le _ (Finset.mem_univ l))

/-- Local reference/double coupling in a two-configuration symmetry sector. -/
def fragment (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, (g : ℂ); (g : ℂ), 0]

local macro "fragment_hermitian" : term =>
  `(fun g : ℝ => show (fragment g).IsHermitian from by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fragment, conjTranspose_apply])

/-- Excitation rank of the reference or doubly excited fragment configuration. -/
def excitationRank (i : Fin 2) : ℕ := if i = 0 then 0 else 2

/-- The reference and the two single-fragment double excitations. -/
def cisdBasis : Fin 3 ↪ (Fin 2 × Fin 2) :=
  ⟨![(0,0), (1,0), (0,1)], by decide⟩

theorem cisd_basis_iff (p : Fin 2 × Fin 2) :
    p ∈ Set.range cisdBasis ↔ excitationRank p.1 + excitationRank p.2 ≤ 2 := by
  revert p
  decide

/-- The two-fragment Hamiltonian restricted to the CISD basis. -/
def cisdMatrix (g : ℝ) := (separated (fragment g) (fragment g)).submatrix cisdBasis cisdBasis

local macro "cisd_hermitian" : term =>
  `(fun g : ℝ => show (cisdMatrix g).IsHermitian from by
    have h := fragment_hermitian g
    have hs : (separated (fragment g) (fragment g)).IsHermitian := by
      simp [IsHermitian, separated, conjTranspose_kronecker, h.eq]
    exact hs.submatrix _)

private theorem cisd_entries (g : ℝ) :
    cisdMatrix g = !![0, (g : ℂ), g; g, 0, 0; g, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cisdMatrix, cisdBasis, separated, fragment, kroneckerMap_apply]

private theorem real_spectral_root {A : Matrix I I ℂ} (r : ℝ) :
    r ∈ spectrum ℝ A ↔ ((Matrix.scalar I (r : ℂ)) - A).det = 0 := by
  rw [← spectrum.algebraMap_mem_iff ℂ, mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot, Matrix.eval_charpoly]
  rfl

private theorem fragment_spectral_iff (g r : ℝ) :
    r ∈ spectrum ℝ (fragment g) ↔ r ^ 2 = g ^ 2 := by
  rw [real_spectral_root, det_fin_two]
  simp [fragment, Matrix.scalar_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, pow_two, sub_eq_zero]

private theorem cisd_spectral_iff (g r : ℝ) :
    r ∈ spectrum ℝ (cisdMatrix g) ↔ r = 0 ∨ r ^ 2 = 2 * g ^ 2 := by
  rw [real_spectral_root, cisd_entries, det_fin_three]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.diagonal_apply, Fin.isValue]
  norm_num
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero, Complex.zero_re] at hr
    have hf : r * (r ^ 2 - 2 * g ^ 2) = 0 := by nlinarith [hr]
    exact (mul_eq_zero.mp hf).imp_right sub_eq_zero.mp
  · rintro (rfl | h)
    · simp
    · have hc : (r : ℂ) ^ 2 = 2 * (g : ℂ) ^ 2 := by exact_mod_cast h
      linear_combination (r : ℂ) * hc

theorem fragment_ground (g : ℝ) (hg : 0 ≤ g) : ground (fragment_hermitian g) = -g := by
  apply (ground_isLeast_spectrum _).unique
  refine ⟨(fragment_spectral_iff _ _).2 (by ring), ?_⟩
  intro r hr
  have he := (fragment_spectral_iff g r).1 hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> linarith

theorem cisd_ground (g : ℝ) (hg : 0 ≤ g) :
    ground (cisd_hermitian g) = -(Real.sqrt 2 * g) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 2 * g) ^ 2 = 2 * g ^ 2 := by rw [mul_pow, hs]
  have hn : 0 ≤ Real.sqrt 2 * g := by positivity
  apply (ground_isLeast_spectrum _).unique
  refine ⟨(cisd_spectral_iff _ _).2 (.inr (by simpa using hsq)), ?_⟩
  intro r hr
  rcases (cisd_spectral_iff g r).1 hr with rfl | hr
  · linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hsq.symm) with h | h <;> linarith

theorem cisd_not_size_consistent (g : ℝ) (hg : 0 < g) :
    ground (fragment_hermitian g) + ground (fragment_hermitian g) < ground (cisd_hermitian g) := by
  rw [fragment_ground g hg.le, cisd_ground g hg.le]
  have hs : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith [mul_lt_mul_of_pos_right hs hg]

/-- At zero intra-fragment coupling the same CISD truncation is exactly additive. -/
theorem cisd_zero_coupling_additive :
    ground (cisd_hermitian 0) = ground (fragment_hermitian 0) + ground (fragment_hermitian 0) := by
  simp [cisd_ground, fragment_ground]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- CI Rayleigh energy for a matrix expressed in the reference energy unit. -/
def ciEnergy (A : Matrix I I ℂ) (x : State I)
    (scale : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨energy A x⟩ : Quantity Dimensionless) * scale)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem ciEnergy_value (A : Matrix I I ℂ) (x : State I)
    (scale : Quantity Energy) :
    (ciEnergy A x scale).value =
      energy A x * scale.value := by
  unfold ciEnergy
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_ciEnergy (u : UnitScale)
    (A : Matrix I I ℂ) (x : State I)
    (scale : Quantity Energy) :
    toUnits u (ciEnergy A x scale) =
      energy A x * toUnits u scale := by
  rw [ciEnergy, toUnits_cast, toUnits_mul]
  simp only [Chemlib.Foundations.UnitSystems.toUnits, Dimensionless, dimScale_zero, div_one]

open Chemlib.QuantumChemistry.Operators

/-- Matching a trial energy to an operator Rayleigh quotient certifies its lower bound. -/
theorem ciEnergy_lower_bound {Q F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [QuantumHamiltonianSystem Q F]
    (q : Q) (v : (QuantumHamiltonianSystem.op q).domain) (hv : v.val ≠ 0)
    (A : Matrix I I ℂ) (x : State I) (scale : Quantity Energy)
    (h : (ciEnergy A x scale).value = QuantumHamiltonianSystem.rayleigh q v) :
    QuantumHamiltonianSystem.energyLowerBound q ≤ (ciEnergy A x scale).value := by
  rw [h]
  exact QuantumHamiltonianSystem.rayleigh_lower_bound q v hv

end

end Chemlib.ComputationalChemistry.ConfigurationInteraction

namespace Chemlib.ComputationalChemistry.ConfigurationInteraction

open Chemlib.QuantumChemistry
open HylleraasUndheimMacDonald ElectronicStructureCore
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Every projected Ritz energy lies above the full configuration interaction minimum. -/
theorem ground_le_projected [Fintype J] [DecidableEq J] (P : TrialFrame ℂ I J)
    {A : Matrix I I ℂ} (ha : A.IsHermitian) (k : Fin (Fintype.card J)) :
    ground ha ≤ ritzEnergy P ha k := by
  refine le_trans ?_ (exact_le_ritz P ha k)
  exact (ground_isLeast_spectrum ha).2 (ordered_mem ha _)

/-- A reference determinant realized in the CI basis bounds its correlation energy. -/
theorem correlation_nonpos {n m : ℕ} (S : FiniteBasisSystem n m)
    {A : Matrix I I ℂ} (ha : A.IsHermitian) (x : State I) (hx : x ≠ 0)
    (a : Fin n) (r : Fin m) (h : energy A x = BrillouinTheorem.energy S.H a r 0) :
    ground ha - (referenceQuantity S).value ≤ 0 := by
  apply sub_nonpos.mpr
  exact (ci_variational_upper_bound ha hx).trans_eq
    (h.trans (congrArg Quantity.value (rotationReference S a r)))

end Chemlib.ComputationalChemistry.ConfigurationInteraction
