/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Structure.StructureClass
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public import Mathlib.Tactic.Ring

/-! # Tetrahedral chirality

## ModelAssumptions

- **Premise structure** The four ordered ligand sites have fixed real Cartesian coordinates.
- **Physical idealizations** A linear transformation of determinant minus one reverses volume.
- **Validity regime** Handedness distinguishes the two orders only for noncoplanar sites.
- **Failure modes** Equal labels allow a reversal of order without changing ligand identities.
  This criterion concerns a single center and does not classify entire molecules.
- **Regime-independent results** The determinant identities hold even for coincident sites.
  Orbit sizes depend only on the finite group action.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Chemlib.Structure.TetrahedralChirality

/-- Homogeneous coordinates with one ligand per row and a leading column of ones. -/
def orientMat (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if h : j = 0 then 1 else p i (j.pred h)

/-- Six times the signed volume of the ordered tetrahedron. -/
def orient (p : Fin 4 → Fin 3 → ℝ) : ℝ := (orientMat p).det

/-- Determinant of the three displacement rows based at ligand zero. -/
def diffDet (p : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i : Fin 3 => fun k : Fin 3 => p i.succ k - p 0 k)

/-- Sites equivalent to a given ligand site under the group action. -/
def LigandOrbit (G : Type*) [Group G] [MulAction G (Fin 4)] (i : Fin 4) : Set (Fin 4) :=
  MulAction.orbit G i

/-- Reordering the sites multiplies the signed volume by the permutation sign. -/
theorem orient_perm (p : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    orient (p ∘ σ) = (Equiv.Perm.sign σ : ℤ) * orient p :=
  Matrix.det_permute σ (orientMat p)

/-- The homogeneous determinant equals the determinant of three displacement vectors. -/
theorem orient_eq_diffDet (p : Fin 4 → Fin 3 → ℝ) : orient p = diffDet p := by
  -- Subtract the base row from each other row, then expand down the first column.
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of <| Fin.cases (orientMat p 0)
    (fun i => Fin.cases 0 (fun k => p i.succ k - p 0 k))
  have hdet : A.det = orient p := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 (fun _ => -1)) 0 rfl
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i
    · simp [A]
    · refine Fin.cases ?_ (fun v => ?_) j <;> simp [A, orientMat, sub_eq_add_neg]
  rw [← hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [A, orientMat, diffDet, Matrix.submatrix, Fin.zero_succAbove]

/-- A spatial transformation of determinant minus one reverses orientation. -/
theorem orient_reflection (p : Fin 4 → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S.det = -1) : orient (fun i => S.mulVec (p i)) = -orient p := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => p i.succ k - p 0 k
  have transform : (Matrix.of fun (i k : Fin 3) =>
      S.mulVec (p i.succ) k - S.mulVec (p 0) k) = D * Sᵀ := by
    ext i k
    change (S.mulVec (p i.succ) - S.mulVec (p 0)) k = (D * Sᵀ) i k
    rw [← Matrix.mulVec_sub, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose]
    rfl
  rw [orient_eq_diffDet, orient_eq_diffDet, diffDet, transform, Matrix.det_mul,
    Matrix.det_transpose, hS, mul_neg_one]
  rfl

/-- Exactly the even permutations preserve nonzero oriented volume. -/
theorem orient_perm_iff_even (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (orient (p ∘ σ) = orient p ↔ Equiv.Perm.sign σ = 1) := by
  rw [orient_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | ho
  · simp [he]
  · norm_num [ho]
    intro heq
    exact h (by linarith)

/-- Positive orientation of an ordered ligand configuration. -/
def chiralSign (p : Fin 4 → Fin 3 → ℝ) : Prop := 0 < orient p

/-- For noncoplanar sites the handedness is invariant precisely under even permutations. -/
theorem chiralSign_wellDefined (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (chiralSign (p ∘ σ) ↔ chiralSign p) ↔ Equiv.Perm.sign σ = 1 := by
  unfold chiralSign
  rw [orient_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | ho
  · simp [he]
  · rcases lt_or_gt_of_ne h with hn | hp
    · simp [ho, hn, not_lt_of_gt hn]
    · simp [ho, hp, not_lt_of_gt hp]

/-- An orientation reversal realized by an even site permutation forces coplanarity. -/
theorem achiral_even_is_planar (p : Fin 4 → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 4)) (hS : S.det = -1)
    (hcomm : ∀ i, S.mulVec (p i) = p (σ i))
    (heven : Equiv.Perm.sign σ = 1) : orient p = 0 := by
  have heq := orient_reflection p S hS
  rw [show (fun i => S.mulVec (p i)) = p ∘ σ from funext hcomm, orient_perm, heven] at heq
  simp only [Units.val_one, Int.cast_one, one_mul] at heq
  linarith

/-- A nontrivial affine dependence makes the homogeneous determinant vanish. -/
theorem orient_eq_zero_of_affine_dependent (p : Fin 4 → Fin 3 → ℝ)
    (h : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (∑ i, c i) = 0 ∧ ∀ k, ∑ i, c i * p i k = 0) :
    orient p = 0 := by
  obtain ⟨c, hc, hsum, hpos⟩ := h
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨c, hc, funext fun j => ?_⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [Matrix.vecMul, dotProduct, orientMat] using hsum
  · simpa [Matrix.vecMul, dotProduct, orientMat] using hpos k

open Classical in
/-- The orbit size times the stabilizer order equals the group order. -/
theorem orbit_stabilizer_general (G : Type*) [Group G] [Fintype G] [MulAction G (Fin 4)]
    (b : Fin 4) :
    Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G b

open Classical in
/-- A label-preserving action has constant labels on each orbit and satisfies orbit counting. -/
theorem orbit_stabilizer_label_preserving (G L : Type*) [Group G] [Fintype G]
    [MulAction G (Fin 4)] (label : Fin 4 → L)
    (hlabel : ∀ (g : G) (i : Fin 4), label (g • i) = label i) (b : Fin 4) :
    (∀ i ∈ MulAction.orbit G b, label i = label b) ∧
      Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
        Fintype.card G := by
  refine ⟨?_, orbit_stabilizer_general G b⟩
  rintro _ ⟨g, rfl⟩
  exact hlabel g b

/-- Exchanging distinct sites reverses the handedness of a noncoplanar configuration. -/
theorem chiralSign_swap (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    {i j : Fin 4} (hij : i ≠ j) :
    chiralSign (p ∘ Equiv.swap i j) ↔ ¬ chiralSign p := by
  rw [chiralSign, chiralSign, orient_perm, Equiv.Perm.sign_swap hij]
  simp [lt_iff_le_and_ne, h, Ne.symm h]

/-- Swapping equal labels preserves all identities while reversing oriented volume. -/
theorem achiral_of_duplicate_ligand_label {L : Type*} (ligands : Fin 4 → L)
    {i j : Fin 4} (hij : i ≠ j) (hlab : ligands i = ligands j) :
    ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = -1 ∧
      (∀ k, ligands (σ k) = ligands k) ∧ ∀ p, orient (p ∘ σ) = -orient p := by
  refine ⟨Equiv.swap i j, Equiv.Perm.sign_swap hij, ?_, ?_⟩
  · intro k
    rw [Equiv.swap_apply_def]
    split_ifs with hi hj
    · exact hi.symm ▸ hlab.symm
    · exact hj.symm ▸ hlab
    · rfl
  · intro p
    simp [orient_perm, Equiv.Perm.sign_swap hij]

/-- Four alternating vertices of the cube with coordinates of magnitude one. -/
def regularTetrahedron : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The regular tetrahedron has nonzero signed volume. -/
theorem regularTetrahedron_orient_ne_zero : orient regularTetrahedron ≠ 0 := by
  rw [orient_eq_diffDet]
  norm_num [diffDet, regularTetrahedron, Matrix.det_fin_three]

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Signed ligand tetrahedron volume with coordinates in a common length unit. -/
def signedVolume (p : Fin 4 → Fin 3 → ℝ) (r : Quantity (base .length)) :
    Quantity Volume :=
  Quantity.cast (by dim_eq)
    ((orient p / 6) • (r * r * r))

@[chemlib_simp] theorem signedVolume_value
    (p : Fin 4 → Fin 3 → ℝ) (r : Quantity (base .length)) :
    (signedVolume p r).value =
      orient p * r.value ^ 3 / 6 := by
  unfold signedVolume
  chemlib_units

@[chemlib_simp] theorem signedVolume_toUnits
    (u : UnitScale) (p : Fin 4 → Fin 3 → ℝ) (r : Quantity (base .length)) :
    toUnits u (signedVolume p r) =
      orient p / 6 * (toUnits u r * toUnits u r * toUnits u r) := by
  simp only [signedVolume, toUnits_cast, toUnits_smul, toUnits_mul]

end

end Chemlib.Structure.TetrahedralChirality

namespace Chemlib.Structure.TetrahedralChirality

open MolecularStructure

/-- An odd site symmetry reverses the oriented tetrahedral determinant. -/
theorem odd_symmetry {M Γ : Type*} (sys : MolecularStructure M (Fin 4) Γ)
    (m : M) (g : Γ) (h : Equiv.Perm.sign (perm sys m g) = -1) (p : Fin 4 → Fin 3 → ℝ) :
    orient (p ∘ perm sys m g) = -orient p := by
  rw [orient_perm, h]
  simp

end Chemlib.Structure.TetrahedralChirality
