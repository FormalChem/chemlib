/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Chemlib.QuantumChemistry.SlaterDeterminant
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Brillouin theorem for the Hartree-Fock reference

Real orthonormal spin orbitals, with the occupied slot retained on substitution
to fix the excitation phase. The Hamiltonian is a symmetric bilinear form on
the exterior power. The single-substitution Slater–Condon rule identifies its
coupling with the usual one-electron plus antisymmetrized two-electron Fock
entry. Vanishing is derived separately by differentiating the determinant
energy on a normalized orbital rotation.

Reference: Szabo and Ostlund, *Modern Quantum Chemistry* (1996), Ch. 3.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (7 local fields — `H`, `symmetric`, `h`, `g`, `rule`,
  `hermitian`, `stationary`; no parent).
- **Physical idealizations**: Real orthonormal spin orbitals generate antisymmetric states with a
  symmetric bilinear Hamiltonian and the single-substitution rule. Only the reference–single
  entries are tied to the integrals. The other matrix elements and full tensor symmetries
  are unconstrained. The occupied count may be odd. Spin pairing and a closed shell are
  additional physical choices.
- **Validity regime**: Use dimensionless occupied–virtual rotations near zero at a stationary
  reference. The perturbative interpretation of singles requires nonzero occupied–virtual gaps.
- **Failure modes**: A nonzero first derivative along a rotation implies nonzero reference–single
  coupling under the symmetry hypothesis.
- **Regime-independent results**: Multilinearity expands the rotated determinant independently of
  stationarity.
-/
@[expose] public section
namespace Chemlib.QuantumChemistry.BrillouinTheorem
noncomputable section

open SlaterDeterminant exteriorPower
open scoped Matrix
variable {n m : ℕ}

/-- Occupied and virtual spin-orbital labels. -/
abbrev Orb (n m : ℕ) := Fin n ⊕ Fin m
/-- Real one-particle space in the chosen orbital basis. -/
abbrev Space (n m : ℕ) := EuclideanSpace ℝ (Orb n m)
/-- Exterior power representing antisymmetric many-particle states. -/
abbrev State (n m : ℕ) := ⋀[ℝ]^n (Space n m)
/-- Bilinear form on the many-particle state space. -/
abbrev Hamiltonian (n m : ℕ) := State n m →ₗ[ℝ] State n m →ₗ[ℝ] ℝ

/-- Unit vector for a spin-orbital label. -/
def orbital (p : Orb n m) : Space n m := EuclideanSpace.basisFun _ ℝ p
/-- Unit vector for an occupied label. -/
def occupied (a : Fin n) : Space n m := orbital (.inl a)
/-- Slater product of the occupied orbitals. -/
def reference (n m : ℕ) : State n m := slater ℝ occupied
/-- Single substitution retaining the original occupied slot. -/
def single (a : Fin n) (r : Fin m) : State n m :=
  slater ℝ (Function.update occupied a (orbital (.inr r)))
/-- Slater product with one occupied orbital rotated toward a virtual orbital. -/
def rotation (a : Fin n) (r : Fin m) (t : ℝ) : State n m :=
  slater ℝ (Function.update occupied a
    (Real.cos t • occupied a + Real.sin t • orbital (.inr r)))

theorem reference_normalized : ‖occupationVector (EuclideanSpace.basisFun (Orb n m) ℝ
    |>.reindex (Fintype.equivFin _)) (reference n m)‖ = 1 :=
  orthonormal_normalized _ ((EuclideanSpace.basisFun (Orb n m) ℝ).orthonormal.comp
    Sum.inl Sum.inl_injective)

theorem rotation_expansion (a : Fin n) (r : Fin m) (t : ℝ) :
    rotation a r t = Real.cos t • reference n m + Real.sin t • single a r := by
  unfold rotation reference single slater
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, Function.update_eq_self]

theorem rotation_zero (a : Fin n) (r : Fin m) : rotation a r 0 = reference n m := by
  simp [rotation_expansion]

/-- Hamiltonian quadratic form on the rotated state. -/
def energy (H : Hamiltonian n m) (a : Fin n) (r : Fin m) (t : ℝ) :=
  H (rotation a r t) (rotation a r t)

/-- Hamiltonian matrix element between the reference and a single substitution. -/
def coupling (H : Hamiltonian n m) (a : Fin n) (r : Fin m) :=
  H (reference n m) (single a r)

theorem energy_expansion (H : Hamiltonian n m) (sym : ∀ x y, H x y = H y x)
    (a : Fin n) (r : Fin m) (t : ℝ) :
    energy H a r t = Real.cos t ^ 2 * H (reference n m) (reference n m) +
      2 * (Real.cos t * Real.sin t) * coupling H a r +
      Real.sin t ^ 2 * H (single a r) (single a r) := by
  simp [energy, rotation_expansion, coupling, sym (single a r) (reference n m)]
  ring

theorem energy_derivative (H : Hamiltonian n m) (sym : ∀ x y, H x y = H y x)
    (a : Fin n) (r : Fin m) : HasDerivAt (energy H a r) (2 * coupling H a r) 0 := by
  rw [show energy H a r = _ from funext (energy_expansion H sym a r)]
  convert ((((Real.hasDerivAt_cos 0).pow 2).mul_const (H (reference n m) (reference n m))).add
    ((((Real.hasDerivAt_cos 0).mul (Real.hasDerivAt_sin 0)).const_mul 2).mul_const
      (coupling H a r)) |>.add (((Real.hasDerivAt_sin 0).pow 2).mul_const
        (H (single a r) (single a r)))) using 1
  simp

theorem stationary_iff_coupling_zero (H : Hamiltonian n m) (sym : ∀ x y, H x y = H y x)
    (a : Fin n) (r : Fin m) : HasDerivAt (energy H a r) 0 0 ↔ coupling H a r = 0 := by
  have d := energy_derivative H sym a r
  constructor
  · intro h
    linarith [d.unique h]
  · intro h
    simpa [h] using d

/-- One-electron matrix plus the occupied contraction of the antisymmetrized integrals. -/
def fock (h : Matrix (Orb n m) (Orb n m) ℝ)
    (g : Orb n m → Orb n m → Orb n m → Orb n m → ℝ) : Matrix (Orb n m) (Orb n m) ℝ :=
  fun p q => h p q + ∑ b : Fin n, g p (.inl b) q (.inl b)

/-- The integrals use the antisymmetrized convention for g. The single-substitution
rule and real Fock symmetry specify the relation to the many-electron Hamiltonian. -/
structure ModelAssumptions (n m : ℕ) where
  /-- Many-electron Hamiltonian form. -/
  H : Hamiltonian n m
  symmetric : ∀ x y, H x y = H y x
  /-- One-electron integral matrix. -/
  h : Matrix (Orb n m) (Orb n m) ℝ
  /-- Antisymmetrized two-electron integral tensor. -/
  g : Orb n m → Orb n m → Orb n m → Orb n m → ℝ
  rule : ∀ a r, coupling H a r = fock h g (.inl a) (.inr r)
  hermitian : Matrix.IsHermitian (fock h g)
  stationary : ∀ a r, HasDerivAt (energy H a r) 0 0

variable (M : ModelAssumptions n m)

theorem brillouin (a : Fin n) (r : Fin m) : M.H (reference n m) (single a r) = 0 :=
  (stationary_iff_coupling_zero M.H M.symmetric a r).mp (M.stationary a r)

theorem fock_entry_zero (a : Fin n) (r : Fin m) : fock M.h M.g (.inl a) (.inr r) = 0 :=
  (M.rule a r).symm.trans (brillouin M a r)

theorem couplings_iff_zero_block :
    (∀ a r, coupling M.H a r = 0) ↔
      (Matrix.submatrix (fock M.h M.g) Sum.inl Sum.inr = 0) := by
  constructor
  · intro h
    ext a r
    exact (M.rule a r).symm.trans (h a r)
  · intro h a r
    exact (M.rule a r).trans (congrFun (congrFun h a) r)

theorem reverse_fock_entry_zero (a : Fin n) (r : Fin m) :
    fock M.h M.g (.inr r) (.inl a) = 0 := by
  simpa using (M.hermitian.apply (.inl a) (.inr r)).trans (fock_entry_zero M a r)

theorem fock_block_diagonal : fock M.h M.g =
    Matrix.fromBlocks ((fock M.h M.g).submatrix Sum.inl Sum.inl) 0 0
      ((fock M.h M.g).submatrix Sum.inr Sum.inr) := by
  ext (a | r) (b | s)
  · rfl
  · exact fock_entry_zero M a s
  · exact reverse_fock_entry_zero M b r
  · rfl

/-- Applied to either injection, this gives canonical orbitals inside that block. -/
theorem canonical_block_basis {k : ℕ} (ι : Fin k → Orb n m) :
    ∃ (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) (ε : Fin k → ℝ),
      ∀ j, ((fock M.h M.g).submatrix ι ι) *ᵥ ⇑(b j) = ε j • ⇑(b j) := by
  have h := M.hermitian.submatrix ι
  exact ⟨h.eigenvectorBasis, h.eigenvalues, h.mulVec_eigenvectorBasis⟩

theorem stationary_energy_change (a : Fin n) (r : Fin m) (t : ℝ) :
    energy M.H a r t - energy M.H a r 0 = Real.sin t ^ 2 *
      (M.H (single a r) (single a r) - M.H (reference n m) (reference n m)) := by
  rw [energy_expansion M.H M.symmetric, show coupling M.H a r = 0 from brillouin M a r]
  simp only [energy, rotation_zero]
  linear_combination (M.H (reference n m) (reference n m)) * (Real.sin_sq_add_cos_sq t)

theorem singles_linear_contribution (c : Fin n → Fin m → ℝ) :
    M.H (reference n m) (∑ a, ∑ r, c a r • single a r) = 0 := by
  simp [brillouin]

/-- This algebraic identity uses Lean's total division, including `0 / 0 = 0`.
For perturbation theory with separated orbital energies use `singles_second_order_orbital_gaps`. -/
theorem singles_second_order (gap : Fin n → Fin m → ℝ) :
    (∑ a, ∑ r, (coupling M.H a r)^2 / gap a r) = 0 := by
  simp [coupling, brillouin]

/-- Nonzero gaps give a well-defined vanishing correction for each single substitution. -/
theorem singles_second_order_nondegenerate (gap : Fin n → Fin m → ℝ)
    (hgap : ∀ a r, gap a r ≠ 0) :
    (∀ a r, gap a r ≠ 0 ∧ (coupling M.H a r)^2 / gap a r = 0) ∧
      (∑ a, ∑ r, (coupling M.H a r)^2 / gap a r) = 0 := by
  refine ⟨fun a r => ⟨hgap a r, ?_⟩, singles_second_order M gap⟩
  rw [div_eq_iff (hgap a r), coupling, brillouin]
  simp

/-- In a canonical orbital basis, each excitation cost is nonzero by hypothesis.
The perturbative denominator is the negative of that cost. -/
theorem singles_second_order_orbital_gaps (ε : Orb n m → ℝ)
    (hcanonical : fock M.h M.g = Matrix.diagonal ε)
    (hgap : ∀ (i : Fin n) (a : Fin m), ε (.inr a) - ε (.inl i) ≠ 0) :
    (∀ i a, fock M.h M.g (.inl i) (.inl i) - fock M.h M.g (.inr a) (.inr a) ≠ 0 ∧
      (coupling M.H i a)^2 / (ε (.inl i) - ε (.inr a)) = 0) ∧
    (∑ i, ∑ a, (coupling M.H i a)^2 / (ε (.inl i) - ε (.inr a))) = 0 := by
  simp only [hcanonical, Matrix.diagonal_apply_eq]
  exact singles_second_order_nondegenerate M (fun i a => ε (.inl i) - ε (.inr a))
    (fun i a => sub_ne_zero.mpr (sub_ne_zero.mp (hgap i a)).symm)

private def pairBra (p q : Orb 2 2) : Module.Dual ℝ (State 2 2) :=
  alternatingMapToDual ℝ _ 2 ![innerₛₗ ℝ (orbital p), innerₛₗ ℝ (orbital q)]

private def occupiedMinor (p q : Orb 2 2) : ℝ :=
  (if p = .inl 0 then 1 else 0) * (if q = .inl 1 then 1 else 0) -
  (if q = .inl 0 then 1 else 0) * (if p = .inl 1 then 1 else 0)

/-- One-electron levels −1 and 1 with unit repulsion on the occupied pair.
The reference energy is −1, the singles have energy zero and the virtual pair has energy 2. -/
theorem nontrivial_hf_modelAssumptions_witness :
    ∃ M : ModelAssumptions 2 2, M.h ≠ 0 ∧
      M.g (.inl 0) (.inl 1) (.inl 0) (.inl 1) = 1 ∧
      (∀ p q u v, M.g p q u v = -M.g q p u v ∧ M.g p q u v = -M.g p q v u ∧
        M.g p q u v = M.g u v p q) ∧
      fock M.h M.g = Matrix.diagonal (Sum.elim (fun _ => 0) (fun _ => 1)) ∧
      fock M.h M.g ≠ 0 ∧ M.H ≠ 0 ∧ M.H (reference 2 2) (reference 2 2) = -1 ∧
      ∀ a r, fock M.h M.g (.inl a) (.inr r) = 0 ∧
        0 < fock M.h M.g (.inr r) (.inr r) - fock M.h M.g (.inl a) (.inl a) := by
  let occ := pairBra (.inl 0) (.inl 1)
  let vir := pairBra (.inr 0) (.inr 1)
  let H : Hamiltonian 2 2 := (2 : ℝ) • vir.smulRight vir - occ.smulRight occ
  have sym (x y) : H x y = H y x := by
    simp [H, LinearMap.smulRight_apply]
    ring
  have ov (p q : Orb 2 2) : inner ℝ (orbital p) (orbital q) = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Orb 2 2) ℝ).orthonormal p q
  have hn (p : Orb 2 2) : ‖orbital p‖ = 1 :=
    (EuclideanSpace.basisFun (Orb 2 2) ℝ).orthonormal.1 p
  have row (x) : H (reference 2 2) x = -occ x := by
    norm_num [H, LinearMap.smulRight_apply, occ, vir, pairBra, reference, slater,
      Matrix.det_fin_two, occupied, ov, hn]
  have href : H (reference 2 2) (reference 2 2) = -1 := by
    rw [row]
    norm_num [occ, pairBra, reference, slater, Matrix.det_fin_two, occupied, ov, hn]
  have hs (a r : Fin 2) : coupling H a r = 0 := by
    rw [coupling, row]
    fin_cases a <;>
      norm_num [occ, pairBra, single, slater, Matrix.det_fin_two, Function.update, occupied, ov]
  let h : Matrix (Orb 2 2) (Orb 2 2) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ => -1) (fun _ => 1))
  let g := fun p q u v => occupiedMinor p q * occupiedMinor u v
  let ε : Orb 2 2 → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hf : fock h g = Matrix.diagonal ε := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        norm_num [fock, h, g, ε, Matrix.diagonal, Fin.sum_univ_two, occupiedMinor]
    all_goals simp [fock, h, g, ε, Matrix.diagonal, occupiedMinor]
  let W : ModelAssumptions 2 2 := {
    H := H
    symmetric := sym
    h := h
    g := g
    rule := fun a r => by rw [hs, hf]; simp
    hermitian := by rw [hf]; exact Matrix.isHermitian_diagonal _
    stationary := fun a r => (stationary_iff_coupling_zero H sym a r).mpr (hs a r) }
  refine ⟨W, ?_, ?_, ?_, hf, ?_, ?_, href, fun a r => ⟨fock_entry_zero W a r, ?_⟩⟩
  · intro he
    have he' : h (.inr 0) (.inr 0) = 0 := congrFun (congrFun he (.inr 0)) (.inr 0)
    simp [h] at he'
  · norm_num [W, g, occupiedMinor]
  · intro p q u v
    simp only [W, g, occupiedMinor]
    exact ⟨by ring, by ring, mul_comm _ _⟩
  · intro he
    have he' : Matrix.diagonal ε = 0 := hf.symm.trans he
    have := congrFun (congrFun he' (.inr 0)) (.inr 0)
    simp [ε] at this
  · intro he
    change H = 0 at he
    simp [he] at href
  · change 0 < fock h g (.inr r) (.inr r) - fock h g (.inl a) (.inl a)
    simp [hf, ε]

/-- One occupied and one virtual spin orbital. The one-electron Hamiltonian has levels
−1 and 1. The antisymmetrized interaction shifts only the virtual Fock level, to 2. -/
theorem twoOrbital_fock_witness :
    ∃ M : ModelAssumptions 1 1, M.H ≠ 0 ∧ M.h ≠ 0 ∧
      M.g (.inl 0) (.inr 0) (.inl 0) (.inr 0) = 1 ∧
      M.H (reference 1 1) (reference 1 1) = -1 ∧
      fock M.h M.g = Matrix.diagonal (Sum.elim (fun _ => -1) (fun _ => 2)) ∧
      ∀ i a, fock M.h M.g (.inr a) (.inr a) - fock M.h M.g (.inl i) (.inl i) = 3 := by
  let bra (p : Orb 1 1) : Module.Dual ℝ (State 1 1) :=
    (innerₛₗ ℝ (orbital p)).comp (oneEquiv ℝ (Space 1 1)).toLinearMap
  let H : Hamiltonian 1 1 := (bra (.inr 0)).smulRight (bra (.inr 0)) -
    (bra (.inl 0)).smulRight (bra (.inl 0))
  have sym (x y) : H x y = H y x := by simp [H, mul_comm]
  have ov (p q : Orb 1 1) : inner ℝ (orbital p) (orbital q) = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Orb 1 1) ℝ).orthonormal p q
  have hn (p : Orb 1 1) : ‖orbital p‖ = 1 :=
    (EuclideanSpace.basisFun (Orb 1 1) ℝ).orthonormal.1 p
  have href : H (reference 1 1) (reference 1 1) = -1 := by
    simp [H, bra, reference, slater, occupied, ov, hn]
  have hs (i a : Fin 1) : coupling H i a = 0 := by
    fin_cases i
    simp [coupling, H, bra, reference, single, slater, occupied, ov, hn]
  let h : Matrix (Orb 1 1) (Orb 1 1) ℝ := Matrix.diagonal (Sum.elim (fun _ => -1) (fun _ => 1))
  let g (p q u v : Orb 1 1) : ℝ :=
    (if p = u ∧ q = v then 1 else 0) - (if p = v ∧ q = u then 1 else 0)
  have hf : fock h g = Matrix.diagonal (Sum.elim (fun _ => -1) (fun _ => 2)) := by
    ext (i | i) (a | a) <;> fin_cases i <;> fin_cases a <;>
      simp only [fock, Fin.sum_univ_one] <;> norm_num [h, g, Matrix.diagonal]
  let W : ModelAssumptions 1 1 := ⟨H, sym, h, g, fun i a => by rw [hs, hf]; simp,
    by rw [hf]; exact Matrix.isHermitian_diagonal _,
    fun i a => (stationary_iff_coupling_zero H sym i a).mpr (hs i a)⟩
  refine ⟨W, ?_, ?_, by simp [W, g], href, hf, ?_⟩
  · intro he
    change H = 0 at he
    simp [he] at href
  · intro he
    have hh : h (.inr 0) (.inr 0) = 0 := congrFun (congrFun he (.inr 0)) (.inr 0)
    simp [h] at hh
  · intro i a
    norm_num [W, hf]

theorem model_nonempty (n m : ℕ) : Nonempty (BrillouinTheorem.ModelAssumptions n m) := by
  refine ⟨⟨0, by simp, 0, fun _ _ _ _ => 0, by simp [coupling, fock],
    ?_, ?_⟩⟩
  · ext
    simp [Matrix.conjTranspose_apply, fock]
  · intro _ _
    exact hasDerivAt_const 0 0

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1) :=
  model_nonempty 1 1

end Chemlib.QuantumChemistry.BrillouinTheorem

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.BrillouinTheorem

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem

variable {Q V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [QuantumHamiltonianSystem Q V] (q : Q) (x y : (op q).domain)

variable {n m : ℕ} (M : ModelAssumptions n m) (a : Fin n) (r : Fin m)

/-- Energy cost of the single substitution. -/
def substitutionCost : Quantity Energy :=
  ⟨M.H (single a r) (single a r) - M.H (reference n m) (reference n m)⟩

/-- At stationarity the full rotation cost has no term linear in the angle. -/
@[chemlib_simp] theorem rotationCost (t : ℝ)
    (hx : rayleigh q x = energy M.H a r 0) (hy : rayleigh q y = energy M.H a r t) :
    transitionEnergy q x y = Real.sin t ^ 2 • (substitutionCost M a r : Quantity Energy) := by
  unfold transitionEnergy
  rw [hx, hy, stationary_energy_change]
  rfl

/-- Reversing the angle leaves the stationary rotation cost unchanged. -/
@[chemlib_simp] theorem rotationCost_neg (t : ℝ) :
    Real.sin (-t) ^ 2 • (substitutionCost M a r : Quantity Energy) =
      Real.sin t ^ 2 • substitutionCost M a r := by
  rw [Real.sin_neg]
  chemlib_units

end Chemlib.QuantumChemistry.BrillouinTheorem
