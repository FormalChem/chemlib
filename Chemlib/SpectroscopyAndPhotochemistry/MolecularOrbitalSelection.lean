/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianModels
public import Chemlib.QuantumChemistry.MolecularSymmetryAction

public import Chemlib.Structure.PointGroupRepresentation
public import Chemlib.SpectroscopyAndPhotochemistry.SelectionRules
public import Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Symmetry-adapted molecular orbitals and transition amplitudes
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

namespace Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection
section

open Representation
open scoped InnerProductSpace

variable {G A B V : Type*} [Group G] [Fintype G]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

section Algebra

variable [AddCommGroup V] [Module ℂ V]
  (α : Representation ℂ G A) (β : Representation ℂ G B) (ρ : Representation ℂ G V)

/-- Weight of a group operation in the central character projector. -/
def weight (g : G) : ℂ :=
  (Module.finrank ℂ A : ℂ) * (Nat.card G : ℂ)⁻¹ * α.character g⁻¹

/-- SALC projector for an irreducible symmetry type acting on an orbital basis. -/
def salc : Module.End ℂ V := ∑ g : G, weight α g • ρ g

omit [FiniteDimensional ℂ A] in
/-- Conjugation permutes the summands without changing their weights. -/
theorem equivariant (h : G) : salc α ρ * ρ h = ρ h * salc α ρ := by
  simp only [salc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
  refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ fun g => ?_
  have e : (MulAut.conj h⁻¹).toEquiv g = h⁻¹ * g * h := by simp
  rw [e, ← mul_assoc h, mul_inv_cancel_left, weight, weight, mul_inv_rev, mul_inv_rev,
    inv_inv, ← mul_assoc h⁻¹, char_mul_comm α h _, ← mul_assoc h, mul_inv_cancel, one_mul]

omit [FiniteDimensional ℂ A] in
/-- Symmetric Hamiltonians preserve the projection of every orbital. -/
theorem commute (H : Module.End ℂ V) (h : ∀ g, H * ρ g = ρ g * H) :
    salc α ρ * H = H * salc α ρ := by
  simp only [salc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]

omit [FiniteDimensional ℂ A] in
/-- The isotypic orbital subspace is invariant under the Hamiltonian. -/
theorem preserves (H : Module.End ℂ V) (h : ∀ g, H * ρ g = ρ g * H)
    {v : V} (hv : v ∈ LinearMap.range (salc α ρ)) :
    H v ∈ LinearMap.range (salc α ρ) := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨H w, LinearMap.congr_fun (commute α ρ H h) w⟩

variable [Invertible (Nat.card G : ℂ)] [α.IsIrreducible] [β.IsIrreducible]

open Classical in
/-- On any irreducible orbital representation the projector selects exactly its own type. -/
theorem scalar :
    salc α β = (if Nonempty (α.Equiv β) then (1 : ℂ) else 0) • (1 : Module.End ℂ B) := by
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  let T : β.IntertwiningMap β := ⟨salc α β, equivariant α β⟩
  obtain ⟨z, hz⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := β)).2 T
  have he : salc α β = z • (1 : Module.End ℂ B) :=
    congrArg IntertwiningMap.toLinearMap hz.symm
  rw [he]
  congr 1
  have ht := congrArg (LinearMap.trace ℂ B) he
  rw [map_smul, LinearMap.trace_one, smul_eq_mul, salc, map_sum] at ht
  have hc := char_orthonormal β α
  have hh : (Nat.card G : ℂ)⁻¹ * ∑ g, β.character g * α.character g⁻¹ =
      if Nonempty (α.Equiv β) then 1 else 0 := by simpa using hc
  by_cases h : Nonempty (α.Equiv β)
  · obtain ⟨e⟩ := h
    have hd := congrFun (char_iso e) 1
    rw [char_one, char_one] at hd
    rw [ite_eq_left ⟨e⟩] at hh ⊢
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr
      (Module.finrank_pos (R := ℂ) (M := B)).ne' : (Module.finrank ℂ B : ℂ) ≠ 0)
    rw [← ht, ← hh, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul, weight, hd]
    change _ * β.character g = _
    ring
  · rw [ite_eq_right h] at hh ⊢
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr
      (Module.finrank_pos (R := ℂ) (M := B)).ne' : (Module.finrank ℂ B : ℂ) ≠ 0)
    rw [← ht, zero_mul, ← mul_zero (Module.finrank ℂ A : ℂ), ← hh,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul, weight]
    change _ * β.character g = _
    ring

omit [Invertible (Nat.card G : ℂ)] [α.IsIrreducible] [β.IsIrreducible]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
private theorem convolution :
    salc α ρ * salc β ρ = ∑ k : G,
      ((Module.finrank ℂ B : ℂ) * (Nat.card G : ℂ)⁻¹ *
        LinearMap.trace ℂ B (β k⁻¹ * salc α β)) • ρ k := by
  rw [salc, Finset.sum_mul]
  simp only [salc, Finset.mul_sum, map_sum, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun k g =>
    ((Module.finrank ℂ B : ℂ) * (Nat.card G : ℂ)⁻¹ *
      LinearMap.trace ℂ B (β k⁻¹ * (weight α g • β g))) • ρ k)]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  rw [show (Equiv.mulLeft g) h = g * h from rfl]
  simp only [mul_inv_rev, mul_smul_comm, smul_mul_assoc, ← map_mul,
    mul_assoc, inv_mul_cancel, mul_one,
    map_smul, smul_eq_mul, smul_smul]
  unfold weight character
  congr 1
  ring

/-- Projecting twice retains the same symmetry species. -/
theorem idempotent : salc α ρ * salc α ρ = salc α ρ := by
  classical
  rw [convolution, scalar, ite_eq_left ⟨Representation.Equiv.refl α⟩, one_smul]
  simp only [mul_one, salc, weight, character]

/-- Distinct irreducible symmetry types have zero product in every orbital action. -/
theorem orthogonal [IsEmpty (α.Equiv β)] : salc α ρ * salc β ρ = 0 := by
  classical
  rw [convolution, scalar, ite_eq_right (not_nonempty_iff.mpr inferInstance)]
  simp

end Algebra

section Unitary

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (α : Representation ℂ G A) (β : Representation ℂ G B) (ρ : Representation ℂ G V)
  [Invertible (Nat.card G : ℂ)] [α.IsIrreducible] [β.IsIrreducible]

/-- The off-block Hamiltonian matrix element vanishes for invariant inner products. -/
theorem hamiltonian_zero [IsEmpty (α.Equiv β)]
    (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (H : Module.End ℂ V) (hH : ∀ g, H * ρ g = ρ g * H)
    {x y : V} (hx : x ∈ LinearMap.range (salc α ρ)) (hy : y ∈ LinearMap.range (salc β ρ)) :
    ⟪x, H y⟫_ℂ = 0 := by
  obtain ⟨w, hw⟩ := preserves β ρ H hH hy
  have h0 : salc α ρ (H y) = 0 := by
    rw [← hw]
    exact LinearMap.congr_fun (orthogonal α β ρ) w
  let z := ∑ g : G, star (weight α g) • ρ g⁻¹ (H y)
  have hz : salc α ρ z = 0 := by
    unfold z
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro g _
    rw [map_smul, show salc α ρ (ρ g⁻¹ (H y)) = ρ g⁻¹ (salc α ρ (H y)) from
      LinearMap.congr_fun (equivariant α ρ g⁻¹) _, h0, map_zero, smul_zero]
  have adj (v : V) : ⟪salc α ρ v, H y⟫_ℂ = ⟪v, z⟫_ℂ := by
    simp only [salc, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, z, inner_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [inner_smul_left, inner_smul_right, ← hu g v (ρ g⁻¹ (H y))]
    rw [show ρ g (ρ g⁻¹ (H y)) = H y by
      change (ρ g * ρ g⁻¹) (H y) = _
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl]
    rfl
  have zero : z = 0 := inner_self_eq_zero.mp (by rw [← adj, hz, inner_zero_left])
  obtain ⟨v, rfl⟩ := hx
  rw [adj, zero, inner_zero_right]

end Unitary

/-- The same idempotent on a bundled finite-dimensional orbital representation. -/
theorem fd_projection (α : Representation ℂ G A) [α.IsIrreducible]
    [Invertible (Nat.card G : ℂ)] (M : FDRep ℂ G) :
    salc α M.ρ * salc α M.ρ = salc α M.ρ := idempotent α M.ρ

open SelectionRules RepresentationSelection Chemlib.Structure.PointGroupOperations
open Chemlib.Structure.PointGroupRepresentation Chemlib.ComputationalChemistry.Equivariance
open scoped TensorProduct

section Parity

variable {K : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  (I : CentralInvolution G) (ρ : Representation K G V)

omit [Fintype G] in
/-- Inversion gives a unique direct sum decomposition respected by the Hamiltonian. -/
theorem parity_blocks {H : Module.End K V} (h : IsEvenOp I ρ H) (v : V) :
    ∃! p : V × V, IsEvenState I ρ p.1 ∧ IsOddState I ρ p.2 ∧ v = p.1 + p.2 ∧
      IsEvenState I ρ (H p.1) ∧ IsOddState I ρ (H p.2) ∧ H v = H p.1 + H p.2 := by
  obtain ⟨p, ⟨hg, hu, he⟩, huniq⟩ := decomp_gerade_ungerade I ρ v
  refine ⟨p, ⟨hg, hu, he, evenOp_maps_even I ρ h hg, evenOp_maps_odd I ρ h hu,
    by rw [he, map_add]⟩, ?_⟩
  exact fun q hq => huniq q ⟨hq.1, hq.2.1, hq.2.2.1⟩

omit [Fintype G] in
/-- A parity-preserving Hamiltonian leaves the IR and Raman channels exclusive. -/
theorem ir_raman {H ir raman : Module.End K V} {B : V →ₗ[K] V →ₗ[K] K}
    (h : IsEvenOp I ρ H) (hb : IsInvariantBilin ρ B)
    (hi : IsOddOp I ρ ir) (hr : IsEvenOp I ρ raman) {u v : V}
    (hu : IsEvenState I ρ u ∨ IsOddState I ρ u)
    (hv : IsEvenState I ρ v ∨ IsOddState I ρ v) :
    (B u (ir (H v)) ≠ 0 → B u (raman (H v)) = 0) ∧
    (B u (raman (H v)) ≠ 0 → B u (ir (H v)) = 0) :=
  mutualExclusion I ρ hb hi hr hu
    (hv.imp (evenOp_maps_even I ρ h) (evenOp_maps_odd I ρ h))

end Parity

/-- Laporte exclusion for either same-parity pair of real molecular orbitals. -/
theorem laporte {P : Subgroup O3} [AddCommGroup V] [Module ℝ V]
    (I : CentralInvolution P) (hi : I.inv.val.val = inversion) (ρ : Representation ℝ P V)
    (T : ((cartesianRepReal P).tprod ρ).IntertwiningMap ρ)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hb : IsInvariantBilin ρ B) (x : Vec3) {u v : V}
    (h : (IsEvenState I ρ v ∧ IsEvenState I ρ u) ∨ (IsOddState I ρ v ∧ IsOddState I ρ u)) :
    B u (T (x ⊗ₜ[ℝ] v)) = 0 :=
  h.elim (fun p => dipole_gerade_gerade I hi T hb x p.1 p.2)
    (fun p => dipole_ungerade_ungerade I hi T hb x p.1 p.2)

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises DimensionalSpectroscopy

/-- Energy of a transition at ordinary frequency ν. -/
def transition (p : PlanckConstant) (ν : Quantity Frequency) : Quantity Energy :=
  Quantity.cast (by dim_eq) (planckQuantity p * ν)

/-- Planck's law in arbitrary coherent units. -/
theorem frequency_units (u : UnitScale) (p : PlanckConstant) (ν : Quantity Frequency) :
    toUnits u (transition p ν) = toUnits u (planckQuantity p) * toUnits u ν := by
  rw [transition, toUnits_cast, toUnits_mul]

/-- The frequency and spectroscopic wavenumber formulas scale coherently. -/
theorem transition_units (u : UnitScale) (p : PlanckConstant) (c : Quantity Velocity)
    (w : Quantity Wavenumber) :
    toUnits u (transition p (spectralFrequency c w)) =
      toUnits u (planckQuantity p) * (toUnits u c * toUnits u w) := by
  rw [frequency_units, spectralFrequency, toUnits_cast, toUnits_mul]

end

section

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises
open Chemlib.QuantumChemistry.MolecularSymmetryAction

/-- A pair of sharp orbital levels gives the same photon as their Rayleigh difference. -/
theorem orbital_line {Q : Type*} {d : ℕ} [QuantumHamiltonianSystem Q (Wavefunction d)]
    (q : Q) (x y : (op q).domain) (p : PlanckConstant) (a b : Quantity Energy)
    (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (ha : (op q).op x = (a.value : ℂ) • x.val)
    (hb : (op q).op y = (b.value : ℂ) • y.val) :
    transition p (bohrFrequency q x y p) =
      levelEnergy (op q) y - levelEnergy (op q) x := by
  rw [transition, ← bohr_relation q x y p, transitionEnergy_of_eigen q x y hx hy ha hb,
    levelEnergy_of_eigen (op q) hx ha, levelEnergy_of_eigen (op q) hy hb]
  chemlib_units

end
end Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection

noncomputable section

namespace Chemlib.Bridges

open QuantumChemistry.Operators QuantumChemistry.Operators.QuantumHamiltonianSystem
open SpectroscopyAndPhotochemistry
open scoped InnerProductSpace

/-- Finite unitary symmetry action commuting with a Hermitian Hamiltonian. -/
structure SymmetryBlockHamiltonian (G : Type*) [Group G] [Fintype G] (n : ℕ) where
  /-- Hamiltonian in an orthonormal orbital basis. -/
  H : MatrixSystem n
  /-- Orbital symmetry action. -/
  ρ : Representation ℂ G (EuclideanSpace ℂ (Fin n))
  /-- The action preserves transition inner products. -/
  unitary : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ
  /-- Symmetries commute with the energy operator. -/
  commute : ∀ g, H.matrix.toEuclideanLin * ρ g = ρ g * H.matrix.toEuclideanLin

namespace SymmetryBlockHamiltonian

open MolecularOrbitalSelection SelectionRules

variable {G : Type*} [Group G] [Fintype G] {n : ℕ} [Nonempty (Fin n)]

/-- A symmetry block inherits its Hamiltonian from its Hermitian matrix. -/
instance : QuantumHamiltonianSystem (SymmetryBlockHamiltonian G n)
    (EuclideanSpace ℂ (Fin n)) := realizeSystem SymmetryBlockHamiltonian.H

variable (q : SymmetryBlockHamiltonian G n)

/-- The group acts within each energy eigenspace. -/
theorem eigen (g : G) (x : (op q).domain) {a : ℂ} (h : (op q).op x = a • x.val) :
    (op q).op ⟨q.ρ g x.val, Submodule.mem_top⟩ = a • q.ρ g x.val :=
  eigen_of_commute q x (q.ρ g) (fun _ => Submodule.mem_top)
    (fun z => LinearMap.congr_fun (q.commute g) z.val) h

omit [Nonempty (Fin n)] in
/-- Inequivalent irreducible symmetry blocks have zero Hamiltonian coupling. -/
theorem decoupled {A B : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (α : Representation ℂ G A) (β : Representation ℂ G B)
    [Invertible (Nat.card G : ℂ)] [α.IsIrreducible] [β.IsIrreducible]
    [IsEmpty (α.Equiv β)] {x y : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ LinearMap.range (salc α q.ρ)) (hy : y ∈ LinearMap.range (salc β q.ρ)) :
    ⟪x, q.H.matrix.toEuclideanLin y⟫_ℂ = 0 :=
  hamiltonian_zero α β q.ρ q.unitary _ q.commute hx hy

omit [Nonempty (Fin n)] in
/-- Laporte exclusion for an odd dipole acting after the parity-preserving Hamiltonian. -/
theorem laporte_zero (I : CentralInvolution G)
    {B : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ}
    (hb : IsInvariantBilin q.ρ B) {T : Module.End ℂ (EuclideanSpace ℂ (Fin n))}
    (ht : IsOddOp I q.ρ T) {x y : EuclideanSpace ℂ (Fin n)}
    (h : (IsEvenState I q.ρ x ∧ IsEvenState I q.ρ y) ∨
      (IsOddState I q.ρ x ∧ IsOddState I q.ρ y)) :
    B x (T (q.H.matrix.toEuclideanLin y)) = 0 := by
  have he : IsEvenOp I q.ρ q.H.matrix.toEuclideanLin :=
    fun z => LinearMap.congr_fun (q.commute I.inv).symm z
  have flip := oddOp_flips_parity I q.ρ ht (q.H.matrix.toEuclideanLin y)
  rcases h with h | h
  · exact invariantBilin_even_odd_eq_zero I q.ρ hb h.1
      (flip.1 (evenOp_maps_even I q.ρ he h.2))
  · exact invariantBilin_odd_even_eq_zero I q.ρ hb h.1
      (flip.2 (evenOp_maps_odd I q.ρ he h.2))

end SymmetryBlockHamiltonian

end Chemlib.Bridges

end
