/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianInstances
public import Chemlib.Structure.PointGroupRepresentation
public import Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection
public import Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection
/-!
# Hamiltonian symmetry sectors and dipole selection

## ModelAssumptions

- **Premise structure** `Symmetry` requires unitarity, domain invariance and commutation.
- **Physical idealizations** The group acts linearly on state vectors.
- **Validity regime** The Hamiltonian acts only on admissible vectors.
- **Failure modes** Without commutation an action can mix different energy eigenspaces.
- **Regime-independent results** The energy to frequency conversion uses the Planck relation.
-/

@[expose] public section

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.Bridges.HamiltonianSymmetryBridge

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem
open Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection
open Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection
open Chemlib.Structure.PointGroupOperations Chemlib.Structure.PointGroupRepresentation
open scoped InnerProductSpace TensorProduct

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)
  {G : Type*} [Group G] (ρ : Representation ℂ G H)

/-- Unitary symmetries preserve the operator domain and intertwine its action. -/
structure Symmetry : Prop where
  /-- Invariance of complex amplitudes. -/
  unitary : ∀ g v w, ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ
  /-- Preservation of the possibly proper domain. -/
  domain : ∀ g (z : (op q).domain), ρ g z.val ∈ (op q).domain
  /-- Equivariance on admissible states. -/
  commute : ∀ g (z : (op q).domain),
    (op q).op ⟨ρ g z.val, domain g z⟩ = ρ g ((op q).op z)

/-- The identity action preserves every state of a bounded zero Hamiltonian. -/
theorem trivial_symmetry :
    ∃ h : SemiboundedObservable ℂ, Symmetry h (Representation.trivial ℂ Unit ℂ) := by
  exact ⟨boundedSystem 0, fun _ _ _ => rfl, fun _ z => z.property, fun _ _ => rfl⟩

variable (s : Symmetry q ρ)

/-- Group action on an admissible state. -/
def act (g : G) : (op q).domain := ⟨ρ g x.val, s.domain g x⟩

/-- Each energy eigenspace is invariant under the representation. -/
theorem eigenspace (g : G) (e : Quantity Energy)
    (hx : (op q).op x = (e.value : ℂ) • x.val) :
    (op q).op (act q x ρ s g) = (e.value : ℂ) • (act q x ρ s g).val :=
  eigen_of_commute q x (ρ g) (s.domain g) (s.commute g) hx

/-- Transforming both states preserves the matrix element, including its phase. -/
theorem matrixElement (g : G) :
    ⟪(act q x ρ s g).val, (op q).op (act q y ρ s g)⟫_ℂ =
      ⟪x.val, (op q).op y⟫_ℂ := by
  unfold act
  rw [s.commute]
  exact s.unitary g _ _

/-- The Rayleigh energy of a symmetry image is unchanged. -/
theorem orbitRayleigh (g : G) : rayleigh q (act q x ρ s g) = rayleigh q x := by
  have hn : ‖ρ g x.val‖ = ‖x.val‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, s.unitary, ← @norm_eq_sqrt_re_inner ℂ]
  rw [rayleigh, rayleigh, matrixElement]
  exact congrArg (fun r : ℝ => (⟪x.val, (op q).op x⟫_ℂ).re / r ^ 2) hn

/-- Symmetry-related states have zero signed gap even outside an eigenbasis. -/
@[chemlib_simp] theorem symmetryGap (g : G) :
    transitionEnergy q x (act q x ρ s g) = (0 : Quantity Energy) := by
  rw [transitionEnergy, orbitRayleigh]
  chemlib_units

section Blocks

variable [Fintype G] {A B : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  (α : Representation ℂ G A) (β : Representation ℂ G B)

include s in
omit [FiniteDimensional ℂ B] in
/-- Finite character projection stays in the graph of an unbounded Hamiltonian. -/
theorem projectedGraph :
    ∃ z : (op q).domain, z.val = salc β ρ y.val ∧
      (op q).op z = salc β ρ ((op q).op y) := by
  refine ⟨∑ g : G, weight β g • act q y ρ s g, ?_, ?_⟩
  · simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, act, salc,
      LinearMap.sum_apply, LinearMap.smul_apply]
  · simp only [map_sum, map_smul, act, s.commute, salc,
      LinearMap.sum_apply, LinearMap.smul_apply]

variable [Invertible (Nat.card G : ℂ)] [α.IsIrreducible] [β.IsIrreducible]

include s in
/-- An admissible state in one symmetry sector stays there under the Hamiltonian. -/
theorem preservesSector (hy : y.val ∈ LinearMap.range (salc β ρ)) :
    (op q).op y ∈ LinearMap.range (salc β ρ) := by
  obtain ⟨z, hz, he⟩ := projectedGraph q y ρ s β
  have h : z = y := by
    apply Subtype.ext
    rw [hz]
    obtain ⟨v, hv⟩ := hy
    rw [← hv]
    exact LinearMap.congr_fun (idempotent β ρ) v
  exact ⟨(op q).op y, he.symm.trans (congrArg (op q).op h)⟩

include s in
/-- Inequivalent irreducible sectors have zero off-diagonal Hamiltonian blocks. -/
theorem blockDiagonal [IsEmpty (α.Equiv β)] (hx : x.val ∈ LinearMap.range (salc α ρ))
    (hy : y.val ∈ LinearMap.range (salc β ρ)) :
    ⟪x.val, (op q).op y⟫_ℂ = 0 :=
  hamiltonian_zero α β ρ s.unitary 1 (fun _ => by rw [one_mul, mul_one])
    hx (preservesSector q y ρ s β hy)

end Blocks

/-- Energy-weighted line strength for a dimensionless transition amplitude. -/
def lineEnergy (a : ℂ) : Quantity Energy := ‖a‖ ^ 2 • transitionEnergy q x y

/-- The energy gap is the spectroscopic Planck energy at its signed frequency. -/
theorem transitionPlanck (p : PlanckConstant) :
    transitionEnergy q x y = (transition p (bohrFrequency q x y p) : Quantity Energy) :=
  bohr_relation q x y p

/-- A forbidden line carries no weighted energy even for a nonzero spectral gap. -/
@[chemlib_simp] theorem lineEnergy_zero : lineEnergy q x y 0 = (0 : Quantity Energy) := by
  simp [lineEnergy]

/-- The transition strength and the photon energy factor in every coherent unit system. -/
theorem lineEnergy_units (a : ℂ) (u : UnitScale) (p : PlanckConstant) :
    toUnits u (lineEnergy q x y a : Quantity Energy) =
      ‖a‖ ^ 2 * (toUnits u (planckQuantity p) * toUnits u (bohrFrequency q x y p)) := by
  rw [lineEnergy, toUnits_smul, toUnits_bohr q x y u p]

variable {P : Subgroup O3} [Fintype P] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {μ : Representation ℂ P V} {ν : Representation ℂ P W}

/-- Vanishing dipole character sum kills the weighted line, independently of the gap. -/
theorem forbiddenDipole
    (h : ∑ g : P, ν.character g * (((g⁻¹).val.val.trace : ℂ) * μ.character g⁻¹) = 0)
    (T : ((cartesianRepComplex P).tprod μ).IntertwiningMap ν)
    (d : Fin 3 → ℂ) (v : V) (f : W →ₗ[ℂ] ℂ) :
    lineEnergy q x y (f (T (d ⊗ₜ[ℂ] v))) = (0 : Quantity Energy) := by
  rw [dipole_transition_forbidden_of_char_sum_zero_complex h T]
  simp [lineEnergy]

end Chemlib.Bridges.HamiltonianSymmetryBridge
