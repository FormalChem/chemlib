module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.QuantumModelInstances
public import Chemlib.StatisticalMechanics.RigidRotor
public import Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi
public import Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection

/-!
# Rotational levels, dressed states and symmetry selection
-/

@[expose] public section

noncomputable section

namespace Chemlib.Bridges

open QuantumChemistry.Operators QuantumChemistry.Operators.QuantumHamiltonianSystem
open SpectroscopyAndPhotochemistry StatisticalMechanics.RigidRotor
open Chemlib.Foundations.Premises
open scoped InnerProductSpace

/-- One coordinate per rotational quantum number, without magnetic multiplicity. -/
structure RigidRotorHamiltonian where
  /-- Rotational energy constant. -/
  B : ℝ
  /-- Positive rotational spacing scale. -/
  positive : 0 < B

namespace RigidRotorHamiltonian

variable (q : RigidRotorHamiltonian)

/-- Rotational levels are ordered by angular momentum. -/
theorem minimum (j : ℕ) : rotorLevel q.B 0 ≤ rotorLevel q.B j :=
  (rotorLevel_strictMono q.positive).monotone (Nat.zero_le _)

/-- Unbounded diagonal rotor on the maximal multiplier domain. -/
def system : SemiboundedObservable Diagonal.Space :=
  ⟨Diagonal.observable (rotorLevel q.B), rotorLevel q.B 0, Diagonal.lower_bound q.minimum⟩

instance : QuantumHamiltonianSystem RigidRotorHamiltonian Diagonal.Space :=
  realizeSystem system

/-- The zero angular momentum state has zero rotational energy. -/
theorem ground : groundEnergy q = 0 :=
  (Diagonal.groundEnergyInf_eq 0 q.minimum).trans (rotorLevel_zero q.B)

end RigidRotorHamiltonian

/-- Rotating-frame two-level parameters in units of reduced Planck action. -/
structure TwoLevelRabiHamiltonian where
  /-- Signed laser detuning. -/
  Δ : ℝ
  /-- Rabi coupling. -/
  Ω : ℝ

namespace TwoLevelRabiHamiltonian

open TwoLevelRabi

variable (q : TwoLevelRabiHamiltonian)

/-- The Hermitian generator of the driven two-level equations. -/
def system : MatrixSystem 2 :=
  ⟨hamiltonian q.Ω q.Δ, hamiltonian_isHermitian q.Ω q.Δ⟩

instance : QuantumHamiltonianSystem TwoLevelRabiHamiltonian (EuclideanSpace ℂ (Fin 2)) :=
  realizeSystem system

/-- Both dressed levels, also valid at zero detuning and zero drive. -/
theorem spectrum :
    groundEnergy q = -(effectiveFrequency q.Ω q.Δ / 2) ∧
      ∃ i, q.system.hermitian.eigenvalues i = effectiveFrequency q.Ω q.Δ / 2 := by
  apply twoLevelSpectrum q.system _ (by unfold effectiveFrequency; positivity)
  · simp [system, hamiltonian, Matrix.trace, Fin.sum_univ_two]
    ring
  · rw [← Complex.ofReal_pow, div_pow, effectiveFrequency, Real.sq_sqrt (by positivity)]
    simp [system, hamiltonian, Matrix.det_fin_two]
    ring

/-- Dressed energy separation equals the generalized angular frequency. -/
theorem gap : ∃ i, q.system.hermitian.eigenvalues i - groundEnergy q =
    effectiveFrequency q.Ω q.Δ := by
  obtain ⟨h, i, hi⟩ := q.spectrum
  exact ⟨i, by rw [h, hi]; ring⟩

end TwoLevelRabiHamiltonian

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

namespace SpectralLines

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain) (p : PlanckConstant)

/-- A zero-frequency line connects equal trial energies. -/
theorem zero_iff : (bohrFrequency q x y p).value = 0 ↔ rayleigh q y = rayleigh q x := by
  change (rayleigh q y - rayleigh q x) / p.h = 0 ↔ _
  simp [div_eq_zero_iff, p.h_pos.ne', sub_eq_zero]

/-- Emission reverses the sign of the absorption frequency. -/
theorem reverse : (bohrFrequency q y x p).value = -(bohrFrequency q x y p).value := by
  change (rayleigh q x - rayleigh q y) / p.h = -((rayleigh q y - rayleigh q x) / p.h)
  rw [← neg_div, neg_sub]

/-- Ritz combination principle for signed lines. -/
theorem combination (z : (op q).domain) :
    (bohrFrequency q x y p).value + (bohrFrequency q y z p).value =
      (bohrFrequency q x z p).value := by
  change (rayleigh q y - rayleigh q x) / p.h + (rayleigh q z - rayleigh q y) / p.h =
    (rayleigh q z - rayleigh q x) / p.h
  rw [← add_div, add_comm, sub_add_sub_cancel]

/-- An initial state at the lower bound gives a nonnegative frequency. -/
theorem from_ground (hx : rayleigh q x = groundEnergy q) (hy : y.val ≠ 0) :
    0 ≤ (bohrFrequency q x y p).value :=
  div_nonneg (upward_ground q x y hy hx) p.h_pos.le

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Signed energy obtained from the sum of two successive line frequencies. -/
def ritzEnergy (z : (op q).domain) : Quantity Energy :=
  Quantity.cast (by dim_eq) (planckQuantity p *
    (bohrFrequency q x y p + bohrFrequency q y z p))

/-- The intermediate level cancels from the combined photon energy. -/
@[chemlib_simp] theorem ritzEnergy_eq (z : (op q).domain) :
    ritzEnergy q x y p z = transitionEnergy q x z := by
  have h : bohrFrequency q x y p + bohrFrequency q y z p = bohrFrequency q x z p :=
    Quantity.ext (combination q x y p z)
  rw [ritzEnergy, h, bohr_relation q x z p]

/-- The Ritz sum recovers the direct energy gap in every coherent unit system. -/
theorem combination_units (u : UnitScale) (z : (op q).domain) :
    toUnits u (planckQuantity p) *
      (toUnits u (bohrFrequency q x y p) + toUnits u (bohrFrequency q y z p)) =
        toUnits u (transitionEnergy q x z : Quantity Energy) := by
  rw [← ritzEnergy_eq q x y p z, ritzEnergy]
  chemlib_units

end SpectralLines

end Chemlib.Bridges
