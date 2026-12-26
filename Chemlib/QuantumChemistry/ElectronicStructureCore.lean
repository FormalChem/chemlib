/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianModels
public import Chemlib.QuantumChemistry.HartreeFockExistence
public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.QuantumChemistry.SlaterDeterminant
public import Chemlib.QuantumChemistry.BrillouinTheorem
public import Chemlib.QuantumChemistry.GaussianIntegrals
public import Chemlib.QuantumChemistry.PerturbationSeries

/-!
# Finite spin-orbital electronic structure core

A real spin-orbital basis with an occupied/virtual partition.

## Physical scope

- **Physical idealizations**: Finite real spin-orbital basis with `n` occupied and `m`
  virtual orbitals; one- and two-electron integrals define a symmetric bilinear
  many-electron Hamiltonian on the antisymmetric exterior-power state space, with
  occupied–virtual orbital rotations and Brillouin stationarity.
- **Validity regime**: Finite basis dimensions; symmetric `H` whose coupling equals the
  Hermitian Fock matrix and an antisymmetrized ERI tensor; stationarity is equivalent to a
  vanishing occupied–virtual Fock block, and compressed canonical perturbation theory requires
  a nondegenerate spectral gap.
- **Failure modes**: Non-stationary references, degenerate levels (zero gaps), truncated
  bases violating the variational bound, and non-Hermitian effective Hamiltonians lie
  outside the stated assumptions.
- **Regime-independent results**: `stationary_iff_zero_block`, `rotation_response`,
  `reference_coordinates`, `occupied_rotation`, `gaussian_entries`,
  `canonical_corrections` and `twoOrbital`.
-/

@[expose] public section

namespace Chemlib.QuantumChemistry.ElectronicStructureCore

open BrillouinTheorem SlaterDeterminant GaussianIntegrals
open scoped Topology

noncomputable section

/-- The ERIs use the antisymmetrized convention of the upstream Fock contraction.
The single-substitution rule is independent of stationarity. -/
structure FiniteBasisSystem (n m : ℕ) where
  /-- One-electron core Hamiltonian matrix in the finite spin-orbital basis. -/
  hCore : Matrix (Orb n m) (Orb n m) ℝ
  /-- Antisymmetrized two-electron repulsion integral tensor. -/
  eri : Orb n m → Orb n m → Orb n m → Orb n m → ℝ
  /-- Bilinear many-electron Hamiltonian form on the antisymmetric exterior-power state space. -/
  H : Hamiltonian n m
  symmetric : ∀ x y, H x y = H y x
  rule : ∀ a r, coupling H a r = fock hCore eri (.inl a) (.inr r)
  hermitian : (fock hCore eri).IsHermitian

variable {n m : ℕ} (S : FiniteBasisSystem n m)

/-- Fock matrix induced by the one- and two-electron integrals of `S`. -/
def fockMatrix := fock S.hCore S.eri

/-- Expectation value of `S.H` on the single-determinant reference state. -/
def referenceEnergy := S.H (reference n m) (reference n m)

/-- Single-excitation orbital-rotation coupling matrix element. -/
def rotationCoupling := coupling S.H

/-- First-order stationarity of the reference energy under occupied–virtual orbital rotations. -/
def Stationary : Prop := ∀ a r, HasDerivAt (energy S.H a r) 0 0

/-- Construct `BrillouinTheorem.ModelAssumptions` from a stationary finite-basis system. -/
def toBrillouin (h : Stationary S) : BrillouinTheorem.ModelAssumptions n m :=
  ⟨S.H, S.symmetric, S.hCore, S.eri, S.rule, S.hermitian, h⟩

theorem stationary_iff_zero_block :
    Stationary S ↔ (fockMatrix S).submatrix Sum.inl Sum.inr = 0 := by
  constructor
  · intro h
    exact (couplings_iff_zero_block (toBrillouin S h)).mp (brillouin (toBrillouin S h))
  · intro h a r
    rw [stationary_iff_coupling_zero _ S.symmetric, S.rule]
    exact congrFun (congrFun h a) r

theorem rotation_response (a : Fin n) (r : Fin m) :
    energy S.H a r 0 = referenceEnergy S ∧
    HasDerivAt (energy S.H a r) (2 * rotationCoupling S a r) 0 ∧
    rotationCoupling S a r = fockMatrix S (.inl a) (.inr r) := by
  refine ⟨?_, energy_derivative _ S.symmetric a r, S.rule a r⟩
  rw [energy, rotation_zero, referenceEnergy]

/-- Coordinates of the reference determinant in any finite occupation basis. -/
theorem reference_coordinates (n m : ℕ)
    (b : OrthonormalBasis (Fin (Fintype.card (Orb n m))) ℝ (Space n m))
    (s : Set.powersetCard (Fin (Fintype.card (Orb n m))) n) :
    occupationVector b (reference n m) s = amplitude ℝ (occupiedBasis b s) occupied :=
  occupation_coefficient_eq_det b occupied s

theorem occupied_rotation {U : Matrix (Fin n) (Fin n) ℝ}
    (hu : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let ψ := slater ℝ (mixOrbitals (occupied (m := m)) U)
    ψ = U.det • reference n m ∧
      Submodule.span ℝ {ψ} = Submodule.span ℝ {reference n m} ∧
      S.H ψ ψ = referenceEnergy S := by
  intro ψ
  obtain ⟨he, hd⟩ := orthogonal_sign
    ((EuclideanSpace.basisFun (Orb n m) ℝ).reindex (Fintype.equivFin _)) occupied hu
  change ψ = U.det • reference n m at he
  refine ⟨he, ?_⟩
  rw [he]
  have hu' : IsUnit U.det := by rcases hd with h | h <;> simp [h]
  refine ⟨Submodule.span_singleton_smul_eq hu' _, ?_⟩
  rcases hd with h | h <;> simp [h, referenceEnergy]

/-- Gaussian overlap matrix before orthogonalization, with common positive exponent. -/
def overlapMatrix (a : ℝ) (x : Orb n m → ℝ) : Matrix (Orb n m) (Orb n m) ℝ :=
  Matrix.of fun i j => overlap1D a a (x i) (x j) 0 0

theorem gaussian_entries {a : ℝ} (ha : 0 < a) (x : Orb n m → ℝ) (i j : Orb n m) :
    0 < overlapMatrix a x i j ∧ overlapMatrix a x i j = overlapMatrix a x j i := by
  simp only [overlapMatrix, Matrix.of_apply, overlap_ss_1D ha ha, ssFactor1D]
  constructor
  · positivity
  · rw [show (x i - x j)^2 = (x j - x i)^2 by ring]

/-- A compressed canonical Fock problem, one occupied orbital and the virtual space.
The residual interaction is given in the same coordinates. -/
def orbitalSeries (a : Fin n) (ε : Orb n m → ℝ)
    (gap : ∀ r, ε (.inl a) < ε (.inr r)) (d : ℝ) (v : Fin m → ℂ)
    (W : Matrix (Fin m) (Fin m) ℂ) (hw : W.IsHermitian) :
    PerturbationSeries.ModelAssumptions m :=
  ⟨ε (.inl a), fun r => ε (.inr r), fun r => (gap r).ne', d, v, W, hw⟩

theorem canonical_corrections (a : Fin n) (ε : Orb n m → ℝ)
    (hc : fockMatrix S = Matrix.diagonal ε) (gap : ∀ r, ε (.inl a) < ε (.inr r))
    (d : ℝ) (v : Fin m → ℂ) (W : Matrix (Fin m) (Fin m) ℂ) (hw : W.IsHermitian) :
    let P := orbitalSeries a ε gap d v W hw
    let idx : Option (Fin m) → Orb n m := fun i => i.elim (.inl a) Sum.inr
    (∀ i j, P.unperturbedMatrix i j = (fockMatrix S (idx i) (idx j) : ℂ)) ∧
    (∀ r, (P.level r : ℂ) - P.base ≠ 0) ∧
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin m → ℂ), AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, P.Eigenpair t (e t) (w t)) ∧ HasDerivAt e (d : ℂ) 0 ∧
      iteratedDeriv 2 e 0 / 2 =
        -∑ r, (Complex.normSq (v r) : ℂ) / ((ε (.inr r) : ℂ) - ε (.inl a)) ∧
      (iteratedDeriv 2 e 0 / 2).re ≤ 0 := by
  intro P idx
  obtain ⟨e, w, he, hw', _, h0, h⟩ := P.analytic_eigenpair
  refine ⟨?_, P.gap_ne_zero, e, w, he, h, P.first_order hw' h0 h,
    P.second_order hw' h0 h, P.ground_second_order hw' h0 h gap⟩
  intro i j
  rw [hc]
  cases i <;> cases j <;>
    simp [P, idx, orbitalSeries, PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Matrix.diagonal_apply, apply_ite]
  split <;> grind

theorem twoOrbital :
    ∃ S : FiniteBasisSystem 1 1, Stationary S ∧ referenceEnergy S = -1 ∧
      S.eri (.inl 0) (.inr 0) (.inl 0) (.inr 0) = 1 ∧
      (fockMatrix S).submatrix Sum.inl Sum.inr = 0 ∧
      fockMatrix S (.inr 0) (.inr 0) - fockMatrix S (.inl 0) (.inl 0) = 3 := by
  obtain ⟨M, _, _, hg, he, _, hgap⟩ := twoOrbital_fock_witness
  let A : FiniteBasisSystem 1 1 := ⟨M.h, M.g, M.H, M.symmetric, M.rule, M.hermitian⟩
  exact ⟨A, M.stationary, he, hg, (stationary_iff_zero_block A).mp M.stationary, hgap 0 0⟩

end
end Chemlib.QuantumChemistry.ElectronicStructureCore

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.ElectronicStructureCore

open BrillouinTheorem

variable {n m : ℕ} (S : FiniteBasisSystem n m) (a : Fin n) (r : Fin m)

/-- Dimensional reference energy of a finite basis model. -/
def referenceQuantity : Quantity Energy := ⟨referenceEnergy S⟩

/-- At zero rotation the trial energy is the reference energy. -/
@[chemlib_simp] theorem rotationReference :
    (⟨energy S.H a r 0⟩ : Quantity Energy) = referenceQuantity S :=
  Quantity.ext (rotation_response S a r).1

/-- Stationarity removes the occupied-virtual response in every system of units. -/
@[chemlib_simp] theorem stationaryResponse (u : UnitScale) (h : Stationary S) :
    toUnits u (⟨rotationCoupling S a r⟩ : Quantity Energy) = 0 := by
  rw [(rotation_response S a r).2.2]
  have hz := congrFun (congrFun ((stationary_iff_zero_block S).mp h) a) r
  change fockMatrix S (.inl a) (.inr r) = 0 at hz
  rw [hz]
  change toUnits u (0 : Quantity Energy) = 0
  chemlib_units

end Chemlib.QuantumChemistry.ElectronicStructureCore

namespace Chemlib.QuantumChemistry.ElectronicStructureCore

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises
open HartreeFockExistence

/-- Thermal weight exponent for a reference determinant. -/
noncomputable def reducedReference {n m : ℕ} (S : FiniteBasisSystem n m)
    (k : BoltzmannConstant) (t : PositiveTemperature) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (referenceQuantity S / molecularThermalEnergyQuantity k t)

/-- A reference matching a feasible orbital frame bounds the optimized energy from above. -/
theorem optimized_le_reference {n m : ℕ} (S : FiniteBasisSystem n m)
    (h : Matrix (Fin m) (Fin m) ℂ) (V : Fin m → Fin m → Fin m → Fin m → ℂ)
    (C : Matrix (Fin m) (Fin n) ℂ) (hc : C ∈ Stiefel m n) (hn : n ≤ m)
    (he : hfEnergy h V C = referenceEnergy S) :
    ∃ D ∈ Stiefel m n, hfEnergy h V D ≤ (referenceQuantity S).value := by
  obtain ⟨D, hd, hmin⟩ := exists_hfEnergy_minimizer h V hn
  exact ⟨D, hd, (hmin hc).trans_eq he⟩

/-- The reference determinant bounds the thermal exponent from below by the ground estimate. -/
theorem reducedReference_lower {n m : ℕ} (S : FiniteBasisSystem n m)
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x : (op q).domain) (hx : x.val ≠ 0) (k : BoltzmannConstant) (t : PositiveTemperature)
    (hs : referenceEnergy S = rayleigh q x) :
    groundEnergy q / (k.kB * t.T) ≤ (reducedReference S k t).value := by
  change _ ≤ referenceEnergy S / (k.kB * t.T)
  rw [hs]
  exact div_le_div_of_nonneg_right (rayleigh_lower_bound q x hx) (mul_pos k.kB_pos t.T_pos).le

end Chemlib.QuantumChemistry.ElectronicStructureCore

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open QuantumHamiltonianSystem Matrix
open scoped InnerProductSpace

variable {n m : ℕ}

/-- Occupied and virtual orbitals together form the full Fock space. -/
structure FockOperatorSystem (n m : ℕ) where
  /-- Electronic integrals and the real symmetric Fock contraction. -/
  basis : ElectronicStructureCore.FiniteBasisSystem n m

namespace FockOperatorSystem

open ElectronicStructureCore

variable (q : FockOperatorSystem n m)

/-- Reindex both orbital sectors before extending scalars. -/
def system : MatrixSystem (n + m) where
  matrix i j := (fockMatrix q.basis (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) : ℂ)
  hermitian := by
    apply IsHermitian.ext
    intro i j
    have h := q.basis.hermitian.apply (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    simpa [fockMatrix] using congrArg Complex.ofReal h

/-- Hermitian occupied block in the original occupied coordinates. -/
def occupied : MatrixSystem n :=
  ⟨q.system.matrix.submatrix (Fin.castAdd m) (Fin.castAdd m),
    q.system.hermitian.submatrix _⟩

instance [Nonempty (Fin n)] :
    QuantumHamiltonianSystem (FockOperatorSystem n m) (EuclideanSpace ℂ (Fin (n + m))) :=
  letI : Nonempty (Fin (n + m)) :=
    Nonempty.map (Fin.castAdd m) (inferInstance : Nonempty (Fin n))
  realizeSystem system

/-- Every real orbital eigenpair survives the complex embedding. -/
theorem eigenpair (v : BrillouinTheorem.Orb n m → ℝ) (e : ℝ)
    (h : fockMatrix q.basis *ᵥ v = e • v) :
    q.system.matrix *ᵥ (fun i => (v (finSumFinEquiv.symm i) : ℂ)) =
      (e : ℂ) • (fun i => (v (finSumFinEquiv.symm i) : ℂ)) := by
  funext i
  have he := congrArg Complex.ofReal (congrFun h (finSumFinEquiv.symm i))
  simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Pi.smul_apply,
    smul_eq_mul] at he ⊢
  rw [← he]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)

/-- Every eigenvalue of the original real Fock matrix has a nonzero complex eigenvector. -/
theorem orbital_eigenvalue (j : BrillouinTheorem.Orb n m) :
    ∃ v : Fin (n + m) → ℂ, v ≠ 0 ∧
      q.system.matrix *ᵥ v = (q.basis.hermitian.eigenvalues j : ℂ) • v := by
  let u := q.basis.hermitian.eigenvectorBasis j
  refine ⟨fun i => (u (finSumFinEquiv.symm i) : ℂ), ?_,
    q.eigenpair u _ (q.basis.hermitian.mulVec_eigenvectorBasis j)⟩
  intro h
  apply q.basis.hermitian.eigenvectorBasis.orthonormal.ne_zero j
  ext i
  have hi := congrFun h (finSumFinEquiv i)
  simpa [u] using hi

end FockOperatorSystem

end Chemlib.QuantumChemistry.Operators

end
