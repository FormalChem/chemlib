module

public import Chemlib.QuantumChemistry.Operators.HamiltonianInstances
public import Chemlib.QuantumChemistry.SpinHalf
public import Chemlib.QuantumChemistry.ElectronicStructureCore
public import Chemlib.QuantumChemistry.HylleraasUndheimMacDonald
public import Chemlib.QuantumChemistry.DegeneratePerturbation

/-!
# Discrete spectra, orbital matrices and finite perturbations
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open QuantumHamiltonianSystem Matrix
open scoped InnerProductSpace

/-- Realize a parameter family by an existing Hamiltonian without changing its domain. -/
@[instance_reducible]
def realizeSystem {P Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (f : P → Q) :
    QuantumHamiltonianSystem P H where
  op p := op (f p)
  groundEnergy p := groundEnergy (f p)
  lowerBound p := lowerBound (f p)

instance : QuantumHamiltonianSystem Hydrogen.Atom Diagonal.Space :=
  realizeSystem Diagonal.shellSystem

/-- Shell zero in the diagonal basis corresponds to principal number one. -/
theorem hydrogenGround (a : Hydrogen.Atom) : groundEnergy a = a.E 1 :=
  Diagonal.groundEnergyInf_eq 0 (Diagonal.firstShell a)

/-- Oscillator in physical energy coordinates. -/
structure HarmonicOscillatorHamiltonian where
  /-- Angular frequency. -/
  ω : ℝ
  /-- Reduced Planck constant. -/
  ℏ : ℝ
  /-- Positive frequency. -/
  frequency : 0 < ω
  /-- Positive action scale. -/
  action : 0 < ℏ

namespace HarmonicOscillatorHamiltonian

variable (q : HarmonicOscillatorHamiltonian)

/-- Equally spaced oscillator ladder. -/
def energy (j : ℕ) := q.ℏ * q.ω * (j + 1 / 2 : ℝ)

/-- The zero point is the bottom of the ladder. -/
theorem minimum (j : ℕ) : q.energy 0 ≤ q.energy j := by
  unfold energy
  exact mul_le_mul_of_nonneg_left (by simp) (mul_pos q.action q.frequency).le

/-- Diagonal realization with its natural maximal domain. -/
def system : SemiboundedObservable Diagonal.Space :=
  ⟨Diagonal.observable q.energy, q.energy 0, Diagonal.lower_bound q.minimum⟩

instance : QuantumHamiltonianSystem HarmonicOscillatorHamiltonian Diagonal.Space :=
  realizeSystem system

/-- The oscillator vacuum has half a quantum of energy. -/
theorem ground : groundEnergy q = q.ℏ * q.ω / 2 := by
  change groundEnergyInf (Diagonal.multiplier q.energy) = _
  rw [Diagonal.groundEnergyInf_eq 0 q.minimum]
  simp [energy, div_eq_mul_inv]

end HarmonicOscillatorHamiltonian

/-- Trace and determinant fix both levels, including the degenerate zero field. -/
theorem twoLevelSpectrum (a : MatrixSystem 2) (r : ℝ) (hr : 0 ≤ r)
    (ht : a.matrix.trace = 0) (hd : a.matrix.det = -((r : ℂ) ^ 2)) :
    groundEnergy a = -r ∧ ∃ i, a.hermitian.eigenvalues i = r := by
  rw [a.hermitian.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at ht
  change (a.hermitian.eigenvalues 0 : ℂ) + ↑(a.hermitian.eigenvalues 1) = 0 at ht
  rw [← Complex.ofReal_add,
    Complex.ofReal_eq_zero] at ht
  rw [a.hermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hd
  change (a.hermitian.eigenvalues 0 : ℂ) * ↑(a.hermitian.eigenvalues 1) = -((r : ℂ) ^ 2) at hd
  rw [← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_inj] at hd
  have hs : a.hermitian.eigenvalues 0 ^ 2 = r ^ 2 := by
    linear_combination a.hermitian.eigenvalues 0 * ht - hd
  change Finset.univ.inf' Finset.univ_nonempty a.hermitian.eigenvalues = -r ∧ _
  have solve (i j : Fin 2) (hi : a.hermitian.eigenvalues i = -r)
      (hj : a.hermitian.eigenvalues j = r) (cover : ∀ k, k = i ∨ k = j) :
      Finset.univ.inf' Finset.univ_nonempty a.hermitian.eigenvalues = -r ∧
        ∃ k, a.hermitian.eigenvalues k = r := by
    refine ⟨le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans_eq hi) ?_, j, hj⟩
    apply Finset.le_inf'
    intro k _
    rcases cover k with rfl | rfl <;> linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact solve 1 0 (by linarith) h (by decide)
  · exact solve 0 1 h (by linarith) (by decide)

/-- Field components in units absorbing the magnetic moment. -/
structure PauliZeemanHamiltonian where
  /-- Transverse x field. -/
  Bx : ℝ
  /-- Transverse y field. -/
  By : ℝ
  /-- Longitudinal field. -/
  Bz : ℝ

namespace PauliZeemanHamiltonian

open SpinHalf

variable (q : PauliZeemanHamiltonian)

/-- Cartesian Pauli contraction. -/
def system : MatrixSystem 2 where
  matrix := (q.Bx : ℂ) • sigma1 + (q.By : ℂ) • sigma2 + (q.Bz : ℂ) • sigma3
  hermitian := by
    apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sigma1, sigma2, sigma3]

instance : QuantumHamiltonianSystem PauliZeemanHamiltonian (EuclideanSpace ℂ (Fin 2)) :=
  realizeSystem system

/-- Exact lower Zeeman level for arbitrary orientation. -/
theorem ground : groundEnergy q = -Real.sqrt (q.Bx ^ 2 + q.By ^ 2 + q.Bz ^ 2) := by
  apply (twoLevelSpectrum q.system _ (Real.sqrt_nonneg _) _ _).1
  · simp [system, trace, Fin.sum_univ_two, sigma1, sigma2, sigma3]
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp [system, det_fin_two, sigma1, sigma2, sigma3]
    linear_combination (q.By : ℂ) ^ 2 * Complex.I_sq

end PauliZeemanHamiltonian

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

/-- A Hermitian ambient matrix and orthonormal trial columns. -/
structure ProjectedTrialHamiltonian (n m : ℕ) where
  /-- Ambient Hamiltonian. -/
  A : MatrixSystem n
  /-- Trial subspace coordinates. -/
  P : HylleraasUndheimMacDonald.TrialFrame ℂ (Fin n) (Fin m)

namespace ProjectedTrialHamiltonian

open HylleraasUndheimMacDonald Chemlib.Foundations.CourantFischer

variable (q : ProjectedTrialHamiltonian n m)

/-- Hermiticity is preserved by compression. -/
def system : MatrixSystem m :=
  ⟨projectedHamiltonian q.P q.A.matrix,
    isHermitian_conjTranspose_mul_mul q.P.columns q.A.hermitian⟩

instance [Nonempty (Fin m)] :
    QuantumHamiltonianSystem (ProjectedTrialHamiltonian n m) (EuclideanSpace ℂ (Fin m)) :=
  realizeSystem system

private theorem bottom [Nonempty (Fin n)] (a : MatrixSystem n) :
    groundEnergy a = ascendingEigenvalue a.hermitian ⟨0, Fintype.card_pos⟩ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
  change Finset.univ.inf' Finset.univ_nonempty (fun i => a.hermitian.eigenvalues₀ (e.symm i)) =
    a.hermitian.eigenvalues₀ j.rev
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (e j.rev))).trans_eq (by simp)
  · apply Finset.le_inf'
    intro i _
    apply a.hermitian.eigenvalues₀_antitone
    simp only [Fin.le_def, Fin.val_rev, j]
    omega

/-- Restricting the trial space cannot lower the variational minimum. -/
theorem ground [Nonempty (Fin n)] [Nonempty (Fin m)] :
    groundEnergy q.A ≤ groundEnergy q := by
  change groundEnergy q.A ≤ groundEnergy q.system
  rw [bottom, bottom]
  exact exact_le_ritz q.P q.A.hermitian ⟨0, Fintype.card_pos⟩

end ProjectedTrialHamiltonian

/-- A real coupling applied to a finite Hermitian perturbation. -/
structure DegeneratePerturbedHamiltonian (n : ℕ) where
  /-- Unperturbed Hamiltonian. -/
  H₀ : MatrixSystem n
  /-- Perturbing potential. -/
  V : MatrixSystem n
  /-- Coupling strength. -/
  coupling : ℝ

namespace DegeneratePerturbedHamiltonian

variable (q : DegeneratePerturbedHamiltonian n)

/-- Finite affine Hamiltonian. -/
def system : MatrixSystem n :=
  ⟨q.H₀.matrix + (q.coupling : ℂ) • q.V.matrix,
    q.H₀.hermitian.add (q.V.hermitian.smul (by simp [IsSelfAdjoint]))⟩

instance [Nonempty (Fin n)] :
    QuantumHamiltonianSystem (DegeneratePerturbedHamiltonian n) (EuclideanSpace ℂ (Fin n)) :=
  realizeSystem system

/-- The secular operator on any degenerate eigenspace is symmetric. -/
theorem secular (D : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := D)
      (DegeneratePerturbation.compression D q.V.matrix.toEuclideanLin.toContinuousLinearMap) :=
  DegeneratePerturbation.compression_symmetric D (matrix_symmetric q.V.hermitian)

open DegeneratePerturbation Filter in
/-- Along an eigenbranch the realized operator has the branch energy near zero coupling. -/
theorem branch [Nonempty (Fin n)] (energy : ℝ → ℝ)
    (state : ℝ → EuclideanSpace ℂ (Fin n))
    (h : Eigenbranch q.H₀.matrix.toEuclideanLin.toContinuousLinearMap
      q.V.matrix.toEuclideanLin.toContinuousLinearMap energy state) :
    ∀ᶠ t in nhds (0 : ℝ),
      (op { q with coupling := t }).op ⟨state t, Submodule.mem_top⟩ =
        (energy t : ℂ) • state t := by
  filter_upwards [h] with t ht
  change (q.H₀.matrix + (t : ℂ) • q.V.matrix).toEuclideanLin (state t) = _
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact ht

end DegeneratePerturbedHamiltonian

namespace QuantumHamiltonianSystem

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- Excitation energy above the supplied bound is nonnegative. -/
theorem excitation_nonneg (hx : x.val ≠ 0) : 0 ≤ rayleigh q x - groundEnergy q :=
  sub_nonneg.mpr (rayleigh_lower_bound q x hx)

/-- Any attained ground estimate minimizes the Rayleigh quotient. -/
theorem ground_minimizes (hy : y.val ≠ 0) (h : rayleigh q x = groundEnergy q) :
    rayleigh q x ≤ rayleigh q y := h.trans_le (rayleigh_lower_bound q y hy)

/-- Excitation from a minimizing state cannot have negative energy. -/
theorem upward_ground (hy : y.val ≠ 0) (h : rayleigh q x = groundEnergy q) :
    0 ≤ (transitionEnergy q x y).value := sub_nonneg.mpr (ground_minimizes q x y hy h)

/-- The infimum bounds all witnessed eigenvalues. -/
theorem infimum_le_eigen {a : ℝ} (hx : x.val ≠ 0) (ha : (op q).op x = (a : ℂ) • x.val) :
    groundEnergyInf (op q).toPMap ≤ a :=
  (infimum_le_trial q x hx).trans_eq (rayleigh_of_eigen q x hx ha)

/-- A nonzero spectral gap excludes overlap of the two eigenstates. -/
theorem gap_orthogonal {a b : ℝ} (ha : (op q).op x = (a : ℂ) • x.val)
    (hb : (op q).op y = (b : ℂ) • y.val) (h : b - a ≠ 0) : ⟪x.val, y.val⟫_ℂ = 0 :=
  orthogonal q x y ha hb (Complex.ofReal_injective.ne (sub_ne_zero.mp h).symm)

end QuantumHamiltonianSystem

end Chemlib.QuantumChemistry.Operators

namespace Chemlib.QuantumChemistry.Operators.HarmonicOscillatorHamiltonian

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open QuantumHamiltonianSystem

/-- Physical ladder spacing, with angular frequency in inverse seconds. -/
noncomputable def spacing (q : HarmonicOscillatorHamiltonian) : Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨q.ℏ⟩ : Quantity Action) * (⟨q.ω⟩ : Quantity Frequency))

/-- Adjacent levels are separated by one quantum. -/
@[chemlib_simp] theorem adjacent_spacing (q : HarmonicOscillatorHamiltonian) (j : ℕ) :
    (⟨q.energy (j + 1) - q.energy j⟩ : Quantity Energy) = q.spacing := by
  unfold spacing energy
  rw [Nat.cast_add, Nat.cast_one]
  chemlib_units

/-- The vacuum energy remains half the measured spacing in every unit system. -/
@[chemlib_simp] theorem vacuum_units (u : UnitScale) (q : HarmonicOscillatorHamiltonian) :
    toUnits u (⟨groundEnergy q⟩ : Quantity Energy) = toUnits u q.spacing / 2 := by
  rw [ground]
  change q.ℏ * q.ω / 2 / dimScale u Energy = q.ℏ * q.ω / dimScale u Energy / 2
  ring

end Chemlib.QuantumChemistry.Operators.HarmonicOscillatorHamiltonian
