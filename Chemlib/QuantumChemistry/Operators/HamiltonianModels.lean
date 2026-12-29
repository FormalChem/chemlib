/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.Operators.SpectralBridge
public import Chemlib.QuantumChemistry.VariationalPrinciple
/-!
# Concrete lower-bounded Hamiltonians and transition energies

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

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators
section

open scoped InnerProductSpace
open QuantumHamiltonianSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric operator with a lower bound on its normalized form. -/
structure SemiboundedObservable (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Observable with its dense domain. -/
  observable : DenselyDefinedSymmetricOp H
  /-- Lower estimate on normalized states. -/
  bound : ℝ
  /-- Certificate of semiboundedness. -/
  bounded : ∀ x : observable.domain, ‖x.val‖ = 1 → bound ≤ (⟪x.val, observable.op x⟫_ℂ).re

/-- Use the variational infimum even when no minimum is attained. -/
instance : QuantumHamiltonianSystem (SemiboundedObservable H) H where
  op q := q.observable
  energyLowerBound q := groundEnergyInf q.observable.toPMap
  lowerBound q x := by
    rw [q.observable.symmetric x x]
    by_cases hx : x.val = 0
    · simp [hx]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
      (q.observable.rayleigh_lower_bound q.bounded x hx)

/-- A finite Hermitian Hamiltonian in an orthonormal basis. -/
structure MatrixSystem (n : ℕ) where
  /-- Matrix in energy coordinates. -/
  matrix : Matrix (Fin n) (Fin n) ℂ
  /-- Hermiticity certificate. -/
  hermitian : matrix.IsHermitian

/-- A bounded self-adjoint operator on its full domain is bounded below by minus its norm. -/
def boundedSystem (A : selfAdjoint (H →L[ℂ] H)) : SemiboundedObservable H where
  observable :=
    { domain := ⊤
      dense := by simp
      op := A.val.toLinearMap.comp (⊤ : Submodule ℂ H).subtype
      symmetric := fun x y => (show IsSelfAdjoint A.val from A.property).isSymmetric x.val y.val }
  bound := -‖A.val‖
  bounded := by
    intro x hx
    change -‖A.val‖ ≤ (⟪x.val, A.val x.val⟫_ℂ).re
    have h : ‖⟪x.val, A.val x.val⟫_ℂ‖ ≤ ‖A.val‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      simpa only [hx, one_mul, mul_one] using
        (mul_le_mul_of_nonneg_left (A.val.le_opNorm x.val) (norm_nonneg x.val))
    exact neg_le.mp ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h))

namespace MatrixSystem

variable {n : ℕ} [Nonempty (Fin n)] (M : MatrixSystem n)

/-- Full-domain realization of the matrix operator. -/
def observable : DenselyDefinedSymmetricOp (EuclideanSpace ℂ (Fin n)) where
  domain := ⊤
  dense := by simp
  op := (VariationalPrinciple.hermOp M.matrix).comp (⊤ : Submodule ℂ _).subtype
  symmetric x y := matrix_symmetric M.hermitian x.val y.val

/-- The least eigenvalue supplies the exact quadratic form bound. -/
instance : QuantumHamiltonianSystem (MatrixSystem n) (EuclideanSpace ℂ (Fin n)) where
  op := observable
  energyLowerBound A := VariationalPrinciple.groundEnergy A.matrix A.hermitian
  lowerBound A x := by
    rw [A.observable.symmetric x x]
    by_cases hx : x.val = 0
    · simp [hx]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
      (VariationalPrinciple.rayleigh_ge_groundEnergy A.matrix A.hermitian x.val hx)

/-- The two Rayleigh quotient conventions agree on the full domain. -/
theorem trial (x : (op M).domain) :
    rayleigh M x = VariationalPrinciple.rayleigh M.matrix x.val := rfl

/-- In finite dimension the class bound is attained by a unit vector. -/
theorem minimum : ∃ x : (op M).domain, ‖x.val‖ = 1 ∧ rayleigh M x = energyLowerBound M := by
  obtain ⟨v, hv, he⟩ := VariationalPrinciple.groundEnergy_attained M.matrix M.hermitian
  exact ⟨⟨v, Submodule.mem_top⟩, hv, he⟩

section Sectors

variable {I : Type*} {dim : I → ℕ} [∀ i, Nonempty (Fin (dim i))]
  (system : ∀ i, MatrixSystem (dim i)) (i : I)

/-- The sector energy of a finite Hermitian matrix equals its least eigenvalue. -/
theorem sectorEnergy_eq :
    sectorEnergy (system i) =
      (⟨VariationalPrinciple.groundEnergy (system i).matrix (system i).hermitian⟩ :
        Quantity Energy) := by
  obtain ⟨x, hx, he⟩ := (system i).minimum
  refine le_antisymm ?_ (energyLowerBound_le_sectorEnergy (system i) x hx)
  exact (sectorEnergy_le_rayleigh (system i) x
    (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).trans_eq (Quantity.ext he)

end Sectors

end MatrixSystem

namespace Diagonal

/-- The unbounded harmonic oscillator with unit level spacing. -/
def oscillatorSystem : SemiboundedObservable Space where
  observable := observable oscillator
  bound := 1 / 2
  bounded := lower_bound (w := oscillator) fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- The abstract variational infimum recovers the half quantum. -/
@[chemlib_simp] theorem oscillatorGround : energyLowerBound oscillatorSystem = 1 / 2 :=
  oscillator_groundEnergyInf

/-- The strongly continuous diagonal group has the system operator as generator. -/
theorem oscillatorGenerator : (generator oscillator).ham = op oscillatorSystem := rfl

/-- Every oscillator level is represented by a normalized domain eigenstate. -/
theorem oscillatorLevel (n : ℕ) :
    ∃ x : (op oscillatorSystem).domain, ‖x.val‖ = 1 ∧
      (op oscillatorSystem).op x = (oscillator n : ℂ) • x.val :=
  level oscillator n

/-- Every consecutive oscillator gap equals the same energy quantum. -/
theorem oscillatorGap (n : ℕ) :
    ∃ x y : (op oscillatorSystem).domain, ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
      transitionEnergy oscillatorSystem x y = (⟨1⟩ : Quantity Energy) := by
  obtain ⟨x, hx, ex⟩ := oscillatorLevel n
  obtain ⟨y, hy, ey⟩ := oscillatorLevel (n + 1)
  refine ⟨x, y, hx, hy, ?_⟩
  rw [transitionEnergy_of_eigen _ _ _ (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)) ex ey]
  simp [oscillator]

end Diagonal

variable {Q : Type*} [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- A bounded realization preserves the quotient along every admissible orbit. -/
theorem boundedOrbit (A : selfAdjoint (H →L[ℂ] H))
    (ha : ∀ z : (op q).domain, (op q).op z = A.val z.val)
    (t : ℝ) (hy : y.val = (evolve A t).val x.val) : rayleigh q y = rayleigh q x := by
  unfold rayleigh
  rw [ha, ha, hy, norm_evolve, expectation_evolve A (Commute.refl A.val)]

/-- No Bohr frequency is accumulated between two points of a stationary energy orbit. -/
theorem boundedFrequency (A : selfAdjoint (H →L[ℂ] H))
    (ha : ∀ z : (op q).domain, (op q).op z = A.val z.val)
    (t : ℝ) (hy : y.val = (evolve A t).val x.val) (p : PlanckConstant) :
    bohrFrequency q x y p = (0 : Quantity Frequency) := by
  unfold bohrFrequency transitionEnergy
  rw [boundedOrbit q x y A ha t hy]
  chemlib_units

/-- Energy divided by action has frequency dimension. -/
theorem gapDimension : Energy - Chemlib.Foundations.Units.Action = Frequency := by
  dim_eq

/-- The physical frequency is the energy gap divided by Planck's constant. -/
@[chemlib_simp] theorem gapFrequency (p : PlanckConstant) :
    Quantity.cast gapDimension (transitionEnergy q x y / planckQuantity p) =
      (bohrFrequency q x y p : Quantity Frequency) := rfl

/-- Every upward line has positive frequency in every coherent system. -/
theorem upwardFrequency (p : PlanckConstant) (u : UnitScale) (h : rayleigh q x < rayleigh q y) :
    0 < toUnits u (bohrFrequency q x y p : Quantity Frequency) := by
  have hp := (bohrFrequency_pos_iff q x y p).mpr h
  change 0 < (bohrFrequency q x y p).value / dimScale u Frequency
  chemlib_pos

end

noncomputable section

section

open QuantumHamiltonianSystem Matrix
open scoped InnerProductSpace

/-- Realize a parameter family by an existing Hamiltonian without changing its domain. -/
@[instance_reducible]
def realizeSystem {P Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (f : P → Q) :
    QuantumHamiltonianSystem P H where
  op p := op (f p)
  energyLowerBound p := energyLowerBound (f p)
  lowerBound p := lowerBound (f p)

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
theorem ground : energyLowerBound q = q.ℏ * q.ω / 2 := by
  change groundEnergyInf (Diagonal.multiplier q.energy) = _
  rw [Diagonal.groundEnergyInf_eq 0 q.minimum]
  simp [energy, div_eq_mul_inv]

end HarmonicOscillatorHamiltonian

/-- Trace and determinant fix both levels, including the degenerate zero field. -/
theorem twoLevelSpectrum (a : MatrixSystem 2) (r : ℝ) (hr : 0 ≤ r)
    (ht : a.matrix.trace = 0) (hd : a.matrix.det = -((r : ℂ) ^ 2)) :
    energyLowerBound a = -r ∧ ∃ i, a.hermitian.eigenvalues i = r := by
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

namespace QuantumHamiltonianSystem

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- Excitation energy above the supplied bound is nonnegative. -/
theorem excitation_nonneg (hx : x.val ≠ 0) : 0 ≤ rayleigh q x - energyLowerBound q :=
  sub_nonneg.mpr (rayleigh_lower_bound q x hx)

/-- An attained lower bound minimizes the Rayleigh quotient. -/
theorem ground_minimizes (hy : y.val ≠ 0) (h : rayleigh q x = energyLowerBound q) :
    rayleigh q x ≤ rayleigh q y := h.trans_le (rayleigh_lower_bound q y hy)

/-- Excitation from a minimizing state cannot have negative energy. -/
theorem upward_ground (hy : y.val ≠ 0) (h : rayleigh q x = energyLowerBound q) :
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

end

end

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
    toUnits u (⟨energyLowerBound q⟩ : Quantity Energy) = toUnits u q.spacing / 2 := by
  rw [ground]
  change q.ℏ * q.ω / 2 / dimScale u Energy = q.ℏ * q.ω / dimScale u Energy / 2
  ring

end Chemlib.QuantumChemistry.Operators.HarmonicOscillatorHamiltonian

noncomputable section

namespace Chemlib.Bridges

open QuantumChemistry.Operators QuantumChemistry.Operators.QuantumHamiltonianSystem
open Chemlib.Foundations.Premises
open scoped InnerProductSpace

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
theorem from_ground (hx : rayleigh q x = energyLowerBound q) (hy : y.val ≠ 0) :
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

end
