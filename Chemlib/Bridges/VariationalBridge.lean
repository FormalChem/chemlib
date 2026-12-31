/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.RitzVariational
public import Chemlib.Foundations.EntropyVariational
public import Chemlib.QuantumChemistry.HylleraasUndheimMacDonald
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.FreeEnergyPerturbation

/-!
# Variational domain bridges

The declarations below instantiate the finite-dimensional variational foundations at
orthonormal Hamiltonian trial frames, canonical distributions, and finite perturbations.

## Physical Scope

- **Premise structure**: Hermiticity, probability normalization, and positive inverse temperature
  remain explicit inputs.
- **Validity regime**: The finite state and trial spaces are the domains of the statements.
- **Failure modes**: Removing a normalization, positivity, or nonzero-vector premise invalidates
  the corresponding inequality.
- **Regime-independent results**: The algebraic interfaces are independent of units.
-/

@[expose] public section

namespace Chemlib.Bridges.VariationalBridge

open Set
open Chemlib.Foundations.RitzVariational
open Chemlib.Foundations.EntropyVariational
open Chemlib.QuantumChemistry.HylleraasUndheimMacDonald

noncomputable section

/-- The projected Hamiltonian obeys the Rayleigh--Ritz lower bound. -/
theorem quantumHamiltonian_rayleigh_bound {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [Nonempty m] (P : TrialFrame ℝ n m)
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ m} (hx : x ≠ 0) :
    minEig (projectedHamiltonian P A)
        (Matrix.isHermitian_conjTranspose_mul_mul P.columns hA) ≤
      rayleighQuotient (projectedHamiltonian P A) x := by
  exact rayleighQuotient_ge_minEig
    (Matrix.isHermitian_conjTranspose_mul_mul P.columns hA) hx

/-- Nested trial frames give the Ritz ordering furnished by the
Hylleraas--Undheim--MacDonald theorem. -/
theorem quantumHamiltonian_subspace_nesting {n m l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l] [Nonempty m] (P : TrialFrame ℝ n m)
    (Q : TrialFrame ℝ n l) {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hV : trialSpace P ≤ trialSpace Q) :
    sInf (subspaceValues A (trialSpace Q)) ≤ sInf (subspaceValues A (trialSpace P)) := by
  have hne_n : Nonempty n := by
    by_contra hn
    have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    obtain ⟨i⟩ := (inferInstance : Nonempty m)
    have hdiag : (Matrix.conjTranspose P.columns * P.columns) i i =
        (1 : Matrix m m ℝ) i i := by
      rw [P.orthonormal]
    have huniv : (Finset.univ : Finset n) = ∅ :=
      Finset.univ_eq_empty_iff.mpr hEmpty
    rw [Matrix.mul_apply, huniv] at hdiag
    have hzero_one : (0 : ℝ) = 1 := by
      simpa only [Finset.sum_empty, Matrix.one_apply, ite_true] using hdiag
    exact zero_ne_one hzero_one
  obtain ⟨i⟩ := (inferInstance : Nonempty m)
  let c : m → ℝ := Pi.single i 1
  have hc : c ≠ 0 := by
    intro h
    have hi := congrFun h i
    have hcontra : (1 : ℝ) = 0 := by
      simpa only [c, Pi.single_eq_same, Pi.zero_apply] using hi
    exact one_ne_zero hcontra
  let v : n → ℝ := Matrix.mulVec P.columns c
  have hv : v ≠ 0 := by
    intro hzero
    have hcv : c = 0 := by
      calc
        c = Matrix.mulVec (1 : Matrix m m ℝ) c := (Matrix.one_mulVec c).symm
        _ = Matrix.mulVec (Matrix.conjTranspose P.columns * P.columns) c := by
          rw [P.orthonormal]
        _ = Matrix.mulVec (Matrix.conjTranspose P.columns)
            (Matrix.mulVec P.columns c) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [v, hzero]
    exact hc hcv
  have hmem : v ∈ trialSpace P := by
    change v ∈ LinearMap.range P.columns.mulVecLin
    refine ⟨c, ?_⟩
    simp [v]
  exact (rayleighQuotient_subspace_anti hA hV ⟨v, hmem, hv⟩).2

/-- A stationary projected Rayleigh quotient is the corresponding Ritz eigenvector. -/
theorem quantumHamiltonian_minimizer {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    (P : TrialFrame ℝ n m) (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ m} (hx : x ≠ 0)
    (hs : ∀ v : EuclideanSpace ℝ m,
      HasDerivAt (fun t : ℝ =>
        rayleighQuotient (projectedHamiltonian P A) (x + t • v)) 0 0) :
    rayleighQuotient (projectedHamiltonian P A) x =
        minEig (projectedHamiltonian P A)
          (Matrix.isHermitian_conjTranspose_mul_mul P.columns hA) ↔
      (projectedHamiltonian P A).toEuclideanLin x =
        (minEig (projectedHamiltonian P A)
          (Matrix.isHermitian_conjTranspose_mul_mul P.columns hA) : ℝ) • x := by
  exact rayleighQuotient_eq_minEig_iff
    (Matrix.isHermitian_conjTranspose_mul_mul P.columns hA) hx hs

theorem boltzmannDist_eq_boltz {ι : Type*} [Fintype ι]
    (β : ℝ) (E : ι → ℝ) :
    boltzmannDist β E = Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz β E := by
  have hZ : partitionFn β E = Chemlib.StatisticalMechanics.BoltzmannGibbs.Z β E := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  funext i
  unfold boltzmannDist Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz
  rw [hZ]
  congr 1
  ring_nf

/-- The canonical domain's Gibbs inequality is the relative-entropy inequality. -/
theorem boltzmannGibbs_kl_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E p : ι → ℝ) (hβ : 0 < β) (hp : IsProbDist p) :
    0 ≤ klDivergence p (boltzmannDist β E) := by
  rw [boltzmannDist_eq_boltz]
  apply Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
  · exact hp.1
  · exact fun i => Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_pos β E hβ i
  · exact hp.2
  · exact Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one β E hβ

/-- Equality in the canonical domain's Gibbs inequality identifies the trial distribution. -/
theorem boltzmannGibbs_kl_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E p : ι → ℝ) (hβ : 0 < β) (hp : IsProbDist p) :
    klDivergence p (boltzmannDist β E) = 0 ↔
      p = boltzmannDist β E := by
  rw [boltzmannDist_eq_boltz]
  unfold klDivergence
  apply Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff
  · exact hp.1
  · exact fun i => Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_pos β E hβ i
  · exact hp.2
  · exact Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one β E hβ

theorem freeEnergy_eq_equilibriumFreeEnergy {ι : Type*} [Fintype ι]
    (β : ℝ) (E : ι → ℝ) :
    Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
        (Finset.univ : Finset ι) β E = equilibriumFreeEnergy β E := by
  simp [Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy,
    Chemlib.StatisticalMechanics.FinsetEnsemble.freeEnergy,
    Chemlib.StatisticalMechanics.FinsetEnsemble.partition, equilibriumFreeEnergy,
    partitionFn]

theorem expectation_eq_boltzmann_sum {ι : Type*} [Fintype ι]
    (β : ℝ) (E₀ V : ι → ℝ) :
    Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation
        (Finset.univ : Finset ι) β E₀ V = ∑ i, boltzmannDist β E₀ i * V i := by
  simp [Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation,
    Chemlib.StatisticalMechanics.FinsetEnsemble.expectation,
    Chemlib.StatisticalMechanics.FinsetEnsemble.weight, boltzmannDist,
    partitionFn, Chemlib.StatisticalMechanics.FinsetEnsemble.partition]

/-- The finite perturbation interface and entropy bound are exposed together. -/
theorem freeEnergyPerturbation_bogoliubov {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E₀ V : ι → ℝ) (hβ : 0 < β) :
    Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
        (Finset.univ : Finset ι) β (fun i => E₀ i + V i) ≤
      Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
        (Finset.univ : Finset ι) β E₀ +
      Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation
        (Finset.univ : Finset ι) β E₀ V := by
  rw [freeEnergy_eq_equilibriumFreeEnergy, freeEnergy_eq_equilibriumFreeEnergy,
    expectation_eq_boltzmann_sum]
  exact bogoliubov_upper_bound hβ E₀ V

end

end Chemlib.Bridges.VariationalBridge
