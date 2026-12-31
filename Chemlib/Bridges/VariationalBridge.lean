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
theorem quantumHamiltonian_rayleigh_bound {n m : Type*} [Fintype n] [DecidableEq n]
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
theorem quantumHamiltonian_subspace_nesting {K n m l : Type*} [RCLike K]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l] (P : TrialFrame K n m) (Q : TrialFrame K n l)
    {A : Matrix n n K} (hA : A.IsHermitian)
    (hV : trialSpace P ≤ trialSpace Q) (k : Fin (Fintype.card m)) :
    ∃ j : Fin (Fintype.card l), j.val = k.val ∧
      ritzEnergy Q hA j ≤ ritzEnergy P hA k := by
  have h := ritz_monotone P Q hA hV k
  exact ⟨_, rfl, h⟩

/-- A stationary projected Rayleigh quotient is the corresponding Ritz eigenvector. -/
theorem quantumHamiltonian_minimizer {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ}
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

private theorem boltzmann_match {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) :
    boltzmannDist β E = Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz β E := by
  have hZ : partitionFn β E = Chemlib.StatisticalMechanics.BoltzmannGibbs.Z β E := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  funext i
  unfold boltzmannDist Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz
  rw [hZ]
  congr 1
  ring

/-- The canonical domain's Gibbs inequality is the relative-entropy inequality. -/
theorem boltzmannGibbs_kl_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E p : ι → ℝ) (hβ : 0 < β) (hp : IsProbDist p) :
    0 ≤ klDivergence p (boltzmannDist β E) := by
  rw [boltzmann_match]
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
  rw [boltzmann_match]
  apply Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff
  · exact hp.1
  · exact fun i => Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_pos β E hβ i
  · exact hp.2
  · exact Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one β E hβ

/-- The finite perturbation interface and entropy bound are exposed together. -/
theorem freeEnergyPerturbation_bogoliubov {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E₀ V : ι → ℝ) (hβ : 0 < β) :
    (let K := fun i => E₀ i + V i
     let dF := Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
       (Finset.univ : Finset ι) β K -
       Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
         (Finset.univ : Finset ι) β E₀
     Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation
         (Finset.univ : Finset ι) β K V ≤ dF ∧
       dF ≤ Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation
         (Finset.univ : Finset ι) β E₀ V) ∧
      equilibriumFreeEnergy β (fun i => E₀ i + V i) ≤
        equilibriumFreeEnergy β E₀ +
          ∑ i, boltzmannDist β E₀ i * V i := by
  constructor
  · have h := Chemlib.StatisticalMechanics.FreeEnergyPerturbation.gibbs_bogoliubov
        (s := (Finset.univ : Finset ι)) Finset.univ_nonempty hβ E₀ V
    exact ⟨h.1, h.2.1⟩
  · exact bogoliubov_upper_bound hβ E₀ V

end

end Chemlib.Bridges.VariationalBridge
