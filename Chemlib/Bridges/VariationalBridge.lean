/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.RitzVariational
public import Chemlib.Foundations.EntropyVariational
public import Chemlib.QuantumChemistry.HylleraasUndheimMacDonald
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.FreeEnergyPerturbation
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.Thermodynamics.ChemicalEquilibrium
public import Chemlib.Thermodynamics.GibbsConvexHull

/-!
# Variational domain bridges

The declarations below apply the finite-dimensional variational foundations to Hamiltonian
trial vectors, canonical distributions, and finite-energy perturbations.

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

noncomputable section

/-- A Hermitian Hamiltonian obeys the Rayleigh--Ritz lower bound. -/
theorem quantumHamiltonian_rayleigh_bound {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    minEig A hA ≤ rayleighQuotient A x := by
  exact rayleighQuotient_ge_minEig hA hx

/-- Nested Hamiltonian trial spaces have monotone Rayleigh infima. -/
theorem quantumHamiltonian_subspace_nesting {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ}
    {V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ n)} (hV : V₁ ≤ V₂)
    (h₁ : ∃ v ∈ V₁, v ≠ 0) (hbelow : BddBelow (subspaceValues A V₂)) :
    sInf (subspaceValues A V₂) ≤ sInf (subspaceValues A V₁) := by
  exact (rayleighQuotient_subspace_anti hV h₁ hbelow).2

/-- The minimum-eigenvalue stationary condition is an actual Ritz eigenvector condition. -/
theorem quantumHamiltonian_minimizer {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    (hs : ∀ v : EuclideanSpace ℝ n,
      HasDerivAt (fun t : ℝ => rayleighQuotient A (x + t • v)) 0 0) :
    rayleighQuotient A x = minEig A hA ↔
      A.toEuclideanLin x = (minEig A hA : ℝ) • x := by
  exact rayleighQuotient_eq_minEig_iff hA hx hs

/-- The canonical Gibbs inequality is relative entropy nonnegativity. -/
theorem boltzmannGibbs_kl_nonneg {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqpos : ∀ i, 0 < q i) : 0 ≤ klDivergence p q := by
  exact klDivergence_nonneg hp hq hqpos

/-- Equality in the finite canonical Gibbs inequality identifies the distribution. -/
theorem boltzmannGibbs_kl_eq_zero {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqpos : ∀ i, 0 < q i) : klDivergence p q = 0 ↔ p = q := by
  exact klDivergence_eq_zero_iff hp hq hqpos

/-- Positive temperature gives the equilibrium free-energy lower bound. -/
theorem freeEnergyPerturbation_bogoliubov {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 < β) (E₀ V : ι → ℝ) :
    equilibriumFreeEnergy β (fun i => E₀ i + V i) ≤
      equilibriumFreeEnergy β E₀ +
        ∑ i, boltzmannDist β E₀ i * V i := by
  exact bogoliubov_upper_bound hβ E₀ V

end

end Chemlib.Bridges.VariationalBridge
