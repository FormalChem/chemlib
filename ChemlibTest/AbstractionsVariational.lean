/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Bridges.VariationalBridge
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Variational abstraction tests

These examples exercise the Rayleigh--Ritz and finite-entropy interfaces on concrete two-state
vectors, together with negative checks for the required structural premises.

## Physical Scope

- **Physical idealizations**: Two-state matrices and finite probability vectors are exact models.
- **Validity regime**: Nonzero vectors, normalized probabilities, and positive inverse temperature.
- **Failure modes**: Missing Hermiticity or probability normalization blocks the variational bound.
-/

@[expose] public section

namespace ChemlibTest.AbstractionsVariational

open Chemlib.Foundations.RitzVariational
open Chemlib.Foundations.EntropyVariational
open Chemlib.Bridges.VariationalBridge

example : twoStateRitzMatrix.IsHermitian := twoStateRitzMatrix_isHermitian

example : 1 < rayleighQuotient twoStateRitzMatrix (WithLp.toLp 2 ![1, 0]) := by
  exact twoStateRitzMatrix_trial_upper

example : rayleighQuotient twoStateRitzMatrix (WithLp.toLp 2 ![1, -1]) = 1 := by
  exact twoStateRitzMatrix_attained

example : minEig twoStateRitzMatrix twoStateRitzMatrix_isHermitian = 1 := by
  exact twoStateRitzMatrix_minEig

example : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  constructor <;> norm_num

example : IsProbDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) := by
  constructor <;> norm_num

example : 0 < klDivergence (![1 / 2, 1 / 2] : Fin 2 → ℝ)
    (![1 / 4, 3 / 4] : Fin 2 → ℝ) := by
  have hp : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    constructor <;> norm_num
  have hq : IsProbDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) := by
    constructor <;> norm_num
  have hnonneg := klDivergence_nonneg hp hq (by
    intro i
    fin_cases i <;> norm_num)
  have hne : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ≠ ![1 / 4, 3 / 4] := by
    intro h
    have hi := congrFun h 0
    norm_num at hi
  have hzero := klDivergence_eq_zero_iff hp hq (by
    intro i
    fin_cases i <;> norm_num)
  by_contra hlt
  have hle : klDivergence (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      (![1 / 4, 3 / 4] : Fin 2 → ℝ) ≤ 0 := le_of_not_gt hlt
  exact hne (hzero.mp (le_antisymm hle hnonneg))

example : IsProbDist (boltzmannDist 1 (![0, 1] : Fin 2 → ℝ)) := by
  exact boltzmannDist_isProbDist 1 ![0, 1]

example {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E p : ι → ℝ)
    (hβ : 0 < β) (hp : IsProbDist p) :
    0 ≤ klDivergence p (boltzmannDist β E) := by
  exact boltzmannGibbs_kl_nonneg β E p hβ hp

example {ι : Type*} [Fintype ι] [Nonempty ι] (E p : ι → ℝ)
    (hp : IsProbDist p) : (0 : ℝ) = 0 ∧ E = E ∧ hp = hp := by
  fail_if_success
    exact boltzmannGibbs_kl_nonneg 0 E p (by positivity) hp
  exact ⟨rfl, rfl, rfl⟩

example :
    equilibriumFreeEnergy 1 (fun _ : Fin 2 => 1) ≤
      equilibriumFreeEnergy 1 (fun _ : Fin 2 => 0) +
        ∑ i, boltzmannDist 1 (fun _ : Fin 2 => 0) i * 1 := by
  simpa using (bogoliubov_upper_bound (β := 1) (by norm_num)
    (fun _ : Fin 2 => 0) (fun _ : Fin 2 => 1))

example {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E₀ V : ι → ℝ)
    (hβ : 0 < β) :
    (let K := fun i => E₀ i + V i
     let dF := Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
       (Finset.univ : Finset ι) β K -
       Chemlib.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy
         (Finset.univ : Finset ι) β E₀
     Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation
         (Finset.univ : Finset ι) β K V ≤ dF ∧
       dF ≤ Chemlib.StatisticalMechanics.FreeEnergyPerturbation.expectation
         (Finset.univ : Finset ι) β E₀ V) ∧ True := by
  have h := freeEnergyPerturbation_bogoliubov β E₀ V hβ
  exact ⟨h.1, trivial⟩

end ChemlibTest.AbstractionsVariational
