/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Stoichiometry
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Species balances from integer stoichiometry

## Physical scope

Columns describe signed net changes. Real fluxes need not be realizable firing counts.
A trajectory conserves a weighted sum only when its entire velocity is accounted for.
The cycle identity assumes a single enthalpy value for each species across all reactions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Foundations

open Stoichiometry Matrix

/-- A model whose species change is the linear combination of its reaction columns. -/
class StoichiometricSystem (M : Type*) (S R : outParam Type*) [Fintype R] where
  /-- Signed species counts per reaction. -/
  ν : M → Matrix S R ℤ
  /-- Species change for given extents or rates. -/
  change : M → (R → ℝ) → S → ℝ
  /-- The model agrees with its integer balance. -/
  balance : ∀ m v, change m v = (castReal (ν m)).mulVec v

namespace StoichiometricSystem

variable {M S R : Type*} [Fintype R] [StoichiometricSystem M S R] (m : M)

/-- Independent changes add. -/
theorem change_add (v u : R → ℝ) : change m (v + u) = change m v + change m u := by
  simp only [balance, mulVec_add]

/-- Rescaling all extents rescales the change. -/
theorem change_smul (a : ℝ) (v : R → ℝ) : change m (a • v) = a • change m v := by
  simp only [balance, mulVec_smul]

/-- Zero flux gives zero change. -/
theorem change_zero : change m 0 = 0 := by simp [balance]

/-- Every change belongs to the column space. -/
theorem change_mem_stoichSubspace (v : R → ℝ) :
    change m v ∈ stoichSubspace (castReal (ν m)) :=
  ⟨v, (balance m v).symm⟩

/-- Reindexing columns and fluxes together preserves the species balance. -/
theorem change_relabel {T : Type*} [Fintype T] (e : T ≃ R) (v : R → ℝ) :
    (castReal ((ν m).submatrix id e)).mulVec (v ∘ e) = change m v := by
  rw [balance]
  funext i
  exact e.sum_comp (fun r => (ν m i r : ℝ) * v r)

variable [Fintype S]

/-- Left null vectors annihilate all allowed changes. -/
theorem conserved {w : S → ℝ} (hw : w ∈ conservationSubspace (castReal (ν m)))
    (v : R → ℝ) : dotProduct w (change m v) = 0 :=
  dotProduct_eq_zero_of_mem_conservationSubspace hw (change_mem_stoichSubspace m v)

/-- A conserved weight gives a first integral along any solution of the balance. -/
theorem conservation_on_trajectory {w : S → ℝ}
    (hw : w ∈ conservationSubspace (castReal (ν m)))
    (x : ℝ → S → ℝ) (v : ℝ → R → ℝ)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (change m (v t) i) t) (t t₀ : ℝ) :
    dotProduct w (x t) = dotProduct w (x t₀) := by
  have hd (u : ℝ) : HasDerivAt (fun s => dotProduct w (x s)) 0 u := by
    rw [← conserved m hw (v u)]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hx u i).const_mul (w i)
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t t₀

/-- Hess's law for a cycle with zero net species change. -/
theorem cycle_enthalpy_zero (h : S → ℝ) {v : R → ℝ}
    (hv : (castReal (ν m)).mulVec v = 0) :
    dotProduct (fun r => dotProduct (fun i => (ν m i r : ℝ)) h) v = 0 := by
  change ((castReal (ν m))ᵀ *ᵥ h) ⬝ᵥ v = 0
  rw [mulVec_transpose, ← dotProduct_mulVec, hv, dotProduct_zero]

end StoichiometricSystem

end Chemlib.Foundations
