/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.CRNTactics

/-! # Exact balance, conserved weights and finite network certificates -/

@[expose] public section

namespace ChemlibTest.V31TacticsCRN

open Chemlib.Kinetics Chemlib.Foundations.Stoichiometry Matrix

-- Methane, oxygen, carbon dioxide, water. Rows count C, H and O.
def methane : Matrix (Fin 3) (Fin 4) ℚ :=
  !![1, 0, -1, 0; 4, 0, 0, -2; 0, 2, -2, -1]

theorem combustion : ∃ v : Fin 4 → ℚ, (∀ i, 0 < v i) ∧
    ∀ s, ∑ i, methane s i * v i = 0 := by chemlib_crn

def transfer : ReactionNetwork (Fin 2) (Fin 2) (Fin 2) where
  complexVec := ![![2, 0], ![0, 3]]
  source := ![0, 1]
  target := ![1, 0]

theorem conserved : ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
    ∀ r, ∑ i, w i * transfer.rxnVec r i = 0 := by chemlib_crn

theorem zeroDeficiency : transfer.deficiency = 0 := by chemlib_crn

theorem rankTwo : 2 ≤ Module.finrank ℝ (LinearMap.range transfer.complexMap) := by chemlib_crn

-- Nitrogen, hydrogen, ammonia.
def ammonia : Matrix (Fin 2) (Fin 3) ℚ := !![2, 0, -1; 0, 2, -3]

theorem haberBosch : ∃ v : Fin 3 → ℚ, (∀ i, 0 < v i) ∧
    ∀ s, ∑ i, ammonia s i * v i = 0 := by chemlib_crn

-- Carbon monoxide, steam, carbon dioxide, hydrogen.
noncomputable def shift : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, -1, 0; 1, 1, -2, 0; 0, 2, 0, -2]

theorem waterGasShift : ∃ v : Fin 4 → ℝ, (∃ i, v i ≠ 0) ∧
    ∀ s, ∑ i, shift s i * v i = 0 := by chemlib_crn

-- The two basis vectors are (1,1,0) and (-3,0,1). Their sum fails positivity.
def mixed : Matrix (Fin 1) (Fin 3) ℚ := !![1, -1, 3]

theorem mixedProducts : ∃ v : Fin 3 → ℚ, (∀ i, 0 < v i) ∧
    ∀ s, ∑ i, mixed s i * v i = 0 := by chemlib_crn

def fractional : Matrix (Fin 2) (Fin 3) ℚ := !![0, 1/3, -1; 1/2, -1, 0]

theorem rationalPivot : ∃ v : Fin 3 → ℚ, (∀ i, 0 < v i) ∧
    ∀ s, ∑ i, fractional s i * v i = 0 := by chemlib_crn

def signed : Matrix (Fin 1) (Fin 2) ℚ := !![2, 3]

theorem signedFlux : ∃ v : Fin 2 → ℚ, (∃ i, v i ≠ 0) ∧
    ∀ s, ∑ i, signed s i * v i = 0 := by chemlib_crn

theorem conservedNonzero : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧
    ∀ r, ∑ i, w i * transfer.rxnVec r i = 0 := by chemlib_crn

theorem reverse : transfer.rxnVec 0 + transfer.rxnVec 1 = 0 := by chemlib_crn

theorem siphon : transfer.IsSiphon {0, 1} := by chemlib_crn

def chain : ReactionNetwork (Fin 3) (Fin 3) (Fin 2) where
  complexVec := ![![2, 0, 0], ![1, 1, 0], ![0, 0, 3]]
  source := ![0, 1]
  target := ![1, 2]

theorem chainWeights : ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧
    ∀ r, ∑ i, w i * chain.rxnVec r i = 0 := by chemlib_crn

theorem chainDeficiency : chain.deficiency = 0 := by chemlib_crn

theorem chainRank : 3 ≤ Module.finrank ℝ (LinearMap.range chain.complexMap) := by chemlib_crn

theorem reactionRank : 2 ≤ Module.finrank ℝ
    (LinearMap.range (chain.complexMap.comp chain.incidenceMap)) := by chemlib_crn

theorem sourceSiphon : chain.IsSiphon {0} := by chemlib_crn

-- A redundant balance row with a kernel whose first coordinate vanishes.
def redundant : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 2, -3; 0, 4, -6]

theorem lateNonzero : ∃ v : Fin 3 → ℚ, (∃ i, v i ≠ 0) ∧
    ∀ s, ∑ i, redundant s i * v i = 0 := by chemlib_crn

def integerColumns : StoichMatrix (Fin 2) (Fin 3) := !![2, 0, -2; 0, 2, -1]

theorem integerBalance : ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧
    ∀ s, ∑ i, castReal integerColumns s i * v i = 0 := by chemlib_crn

def full : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 1]

example : (∃ v : Fin 2 → ℚ, (∃ i, v i ≠ 0) ∧
    ∀ s, ∑ i, full s i * v i = 0) ∨ True := by
  fail_if_success (left; chemlib_crn)
  exact Or.inr trivial

example : (∃ v : Fin 2 → ℚ, (∀ i, 0 < v i) ∧
    ∀ s, ∑ i, signed s i * v i = 0) ∨ True := by
  fail_if_success (left; chemlib_crn)
  exact Or.inr trivial

example : transfer.deficiency = 1 ∨ True := by
  fail_if_success (left; chemlib_crn)
  exact Or.inr trivial

example : transfer.IsSiphon {1} ∨ True := by
  fail_if_success (left; chemlib_crn)
  exact Or.inr trivial

example : 3 ≤ Module.finrank ℝ (LinearMap.range transfer.complexMap) ∨ True := by
  fail_if_success (left; chemlib_crn)
  exact Or.inr trivial

example : 1 + 1 = 2 := by
  fail_if_success chemlib_crn
  rfl

end ChemlibTest.V31TacticsCRN
