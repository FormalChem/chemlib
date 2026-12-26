/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Automation

/-! # Chemical conversion, numerical, Maxwell and network tactic checks -/

@[expose] public section

namespace ChemlibTest.V30Tactics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises
open Chemlib.Meta.MaxwellTactics
open Chemlib.Foundations.Stoichiometry Chemlib.Foundations.ReactionBalancing
open Chemlib.Kinetics Matrix

theorem exactElectronVolt : dimScale evScale Energy = 1602176634 / 10 ^ 28 := by chemlib_convert

example : toUnits evScale electronVolt = 1 := by chemlib_convert

example (x : ℝ) :
    toUnits siScale (ofUnits evScale Energy x) = x * (1602176634 / 10 ^ 28) := by
  chemlib_convert

example : toUnits barScale standardAtmosphere = 101325 / 100000 := by chemlib_convert

example : ofUnits atmScale Pressure 1 = standardAtmosphere := by chemlib_convert

example : toUnits atmScale barPressure = 100000 / 101325 := by chemlib_convert

example (x : ℝ) : toUnits angstromScale (ofUnits siScale (base .length) x) = x * 10 ^ 10 := by
  chemlib_convert

example : toUnits kJPerMolScale kilocaloriePerMole = 4184 / 1000 := by chemlib_convert

example : toUnits kcalPerMolScale kilojoulePerMole = 1000 / 4184 := by chemlib_convert

example : dimScale kcalPerMolScale Energy = 1 := by chemlib_convert

example (a : AtomicUnits) : dimScale (bohrScale a) (base .length) = a.bohr := by
  chemlib_convert

example (a : AtomicUnits) : dimScale (hartreeScale a) Energy = a.hartree := by
  chemlib_convert

example (p : PlanckConstant) :
    dimScale (wavenumberScale p) Energy = p.h * 299792458 * 100 := by chemlib_convert

example (a : AtomicUnits) (x : ℝ) :
    toUnits (hartreeScale a) (ofUnits siScale Energy (a.hartree * x)) = x := by
  chemlib_convert

example : toUnits barScale standardAtmosphere = 1 ∨ toUnits barScale barPressure = 1 := by
  fail_if_success (left; chemlib_convert)
  right
  chemlib_convert

example (a : AtomicUnits) : dimScale (hartreeScale a) Energy = 1 ∨
    toUnits (hartreeScale a) (ofUnits siScale Energy a.hartree) = 1 := by
  fail_if_success (left; chemlib_convert)
  right
  chemlib_convert

example : (22 / 7 : ℚ) < 4 := by chemlib_bound

example : (3 : ℝ) < 22 / 7 ∧ (22 : ℝ) / 7 ≤ 4 := by chemlib_bound

example : (7 / 3 : ℚ) ∈ Set.Ioo 2 3 := by chemlib_bound

example (x : ℝ) (h : 3 ≤ x) : 9 ≤ x ^ 2 := by chemlib_bound

example (p : PlanckConstant) : 0 < p.h / 2 := by chemlib_bound

example (x : ℝ) (h : 0 ≤ x) : 0 < x ∨ 0 ≤ x := by
  fail_if_success (left; chemlib_bound)
  exact Or.inr h

example : (4 : ℚ) < 22 / 7 ∨ (22 : ℚ) / 7 ≤ 4 := by
  fail_if_success (left; chemlib_bound)
  right
  chemlib_bound

section Maxwell

variable (U T S p V n : ℝ)

example : U + p * V - T * S = U - T * S + p * V := by chemlib_maxwell

example (F H G : ℝ) (hf : F = U - T * S) (hh : H = U + p * V) :
    G = H - T * S ↔ G = F + p * V := by chemlib_maxwell

example : U - T * S + p * V + T * S = U + p * V := by chemlib_maxwell

example : jacobian T p S V + jacobian S V T p = 0 := by chemlib_maxwell

example (a b c d : ℝ) :
    jacobian (T * a + p * c) (T * b + p * d) (S * a + V * c) (S * b + V * d) =
      jacobian T p S V * jacobian a b c d := by chemlib_maxwell

example : jacobian S V S V = 0 := by simp only [chemlib_maxwell_simp]

example (G : Potential) (h : MixedPartials G T p n) :
    dY (-dX G) T p n = -dX (dY G) T p n := by chemlib_maxwell

example (F : Potential) (h : MixedPartials F T V n) :
    dY (-dX F) T V n = dX (-dY F) T V n := by chemlib_maxwell

example (H : Potential) (h : MixedPartials H S p n) :
    dY (dX H) S p n = dX (dY H) S p n := by chemlib_maxwell

example (E : Potential) (h : MixedPartials E S V n) :
    dY (dX E) S V n = -dX (-dY E) S V n := by chemlib_maxwell

example (G entropy volume : Potential) (h : MixedPartials G T p n)
    (hs : entropy = -dX G) (hv : volume = dY G) :
    dY entropy T p n = -dX volume T p n := by chemlib_maxwell

example (G : Potential) (h : MixedPartials G T p n) (m : ℝ) :
    dY (dX G) T p m = dX (dY G) T p m ∨ dY (dX G) T p n = dX (dY G) T p n := by
  fail_if_success (left; chemlib_maxwell)
  right
  chemlib_maxwell

example (G : Potential) : dY (dX G) T p n = dX (dY G) T p n ∨
    (MixedPartials G T p n → dY (dX G) T p n = dX (dY G) T p n) := by
  fail_if_success (left; chemlib_maxwell)
  right
  intro h
  chemlib_maxwell

example (G : Potential) (h : MixedPartials G T p n) :
    dY (-dX G) T p n = dX (dY G) T p n ∨ dY (dX G) T p n = dX (dY G) T p n := by
  fail_if_success (left; chemlib_maxwell)
  right
  chemlib_maxwell

end Maxwell

private def reactants : ElementMatrix Bool Bool :=
  Matrix.of fun e i => if e = i then 2 else 0

private def water : ElementMatrix Bool Unit := Matrix.of fun e _ => if e then 1 else 2

example : IsBalancedReaction reactants water (fun i => if i then 1 else 2) (fun _ => 2) := by
  chemlib_crn

example : IsBalancedReaction reactants water (fun _ => 1) (fun _ => 1) ∨
    ¬ IsBalancedReaction reactants water (fun _ => 1) (fun _ => 1) := by
  fail_if_success (left; chemlib_crn)
  right
  chemlib_crn

private def exchange : StoichMatrix Unit Bool := Matrix.of fun _ i => if i then 1 else -1

example : IsSteadyStateFlux exchange (fun _ => 3) := by chemlib_crn

example : ElementBalanced (Matrix.of fun (_ : Unit) (_ : Bool) => (1 : ℤ)) exchangeᵀ := by
  chemlib_crn

example {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (y : ι → ℝ)
    (hy : y ∈ conservationSubspace A) (v : κ → ℝ) : dotProduct y (A *ᵥ v) = 0 := by
  chemlib_crn

private def transfer : ReactionNetwork Bool Bool Unit where
  complexVec c i := if c = i then 1 else 0
  source _ := false
  target _ := true

example : transfer.IsSiphon {false, true} := by chemlib_crn

example : transfer.IsSiphon {true} ∨ transfer.IsSiphon {false} := by
  fail_if_success (left; chemlib_crn)
  right
  chemlib_crn

example : transfer.deficiency = 0 := by
  have h : Function.Injective transfer.complexMap := by
    intro x y hxy
    funext i
    have hi := congrFun hxy i
    cases i <;> simpa [ReactionNetwork.complexMap, ReactionNetwork.columnMap, transfer,
      Fintype.sum_bool] using hi
  chemlib_crn

section Network

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

example (r : R) (h : N.target r = N.source r) : N.rxnVec r = 0 := by chemlib_crn

example (r s : R) (h : N.target r = N.source s) (g : N.source r = N.target s) :
    N.rxnVec r + N.rxnVec s = 0 := by chemlib_crn

example (k : ℕ) (hi : Module.finrank ℝ (LinearMap.range N.incidenceMap) = k)
    (hc : Module.finrank ℝ (LinearMap.range (N.complexMap.comp N.incidenceMap)) = k) :
    N.deficiency = 0 := by chemlib_crn

example (hi : Module.finrank ℝ (LinearMap.range N.incidenceMap) = 2)
    (hc : Module.finrank ℝ (LinearMap.range (N.complexMap.comp N.incidenceMap)) = 1) :
    N.deficiency = 0 ∨ Module.finrank ℝ (LinearMap.range (N.complexMap.comp N.incidenceMap)) <
      Module.finrank ℝ (LinearMap.range N.incidenceMap) := by
  fail_if_success (left; chemlib_crn)
  right
  omega

end Network

end ChemlibTest.V30Tactics
