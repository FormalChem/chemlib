/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under the terms in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Basic
public import Chemlib.Meta.PositivityClasses
public import Chemlib.Meta.GcongrClasses
public import Chemlib.Meta.FunPropClasses
public import Chemlib.Meta.AbstractionSimpSets
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

/-!
# Automation density tests

These examples exercise the opt-in automation interfaces on concrete finite and scalar models.

## Physical Scope

- **Physical idealizations**: Scalar quantities and finite canonical ensembles are exact models.
- **Validity regime**: Positivity and monotonicity premises are stated at each use site.
- **Failure modes**: Removing a sign or regularity premise makes the corresponding tactic fail.
-/

@[expose] public section

namespace ChemlibTest.AutomationDensity

open Chemlib.Foundations.Premises
open Chemlib.Foundations.Units
open Chemlib.Foundations.UnitSystems
open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Meta.GcongrClasses
open Chemlib.Meta.FunPropClasses
open Chemlib.Foundations.EntropyVariational

example (h : PositiveTemperature) : 0 < h.T := by positivity
example (h : GasConstant) : 0 < h.R := by positivity
example (h : BoltzmannConstant) : 0 < h.kB := by positivity
example (h : FaradayConstant) : 0 < h.F := by positivity
example (h : PlanckConstant) : 0 < h.h := by positivity
example (h : PositiveVolume) : 0 < h.V := by positivity
example (h : PositivePressure) : 0 < h.P := by positivity
example (h : PositiveAmount) : 0 < h.n := by positivity
example (h : PositiveConcentration) : 0 < h.c := by positivity
example (h : PositiveActivity) : 0 < h.a := by positivity

example : 0 < avogadroConstant.value := by positivity
example (x : Quantity Dimensionless) : 0 < Quantity.exp x := by positivity
example (x : Quantity Dimensionless) : 0 ≤ Quantity.abs x := by positivity
example (x : Quantity Dimensionless) (q : ℚ) (hx : 0 < x.value) :
    0 < (Quantity.qpow x q).value := by exact Quantity.qpow_pos x q hx
example (x : Quantity Dimensionless) (r : ℝ) (hx : 0 < x.value) :
    0 < (Quantity.rpow x r).value := by exact Quantity.rpow_pos x r hx

example {α : Type*} [CanonicalEnsemble α] (m : α) :
    0 < CanonicalEnsemble.partitionZ m := CanonicalEnsemble.partitionZ_pos m
example {α : Type*} [CanonicalEnsemble α] (m : α) :
    0 ≤ CanonicalEnsemble.energyVariance m := CanonicalEnsemble.energyVariance_nonneg m
example {α : Type*} [CanonicalEnsemble α] (m : α) :
    0 ≤ CanonicalEnsemble.heatCapacity m := heatCapacity_nonneg m

example {d : Dimension} {x y z : Quantity d} (h : x ≤ y) :
    x + z ≤ y + z := by gcongr
example {x y : Quantity Dimensionless} (h : x ≤ y) :
    Quantity.exp x ≤ Quantity.exp y := by gcongr
example {d : Dimension} {x y : Quantity d} (hz : 0 ≤ x.value) (h : x ≤ y) (n : ℕ) :
    x.pow n ≤ y.pow n := by gcongr
example {x y : Quantity Dimensionless} (h : x ≤ y) :
    Quantity.exp x ≤ Quantity.exp y := by gcongr
example {ι : Type*} [Fintype ι] {β : ℝ} (hb : 0 ≤ β)
    {E₁ E₂ : ι → ℝ} (h : ∀ i, E₁ i ≤ E₂ i) :
    partitionFn β E₂ ≤ partitionFn β E₁ := by
  gcongr
  exact h _
example {d : Dimension} (u : UnitScale) {x y : Quantity d} (h : x ≤ y) :
    toUnits u x ≤ toUnits u y := by gcongr

example : Continuous (fun x : ℝ => (⟨x⟩ : Quantity Dimensionless)) := by fun_prop
example : Continuous (fun x : Quantity Dimensionless => x.value) := by fun_prop
example : Continuous (fun x : Quantity Dimensionless => Quantity.exp x) := by fun_prop
example : Continuous (fun x : ℝ => x + 1) := by fun_prop
example : Differentiable ℝ (fun x : ℝ => Real.exp x) := by fun_prop
example {ι : Type*} [Fintype ι] : Continuous (fun x : ℝ =>
    partitionFn x (fun _ : ι => x)) := by fun_prop

example {x y : ℝ} : x + y - y = x := by chemlib_abstraction_simp
example {x : Quantity Dimensionless} :
    Quantity.exp x = Quantity.exp x := by chemlib_abstraction_simp

example (x : ℝ) : (0 ≤ x ∨ x ≤ 0) := by
  fail_if_success positivity
  exact le_total 0 x

end ChemlibTest.AutomationDensity
