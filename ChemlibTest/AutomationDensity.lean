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
- **Regime-independent results**: Every returned proof is checked by the kernel.
-/

@[expose] public section

namespace ChemlibTest.AutomationDensity

open Chemlib.Foundations.Premises
open Chemlib.Foundations.Units
open Chemlib.Foundations.UnitSystems
open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass
open Chemlib.Thermodynamics
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations
open Chemlib.Foundations.RitzVariational
open Chemlib.Meta.GcongrClasses
open Chemlib.Meta.FunPropClasses
open Chemlib.Foundations.EntropyVariational

private instance automationMixture : ChemicalMixture Unit (Fin 1) where
  moles _ _ := 1
  moles_nonneg _ _ := by norm_num
  totalMoles_pos _ := by simp
  chemPot _ _ := 1
  stdChemPot _ _ := 0
  activity _ _ := 1
  activity_pos _ _ := by norm_num
  thermalState _ := ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

private instance automationPhase : ThermodynamicPhase Unit (Fin 1) where
  temperature _ := ⟨1, by norm_num⟩
  temperature_eq _ := rfl
  pressure _ := ⟨1, by norm_num⟩
  molarVolume _ := 1
  volume_pos _ := by norm_num
  molarInternalEnergy _ := 0
  molarEntropy _ := 0
  molarHelmholtz _ := 0
  molarEnthalpy _ := 1
  molarGibbs _ := 1
  mixture_eq _ := by simp [ChemicalMixture.molarGibbs, ChemicalMixture.totalGibbs,
    ChemicalMixture.totalMoles, ChemicalMixture.moles, ChemicalMixture.chemPot]
  isothermalCompressibility _ := 0
  heatCapacityP _ := 0
  heatCapacityV _ := 0
  helmholtz_eq _ := by norm_num
  enthalpy_eq _ := by norm_num
  gibbs_eq _ := by norm_num
  kappa_nonneg _ := by norm_num
  cv_nonneg _ := by norm_num
  cp_ge_cv _ := by norm_num

private instance automationRate : ActivatedRateLaw Unit where
  prefactor _ := 1
  barrier _ := 0
  prefactor_pos _ := by norm_num
  rate _ _ := 1
  rate_eq _ _ := by simp

private instance automationIsotherm : AdsorptionIsotherm Unit where
  coverage _ _ := 0
  coverage_nonneg _ _ := by norm_num
  coverage_le_one _ _ := by norm_num
  coverage_monoOn _ := by intro x _ y _ _; norm_num
  coverage_zero _ := by norm_num

private instance automationEquation : EquationOfState Unit where
  minVolume _ := 0
  minVolume_nonneg _ := by norm_num
  gasConstant _ := 1
  gasConstant_pos _ := by norm_num
  pressure _ _ _ := 0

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
    0 < Quantity.qpow x q := by positivity
example (x : Quantity Dimensionless) (q : ℚ) (hx : 0 < x.value) :
    0 < (Quantity.qpow x q).value := by positivity
example (x : Quantity Dimensionless) (r : ℝ) (hx : 0 < x.value) :
    0 < Quantity.rpow x r := by positivity
example (x : Quantity Dimensionless) (r : ℝ) (hx : 0 < x.value) :
    0 < (Quantity.rpow x r).value := by positivity

example {α : Type*} [CanonicalEnsemble α] (m : α) :
    0 < CanonicalEnsemble.partitionZ m := by positivity
example {α : Type*} [CanonicalEnsemble α] (m : α) :
    0 ≤ CanonicalEnsemble.energyVariance m := by positivity
example {α : Type*} [CanonicalEnsemble α] (m : α) :
    0 ≤ CanonicalEnsemble.heatCapacity m := by positivity
example (m : Unit) : 0 < ThermodynamicPhase.molarVolume m := by positivity
example (m : Unit) (T : ℝ) (hT : 0 < T) :
    0 < ActivatedRateLaw.rate m T := by positivity
example (m : Unit) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ AdsorptionIsotherm.coverage m p := by positivity
example (m : Unit) : 0 ≤ EquationOfState.minVolume m := by positivity
example (m : Unit) : 0 < EquationOfState.gasConstant m := by positivity
example (m : Unit) (i : Fin 1) : 0 < ChemicalMixture.activity m i := by positivity
example (m : Unit) (i : Fin 1) : 0 ≤ ChemicalMixture.moles m i := by positivity

example {d : Dimension} {x y z : Quantity d} (h : x ≤ y) :
    x + z ≤ y + z := by gcongr
example {x y : Quantity Dimensionless} (h : x ≤ y) :
    Quantity.exp x ≤ Quantity.exp y := by gcongr
example {d : Dimension} {x y : Quantity d} (hx : 0 ≤ x.value) (h : x ≤ y) (n : ℕ) :
    x.pow n ≤ y.pow n := by gcongr
example {d : Dimension} {x y : Quantity d} (hx : 0 ≤ x.value) (h : x ≤ y)
    (q : ℚ) (hq : 0 ≤ q) : x.qpow q ≤ y.qpow q := by gcongr
example {x y : Quantity Dimensionless} (hx : 0 ≤ x.value) (h : x ≤ y)
    (r : ℝ) (hr : 0 ≤ r) : x.rpow r ≤ y.rpow r := by gcongr
example {d : Dimension} (u : UnitScale) {x y : Quantity d} (h : x ≤ y) :
    toUnits u x ≤ toUnits u y := by gcongr
example {x y : ℝ} (h : x ≤ y) :
    twoConductanceChannel.flux x ≤ twoConductanceChannel.flux y := by gcongr
example {ι : Type*} [Fintype ι] {β : ℝ} (hb : 0 ≤ β)
    {E₁ E₂ : ι → ℝ} (h : ∀ i, E₁ i ≤ E₂ i) :
    partitionFn β E₂ ≤ partitionFn β E₁ := by
  gcongr
  exact h _

example : Continuous (fun x : ℝ => (⟨x⟩ : Quantity Dimensionless)) := by fun_prop
example : Continuous (fun x : Quantity Dimensionless => x.value) := by fun_prop
example (u : UnitScale) : Continuous (fun x : Quantity Dimensionless => toUnits u x) := by
  fun_prop
example : Continuous (fun x : Quantity Dimensionless => Quantity.exp x) := by fun_prop
example {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    Continuous (fun x : ℝ => boltzmannDist x (fun _ : ι => x) i) := by fun_prop
example (L : ℝ) (hL : 0 < L) :
    Continuous (LinearChannel L hL).flux := by fun_prop

example {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotient A ((2 : ℝ) • x) = rayleighQuotient A x := by
  fail_if_success ring1
  fail_if_success linarith
  chemlib_abstraction_simp
example {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotient A ((3 : ℝ) • x) = rayleighQuotient A x := by
  fail_if_success ring1
  fail_if_success linarith
  chemlib_abstraction_simp

example : ¬ (0 < (0 : ℝ)) := by
  fail_if_success positivity
  norm_num
example {f : ℝ → ℝ} (h : ¬ Differentiable ℝ f) : ¬ Differentiable ℝ f := by
  fail_if_success fun_prop
  exact h
example {x y : ℝ} (h : x = y) : x = y := by
  fail_if_success chemlib_abstraction_simp
  exact h
example {x y : ℝ} (h : ¬ x ≤ y) : ¬ x ≤ y := by
  fail_if_success gcongr
  exact h

end ChemlibTest.AutomationDensity
