/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.ChemicalEngineering.HenryLaw
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.Electrochemistry.InterfaceKinetics
public import Chemlib.Electrochemistry.LimitingCurrent
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.EnsembleCore
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Thermodynamics.VanDerWaals

/-!
# Differentiability of chemical laws

The rules cover real differentiability globally and at a point.

## Physical scope

The laws use real parameters and fixed microstate energies. Varying denominators and
logarithm arguments must stay nonzero. A specified microstate ensures a positive partition sum.
-/

@[expose] public section

namespace Chemlib.Meta.FunProp

open Chemlib.ChemicalEngineering.HenryLaw Chemlib.Kinetics.ArrheniusLaw
open Chemlib.Electrochemistry Chemlib.Electrochemistry.InterfaceKinetics
open Chemlib.Electrochemistry.LimitingCurrent Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
open Chemlib.StatisticalMechanics.BoltzmannGibbs Chemlib.StatisticalMechanics.EnsembleCore
open Chemlib.Thermodynamics.ChemicalPotential Chemlib.Thermodynamics.VanDerWaals

private theorem partition_ne_zero {ι : Type*} [Fintype ι] (E : ι → ℝ) (i : ι) (β : ℝ) :
    Z β E ≠ 0 :=
  (Finset.sum_pos (s := Finset.univ) (f := fun j => Real.exp (-(β * E j)))
    (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ _⟩).ne'

section Differentiability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- Differentiability of `arrhenius` at fixed temperature. -/
@[fun_prop] theorem differentiable_arrhenius_fixed_temperature (R T : ℝ) {A Ea : X → ℝ}
    (hA : Differentiable ℝ A)
    (hEa : Differentiable ℝ Ea) :
    Differentiable ℝ (fun x => arrhenius (A x) (Ea x) R T) := by
  unfold arrhenius
  fun_prop

/-- Differentiability at a point of `arrhenius` at fixed temperature. -/
@[fun_prop] theorem differentiable_at_arrhenius_fixed_temperature (R T : ℝ) {A Ea : X → ℝ}
    (hA : DifferentiableAt ℝ A x)
    (hEa : DifferentiableAt ℝ Ea x) :
    DifferentiableAt ℝ (fun x => arrhenius (A x) (Ea x) R T) x := by
  unfold arrhenius
  fun_prop

/-- Differentiability of `arrhenius`. -/
@[fun_prop] theorem differentiable_arrhenius {A Ea R T : X → ℝ} (hA : Differentiable ℝ A)
    (hEa : Differentiable ℝ Ea)
    (hR : Differentiable ℝ R)
    (hT : Differentiable ℝ T)
    (h : ∀ x, R x * T x ≠ 0) :
    Differentiable ℝ (fun x => arrhenius (A x) (Ea x) (R x) (T x)) := by
  intro y
  specialize h y
  unfold arrhenius
  fun_prop

/-- Differentiability of `arrhenius` at nonzero temperature. -/
@[fun_prop] theorem differentiable_arrhenius_of_temperature_ne_zero
    (R : ℝ) {A Ea T : X → ℝ} (hA : Differentiable ℝ A)
    (hEa : Differentiable ℝ Ea)
    (hT : Differentiable ℝ T)
    (h : ∀ x, T x ≠ 0) :
    Differentiable ℝ (fun x => arrhenius (A x) (Ea x) R (T x)) := by
  intro y
  specialize h y
  unfold arrhenius
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Differentiability at a point of `arrhenius`. -/
@[fun_prop] theorem differentiable_at_arrhenius {A Ea R T : X → ℝ}
    (hA : DifferentiableAt ℝ A x)
    (hEa : DifferentiableAt ℝ Ea x)
    (hR : DifferentiableAt ℝ R x)
    (hT : DifferentiableAt ℝ T x)
    (h : R x * T x ≠ 0) :
    DifferentiableAt ℝ (fun x => arrhenius (A x) (Ea x) (R x) (T x)) x := by
  unfold arrhenius
  fun_prop

/-- Differentiability at a point of `arrhenius` at nonzero temperature. -/
@[fun_prop] theorem differentiable_at_arrhenius_of_temperature_ne_zero
    (R : ℝ) {A Ea T : X → ℝ}
    (hA : DifferentiableAt ℝ A x)
    (hEa : DifferentiableAt ℝ Ea x)
    (hT : DifferentiableAt ℝ T x)
    (h : T x ≠ 0) :
    DifferentiableAt ℝ (fun x => arrhenius (A x) (Ea x) R (T x)) x := by
  unfold arrhenius
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Differentiability of `coverage`. -/
@[fun_prop] theorem differentiable_coverage {K p : X → ℝ} (hK : Differentiable ℝ K)
    (hp : Differentiable ℝ p)
    (h : ∀ x, 1 + K x * p x ≠ 0) :
    Differentiable ℝ (fun x => coverage (K x) (p x)) := by
  intro y
  specialize h y
  unfold coverage
  fun_prop

/-- Differentiability of `coverage` at nonnegative pressure. -/
@[fun_prop] theorem differentiable_coverage_of_nonneg
    (K : ℝ) {p : X → ℝ}
    (hp : Differentiable ℝ p)
    (hk : 0 < K) (hn : ∀ x, 0 ≤ p x) :
    Differentiable ℝ (fun x => coverage K (p x)) :=
  differentiable_coverage (K := fun _ => K) (by fun_prop) hp
    (fun y => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le (hn y))).ne')

/-- Differentiability at a point of `coverage`. -/
@[fun_prop] theorem differentiable_at_coverage {K p : X → ℝ} (hK : DifferentiableAt ℝ K x)
    (hp : DifferentiableAt ℝ p x)
    (h : 1 + K x * p x ≠ 0) :
    DifferentiableAt ℝ (fun x => coverage (K x) (p x)) x := by
  unfold coverage
  fun_prop

/-- Differentiability at a point of `coverage` at nonnegative pressure. -/
@[fun_prop] theorem differentiable_at_coverage_of_nonneg
    (K : ℝ) {p : X → ℝ}
    (hp : DifferentiableAt ℝ p x)
    (hk : 0 < K) (hn : 0 ≤ p x) :
    DifferentiableAt ℝ (fun x => coverage K (p x)) x :=
  differentiable_at_coverage (K := fun _ => K) (by fun_prop) hp
    ((add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le (hn))).ne')

/-- Differentiability of `partitionConstant` at fixed temperature. -/
@[fun_prop] theorem differentiable_partition_constant_fixed_temperature (R T : ℝ)
    {μA μB : X → ℝ}
    (hμA : Differentiable ℝ μA)
    (hμB : Differentiable ℝ μB) :
    Differentiable ℝ (fun x => partitionConstant R T (μA x) (μB x)) := by
  unfold partitionConstant
  fun_prop

/-- Differentiability at a point of `partitionConstant` at fixed temperature. -/
@[fun_prop] theorem differentiable_at_partition_constant_fixed_temperature (R T : ℝ)
    {μA μB : X → ℝ}
    (hμA : DifferentiableAt ℝ μA x)
    (hμB : DifferentiableAt ℝ μB x) :
    DifferentiableAt ℝ (fun x => partitionConstant R T (μA x) (μB x)) x := by
  unfold partitionConstant
  fun_prop

/-- Differentiability of `partitionConstant`. -/
@[fun_prop] theorem differentiable_partition_constant {R T μA μB : X → ℝ}
    (hR : Differentiable ℝ R)
    (hT : Differentiable ℝ T)
    (hμA : Differentiable ℝ μA)
    (hμB : Differentiable ℝ μB)
    (h : ∀ x, R x * T x ≠ 0) :
    Differentiable ℝ (fun x => partitionConstant (R x) (T x) (μA x) (μB x)) := by
  intro y
  specialize h y
  unfold partitionConstant
  fun_prop

/-- Differentiability of `partitionConstant` at nonzero temperature. -/
@[fun_prop] theorem differentiable_partition_constant_of_temperature_ne_zero
    (R : ℝ) {T μA μB : X → ℝ}
    (hT : Differentiable ℝ T)
    (hμA : Differentiable ℝ μA)
    (hμB : Differentiable ℝ μB)
    (h : ∀ x, T x ≠ 0) :
    Differentiable ℝ (fun x => partitionConstant R (T x) (μA x) (μB x)) := by
  intro y
  specialize h y
  unfold partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Differentiability at a point of `partitionConstant`. -/
@[fun_prop] theorem differentiable_at_partition_constant {R T μA μB : X → ℝ}
    (hR : DifferentiableAt ℝ R x)
    (hT : DifferentiableAt ℝ T x)
    (hμA : DifferentiableAt ℝ μA x)
    (hμB : DifferentiableAt ℝ μB x)
    (h : R x * T x ≠ 0) :
    DifferentiableAt ℝ (fun x => partitionConstant (R x) (T x) (μA x) (μB x)) x := by
  unfold partitionConstant
  fun_prop

/-- Differentiability at a point of `partitionConstant` at nonzero temperature. -/
@[fun_prop] theorem differentiable_at_partition_constant_of_temperature_ne_zero
    (R : ℝ) {T μA μB : X → ℝ}
    (hT : DifferentiableAt ℝ T x)
    (hμA : DifferentiableAt ℝ μA x)
    (hμB : DifferentiableAt ℝ μB x)
    (h : T x ≠ 0) :
    DifferentiableAt ℝ (fun x => partitionConstant R (T x) (μA x) (μB x)) x := by
  unfold partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Differentiability of `chemicalPotential` at fixed activity. -/
@[fun_prop] theorem differentiable_chemical_potential_fixed_activity (a : ℝ) {μ R T : X → ℝ}
    (hμ : Differentiable ℝ μ)
    (hR : Differentiable ℝ R)
    (hT : Differentiable ℝ T) :
    Differentiable ℝ (fun x => chemicalPotential (μ x) (R x) (T x) a) := by
  unfold chemicalPotential
  fun_prop

/-- Differentiability at a point of `chemicalPotential` at fixed activity. -/
@[fun_prop] theorem differentiable_at_chemical_potential_fixed_activity (a : ℝ) {μ R T : X → ℝ}
    (hμ : DifferentiableAt ℝ μ x)
    (hR : DifferentiableAt ℝ R x)
    (hT : DifferentiableAt ℝ T x) :
    DifferentiableAt ℝ (fun x => chemicalPotential (μ x) (R x) (T x) a) x := by
  unfold chemicalPotential
  fun_prop

/-- Differentiability of `chemicalPotential`. -/
@[fun_prop] theorem differentiable_chemical_potential {μ R T a : X → ℝ}
    (hμ : Differentiable ℝ μ)
    (hR : Differentiable ℝ R)
    (hT : Differentiable ℝ T)
    (ha : Differentiable ℝ a)
    (h : ∀ x, a x ≠ 0) :
    Differentiable ℝ (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) := by
  intro y
  specialize h y
  unfold chemicalPotential
  fun_prop

/-- Differentiability of `chemicalPotential` at positive activity. -/
@[fun_prop] theorem differentiable_chemical_potential_of_pos
    {μ R T a : X → ℝ}
    (hμ : Differentiable ℝ μ)
    (hR : Differentiable ℝ R)
    (hT : Differentiable ℝ T)
    (ha : Differentiable ℝ a)
    (h : ∀ x, 0 < a x) :
    Differentiable ℝ (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) :=
  differentiable_chemical_potential hμ hR hT ha (fun y => (h y).ne')

/-- Differentiability at a point of `chemicalPotential`. -/
@[fun_prop] theorem differentiable_at_chemical_potential {μ R T a : X → ℝ}
    (hμ : DifferentiableAt ℝ μ x)
    (hR : DifferentiableAt ℝ R x)
    (hT : DifferentiableAt ℝ T x)
    (ha : DifferentiableAt ℝ a x)
    (h : a x ≠ 0) :
    DifferentiableAt ℝ (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) x := by
  unfold chemicalPotential
  fun_prop

/-- Differentiability at a point of `chemicalPotential` at positive activity. -/
@[fun_prop] theorem differentiable_at_chemical_potential_of_pos
    {μ R T a : X → ℝ}
    (hμ : DifferentiableAt ℝ μ x)
    (hR : DifferentiableAt ℝ R x)
    (hT : DifferentiableAt ℝ T x)
    (ha : DifferentiableAt ℝ a x)
    (h : 0 < a x) :
    DifferentiableAt ℝ (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) x :=
  differentiable_at_chemical_potential hμ hR hT ha ((h).ne')

/-- Differentiability of `henryConstant` at fixed temperature. -/
@[fun_prop] theorem differentiable_henry_constant_fixed_temperature (R T : ℝ)
    {pRef gas liq : X → ℝ}
    (hpRef : Differentiable ℝ pRef)
    (hgas : Differentiable ℝ gas)
    (hliq : Differentiable ℝ liq) :
    Differentiable ℝ (fun x => henryConstant R T (pRef x) (gas x) (liq x)) := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Differentiability at a point of `henryConstant` at fixed temperature. -/
@[fun_prop] theorem differentiable_at_henry_constant_fixed_temperature (R T : ℝ)
    {pRef gas liq : X → ℝ}
    (hpRef : DifferentiableAt ℝ pRef x)
    (hgas : DifferentiableAt ℝ gas x)
    (hliq : DifferentiableAt ℝ liq x) :
    DifferentiableAt ℝ (fun x => henryConstant R T (pRef x) (gas x) (liq x)) x := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Differentiability of `henryConstant`. -/
@[fun_prop] theorem differentiable_henry_constant {R T pRef gas liq : X → ℝ}
    (hR : Differentiable ℝ R)
    (hT : Differentiable ℝ T)
    (hpRef : Differentiable ℝ pRef)
    (hgas : Differentiable ℝ gas)
    (hliq : Differentiable ℝ liq)
    (h : ∀ x, R x * T x ≠ 0) :
    Differentiable ℝ (fun x => henryConstant (R x) (T x) (pRef x) (gas x) (liq x)) := by
  intro y
  specialize h y
  unfold henryConstant partitionConstant
  fun_prop

/-- Differentiability of `henryConstant` at nonzero temperature. -/
@[fun_prop] theorem differentiable_henry_constant_of_temperature_ne_zero
    (R : ℝ) {T pRef gas liq : X → ℝ}
    (hT : Differentiable ℝ T)
    (hpRef : Differentiable ℝ pRef)
    (hgas : Differentiable ℝ gas)
    (hliq : Differentiable ℝ liq)
    (h : ∀ x, T x ≠ 0) :
    Differentiable ℝ (fun x => henryConstant R (T x) (pRef x) (gas x) (liq x)) := by
  intro y
  specialize h y
  unfold henryConstant partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Differentiability at a point of `henryConstant`. -/
@[fun_prop] theorem differentiable_at_henry_constant {R T pRef gas liq : X → ℝ}
    (hR : DifferentiableAt ℝ R x)
    (hT : DifferentiableAt ℝ T x)
    (hpRef : DifferentiableAt ℝ pRef x)
    (hgas : DifferentiableAt ℝ gas x)
    (hliq : DifferentiableAt ℝ liq x)
    (h : R x * T x ≠ 0) :
    DifferentiableAt ℝ (fun x => henryConstant (R x) (T x) (pRef x) (gas x) (liq x)) x := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Differentiability at a point of `henryConstant` at nonzero temperature. -/
@[fun_prop] theorem differentiable_at_henry_constant_of_temperature_ne_zero
    (R : ℝ) {T pRef gas liq : X → ℝ}
    (hT : DifferentiableAt ℝ T x)
    (hpRef : DifferentiableAt ℝ pRef x)
    (hgas : DifferentiableAt ℝ gas x)
    (hliq : DifferentiableAt ℝ liq x)
    (h : T x ≠ 0) :
    DifferentiableAt ℝ (fun x => henryConstant R (T x) (pRef x) (gas x) (liq x)) x := by
  unfold henryConstant partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Differentiability of `boltz`. -/
@[fun_prop] theorem differentiable_boltz {ι : Type*} [Fintype ι] (E : ι → ℝ) (i : ι)
    {β : X → ℝ}
    (hβ : Differentiable ℝ β) :
    Differentiable ℝ (fun x => boltz (β x) E i) := by
  intro y
  unfold boltz Z
  fun_prop (disch := exact partition_ne_zero E i _)

/-- Differentiability at a point of `boltz`. -/
@[fun_prop] theorem differentiable_at_boltz {ι : Type*} [Fintype ι] (E : ι → ℝ) (i : ι)
    {β : X → ℝ}
    (hβ : DifferentiableAt ℝ β x) :
    DifferentiableAt ℝ (fun x => boltz (β x) E i) x := by
  unfold boltz Z
  fun_prop (disch := intros; exact partition_ne_zero E i _)

/-- Differentiability of `boltzmannWeight`. -/
@[fun_prop] theorem differentiable_boltzmann_weight
    {ι : Type*} (E : DiscreteEnsemble ι) (i : ι)
    {β : X → ℝ}
    (hβ : Differentiable ℝ β) :
    Differentiable ℝ (fun x => boltzmannWeight E (β x) i) := by
  unfold boltzmannWeight
  fun_prop

/-- Differentiability at a point of `boltzmannWeight`. -/
@[fun_prop] theorem differentiable_at_boltzmann_weight
    {ι : Type*} (E : DiscreteEnsemble ι) (i : ι)
    {β : X → ℝ}
    (hβ : DifferentiableAt ℝ β x) :
    DifferentiableAt ℝ (fun x => boltzmannWeight E (β x) i) x := by
  unfold boltzmannWeight
  fun_prop

/-- Differentiability of `bvForward`. -/
@[fun_prop] theorem differentiable_bv_forward {k α f η : X → ℝ} (hk : Differentiable ℝ k)
    (hα : Differentiable ℝ α)
    (hf : Differentiable ℝ f)
    (hη : Differentiable ℝ η) :
    Differentiable ℝ (fun x => bvForward (k x) (α x) (f x) (η x)) := by
  unfold bvForward
  fun_prop

/-- Differentiability at a point of `bvForward`. -/
@[fun_prop] theorem differentiable_at_bv_forward {k α f η : X → ℝ}
    (hk : DifferentiableAt ℝ k x)
    (hα : DifferentiableAt ℝ α x)
    (hf : DifferentiableAt ℝ f x)
    (hη : DifferentiableAt ℝ η x) :
    DifferentiableAt ℝ (fun x => bvForward (k x) (α x) (f x) (η x)) x := by
  unfold bvForward
  fun_prop

/-- Differentiability of `bvReverse`. -/
@[fun_prop] theorem differentiable_bv_reverse {k α f η : X → ℝ} (hk : Differentiable ℝ k)
    (hα : Differentiable ℝ α)
    (hf : Differentiable ℝ f)
    (hη : Differentiable ℝ η) :
    Differentiable ℝ (fun x => bvReverse (k x) (α x) (f x) (η x)) := by
  unfold bvReverse
  fun_prop

/-- Differentiability at a point of `bvReverse`. -/
@[fun_prop] theorem differentiable_at_bv_reverse {k α f η : X → ℝ}
    (hk : DifferentiableAt ℝ k x)
    (hα : DifferentiableAt ℝ α x)
    (hf : DifferentiableAt ℝ f x)
    (hη : DifferentiableAt ℝ η x) :
    DifferentiableAt ℝ (fun x => bvReverse (k x) (α x) (f x) (η x)) x := by
  unfold bvReverse
  fun_prop

/-- Differentiability of `bvCurrent`. -/
@[fun_prop] theorem differentiable_bv_current {k α f η : X → ℝ} (hk : Differentiable ℝ k)
    (hα : Differentiable ℝ α)
    (hf : Differentiable ℝ f)
    (hη : Differentiable ℝ η) :
    Differentiable ℝ (fun x => bvCurrent (k x) (α x) (f x) (η x)) := by
  unfold bvCurrent
  fun_prop

/-- Differentiability at a point of `bvCurrent`. -/
@[fun_prop] theorem differentiable_at_bv_current {k α f η : X → ℝ}
    (hk : DifferentiableAt ℝ k x)
    (hα : DifferentiableAt ℝ α x)
    (hf : DifferentiableAt ℝ f x)
    (hη : DifferentiableAt ℝ η x) :
    DifferentiableAt ℝ (fun x => bvCurrent (k x) (α x) (f x) (η x)) x := by
  unfold bvCurrent
  fun_prop

/-- Differentiability of `activatedRate` at fixed rt. -/
@[fun_prop] theorem differentiable_activated_rate_fixed_rt (rt : ℝ) {A g : X → ℝ}
    (hA : Differentiable ℝ A)
    (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x => activatedRate (A x) (g x) rt) := by
  unfold activatedRate
  fun_prop

/-- Differentiability at a point of `activatedRate` at fixed rt. -/
@[fun_prop] theorem differentiable_at_activated_rate_fixed_rt (rt : ℝ) {A g : X → ℝ}
    (hA : DifferentiableAt ℝ A x)
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun x => activatedRate (A x) (g x) rt) x := by
  unfold activatedRate
  fun_prop

/-- Differentiability of `activatedRate`. -/
@[fun_prop] theorem differentiable_activated_rate {A g rt : X → ℝ} (hA : Differentiable ℝ A)
    (hg : Differentiable ℝ g)
    (hrt : Differentiable ℝ rt)
    (h : ∀ x, rt x ≠ 0) :
    Differentiable ℝ (fun x => activatedRate (A x) (g x) (rt x)) := by
  intro y
  specialize h y
  unfold activatedRate
  fun_prop

/-- Differentiability at a point of `activatedRate`. -/
@[fun_prop] theorem differentiable_at_activated_rate {A g rt : X → ℝ}
    (hA : DifferentiableAt ℝ A x)
    (hg : DifferentiableAt ℝ g x)
    (hrt : DifferentiableAt ℝ rt x)
    (h : rt x ≠ 0) :
    DifferentiableAt ℝ (fun x => activatedRate (A x) (g x) (rt x)) x := by
  unfold activatedRate
  fun_prop

/-- Differentiability of `pressure` at fixed volume. -/
@[fun_prop] theorem differentiable_pressure_fixed_volume (a b R V : ℝ) {T : X → ℝ}
    (hT : Differentiable ℝ T) :
    Differentiable ℝ (fun x => pressure a b R (T x) V) := by
  unfold pressure
  fun_prop

/-- Differentiability at a point of `pressure` at fixed volume. -/
@[fun_prop] theorem differentiable_at_pressure_fixed_volume (a b R V : ℝ) {T : X → ℝ}
    (hT : DifferentiableAt ℝ T x) :
    DifferentiableAt ℝ (fun x => pressure a b R (T x) V) x := by
  unfold pressure
  fun_prop

/-- Differentiability of `pressure`. -/
@[fun_prop] theorem differentiable_pressure (a b R : ℝ) {T V : X → ℝ} (hT : Differentiable ℝ T)
    (hV : Differentiable ℝ V)
    (h : ∀ x, V x - b ≠ 0)
    (hne : ∀ x, V x ≠ 0) :
    Differentiable ℝ (fun x => pressure a b R (T x) (V x)) := by
  intro y
  specialize h y
  unfold pressure
  have hs : ∀ x, V x ^ 2 ≠ 0 := fun y => pow_ne_zero _ (hne y)
  specialize hs y
  fun_prop

/-- Differentiability of `pressure` when 0 < b < V. -/
@[fun_prop] theorem differentiable_pressure_of_lt
    (a b R : ℝ) {T V : X → ℝ} (hT : Differentiable ℝ T)
    (hV : Differentiable ℝ V)
    (hb : 0 < b) (hv : ∀ x, b < V x) :
    Differentiable ℝ (fun x => pressure a b R (T x) (V x)) :=
  differentiable_pressure a b R hT hV
    (fun y => sub_ne_zero.mpr (hv y).ne') (fun y => (hb.trans (hv y)).ne')

/-- Differentiability at a point of `pressure`. -/
@[fun_prop] theorem differentiable_at_pressure (a b R : ℝ) {T V : X → ℝ}
    (hT : DifferentiableAt ℝ T x)
    (hV : DifferentiableAt ℝ V x)
    (h : V x - b ≠ 0)
    (hne : V x ≠ 0) :
    DifferentiableAt ℝ (fun x => pressure a b R (T x) (V x)) x := by
  unfold pressure
  have hs : V x ^ 2 ≠ 0 := pow_ne_zero _ hne
  fun_prop

/-- Differentiability at a point of `pressure` when 0 < b < V. -/
@[fun_prop] theorem differentiable_at_pressure_of_lt
    (a b R : ℝ) {T V : X → ℝ}
    (hT : DifferentiableAt ℝ T x)
    (hV : DifferentiableAt ℝ V x)
    (hb : 0 < b) (hv : b < V x) :
    DifferentiableAt ℝ (fun x => pressure a b R (T x) (V x)) x :=
  differentiable_at_pressure a b R hT hV
    (sub_ne_zero.mpr (hv).ne') ((hb.trans (hv)).ne')

/-- Differentiability of `limitingCurrent` at fixed thickness. -/
@[fun_prop] theorem differentiable_limiting_current_fixed_thickness (n F δ : ℝ) {D cb : X → ℝ}
    (hD : Differentiable ℝ D)
    (hcb : Differentiable ℝ cb) :
    Differentiable ℝ (fun x => limitingCurrent n F (D x) δ (cb x)) := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Differentiability at a point of `limitingCurrent` at fixed thickness. -/
@[fun_prop] theorem differentiable_at_limiting_current_fixed_thickness (n F δ : ℝ)
    {D cb : X → ℝ}
    (hD : DifferentiableAt ℝ D x)
    (hcb : DifferentiableAt ℝ cb x) :
    DifferentiableAt ℝ (fun x => limitingCurrent n F (D x) δ (cb x)) x := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Differentiability of `limitingCurrent`. -/
@[fun_prop] theorem differentiable_limiting_current (n F : ℝ) {D δ cb : X → ℝ}
    (hD : Differentiable ℝ D)
    (hδ : Differentiable ℝ δ)
    (hcb : Differentiable ℝ cb)
    (h : ∀ x, δ x ≠ 0) :
    Differentiable ℝ (fun x => limitingCurrent n F (D x) (δ x) (cb x)) := by
  intro y
  specialize h y
  unfold limitingCurrent massTransfer
  fun_prop

/-- Differentiability at a point of `limitingCurrent`. -/
@[fun_prop] theorem differentiable_at_limiting_current (n F : ℝ) {D δ cb : X → ℝ}
    (hD : DifferentiableAt ℝ D x)
    (hδ : DifferentiableAt ℝ δ x)
    (hcb : DifferentiableAt ℝ cb x)
    (h : δ x ≠ 0) :
    DifferentiableAt ℝ (fun x => limitingCurrent n F (D x) (δ x) (cb x)) x := by
  unfold limitingCurrent massTransfer
  fun_prop

end Differentiability

end Chemlib.Meta.FunProp
