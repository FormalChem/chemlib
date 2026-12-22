/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.ChemicalEngineering.HenryLaw
import Chemlib.Electrochemistry.ButlerVolmer
import Chemlib.Electrochemistry.InterfaceKinetics
import Chemlib.Electrochemistry.LimitingCurrent
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.StatisticalMechanics.BoltzmannGibbs
import Chemlib.StatisticalMechanics.EnsembleCore
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.Thermodynamics.ChemicalPotential
import Chemlib.Thermodynamics.VanDerWaals

/-!
# Function properties of chemical laws

The rules propagate regularity through parameter functions on a common domain.

## ModelAssumptions

- **Premise structure**: Each varying input has the requested regularity.
- **Physical idealizations**: The laws use real scalars and fixed microstate energies.
- **Validity regime**: Varying denominators and logarithm arguments must stay nonzero.
- **Failure modes**: The rules give no extension through a pole or zero activity.
- **Regime-independent results**: Fixed divisors use Lean's total division. A specified
  microstate witnesses nonemptiness, so the finite partition sum is positive for every β.
-/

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

section Continuity

variable {X : Type*} [TopologicalSpace X] {s : Set X} {x : X}

/-- Continuity of `arrhenius` at fixed temperature. -/
@[fun_prop] theorem continuous_arrhenius_fixed_temperature (R T : ℝ) {A Ea : X → ℝ}
    (hA : Continuous A)
    (hEa : Continuous Ea) :
    Continuous (fun x => arrhenius (A x) (Ea x) R T) := by
  unfold arrhenius
  fun_prop

/-- Continuity at a point of `arrhenius` at fixed temperature. -/
@[fun_prop] theorem continuous_at_arrhenius_fixed_temperature (R T : ℝ) {A Ea : X → ℝ}
    (hA : ContinuousAt A x)
    (hEa : ContinuousAt Ea x) :
    ContinuousAt (fun x => arrhenius (A x) (Ea x) R T) x := by
  unfold arrhenius
  fun_prop

/-- Continuity on a set of `arrhenius` at fixed temperature. -/
@[fun_prop] theorem continuous_on_arrhenius_fixed_temperature (R T : ℝ) {A Ea : X → ℝ}
    (hA : ContinuousOn A s)
    (hEa : ContinuousOn Ea s) :
    ContinuousOn (fun x => arrhenius (A x) (Ea x) R T) s := by
  unfold arrhenius
  fun_prop

/-- Continuity of `arrhenius`. -/
@[fun_prop] theorem continuous_arrhenius {A Ea R T : X → ℝ} (hA : Continuous A)
    (hEa : Continuous Ea)
    (hR : Continuous R)
    (hT : Continuous T)
    (h : ∀ x, R x * T x ≠ 0) :
    Continuous (fun x => arrhenius (A x) (Ea x) (R x) (T x)) := by
  unfold arrhenius
  fun_prop

/-- Continuity of `arrhenius` at nonzero temperature. -/
@[fun_prop] theorem continuous_arrhenius_of_temperature_ne_zero
    (R : ℝ) {A Ea T : X → ℝ} (hA : Continuous A)
    (hEa : Continuous Ea)
    (hT : Continuous T)
    (h : ∀ x, T x ≠ 0) :
    Continuous (fun x => arrhenius (A x) (Ea x) R (T x)) := by
  unfold arrhenius
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity at a point of `arrhenius`. -/
@[fun_prop] theorem continuous_at_arrhenius {A Ea R T : X → ℝ} (hA : ContinuousAt A x)
    (hEa : ContinuousAt Ea x)
    (hR : ContinuousAt R x)
    (hT : ContinuousAt T x)
    (h : R x * T x ≠ 0) :
    ContinuousAt (fun x => arrhenius (A x) (Ea x) (R x) (T x)) x := by
  unfold arrhenius
  fun_prop

/-- Continuity at a point of `arrhenius` at nonzero temperature. -/
@[fun_prop] theorem continuous_at_arrhenius_of_temperature_ne_zero
    (R : ℝ) {A Ea T : X → ℝ} (hA : ContinuousAt A x)
    (hEa : ContinuousAt Ea x)
    (hT : ContinuousAt T x)
    (h : T x ≠ 0) :
    ContinuousAt (fun x => arrhenius (A x) (Ea x) R (T x)) x := by
  unfold arrhenius
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity on a set of `arrhenius`. -/
@[fun_prop] theorem continuous_on_arrhenius {A Ea R T : X → ℝ} (hA : ContinuousOn A s)
    (hEa : ContinuousOn Ea s)
    (hR : ContinuousOn R s)
    (hT : ContinuousOn T s)
    (h : ∀ x ∈ s, R x * T x ≠ 0) :
    ContinuousOn (fun x => arrhenius (A x) (Ea x) (R x) (T x)) s := by
  unfold arrhenius
  fun_prop

/-- Continuity on a set of `arrhenius` at nonzero temperature. -/
@[fun_prop] theorem continuous_on_arrhenius_of_temperature_ne_zero
    (R : ℝ) {A Ea T : X → ℝ} (hA : ContinuousOn A s)
    (hEa : ContinuousOn Ea s)
    (hT : ContinuousOn T s)
    (h : ∀ x ∈ s, T x ≠ 0) :
    ContinuousOn (fun x => arrhenius (A x) (Ea x) R (T x)) s := by
  unfold arrhenius
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity of `coverage`. -/
@[fun_prop] theorem continuous_coverage {K p : X → ℝ} (hK : Continuous K) (hp : Continuous p)
    (h : ∀ x, 1 + K x * p x ≠ 0) :
    Continuous (fun x => coverage (K x) (p x)) := by
  unfold coverage
  fun_prop

/-- Continuity of `coverage` at nonnegative pressure. -/
@[fun_prop] theorem continuous_coverage_of_nonneg
    (K : ℝ) {p : X → ℝ} (hp : Continuous p)
    (hk : 0 < K) (hn : ∀ x, 0 ≤ p x) :
    Continuous (fun x => coverage K (p x)) :=
  continuous_coverage (K := fun _ => K) (by fun_prop) hp
    (fun y => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le (hn y))).ne')

/-- Continuity at a point of `coverage`. -/
@[fun_prop] theorem continuous_at_coverage {K p : X → ℝ} (hK : ContinuousAt K x)
    (hp : ContinuousAt p x)
    (h : 1 + K x * p x ≠ 0) :
    ContinuousAt (fun x => coverage (K x) (p x)) x := by
  unfold coverage
  fun_prop

/-- Continuity at a point of `coverage` at nonnegative pressure. -/
@[fun_prop] theorem continuous_at_coverage_of_nonneg
    (K : ℝ) {p : X → ℝ}
    (hp : ContinuousAt p x)
    (hk : 0 < K) (hn : 0 ≤ p x) :
    ContinuousAt (fun x => coverage K (p x)) x :=
  continuous_at_coverage (K := fun _ => K) (by fun_prop) hp
    ((add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le (hn))).ne')

/-- Continuity on a set of `coverage`. -/
@[fun_prop] theorem continuous_on_coverage {K p : X → ℝ} (hK : ContinuousOn K s)
    (hp : ContinuousOn p s)
    (h : ∀ x ∈ s, 1 + K x * p x ≠ 0) :
    ContinuousOn (fun x => coverage (K x) (p x)) s := by
  unfold coverage
  fun_prop

/-- Continuity on a set of `coverage` at nonnegative pressure. -/
@[fun_prop] theorem continuous_on_coverage_of_nonneg
    (K : ℝ) {p : X → ℝ}
    (hp : ContinuousOn p s)
    (hk : 0 < K) (hn : ∀ x ∈ s, 0 ≤ p x) :
    ContinuousOn (fun x => coverage K (p x)) s :=
  continuous_on_coverage (K := fun _ => K) (by fun_prop) hp
    (fun y hy => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le (hn y hy))).ne')

/-- Continuity of `partitionConstant` at fixed temperature. -/
@[fun_prop] theorem continuous_partition_constant_fixed_temperature (R T : ℝ) {μA μB : X → ℝ}
    (hμA : Continuous μA)
    (hμB : Continuous μB) :
    Continuous (fun x => partitionConstant R T (μA x) (μB x)) := by
  unfold partitionConstant
  fun_prop

/-- Continuity at a point of `partitionConstant` at fixed temperature. -/
@[fun_prop] theorem continuous_at_partition_constant_fixed_temperature (R T : ℝ)
    {μA μB : X → ℝ}
    (hμA : ContinuousAt μA x)
    (hμB : ContinuousAt μB x) :
    ContinuousAt (fun x => partitionConstant R T (μA x) (μB x)) x := by
  unfold partitionConstant
  fun_prop

/-- Continuity on a set of `partitionConstant` at fixed temperature. -/
@[fun_prop] theorem continuous_on_partition_constant_fixed_temperature (R T : ℝ)
    {μA μB : X → ℝ}
    (hμA : ContinuousOn μA s)
    (hμB : ContinuousOn μB s) :
    ContinuousOn (fun x => partitionConstant R T (μA x) (μB x)) s := by
  unfold partitionConstant
  fun_prop

/-- Continuity of `partitionConstant`. -/
@[fun_prop] theorem continuous_partition_constant {R T μA μB : X → ℝ} (hR : Continuous R)
    (hT : Continuous T)
    (hμA : Continuous μA)
    (hμB : Continuous μB)
    (h : ∀ x, R x * T x ≠ 0) :
    Continuous (fun x => partitionConstant (R x) (T x) (μA x) (μB x)) := by
  unfold partitionConstant
  fun_prop

/-- Continuity of `partitionConstant` at nonzero temperature. -/
@[fun_prop] theorem continuous_partition_constant_of_temperature_ne_zero
    (R : ℝ) {T μA μB : X → ℝ}
    (hT : Continuous T)
    (hμA : Continuous μA)
    (hμB : Continuous μB)
    (h : ∀ x, T x ≠ 0) :
    Continuous (fun x => partitionConstant R (T x) (μA x) (μB x)) := by
  unfold partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity at a point of `partitionConstant`. -/
@[fun_prop] theorem continuous_at_partition_constant {R T μA μB : X → ℝ}
    (hR : ContinuousAt R x)
    (hT : ContinuousAt T x)
    (hμA : ContinuousAt μA x)
    (hμB : ContinuousAt μB x)
    (h : R x * T x ≠ 0) :
    ContinuousAt (fun x => partitionConstant (R x) (T x) (μA x) (μB x)) x := by
  unfold partitionConstant
  fun_prop

/-- Continuity at a point of `partitionConstant` at nonzero temperature. -/
@[fun_prop] theorem continuous_at_partition_constant_of_temperature_ne_zero
    (R : ℝ) {T μA μB : X → ℝ}
    (hT : ContinuousAt T x)
    (hμA : ContinuousAt μA x)
    (hμB : ContinuousAt μB x)
    (h : T x ≠ 0) :
    ContinuousAt (fun x => partitionConstant R (T x) (μA x) (μB x)) x := by
  unfold partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity on a set of `partitionConstant`. -/
@[fun_prop] theorem continuous_on_partition_constant {R T μA μB : X → ℝ}
    (hR : ContinuousOn R s)
    (hT : ContinuousOn T s)
    (hμA : ContinuousOn μA s)
    (hμB : ContinuousOn μB s)
    (h : ∀ x ∈ s, R x * T x ≠ 0) :
    ContinuousOn (fun x => partitionConstant (R x) (T x) (μA x) (μB x)) s := by
  unfold partitionConstant
  fun_prop

/-- Continuity on a set of `partitionConstant` at nonzero temperature. -/
@[fun_prop] theorem continuous_on_partition_constant_of_temperature_ne_zero
    (R : ℝ) {T μA μB : X → ℝ}
    (hT : ContinuousOn T s)
    (hμA : ContinuousOn μA s)
    (hμB : ContinuousOn μB s)
    (h : ∀ x ∈ s, T x ≠ 0) :
    ContinuousOn (fun x => partitionConstant R (T x) (μA x) (μB x)) s := by
  unfold partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity of `chemicalPotential` at fixed activity. -/
@[fun_prop] theorem continuous_chemical_potential_fixed_activity (a : ℝ) {μ R T : X → ℝ}
    (hμ : Continuous μ)
    (hR : Continuous R)
    (hT : Continuous T) :
    Continuous (fun x => chemicalPotential (μ x) (R x) (T x) a) := by
  unfold chemicalPotential
  fun_prop

/-- Continuity at a point of `chemicalPotential` at fixed activity. -/
@[fun_prop] theorem continuous_at_chemical_potential_fixed_activity (a : ℝ) {μ R T : X → ℝ}
    (hμ : ContinuousAt μ x)
    (hR : ContinuousAt R x)
    (hT : ContinuousAt T x) :
    ContinuousAt (fun x => chemicalPotential (μ x) (R x) (T x) a) x := by
  unfold chemicalPotential
  fun_prop

/-- Continuity on a set of `chemicalPotential` at fixed activity. -/
@[fun_prop] theorem continuous_on_chemical_potential_fixed_activity (a : ℝ) {μ R T : X → ℝ}
    (hμ : ContinuousOn μ s)
    (hR : ContinuousOn R s)
    (hT : ContinuousOn T s) :
    ContinuousOn (fun x => chemicalPotential (μ x) (R x) (T x) a) s := by
  unfold chemicalPotential
  fun_prop

/-- Continuity of `chemicalPotential`. -/
@[fun_prop] theorem continuous_chemical_potential {μ R T a : X → ℝ} (hμ : Continuous μ)
    (hR : Continuous R)
    (hT : Continuous T)
    (ha : Continuous a)
    (h : ∀ x, a x ≠ 0) :
    Continuous (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) := by
  unfold chemicalPotential
  fun_prop

/-- Continuity of `chemicalPotential` at positive activity. -/
@[fun_prop] theorem continuous_chemical_potential_of_pos
    {μ R T a : X → ℝ} (hμ : Continuous μ)
    (hR : Continuous R)
    (hT : Continuous T)
    (ha : Continuous a)
    (h : ∀ x, 0 < a x) :
    Continuous (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) :=
  continuous_chemical_potential hμ hR hT ha (fun y => (h y).ne')

/-- Continuity at a point of `chemicalPotential`. -/
@[fun_prop] theorem continuous_at_chemical_potential {μ R T a : X → ℝ} (hμ : ContinuousAt μ x)
    (hR : ContinuousAt R x)
    (hT : ContinuousAt T x)
    (ha : ContinuousAt a x)
    (h : a x ≠ 0) :
    ContinuousAt (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) x := by
  unfold chemicalPotential
  fun_prop

/-- Continuity at a point of `chemicalPotential` at positive activity. -/
@[fun_prop] theorem continuous_at_chemical_potential_of_pos
    {μ R T a : X → ℝ} (hμ : ContinuousAt μ x)
    (hR : ContinuousAt R x)
    (hT : ContinuousAt T x)
    (ha : ContinuousAt a x)
    (h : 0 < a x) :
    ContinuousAt (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) x :=
  continuous_at_chemical_potential hμ hR hT ha ((h).ne')

/-- Continuity on a set of `chemicalPotential`. -/
@[fun_prop] theorem continuous_on_chemical_potential {μ R T a : X → ℝ} (hμ : ContinuousOn μ s)
    (hR : ContinuousOn R s)
    (hT : ContinuousOn T s)
    (ha : ContinuousOn a s)
    (h : ∀ x ∈ s, a x ≠ 0) :
    ContinuousOn (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) s := by
  unfold chemicalPotential
  fun_prop

/-- Continuity on a set of `chemicalPotential` at positive activity. -/
@[fun_prop] theorem continuous_on_chemical_potential_of_pos
    {μ R T a : X → ℝ} (hμ : ContinuousOn μ s)
    (hR : ContinuousOn R s)
    (hT : ContinuousOn T s)
    (ha : ContinuousOn a s)
    (h : ∀ x ∈ s, 0 < a x) :
    ContinuousOn (fun x => chemicalPotential (μ x) (R x) (T x) (a x)) s :=
  continuous_on_chemical_potential hμ hR hT ha (fun y hy => (h y hy).ne')

/-- Continuity of `henryConstant` at fixed temperature. -/
@[fun_prop] theorem continuous_henry_constant_fixed_temperature (R T : ℝ)
    {pRef gas liq : X → ℝ}
    (hpRef : Continuous pRef)
    (hgas : Continuous gas)
    (hliq : Continuous liq) :
    Continuous (fun x => henryConstant R T (pRef x) (gas x) (liq x)) := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Continuity at a point of `henryConstant` at fixed temperature. -/
@[fun_prop] theorem continuous_at_henry_constant_fixed_temperature (R T : ℝ)
    {pRef gas liq : X → ℝ}
    (hpRef : ContinuousAt pRef x)
    (hgas : ContinuousAt gas x)
    (hliq : ContinuousAt liq x) :
    ContinuousAt (fun x => henryConstant R T (pRef x) (gas x) (liq x)) x := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Continuity on a set of `henryConstant` at fixed temperature. -/
@[fun_prop] theorem continuous_on_henry_constant_fixed_temperature (R T : ℝ)
    {pRef gas liq : X → ℝ}
    (hpRef : ContinuousOn pRef s)
    (hgas : ContinuousOn gas s)
    (hliq : ContinuousOn liq s) :
    ContinuousOn (fun x => henryConstant R T (pRef x) (gas x) (liq x)) s := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Continuity of `henryConstant`. -/
@[fun_prop] theorem continuous_henry_constant {R T pRef gas liq : X → ℝ} (hR : Continuous R)
    (hT : Continuous T)
    (hpRef : Continuous pRef)
    (hgas : Continuous gas)
    (hliq : Continuous liq)
    (h : ∀ x, R x * T x ≠ 0) :
    Continuous (fun x => henryConstant (R x) (T x) (pRef x) (gas x) (liq x)) := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Continuity of `henryConstant` at nonzero temperature. -/
@[fun_prop] theorem continuous_henry_constant_of_temperature_ne_zero
    (R : ℝ) {T pRef gas liq : X → ℝ}
    (hT : Continuous T)
    (hpRef : Continuous pRef)
    (hgas : Continuous gas)
    (hliq : Continuous liq)
    (h : ∀ x, T x ≠ 0) :
    Continuous (fun x => henryConstant R (T x) (pRef x) (gas x) (liq x)) := by
  unfold henryConstant partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity at a point of `henryConstant`. -/
@[fun_prop] theorem continuous_at_henry_constant {R T pRef gas liq : X → ℝ}
    (hR : ContinuousAt R x)
    (hT : ContinuousAt T x)
    (hpRef : ContinuousAt pRef x)
    (hgas : ContinuousAt gas x)
    (hliq : ContinuousAt liq x)
    (h : R x * T x ≠ 0) :
    ContinuousAt (fun x => henryConstant (R x) (T x) (pRef x) (gas x) (liq x)) x := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Continuity at a point of `henryConstant` at nonzero temperature. -/
@[fun_prop] theorem continuous_at_henry_constant_of_temperature_ne_zero
    (R : ℝ) {T pRef gas liq : X → ℝ}
    (hT : ContinuousAt T x)
    (hpRef : ContinuousAt pRef x)
    (hgas : ContinuousAt gas x)
    (hliq : ContinuousAt liq x)
    (h : T x ≠ 0) :
    ContinuousAt (fun x => henryConstant R (T x) (pRef x) (gas x) (liq x)) x := by
  unfold henryConstant partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity on a set of `henryConstant`. -/
@[fun_prop] theorem continuous_on_henry_constant {R T pRef gas liq : X → ℝ}
    (hR : ContinuousOn R s)
    (hT : ContinuousOn T s)
    (hpRef : ContinuousOn pRef s)
    (hgas : ContinuousOn gas s)
    (hliq : ContinuousOn liq s)
    (h : ∀ x ∈ s, R x * T x ≠ 0) :
    ContinuousOn (fun x => henryConstant (R x) (T x) (pRef x) (gas x) (liq x)) s := by
  unfold henryConstant partitionConstant
  fun_prop

/-- Continuity on a set of `henryConstant` at nonzero temperature. -/
@[fun_prop] theorem continuous_on_henry_constant_of_temperature_ne_zero
    (R : ℝ) {T pRef gas liq : X → ℝ}
    (hT : ContinuousOn T s)
    (hpRef : ContinuousOn pRef s)
    (hgas : ContinuousOn gas s)
    (hliq : ContinuousOn liq s)
    (h : ∀ x ∈ s, T x ≠ 0) :
    ContinuousOn (fun x => henryConstant R (T x) (pRef x) (gas x) (liq x)) s := by
  unfold henryConstant partitionConstant
  simp only [div_mul_eq_div_div]
  fun_prop

/-- Continuity of `boltz`. -/
@[fun_prop] theorem continuous_boltz {ι : Type*} [Fintype ι] (E : ι → ℝ) (i : ι) {β : X → ℝ}
    (hβ : Continuous β) :
    Continuous (fun x => boltz (β x) E i) := by
  unfold boltz Z
  fun_prop (disch := intros; exact partition_ne_zero E i _)

/-- Continuity at a point of `boltz`. -/
@[fun_prop] theorem continuous_at_boltz {ι : Type*} [Fintype ι] (E : ι → ℝ) (i : ι) {β : X → ℝ}
    (hβ : ContinuousAt β x) :
    ContinuousAt (fun x => boltz (β x) E i) x := by
  unfold boltz Z
  fun_prop (disch := intros; exact partition_ne_zero E i _)

/-- Continuity on a set of `boltz`. -/
@[fun_prop] theorem continuous_on_boltz {ι : Type*} [Fintype ι] (E : ι → ℝ) (i : ι) {β : X → ℝ}
    (hβ : ContinuousOn β s) :
    ContinuousOn (fun x => boltz (β x) E i) s := by
  unfold boltz Z
  fun_prop (disch := intros; exact partition_ne_zero E i _)

/-- Continuity of `boltzmannWeight`. -/
@[fun_prop] theorem continuous_boltzmann_weight {ι : Type*} (E : DiscreteEnsemble ι) (i : ι)
    {β : X → ℝ}
    (hβ : Continuous β) :
    Continuous (fun x => boltzmannWeight E (β x) i) := by
  unfold boltzmannWeight
  fun_prop

/-- Continuity at a point of `boltzmannWeight`. -/
@[fun_prop] theorem continuous_at_boltzmann_weight {ι : Type*} (E : DiscreteEnsemble ι) (i : ι)
    {β : X → ℝ}
    (hβ : ContinuousAt β x) :
    ContinuousAt (fun x => boltzmannWeight E (β x) i) x := by
  unfold boltzmannWeight
  fun_prop

/-- Continuity on a set of `boltzmannWeight`. -/
@[fun_prop] theorem continuous_on_boltzmann_weight {ι : Type*} (E : DiscreteEnsemble ι) (i : ι)
    {β : X → ℝ}
    (hβ : ContinuousOn β s) :
    ContinuousOn (fun x => boltzmannWeight E (β x) i) s := by
  unfold boltzmannWeight
  fun_prop

/-- Continuity of `bvForward`. -/
@[fun_prop] theorem continuous_bv_forward {k α f η : X → ℝ} (hk : Continuous k)
    (hα : Continuous α)
    (hf : Continuous f)
    (hη : Continuous η) :
    Continuous (fun x => bvForward (k x) (α x) (f x) (η x)) := by
  unfold bvForward
  fun_prop

/-- Continuity at a point of `bvForward`. -/
@[fun_prop] theorem continuous_at_bv_forward {k α f η : X → ℝ} (hk : ContinuousAt k x)
    (hα : ContinuousAt α x)
    (hf : ContinuousAt f x)
    (hη : ContinuousAt η x) :
    ContinuousAt (fun x => bvForward (k x) (α x) (f x) (η x)) x := by
  unfold bvForward
  fun_prop

/-- Continuity on a set of `bvForward`. -/
@[fun_prop] theorem continuous_on_bv_forward {k α f η : X → ℝ} (hk : ContinuousOn k s)
    (hα : ContinuousOn α s)
    (hf : ContinuousOn f s)
    (hη : ContinuousOn η s) :
    ContinuousOn (fun x => bvForward (k x) (α x) (f x) (η x)) s := by
  unfold bvForward
  fun_prop

/-- Continuity of `bvReverse`. -/
@[fun_prop] theorem continuous_bv_reverse {k α f η : X → ℝ} (hk : Continuous k)
    (hα : Continuous α)
    (hf : Continuous f)
    (hη : Continuous η) :
    Continuous (fun x => bvReverse (k x) (α x) (f x) (η x)) := by
  unfold bvReverse
  fun_prop

/-- Continuity at a point of `bvReverse`. -/
@[fun_prop] theorem continuous_at_bv_reverse {k α f η : X → ℝ} (hk : ContinuousAt k x)
    (hα : ContinuousAt α x)
    (hf : ContinuousAt f x)
    (hη : ContinuousAt η x) :
    ContinuousAt (fun x => bvReverse (k x) (α x) (f x) (η x)) x := by
  unfold bvReverse
  fun_prop

/-- Continuity on a set of `bvReverse`. -/
@[fun_prop] theorem continuous_on_bv_reverse {k α f η : X → ℝ} (hk : ContinuousOn k s)
    (hα : ContinuousOn α s)
    (hf : ContinuousOn f s)
    (hη : ContinuousOn η s) :
    ContinuousOn (fun x => bvReverse (k x) (α x) (f x) (η x)) s := by
  unfold bvReverse
  fun_prop

/-- Continuity of `bvCurrent`. -/
@[fun_prop] theorem continuous_bv_current {k α f η : X → ℝ} (hk : Continuous k)
    (hα : Continuous α)
    (hf : Continuous f)
    (hη : Continuous η) :
    Continuous (fun x => bvCurrent (k x) (α x) (f x) (η x)) := by
  unfold bvCurrent
  fun_prop

/-- Continuity at a point of `bvCurrent`. -/
@[fun_prop] theorem continuous_at_bv_current {k α f η : X → ℝ} (hk : ContinuousAt k x)
    (hα : ContinuousAt α x)
    (hf : ContinuousAt f x)
    (hη : ContinuousAt η x) :
    ContinuousAt (fun x => bvCurrent (k x) (α x) (f x) (η x)) x := by
  unfold bvCurrent
  fun_prop

/-- Continuity on a set of `bvCurrent`. -/
@[fun_prop] theorem continuous_on_bv_current {k α f η : X → ℝ} (hk : ContinuousOn k s)
    (hα : ContinuousOn α s)
    (hf : ContinuousOn f s)
    (hη : ContinuousOn η s) :
    ContinuousOn (fun x => bvCurrent (k x) (α x) (f x) (η x)) s := by
  unfold bvCurrent
  fun_prop

/-- Continuity of `activatedRate` at fixed rt. -/
@[fun_prop] theorem continuous_activated_rate_fixed_rt (rt : ℝ) {A g : X → ℝ}
    (hA : Continuous A)
    (hg : Continuous g) :
    Continuous (fun x => activatedRate (A x) (g x) rt) := by
  unfold activatedRate
  fun_prop

/-- Continuity at a point of `activatedRate` at fixed rt. -/
@[fun_prop] theorem continuous_at_activated_rate_fixed_rt (rt : ℝ) {A g : X → ℝ}
    (hA : ContinuousAt A x)
    (hg : ContinuousAt g x) :
    ContinuousAt (fun x => activatedRate (A x) (g x) rt) x := by
  unfold activatedRate
  fun_prop

/-- Continuity on a set of `activatedRate` at fixed rt. -/
@[fun_prop] theorem continuous_on_activated_rate_fixed_rt (rt : ℝ) {A g : X → ℝ}
    (hA : ContinuousOn A s)
    (hg : ContinuousOn g s) :
    ContinuousOn (fun x => activatedRate (A x) (g x) rt) s := by
  unfold activatedRate
  fun_prop

/-- Continuity of `activatedRate`. -/
@[fun_prop] theorem continuous_activated_rate {A g rt : X → ℝ} (hA : Continuous A)
    (hg : Continuous g)
    (hrt : Continuous rt)
    (h : ∀ x, rt x ≠ 0) :
    Continuous (fun x => activatedRate (A x) (g x) (rt x)) := by
  unfold activatedRate
  fun_prop

/-- Continuity at a point of `activatedRate`. -/
@[fun_prop] theorem continuous_at_activated_rate {A g rt : X → ℝ} (hA : ContinuousAt A x)
    (hg : ContinuousAt g x)
    (hrt : ContinuousAt rt x)
    (h : rt x ≠ 0) :
    ContinuousAt (fun x => activatedRate (A x) (g x) (rt x)) x := by
  unfold activatedRate
  fun_prop

/-- Continuity on a set of `activatedRate`. -/
@[fun_prop] theorem continuous_on_activated_rate {A g rt : X → ℝ} (hA : ContinuousOn A s)
    (hg : ContinuousOn g s)
    (hrt : ContinuousOn rt s)
    (h : ∀ x ∈ s, rt x ≠ 0) :
    ContinuousOn (fun x => activatedRate (A x) (g x) (rt x)) s := by
  unfold activatedRate
  fun_prop

/-- Continuity of `pressure` at fixed volume. -/
@[fun_prop] theorem continuous_pressure_fixed_volume (a b R V : ℝ) {T : X → ℝ}
    (hT : Continuous T) :
    Continuous (fun x => pressure a b R (T x) V) := by
  unfold pressure
  fun_prop

/-- Continuity at a point of `pressure` at fixed volume. -/
@[fun_prop] theorem continuous_at_pressure_fixed_volume (a b R V : ℝ) {T : X → ℝ}
    (hT : ContinuousAt T x) :
    ContinuousAt (fun x => pressure a b R (T x) V) x := by
  unfold pressure
  fun_prop

/-- Continuity on a set of `pressure` at fixed volume. -/
@[fun_prop] theorem continuous_on_pressure_fixed_volume (a b R V : ℝ) {T : X → ℝ}
    (hT : ContinuousOn T s) :
    ContinuousOn (fun x => pressure a b R (T x) V) s := by
  unfold pressure
  fun_prop

/-- Continuity of `pressure`. -/
@[fun_prop] theorem continuous_pressure (a b R : ℝ) {T V : X → ℝ} (hT : Continuous T)
    (hV : Continuous V)
    (h : ∀ x, V x - b ≠ 0)
    (hne : ∀ x, V x ≠ 0) :
    Continuous (fun x => pressure a b R (T x) (V x)) := by
  unfold pressure
  have hs : ∀ x, V x ^ 2 ≠ 0 := fun y => pow_ne_zero _ (hne y)
  fun_prop

/-- Continuity of `pressure` when 0 < b < V. -/
@[fun_prop] theorem continuous_pressure_of_lt
    (a b R : ℝ) {T V : X → ℝ} (hT : Continuous T)
    (hV : Continuous V)
    (hb : 0 < b) (hv : ∀ x, b < V x) :
    Continuous (fun x => pressure a b R (T x) (V x)) :=
  continuous_pressure a b R hT hV
    (fun y => sub_ne_zero.mpr (hv y).ne') (fun y => (hb.trans (hv y)).ne')

/-- Continuity at a point of `pressure`. -/
@[fun_prop] theorem continuous_at_pressure (a b R : ℝ) {T V : X → ℝ} (hT : ContinuousAt T x)
    (hV : ContinuousAt V x)
    (h : V x - b ≠ 0)
    (hne : V x ≠ 0) :
    ContinuousAt (fun x => pressure a b R (T x) (V x)) x := by
  unfold pressure
  have hs : V x ^ 2 ≠ 0 := pow_ne_zero _ hne
  fun_prop

/-- Continuity at a point of `pressure` when 0 < b < V. -/
@[fun_prop] theorem continuous_at_pressure_of_lt
    (a b R : ℝ) {T V : X → ℝ} (hT : ContinuousAt T x)
    (hV : ContinuousAt V x)
    (hb : 0 < b) (hv : b < V x) :
    ContinuousAt (fun x => pressure a b R (T x) (V x)) x :=
  continuous_at_pressure a b R hT hV
    (sub_ne_zero.mpr (hv).ne') ((hb.trans (hv)).ne')

/-- Continuity on a set of `pressure`. -/
@[fun_prop] theorem continuous_on_pressure (a b R : ℝ) {T V : X → ℝ} (hT : ContinuousOn T s)
    (hV : ContinuousOn V s)
    (h : ∀ x ∈ s, V x - b ≠ 0)
    (hne : ∀ x ∈ s, V x ≠ 0) :
    ContinuousOn (fun x => pressure a b R (T x) (V x)) s := by
  unfold pressure
  have hs : ∀ x ∈ s, V x ^ 2 ≠ 0 := fun y hy => pow_ne_zero _ (hne y hy)
  fun_prop

/-- Continuity on a set of `pressure` when 0 < b < V. -/
@[fun_prop] theorem continuous_on_pressure_of_lt
    (a b R : ℝ) {T V : X → ℝ} (hT : ContinuousOn T s)
    (hV : ContinuousOn V s)
    (hb : 0 < b) (hv : ∀ x ∈ s, b < V x) :
    ContinuousOn (fun x => pressure a b R (T x) (V x)) s :=
  continuous_on_pressure a b R hT hV
    (fun y hy => sub_ne_zero.mpr (hv y hy).ne') (fun y hy => (hb.trans (hv y hy)).ne')

/-- Continuity of `limitingCurrent` at fixed thickness. -/
@[fun_prop] theorem continuous_limiting_current_fixed_thickness (n F δ : ℝ) {D cb : X → ℝ}
    (hD : Continuous D)
    (hcb : Continuous cb) :
    Continuous (fun x => limitingCurrent n F (D x) δ (cb x)) := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Continuity at a point of `limitingCurrent` at fixed thickness. -/
@[fun_prop] theorem continuous_at_limiting_current_fixed_thickness (n F δ : ℝ) {D cb : X → ℝ}
    (hD : ContinuousAt D x)
    (hcb : ContinuousAt cb x) :
    ContinuousAt (fun x => limitingCurrent n F (D x) δ (cb x)) x := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Continuity on a set of `limitingCurrent` at fixed thickness. -/
@[fun_prop] theorem continuous_on_limiting_current_fixed_thickness (n F δ : ℝ) {D cb : X → ℝ}
    (hD : ContinuousOn D s)
    (hcb : ContinuousOn cb s) :
    ContinuousOn (fun x => limitingCurrent n F (D x) δ (cb x)) s := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Continuity of `limitingCurrent`. -/
@[fun_prop] theorem continuous_limiting_current (n F : ℝ) {D δ cb : X → ℝ} (hD : Continuous D)
    (hδ : Continuous δ)
    (hcb : Continuous cb)
    (h : ∀ x, δ x ≠ 0) :
    Continuous (fun x => limitingCurrent n F (D x) (δ x) (cb x)) := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Continuity at a point of `limitingCurrent`. -/
@[fun_prop] theorem continuous_at_limiting_current (n F : ℝ) {D δ cb : X → ℝ}
    (hD : ContinuousAt D x)
    (hδ : ContinuousAt δ x)
    (hcb : ContinuousAt cb x)
    (h : δ x ≠ 0) :
    ContinuousAt (fun x => limitingCurrent n F (D x) (δ x) (cb x)) x := by
  unfold limitingCurrent massTransfer
  fun_prop

/-- Continuity on a set of `limitingCurrent`. -/
@[fun_prop] theorem continuous_on_limiting_current (n F : ℝ) {D δ cb : X → ℝ}
    (hD : ContinuousOn D s)
    (hδ : ContinuousOn δ s)
    (hcb : ContinuousOn cb s)
    (h : ∀ x ∈ s, δ x ≠ 0) :
    ContinuousOn (fun x => limitingCurrent n F (D x) (δ x) (cb x)) s := by
  unfold limitingCurrent massTransfer
  fun_prop

end Continuity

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

section Examples

/-- A temperature-dependent rate inside the net current. -/
theorem continuous_at_arrhenius_current (A Ea R T α f η : ℝ) (h : R * T ≠ 0) :
    ContinuousAt (fun t => bvCurrent (arrhenius A Ea R t) α f η) T := by fun_prop

/-- Coverage along a pressure path avoiding the pole. -/
theorem continuous_on_coverage_path (K : ℝ) {s : Set ℝ} {p : ℝ → ℝ}
    (hp : ContinuousOn p s) (h : ∀ x ∈ s, 1 + K * p x ≠ 0) :
    ContinuousOn (fun x => coverage K (p x)) s := by fun_prop

/-- A limiting current with an activated diffusion coefficient. -/
theorem differentiable_at_activated_current (n F A g δ cb t : ℝ) (ht : t ≠ 0) :
    DifferentiableAt ℝ (fun x => limitingCurrent n F (activatedRate A g x) δ cb) t := by fun_prop

end Examples

end Chemlib.Meta.FunProp
