/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.DissipativeChannel
public import Chemlib.Foundations.EntropyVariational
public import Chemlib.Meta.SimpSets
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Function-property rules for chemistry abstractions

The rules expose continuity and differentiability of low-layer quantity maps,
finite canonical sums, and certified linear channels.

## Physical Scope

- **Premise structure**: Regularity hypotheses are explicit in every rule.
- **Validity regime**: Finite sums and unit scales use their stated domains.
- **Failure modes**: A missing denominator or regularity hypothesis blocks the rule.
- **Regime-independent results**: The rules are ordinary topology and calculus facts.
-/

@[expose] public section

namespace Chemlib.Meta.FunPropClasses

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations
open Chemlib.Foundations.EntropyVariational

variable {X : Type*} [TopologicalSpace X]

@[fun_prop] theorem continuous_quantity_mk {d : Dimension} {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x => (⟨f x⟩ : Quantity d)) := by
  apply (continuous_induced_rng (f := Quantity.valueLinearEquiv d)).mpr
  change Continuous f
  exact hf

@[fun_prop] theorem continuous_quantity_value {d : Dimension} :
    Continuous (fun q : Quantity d => q.value) := by
  change Continuous (Quantity.valueLinearEquiv d)
  exact continuous_induced_dom

@[fun_prop] theorem continuous_quantity_toUnits (u : UnitScale) {d : Dimension}
    {f : X → Quantity d} (hf : Continuous f) :
    Continuous (fun x => Chemlib.Foundations.UnitSystems.toUnits u (f x)) := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  fun_prop

@[fun_prop] theorem continuous_quantity_ofUnits (u : UnitScale) (d : Dimension)
    {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => ofUnits u d (f x)) := by
  unfold ofUnits
  apply continuous_quantity_mk
  fun_prop

@[fun_prop] theorem continuous_quantity_exp {f : X → Quantity Dimensionless}
    (hf : Continuous f) : Continuous (fun x => Quantity.exp (f x)) := by
  apply continuous_quantity_mk
  change Continuous (fun x => Real.exp (f x).value)
  fun_prop

@[fun_prop] theorem continuous_quantity_smul {d : Dimension}
    {r : X → ℝ} {f : X → Quantity d} (hr : Continuous r) (hf : Continuous f) :
    Continuous (fun x => r x • f x) := by
  apply continuous_quantity_mk
  change Continuous (fun x => r x * (f x).value)
  fun_prop

@[fun_prop] theorem continuous_quantity_add {d : Dimension}
    {f g : X → Quantity d} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) := by
  apply continuous_quantity_mk
  change Continuous (fun x => (f x).value + (g x).value)
  fun_prop

@[fun_prop] theorem differentiable_real_exp_comp {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → ℝ}
    (hf : Differentiable ℝ f) : Differentiable ℝ (fun x => Real.exp (f x)) := by
  exact Differentiable.exp (E := Y) hf

@[fun_prop] theorem continuous_partitionFn {ι : Type*} [Fintype ι]
    {β : X → ℝ} {E : ι → X → ℝ} (hβ : Continuous β)
    (hE : ∀ i, Continuous (E i)) :
    Continuous (fun x => partitionFn (β x) (fun i => E i x)) := by
  unfold partitionFn
  fun_prop

@[fun_prop] theorem continuous_boltzmannDist {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : X → ℝ} {E : ι → X → ℝ} (hβ : Continuous β)
    (hE : ∀ i, Continuous (E i)) (i : ι) :
    Continuous (fun x => boltzmannDist (β x) (fun j => E j x) i) := by
  unfold boltzmannDist
  apply Continuous.div
  · fun_prop
  · exact continuous_partitionFn hβ hE
  · intro x
    exact (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'

@[fun_prop] theorem continuous_linearChannel_flux (L : ℝ) (hL : 0 < L) :
    Continuous (LinearChannel L hL).flux := by
  unfold LinearChannel
  fun_prop

end Chemlib.Meta.FunPropClasses
