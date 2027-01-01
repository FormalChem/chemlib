/-
Copyright (c) 2027 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Dynamics.Continuum.C0Semigroup
public import Chemlib.Dynamics.Continuum.HeatKernelSemigroup

/-! # Continuum semigroup checks

## Physical Scope

These examples exercise the semigroup, generator, contraction, and heat-kernel interfaces.
-/

@[expose] public section
noncomputable section

namespace ChemlibTest.ContinuumSemigroups

open Chemlib.Dynamics.Continuum
open MeasureTheory
open Set
open scoped InnerProductSpace

example (α : ℝ) (hα : 0 < α) (x : ℝ) :
    HasGeneratorAt (expDecaySemigroup α hα) x (-α * x) :=
  expDecaySemigroup_hasGenerator α hα x

example (α : ℝ) (hα : 0 < α) (x : ℝ) :
    ⟪x, -α * x⟫_ℝ ≤ 0 := by
  apply dissipative_of_contraction (S := expDecaySemigroup α hα)
  exact expDecaySemigroup_hasGenerator α hα x

example (lam : ℝ) (hlam : 0 < lam) (u : (⊤ : Submodule ℝ ℝ)) :
    lam * ‖(u : ℝ)‖ ≤
      ‖lam • (u : ℝ) - (0 : (⊤ : Submodule ℝ ℝ) →ₗ[ℝ] ℝ) u‖ := by
  apply lumerPhillips_resolvent_bound (A := 0) (u := u) ?_ hlam
  intro v
  simp

example (x : ℝ) :
    ‖(ContinuousLinearMap.id ℝ ℝ) x - (ContinuousLinearMap.id ℝ ℝ) x‖ ≤
      ∑ k ∈ Finset.range 3,
        ‖(ContinuousLinearMap.id ℝ ℝ) ((ContinuousLinearMap.id ℝ ℝ ^ k) x) -
          (ContinuousLinearMap.id ℝ ℝ) ((ContinuousLinearMap.id ℝ ℝ ^ k) x)‖ := by
  exact trotter_power_error_bound
    (U := ContinuousLinearMap.id ℝ ℝ) (V := ContinuousLinearMap.id ℝ ℝ)
    (by simp) (by simp) 3 x

example (α : ℝ) (hα : 0 < α) (x : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (expDecaySemigroup α hα).T s x)
      ((expDecaySemigroup α hα).T t (-α * x)) (Ici t) t := by
  apply orbit_hasDerivWithinAt ht
  exact expDecaySemigroup_hasGenerator α hα x

example : ∫ x : ℝ, heatKernel1D 1 x = 1 := by
  simpa using heatKernel1D_integral_one (t := 1) (by norm_num)

example : ∫ y : ℝ, heatKernel1D 1 (0 - y) * heatKernel1D 1 y =
    heatKernel1D 2 0 := by
  convert heatKernel1D_semigroup_convolution (s := 1) (t := 1)
    (by norm_num) (by norm_num) 0 using 1
  norm_num

example (t : ℝ) (ht : 0 < t) :
    (heatOp1D t (fun _ => 0) 0) ^ 2 ≤
      ∫ y : ℝ, heatKernel1D t (0 - y) * (0 : ℝ) ^ 2 := by
  apply heatOp1D_pointwise_sq_le ht 0 (fun _ => 0)
  · simp
  · simp

example (t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ, (heatOp1D t (fun _ => 0) x) ^ 2 ≤ ∫ _y : ℝ, (0 : ℝ) ^ 2 := by
  apply heatOp1D_L2_contraction ht (fun _ => 0)
  · simp
  · intro x
    simp
  · intro x
    simp
  · simp [heatOp1D]

example : True := by
  fail_if_success exact heatKernel1D_integral_one (t := 0) (by norm_num)
  fail_if_success exact expDecaySemigroup_hasGenerator 0 (by norm_num) 0
  trivial

end ChemlibTest.ContinuumSemigroups
