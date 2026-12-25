/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Reversible branches and dimensionless affinity

## Physical scope

Positive forward and reverse branches satisfy local detailed balance on a common domain.
The linear response formula requires differentiability at an interior equilibrium.
-/

@[expose] public section

namespace Chemlib.Kinetics

noncomputable section

/-- A pair of positive branches related by a dimensionless thermodynamic force. -/
class ReversibleInterface (M X : Type*) where
  /-- States where the branch laws apply. -/
  domain : M → Set X
  /-- Forward branch. -/
  fwd : M → X → ℝ
  /-- Reverse branch. -/
  rev : M → X → ℝ
  /-- Dimensionless affinity in the forward orientation. -/
  affinity : M → X → ℝ
  /-- Forward positivity. -/
  fwd_pos : ∀ m x, x ∈ domain m → 0 < fwd m x
  /-- Reverse positivity. -/
  rev_pos : ∀ m x, x ∈ domain m → 0 < rev m x
  /-- Local detailed balance. -/
  ratio : ∀ m x, x ∈ domain m → fwd m x / rev m x = Real.exp (affinity m x)

namespace ReversibleInterface

open Real Filter Topology

section

variable {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)

/-- Signed flux in the forward orientation. -/
def netFlux : ℝ := fwd m x - rev m x

variable (hx : x ∈ domain m)
include hx

/-- The ratio recovers the affinity uniquely. -/
theorem affinity_eq_log_ratio : log (fwd m x / rev m x) = affinity m x := by
  rw [ratio m x hx, log_exp]

/-- Factorization around the reverse branch. -/
theorem netFlux_eq : netFlux m x = rev m x * (exp (affinity m x) - 1) := by
  rw [netFlux, (div_eq_iff (rev_pos m x hx).ne').mp (ratio m x hx)]
  ring

/-- Detailed balance characterizes zero flux. -/
theorem netFlux_eq_zero_iff : netFlux m x = 0 ↔ affinity m x = 0 := by
  rw [netFlux_eq m x hx, mul_eq_zero, or_iff_right (rev_pos m x hx).ne',
    sub_eq_zero, exp_eq_one_iff]

/-- A positive affinity drives forward flux. -/
theorem netFlux_pos_iff : 0 < netFlux m x ↔ 0 < affinity m x := by
  rw [netFlux_eq m x hx, mul_pos_iff_of_pos_left (rev_pos m x hx), sub_pos, one_lt_exp_iff]

/-- A negative affinity drives reverse flux. -/
theorem netFlux_neg_iff : netFlux m x < 0 ↔ affinity m x < 0 := by
  rw [netFlux_eq m x hx, ← mul_zero (rev m x),
    mul_lt_mul_iff_right₀ (rev_pos m x hx), sub_neg, exp_lt_one_iff, mul_zero]

/-- Flux and force have nonnegative product. -/
theorem dissipation_nonneg : 0 ≤ netFlux m x * affinity m x := by
  rcases lt_trichotomy (affinity m x) 0 with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos ((netFlux_neg_iff m x hx).mpr h).le h.le
  · simp [h]
  · exact (mul_pos ((netFlux_pos_iff m x hx).mpr h) h).le

/-- Dissipation vanishes exactly at equilibrium. -/
theorem dissipation_eq_zero_iff : netFlux m x * affinity m x = 0 ↔ affinity m x = 0 := by
  rw [mul_eq_zero, netFlux_eq_zero_iff m x hx, or_self]

/-- Normalized net flux depends only on affinity. -/
theorem relativeNetFlux_eq : netFlux m x / fwd m x = 1 - exp (-affinity m x) := by
  rw [netFlux, sub_div, div_self (fwd_pos m x hx).ne', exp_neg, ← ratio m x hx, inv_div]

end

/-- Linear response at an interior equilibrium. Local balance supplies the forward derivative. -/
theorem hasDerivAt_netFlux_at_eq {M : Type*} [ReversibleInterface M ℝ] (m : M)
    {x r' a' : ℝ} (hd : domain m ∈ 𝓝 x) (hz : affinity m x = 0)
    (hr : HasDerivAt (rev m) r' x) (ha : HasDerivAt (affinity m) a' x) :
    HasDerivAt (netFlux m) (rev m x * a') x := by
  have h := hr.mul (ha.exp.sub_const 1)
  apply (h.congr_of_eventuallyEq (show netFlux m =ᶠ[𝓝 x]
    fun y => rev m y * (exp (affinity m y) - 1) from
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ domain m from hd) fun y hy =>
        netFlux_eq m y hy)).congr_deriv
  simp [hz]

end ReversibleInterface

end

end Chemlib.Kinetics

namespace Chemlib.Kinetics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Molar driving force at thermal energy RT. -/
noncomputable def affinityWork {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)
    (e : Quantity MolarEnergy) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((⟨ReversibleInterface.affinity m x⟩ : Quantity Dimensionless) * e)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem affinityWork_value {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)
    (e : Quantity MolarEnergy) :
    (affinityWork m x e).value =
      ReversibleInterface.affinity m x * e.value := by
  unfold affinityWork
  chemlib_units

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_affinityWork (u : UnitScale)
    {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)
    (e : Quantity MolarEnergy) :
    toUnits u (affinityWork m x e) =
      toUnits u (⟨ReversibleInterface.affinity m x⟩ : Quantity Dimensionless) * toUnits u e := by
  unfold affinityWork
  rw [toUnits_cast, toUnits_mul]

end Chemlib.Kinetics
