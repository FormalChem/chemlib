/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.DissipativeChannel
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.EntropyVariational
public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.Meta.SimpSets
public import Mathlib.Tactic.GCongr

/-!
# Monotonicity rules for chemistry abstractions

The declarations expose order-preserving operations and certified response maps
as opt-in `gcongr` rules.

## Physical Scope

- **Premise structure**: Every sign condition is an explicit argument.
- **Validity regime**: Division and fractional powers retain their domain signs.
- **Failure modes**: A missing sign condition prevents monotonicity.
- **Regime-independent results**: Rules are ordinary order theorems.
-/

@[expose] public section

namespace Chemlib.Meta.GcongrClasses

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations
open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass
open Chemlib.Foundations.EntropyVariational

@[gcongr] theorem quantity_add_right {d : Dimension} {x y z : Quantity d}
    (h : x ≤ y) : x + z ≤ y + z := by simpa [add_comm] using add_le_add_right h z

@[gcongr] theorem quantity_add_left {d : Dimension} {x y z : Quantity d}
    (h : x ≤ y) : z + x ≤ z + y := by simpa [add_comm] using add_le_add_left h z

@[gcongr] theorem quantity_smul_right {d : Dimension} {r : ℝ}
    {x y : Quantity d} (hr : 0 ≤ r) (h : x ≤ y) : r • x ≤ r • y :=
  smul_le_smul_of_nonneg_left h hr

@[gcongr] theorem quantity_smul_left {d : Dimension} {r s : ℝ}
    {x : Quantity d} (hx : 0 ≤ x.value) (h : r ≤ s) : r • x ≤ s • x := by
  change r * x.value ≤ s * x.value
  exact mul_le_mul_of_nonneg_right h hx

@[gcongr] theorem quantity_mul_right {d e : Dimension} {x y : Quantity d}
    {z : Quantity e} (hz : 0 ≤ z.value) (h : x ≤ y) : x * z ≤ y * z := by
  change x.value * z.value ≤ y.value * z.value
  exact mul_le_mul_of_nonneg_right h hz

@[gcongr] theorem quantity_mul_left {d e : Dimension} {x : Quantity d}
    {y z : Quantity e} (hx : 0 ≤ x.value) (h : y ≤ z) : x * y ≤ x * z := by
  change x.value * y.value ≤ x.value * z.value
  exact mul_le_mul_of_nonneg_left h hx

@[gcongr] theorem quantity_div_right {d e : Dimension} {x y : Quantity d}
    {z : Quantity e} (hz : 0 < z.value) (h : x ≤ y) : x / z ≤ y / z := by
  change x.value / z.value ≤ y.value / z.value
  exact div_le_div_of_nonneg_right h (le_of_lt hz)

@[gcongr] theorem quantity_div_left {d e : Dimension} {x : Quantity d}
    {y z : Quantity e} (hx : 0 ≤ x.value) (hy : 0 < y.value)
    (h : y ≤ z) : x / z ≤ x / y := by
  change x.value / z.value ≤ x.value / y.value
  exact div_le_div_of_nonneg_left hx hy h

@[gcongr] theorem quantity_pow {d : Dimension} {x y : Quantity d}
    (hx : 0 ≤ x.value) (h : x ≤ y) (n : ℕ) : x.pow n ≤ y.pow n := by
  apply (Quantity.le_iff _ _).2
  simp only [Quantity.pow_value]
  exact pow_le_pow_left₀ hx h n

@[gcongr] theorem quantity_qpow {d : Dimension} {x y : Quantity d}
    (hx : 0 ≤ x.value) (h : x ≤ y) (q : ℚ) (hq : 0 ≤ q) :
    x.qpow q ≤ y.qpow q := by
  apply (Quantity.le_iff _ _).2
  simp only [Quantity.qpow_value]
  exact Real.rpow_le_rpow hx h (Rat.cast_nonneg.mpr hq)

@[gcongr] theorem quantity_rpow {x y : Quantity Dimensionless}
    (hx : 0 ≤ x.value) (h : x ≤ y) (r : ℝ) (hr : 0 ≤ r) :
    x.rpow r ≤ y.rpow r := by
  apply (Quantity.le_iff _ _).2
  simp only [Quantity.rpow_value]
  exact Real.rpow_le_rpow hx h hr

@[gcongr] theorem quantity_exp {x y : Quantity Dimensionless}
    (h : x ≤ y) : Quantity.exp x ≤ Quantity.exp y :=
  Quantity.exp_strictMono.monotone h

@[gcongr] theorem quantity_log {x y : Quantity Dimensionless}
    (hx : 0 < x.value) (h : x ≤ y) : Quantity.log x ≤ Quantity.log y := by
  rcases h.eq_or_lt with rfl | hxy
  · exact le_rfl
  · have hy : 0 < y.value := lt_of_lt_of_le hx h
    exact (Quantity.log_strictMonoOn hx hy hxy).le

@[gcongr] theorem quantity_toUnits (u : UnitScale) {d : Dimension}
    {x y : Quantity d} (h : x ≤ y) : toUnits u x ≤ toUnits u y :=
  toUnits_le_toUnits u h

@[gcongr] theorem quantity_ofUnits (u : UnitScale) {d : Dimension}
    {x y : ℝ} (h : x ≤ y) : ofUnits u d x ≤ ofUnits u d y := by
  change x * dimScale u d ≤ y * dimScale u d
  exact mul_le_mul_of_nonneg_right h (dimScale_pos u d).le

@[gcongr] theorem monotoneChannel_flux (C : MonotoneChannel)
    {x y : ℝ} (h : x ≤ y) : C.flux x ≤ C.flux y := C.strictMono.monotone h

@[gcongr] theorem linearTransport_flux {M : Type*} [LinearTransportLaw M]
    (m : M) {x y : ℝ} (h : x ≤ y) : LinearTransportLaw.J m x ≤ LinearTransportLaw.J m y :=
  LinearTransportLaw.flux_mono m h

@[gcongr] theorem activatedRate_rate {α : Type*} [ActivatedRateLaw α]
    (m : α) (hb : 0 < ActivatedRateLaw.barrier m)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    ActivatedRateLaw.rate m x ≤ ActivatedRateLaw.rate m y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (rate_strictMonoOn_of_barrier_pos m hb hx hy h).le

@[gcongr] theorem adsorptionCoverage {α : Type*} [AdsorptionIsotherm α]
    (m : α) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    AdsorptionIsotherm.coverage m x ≤ AdsorptionIsotherm.coverage m y :=
  AdsorptionIsotherm.coverage_monoOn m hx (hx.trans_le h) h

@[gcongr] theorem partitionFn_energy {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 ≤ β) {E₁ E₂ : ι → ℝ}
    (hE : ∀ i, E₁ i ≤ E₂ i) :
    partitionFn β E₂ ≤ partitionFn β E₁ := by
  unfold partitionFn
  apply Finset.sum_le_sum
  intro i hi
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (hE i) (neg_nonpos.mpr hβ)

theorem equilibriumFreeEnergy_partition {ι : Type*} [Fintype ι]
    [Nonempty ι] {β : ℝ} (hβ : 0 < β) {Z₁ Z₂ : ℝ}
    (h₁ : 0 < Z₁) (h₂ : 0 < Z₂) (h : Z₁ ≤ Z₂) :
    -(1 / β) * Real.log Z₂ ≤ -(1 / β) * Real.log Z₁ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hlog : Real.log Z₁ < Real.log Z₂ := Real.strictMonoOn_log h₁ h₂ hlt
    exact (mul_lt_mul_of_neg_left hlog (neg_lt_zero.mpr (one_div_pos.mpr hβ))).le

end Chemlib.Meta.GcongrClasses
