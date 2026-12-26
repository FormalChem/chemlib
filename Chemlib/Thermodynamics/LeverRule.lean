/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.ExcessGibbsPhaseEq
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Two-phase mass balance and the lever rule

A mixture whose overall composition lies between the compositions of two coexisting phases splits
into phase fractions fixed by the overall composition alone. Each component obeys its own mole
balance, and combining the component balances with the normalisation of the phase fractions gives
the phase fractions as the ratios of the opposite tie-line segments. The fractions are nonnegative
and sum to one whenever the two phase compositions differ and the overall composition lies between
them, and the reconstruction of the overall composition from the phase fractions is an identity of
the component balances rather than an extra hypothesis. Phase compositions are taken from the
phase boundary; interfacial effects, finite phase volumes and non-equilibrium splitting are not
modelled.

## Physical scope

- **Physical idealizations**: Two homogeneous phases in equilibrium at fixed temperature and
  pressure obey a closed material balance with no interfacial excess or chemical reaction.
- **Validity regime**: Use the same composition basis for both phases and the mixture.
  When `xL < xV` and `x ∈ [xL, xV]`, the phase fractions lie in `[0, 1]` and sum to one.
  In the interior their ratio is `(xV - x) / (x - xL)`.
- **Failure modes**: Coincident endpoints leave the fractions undetermined. Outside the
  tie line one fraction is negative and the other exceeds one.
- **Regime-independent results**: `leverFractions_sum`, `leverFractionV_eq_one_sub`,
  `leverFractionL_eq_overall`, `leverFractionV_eq_overall`, `leverFractionL_endpoint_vapour`, and
  `leverFractionL_endpoint_liquid` require only `xV ≠ xL` (holding for all real `x`, including
  outside `[xL, xV]` or with `xV < xL`), and `phaseFractions_unique` additionally requires
  normalization `fL + fV = 1` and mass balance `fL * xL + fV * xV = x`;
  `overallComposition_mem_interval` holds for any `fL ∈ [0, 1]` and `xL ≤ xV` (including
  `xL = xV`); and `overallVector_from_component_balance` holds for arbitrary `n`-component
  composition vectors whenever `nL + nV ≠ 0`.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.LeverRule

noncomputable section

/-- Liquid-phase fraction of a two-phase mixture of overall composition `x` whose phase
compositions are `xL` and `xV`. -/
def leverFractionL (x xL xV : ℝ) : ℝ := (xV - x) / (xV - xL)

/-- Vapour-phase fraction, the complement of `leverFractionL`. -/
def leverFractionV (x xL xV : ℝ) : ℝ := (x - xL) / (xV - xL)

/-- Fraction of the total mole number carried by a phase with `nL` moles when the other phase has
`nV` moles. -/
def phaseFractionFromAmounts (nL nV : ℝ) : ℝ := nL / (nL + nV)

/-- Composition reconstructed from a phase fraction and the two phase compositions. -/
def overallComposition (fL xL xV : ℝ) : ℝ := fL * xL + (1 - fL) * xV

/-- Componentwise composition vector reconstructed from a phase fraction. -/
def overallVector {n : ℕ} (fL : ℝ) (xL xV : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fL * xL i + (1 - fL) * xV i

theorem leverFractions_sum {x xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionL x xL xV + leverFractionV x xL xV = 1 := by
  unfold leverFractionL leverFractionV
  rw [← add_div, div_eq_iff (sub_ne_zero.mpr h)]
  ring

theorem leverFractionV_eq_one_sub {x xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionV x xL xV = 1 - leverFractionL x xL xV := by
  linarith only [leverFractions_sum (x := x) h]

theorem leverFractionL_eq_overall {x xL xV : ℝ} (h : xV ≠ xL) :
    overallComposition (leverFractionL x xL xV) xL xV = x := by
  unfold overallComposition leverFractionL
  field_simp [sub_ne_zero.mpr h]
  ring

theorem leverFractionV_eq_overall {x xL xV : ℝ} (h : xV ≠ xL) :
    overallComposition (leverFractionV x xL xV) xV xL = x := by
  rw [leverFractionV_eq_one_sub h]
  simpa only [overallComposition, sub_sub_cancel,
      add_comm] using leverFractionL_eq_overall (x := x) h

theorem leverFractionL_pos {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    0 < leverFractionL x xL xV := by
  exact div_pos (sub_pos.mpr hxV) (sub_pos.mpr (hxL.trans hxV))

theorem leverFractionL_lt_one {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    leverFractionL x xL xV < 1 := by
  exact (div_lt_one (sub_pos.mpr (hxL.trans hxV))).mpr (sub_lt_sub_left hxL _)

theorem leverFractionV_pos {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    0 < leverFractionV x xL xV := by
  exact div_pos (sub_pos.mpr hxL) (sub_pos.mpr (hxL.trans hxV))

theorem leverFractionV_lt_one {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    leverFractionV x xL xV < 1 := by
  exact (div_lt_one (sub_pos.mpr (hxL.trans hxV))).mpr (sub_lt_sub_right hxV _)

theorem leverFraction_ratio {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    leverFractionL x xL xV / leverFractionV x xL xV = (xV - x) / (x - xL) := by
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr (hxL.trans hxV).ne') _ _

theorem leverFractionL_endpoint_vapour {xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionL xV xL xV = 0 := by
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  simp

theorem leverFractionL_endpoint_liquid {xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionL xL xL xV = 1 := by
  exact div_self (sub_ne_zero.mpr h)

theorem phaseFractions_unique {x xL xV fL fV : ℝ} (h : xV ≠ xL) (hsum : fL + fV = 1)
    (hmass : fL * xL + fV * xV = x) :
    fL = leverFractionL x xL xV ∧ fV = leverFractionV x xL xV := by
  have hL : fL = leverFractionL x xL xV := by
    apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
    linear_combination xV * hsum - hmass
  refine ⟨hL, ?_⟩
  rw [leverFractionV_eq_one_sub h, ← hL]
  linarith only [hsum]

theorem overallComposition_mem_interval {fL xL xV : ℝ} (h0 : 0 ≤ fL) (h1 : fL ≤ 1)
    (hsep : xL ≤ xV) :
    overallComposition fL xL xV ∈ Set.Icc xL xV := by
  constructor
  · unfold overallComposition
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hsep)]
  · unfold overallComposition
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr hsep)]

/-- Componentwise material balance: the overall mole fraction of every component computed from the
mole numbers of the two phases equals the lever reconstruction from the phase fraction. -/
theorem overallVector_from_component_balance {n : ℕ} {nL nV : ℝ} (htot : nL + nV ≠ 0)
    (xL xV : Fin n → ℝ) :
    ∀ i, (nL * xL i + nV * xV i) / (nL + nV) =
      overallVector (phaseFractionFromAmounts nL nV) xL xV i := by
  intro i
  unfold overallVector phaseFractionFromAmounts
  field_simp [htot]
  ring

/-- The lever fraction of the liquid phase is the fraction of the total mole number obtained from
the tie-line segment lengths. -/
theorem leverFractionL_eq_amountFraction {x xL xV : ℝ} (h : xL < xV) :
    leverFractionL x xL xV = phaseFractionFromAmounts (xV - x) (x - xL) := by
  unfold leverFractionL phaseFractionFromAmounts
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr
  rw [sub_add_sub_cancel, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

variable (l g : Quantity (base .amount))

/-- Dimensionless liquid fraction in a two-phase sample. -/
def liquidFraction : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (l / (l + g))

/-- The liquid fraction reproduces the amount formula in every coherent system. -/
theorem liquidFraction_toUnits (u : UnitScale) (_hl : 0 < l.value) (_hg : 0 < g.value) :
    (liquidFraction l g).value = phaseFractionFromAmounts (toUnits u l) (toUnits u g) := by
  rw [phaseFractionFromAmounts, ← toUnits_add, dimensionless_ratio_unit_invariant]
  rfl

/-- At a common thermal state the two extensive RT scales give the same liquid fraction. -/
theorem liquidFraction_thermal (t : ThermalState) (hl : 0 < l.value) (hg : 0 < g.value) :
    phaseFractionFromAmounts (l * molarThermalEnergyQuantity t).value
      (g * molarThermalEnergyQuantity t).value = (liquidFraction l g).value := by
  rw [phaseFractionFromAmounts, Quantity.mul_value, Quantity.mul_value, ← add_mul,
    mul_div_mul_right _ _ (molarThermalEnergyQuantity_pos t).ne',
    liquidFraction_toUnits l g siScale hl hg, toUnits_si, toUnits_si]
  rfl

end

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Amount of liquid from the molar liquid fraction on a tie line. -/
noncomputable def liquidAmount
    (fraction : Quantity Dimensionless) (total : Quantity (base .amount)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (fraction * total)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem liquidAmount_value
    (fraction : Quantity Dimensionless) (total : Quantity (base .amount)) :
    (liquidAmount fraction total).value = fraction.value * total.value := by
  unfold liquidAmount
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_liquidAmount (u : UnitScale)
    (fraction : Quantity Dimensionless) (total : Quantity (base .amount)) :
    toUnits u (liquidAmount fraction total) = toUnits u fraction * toUnits u total := by
  unfold liquidAmount
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem liquidAmount_recover
    (fraction : Quantity Dimensionless) (total : Quantity (base .amount))
    (h : 0 < total.value) :
    (liquidAmount fraction total).value / total.value = fraction.value := by
  rw [liquidAmount_value]
  have hn : total.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- The liquid and vapor shares exhaust the sample. -/
theorem split_amount (n : Quantity (base .amount)) {x l v : ℝ} (h : v ≠ l) :
    liquidAmount ⟨leverFractionL x l v⟩ n + liquidAmount ⟨leverFractionV x l v⟩ n = n := by
  apply Quantity.ext
  change leverFractionL x l v * n.value + leverFractionV x l v * n.value = n.value
  rw [← add_mul, leverFractions_sum h, one_mul]
end ThermoUnits

end Chemlib.Thermodynamics.LeverRule

noncomputable section

namespace Chemlib.Thermodynamics.LeverRule

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open ChemicalMixture ExcessGibbsPhaseEq

/-- Two physical phase compositions give a physical overall composition by the lever rule. -/
theorem overall_mixture_simplex {L V : Type*} {k : ℕ} [ChemicalMixture L (Fin k)]
    [ChemicalMixture V (Fin k)] (l : L) (v : V) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    overallVector f (moleFraction l) (moleFraction v) ∈ simplex k := by
  exact simplex_convex (mixture_simplex l) (mixture_simplex v) hf.1 (sub_nonneg.mpr hf.2)
    (by ring)

/-- The material balance reconstructs a normalized composition for unlike phases. -/
@[chemlib_simp] theorem overall_mixture_sum {L V : Type*} {k : ℕ} [ChemicalMixture L (Fin k)]
    [ChemicalMixture V (Fin k)] (l : L) (v : V) (f : ℝ) :
    ∑ i, overallVector f (moleFraction l) (moleFraction v) i = 1 := by
  simp only [overallVector, Finset.sum_add_distrib, ← Finset.mul_sum, sum_moleFraction_eq_one,
    mul_one]
  ring

end Chemlib.Thermodynamics.LeverRule

end
