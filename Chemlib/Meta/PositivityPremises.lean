/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Mathlib.Util.Qq
public import Mathlib.Tactic.Positivity.Core

/-!
# Positivity rules for primitive premises and low-layer quantities

The rules in this module depend only on primitive sign records, unit magnitudes,
and the core positivity evaluator.

## Physical Scope

- **Premise structure**: Primitive records carry the strict signs used here.
- **Validity regime**: Quantity powers require a positive numerical base.
- **Failure modes**: Expressions without a certified sign remain unresolved.
- **Regime-independent results**: Every returned proof is checked by the kernel.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Meta.PositivityPremises

open Lean Meta Qq Mathlib.Meta.Positivity
open Chemlib.Foundations.Premises Chemlib.Foundations.Units

private meta def premisePositive (field : Name) : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(PositiveTemperature.T $x) =>
        if field == ``PositiveTemperature.T then
          assertInstancesCommute
          pure (.positive q(PositiveTemperature.T_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(GasConstant.R $x) =>
        if field == ``GasConstant.R then
          assertInstancesCommute
          pure (.positive q(GasConstant.R_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(BoltzmannConstant.kB $x) =>
        if field == ``BoltzmannConstant.kB then
          assertInstancesCommute
          pure (.positive q(BoltzmannConstant.kB_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(FaradayConstant.F $x) =>
        if field == ``FaradayConstant.F then
          assertInstancesCommute
          pure (.positive q(FaradayConstant.F_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(PlanckConstant.h $x) =>
        if field == ``PlanckConstant.h then
          assertInstancesCommute
          pure (.positive q(PlanckConstant.h_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(PositiveVolume.V $x) =>
        if field == ``PositiveVolume.V then
          assertInstancesCommute
          pure (.positive q(PositiveVolume.V_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(PositivePressure.P $x) =>
        if field == ``PositivePressure.P then
          assertInstancesCommute
          pure (.positive q(PositivePressure.P_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(PositiveAmount.n $x) =>
        if field == ``PositiveAmount.n then
          assertInstancesCommute
          pure (.positive q(PositiveAmount.n_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(PositiveConcentration.c $x) =>
        if field == ``PositiveConcentration.c then
          assertInstancesCommute
          pure (.positive q(PositiveConcentration.c_pos $x))
        else pure .none
      | 0, ~q(ℝ), ~q(PositiveActivity.a $x) =>
        if field == ``PositiveActivity.a then
          assertInstancesCommute
          pure (.positive q(PositiveActivity.a_pos $x))
        else pure .none
      | _, _ => pure .none

/-- Evaluates positivity of a certified positive temperature. -/
@[positivity Chemlib.Foundations.Premises.PositiveTemperature.T _]
meta def evalTemperature : PositivityExt := premisePositive ``PositiveTemperature.T

/-- Evaluates positivity of a certified gas constant. -/
@[positivity Chemlib.Foundations.Premises.GasConstant.R _]
meta def evalGasConstant : PositivityExt := premisePositive ``GasConstant.R

/-- Evaluates positivity of a certified Boltzmann constant. -/
@[positivity Chemlib.Foundations.Premises.BoltzmannConstant.kB _]
meta def evalBoltzmannConstant : PositivityExt := premisePositive ``BoltzmannConstant.kB

/-- Evaluates positivity of a certified Faraday constant. -/
@[positivity Chemlib.Foundations.Premises.FaradayConstant.F _]
meta def evalFaradayConstant : PositivityExt := premisePositive ``FaradayConstant.F

/-- Evaluates positivity of a certified Planck constant. -/
@[positivity Chemlib.Foundations.Premises.PlanckConstant.h _]
meta def evalPlanckConstant : PositivityExt := premisePositive ``PlanckConstant.h

/-- Evaluates positivity of a certified positive volume. -/
@[positivity Chemlib.Foundations.Premises.PositiveVolume.V _]
meta def evalVolume : PositivityExt := premisePositive ``PositiveVolume.V

/-- Evaluates positivity of a certified positive pressure. -/
@[positivity Chemlib.Foundations.Premises.PositivePressure.P _]
meta def evalPressure : PositivityExt := premisePositive ``PositivePressure.P

/-- Evaluates positivity of a certified positive amount. -/
@[positivity Chemlib.Foundations.Premises.PositiveAmount.n _]
meta def evalAmount : PositivityExt := premisePositive ``PositiveAmount.n

/-- Evaluates positivity of a certified positive concentration. -/
@[positivity Chemlib.Foundations.Premises.PositiveConcentration.c _]
meta def evalConcentration : PositivityExt := premisePositive ``PositiveConcentration.c

/-- Evaluates positivity of a certified positive activity. -/
@[positivity Chemlib.Foundations.Premises.PositiveActivity.a _]
meta def evalActivity : PositivityExt := premisePositive ``PositiveActivity.a

/-- Evaluates positivity of primitive quantity values and powers. -/
@[positivity Chemlib.Foundations.Units.Quantity.value _]
meta def evalQuantityValue : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(avogadroConstant.value) =>
        assertInstancesCommute
        pure (.positive q(avogadroConstant_pos))
      | 0, ~q(ℝ), ~q(boltzmannConstant.value) =>
        assertInstancesCommute
        pure (.positive q(boltzmannConstant_pos))
      | 0, ~q(ℝ), ~q(elementaryCharge.value) =>
        assertInstancesCommute
        pure (.positive q(elementaryCharge_pos))
      | 0, ~q(ℝ), ~q(planckConstant.value) =>
        assertInstancesCommute
        pure (.positive q(planckConstant_pos))
      | 0, ~q(ℝ), ~q(gasConstant.value) =>
        assertInstancesCommute
        pure (.positive q(gasConstant_pos))
      | 0, ~q(ℝ), ~q(faradayConstant.value) =>
        assertInstancesCommute
        pure (.positive q(faradayConstant_pos))
      | 0, ~q(ℝ), ~q((Quantity.qpow $x $q).value) =>
        let some hx := (← core q(inferInstance) (some q(inferInstance)) q(($x).value)).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(Quantity.qpow_pos $x $q $hx))
      | 0, ~q(ℝ), ~q((Quantity.rpow $x $r).value) =>
        let some hx := (← core q(inferInstance) (some q(inferInstance)) q(($x).value)).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(Quantity.rpow_pos $x $r $hx))
      | _, _ => pure .none

/-- Evaluates positivity of the quantity exponential. -/
@[positivity Chemlib.Foundations.Units.Quantity.exp _]
meta def evalQuantityExp : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Dimensionless), ~q(Quantity.exp $x) =>
        assertInstancesCommute
        pure (.positive q(Quantity.exp_pos $x))
      | _, _, _ => pure .none

/-- Evaluates nonnegativity of the quantity absolute value. -/
@[positivity Chemlib.Foundations.Units.Quantity.abs _]
meta def evalQuantityAbs : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity $d), ~q(Quantity.abs $x) =>
        assertInstancesCommute
        pure (.nonnegative q(Quantity.abs_nonneg $x))
      | _, _, _ => pure .none

/-- Evaluates positivity of a quantity rational power. -/
@[positivity Chemlib.Foundations.Units.Quantity.qpow _ _]
meta def evalQuantityQpow : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      match u, α with
      | 0, ~q(Quantity $d) =>
        let e' : Q(Quantity $d) := q($e)
        let some hx :=
            (← core q(inferInstance) (some q(inferInstance)) q(($e').value)).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q((Quantity.pos_iff $e).mpr $hx))
      | _, _ => pure .none

/-- Evaluates positivity of a quantity real power. -/
@[positivity Chemlib.Foundations.Units.Quantity.rpow _ _]
meta def evalQuantityRpow : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(Quantity Dimensionless), ~q(Quantity.rpow $x $r) =>
        let some hx :=
            (← core q(inferInstance) (some q(inferInstance)) q(($x).value)).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q((Quantity.pos_iff (Quantity.rpow $x $r)).mpr
          (Quantity.rpow_pos $x $r $hx)))
      | _, _, _ => pure .none

/-- A positive quantity value remains positive under a real power. -/
theorem quantity_rpow_value_pos_of_value_pos (x : Quantity Dimensionless)
    (r : ℝ) (hx : 0 < x.value) :
    0 < (Quantity.rpow x r).value :=
  Quantity.rpow_pos x r hx

end Chemlib.Meta.PositivityPremises
