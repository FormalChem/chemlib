/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.DimEq
public import Chemlib.Meta.PositivityPremises
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Mathlib.Util.Qq
public import Mathlib.Tactic.Positivity
public import Chemlib.Foundations.QuantityBridge
public import Mathlib.Tactic.FieldSimp

/-!
# Sign, unit and algebra tactics for chemistry

## Mathematical scope

* `chemlib_pos` makes the sign witnesses in local premise records available to `positivity`.
* `chemlib_units` proves dimension identities and reduces quantity equalities to real arithmetic.
* `chemlib_simp_all` simplifies chemical laws and uses the sign witnesses for side conditions.

## Validity

The tactics use the hypotheses of the current goal. Dimensional agreement alone supplies
neither positivity nor permission to cancel a denominator.

## Physical Scope

- **Premise structure**: `Basic` contains Lean metaprogramming declarations for the
  repository's formal syntax, attributes, simplification, or tactic interfaces.
- **Physical idealizations**: No physical model is introduced; behavior is determined by
  elaborator state, registered attributes, and explicit tactic hypotheses.
- **Validity regime**: The declarations apply to the imported Lean environment and the
  documented chemical expressions accepted by their types and typeclass instances.
- **Failure modes**: Missing imports, attributes, instances, or well-typed hypotheses
  prevent the corresponding elaboration, simplification, or tactic result.
- **Regime-independent results**: Soundness follows from Lean kernel checking of the
  generated terms and from the explicit propositions used by each tactic.
-/

@[expose] public section

namespace Chemlib.Foundations.UnitSystems

open Chemlib.Foundations.Premises

/-- The SI coordinate of an absolute temperature is its kelvin parameter. -/
@[chemlib_simp] theorem temperatureQuantity_value (t : PositiveTemperature) :
    (temperatureQuantity t).value = t.T := rfl

/-- The SI coordinate of a symbolic molar gas constant. -/
@[chemlib_simp] theorem gasConstantQuantity_value (r : GasConstant) :
    (gasConstantQuantity r).value = r.R := rfl

/-- The SI coordinate of a symbolic Boltzmann constant. -/
@[chemlib_simp] theorem boltzmannQuantity_value (k : BoltzmannConstant) :
    (boltzmannQuantity k).value = k.kB := rfl

/-- The SI coordinate of a symbolic Faraday constant. -/
@[chemlib_simp] theorem faradayQuantity_value (f : FaradayConstant) :
    (faradayQuantity f).value = f.F := rfl

/-- The SI coordinate of a symbolic Planck constant. -/
@[chemlib_simp] theorem planckQuantity_value (p : PlanckConstant) :
    (planckQuantity p).value = p.h := rfl

/-- The molar thermal energy in joules per mole. -/
@[chemlib_simp] theorem molarThermalEnergyQuantity_value (s : ThermalState) :
    (molarThermalEnergyQuantity s).value = s.R * s.T := rfl

/-- The thermal energy per particle in joules. -/
@[chemlib_simp] theorem molecularThermalEnergyQuantity_value (k : BoltzmannConstant)
    (t : PositiveTemperature) : (molecularThermalEnergyQuantity k t).value = k.kB * t.T := rfl

attribute [chemlib_simp] dimensionless_ratio_unit_invariant toUnits_molarThermalEnergy
  toUnits_molecularThermalEnergy dimScale_pos UnitScale.scale_pos

end Chemlib.Foundations.UnitSystems

namespace Chemlib.Meta.ChemTactics

open Lean Meta Elab Tactic
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

open Qq Mathlib.Meta.Positivity in
/-- Retain positivity when `dimScale_base` simplifies a conversion factor to a base scale. -/
@[positivity Chemlib.Foundations.UnitSystems.UnitScale.scale _ _]
meta def evalBaseScale : PositivityExt where
  eval {u α} _ po e :=
    match po with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(UnitScale.scale $s $b) =>
        assertInstancesCommute
        pure (.positive q(UnitScale.scale_pos $s $b))
      | _, _, _ => pure .none

open Qq Mathlib.Meta.Positivity in
/-- A coherent scale is positive in every dimension, including fractional dimensions. -/
@[positivity Chemlib.Foundations.UnitSystems.dimScale _ _]
meta def evalCoherentScale : PositivityExt where
  eval {u α} _ po e :=
    match po with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(dimScale $s $d) =>
        assertInstancesCommute
        pure (.positive q(dimScale_pos $s $d))
      | _, _, _ => pure .none

/-- Collect the actual proof fields, including those inherited through multiple parents.
Using free variables directly also handles shadowed names and locally projected records. -/
private meta def premiseSigns : MetaM (Array Hypothesis) := do
  let env ← getEnv
  let mut facts := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some name := (← whnfR decl.type).getAppFn.constName? | continue
    unless isStructure env name do continue
    for field in getStructureFieldsFlattened env name false do
      let value ← mkProjection decl.toExpr field
      let type ← inferType value
      if type.isAppOf ``LT.lt || type.isAppOf ``LE.le then
        facts := facts.push { userName := field, type, value }
  return facts

/-- Prove strict positivity, nonnegativity or nonzeroness using premise projections and
the registered chemistry rules. If necessary, retry on real coordinates of quantities. -/
elab (name := chemlibPos) "chemlib_pos" : tactic => do
  liftMetaTactic1 fun goal => do
    let target ← withReducible goal.getType'
    let isNe := target.ne?.isSome || (target.not?.bind Expr.eq?).isSome
    unless target.isAppOf ``LT.lt || target.isAppOf ``LE.le || isNe do
      throwTacticEx `chemlib_pos goal m!"expected a positivity, nonnegativity or nonzero goal"
    let (_, goal) ← goal.assertHypotheses (← premiseSigns)
    return some goal
  try
    liftMetaFinishingTactic Mathlib.Meta.Positivity.positivity
  catch err =>
    let retry ← `(tactic| simp only [
      show ∀ {d : Dimension} (x : Quantity d), x ≠ 0 ↔ x.value ≠ 0 from
        fun {_} _ => not_congr Quantity.ext_iff, chemlib_simp,
      Chemlib.Foundations.UnitSystems.toUnits, ofUnits] at * <;> positivity)
    unless ← tryTactic (withoutRecover (evalTactic retry)) do
      throwTacticEx `chemlib_pos (← getMainGoal) err.toMessageData

/-- Real-valued readings and scale factors can occur on either side, under arithmetic. -/
private meta def containsReading (e : Expr) : Bool :=
  -- Match only fully applied coordinate, conversion, base scale and dimension scale constants.
  (e.find? fun t =>
    t.isAppOfArity ``Quantity.value 2 ||
    t.isAppOfArity ``Chemlib.Foundations.UnitSystems.toUnits 3 ||
    t.isAppOfArity ``UnitScale.scale 2 || t.isAppOfArity ``dimScale 2).isSome

/-- Check the original equality before simplification can erase its unit information. -/
private meta def isUnitEquality (target : Expr) : MetaM Bool := do
  let some (α, lhs, rhs) := target.consumeMData.eq? | return false
  let α ← whnfR α
  if α.isAppOf ``Quantity || α.isConstOf ``BaseDimension then return true
  if α.isConstOf ``Real then return containsReading lhs || containsReading rhs
  return ← withReducible (isDefEq α (mkConst ``Dimension))

/-- Shared solver: after chemistry simplification the residual equality may be purely scalar. -/
private meta def unitSolver : TacticM (TSyntax `tactic) :=
  `(tactic| first
    | solve | dim_eq
    | ((try simp (disch := chemlib_pos) only [chemlib_simp, Quantity.ext_iff]) <;>
        (try simp only [Chemlib.Foundations.UnitSystems.toUnits, ofUnits, chemlib_simp]) <;>
        first | ring1 | (field_simp (disch := first | assumption | chemlib_pos) <;> ring1))
    | fail "check dimensions, scalar equality and nonzero denominators")

/-- Prove a dimension identity or an equality of quantities or readings. First preserve
coherent conversion rules, then expand residual readings and clear provably nonzero factors.
Reject non-equalities (including `≠`) and scalar equalities without a reading or scale factor. -/
elab (name := chemlibUnits) "chemlib_units" : tactic => withMainContext do
  let goal ← getMainGoal
  unless ← isUnitEquality (← getMainTarget) do
    throwTacticEx `chemlib_units goal
      m!"expected an equality of dimensions, quantities, readings or scales"
  unless ← tryTactic (withoutRecover (evalTactic (← unitSolver))) do
    throwTacticEx `chemlib_units goal m!"check dimensions, scalar equality and nonzero denominators"

/-- Simplify the target using ordinary and chemistry simp rules, proving their sign
conditions with `chemlib_pos`, then close remaining signs or algebraic identities. -/
elab (name := chemlibSimpAll) "chemlib_simp_all" : tactic => do
  let solver ← unitSolver
  let simpAll ← `(tactic| (
    (try simp (disch := chemlib_pos) [chemlib_simp]) <;>
      first | chemlib_pos | $solver:tactic))
  unless ← tryTactic (withoutRecover (evalTactic simpAll)) do
    throwTacticEx `chemlib_simp_all (← getMainGoal)
      m!"check sign hypotheses, dimensions, scalar equality and nonzero denominators"

end Chemlib.Meta.ChemTactics
