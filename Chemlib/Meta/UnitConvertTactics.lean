/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Exact chemical readings in coherent unit systems
## Physical Scope

- **Premise structure**: `UnitConvertTactics` contains Lean metaprogramming declarations for the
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

open Chemlib.Foundations.Units Chemlib.Foundations.Premises

noncomputable section

/-- Change one SI base unit and retain the six others. -/
def singleBaseScale (b : BaseDimension) (x : ℝ) (hx : 0 < x) : UnitScale where
  scale i := if i = b then x else 1
  scale_pos i := by split <;> first | exact hx | exact one_pos

/-- One electronvolt per energy unit, with metre and second unchanged. -/
def evScale : UnitScale := singleBaseScale .mass electronVolt.value elementaryCharge_pos

/-- One bar per pressure unit. -/
def barScale : UnitScale := singleBaseScale .mass barPressure.value (by norm_num [barPressure])

/-- One standard atmosphere per pressure unit. -/
def atmScale : UnitScale :=
  singleBaseScale .mass standardAtmosphere.value (by norm_num [standardAtmosphere])

/-- One angstrom per length unit. -/
def angstromScale : UnitScale := singleBaseScale .length (1 / 10 ^ 10) (by norm_num)

/-- One kilojoule per mole per molar energy unit, retaining the joule as energy unit. -/
def kJPerMolScale : UnitScale :=
  singleBaseScale .amount (1 / kilojoulePerMole.value) (by norm_num [kilojoulePerMole])

/-- One thermochemical kilocalorie per mole per molar energy unit, retaining the joule. -/
def kcalPerMolScale : UnitScale :=
  singleBaseScale .amount (1 / kilocaloriePerMole.value) (by norm_num [kilocaloriePerMole])

/-- Positive atomic calibrations in metres and joules. -/
structure AtomicUnits where
  /-- Bohr radius in metres. -/
  bohr : ℝ
  bohr_pos : 0 < bohr
  /-- Hartree energy in joules. -/
  hartree : ℝ
  hartree_pos : 0 < hartree

/-- Length measured in Bohr radii. -/
def bohrScale (a : AtomicUnits) : UnitScale := singleBaseScale .length a.bohr a.bohr_pos

/-- Energy measured in hartrees. -/
def hartreeScale (a : AtomicUnits) : UnitScale := singleBaseScale .mass a.hartree a.hartree_pos

/-- Energy of a photon at one inverse centimetre, using the exact SI speed of light. -/
def wavenumberScale (p : PlanckConstant) : UnitScale :=
  singleBaseScale .mass (p.h * 299792458 * 100) (by chemlib_pos)

open Lean Meta Elab Tactic

-- SI definitions and derived readings. Experimental calibrations are never assigned numbers.
private meta def readings : Array Name := #[
  ``elementaryCharge, ``avogadroConstant, ``planckConstant, ``boltzmannConstant,
  ``gasConstant, ``faradayConstant, ``gasConstantOfUnits, ``faradayConstantOfUnits,
  ``planckConstantOfUnits, ``boltzmannConstantOfUnits, ``electronVolt, ``barPressure,
  ``standardAtmosphere, ``kilojoulePerMole, ``kilocaloriePerMole, ``thermochemicalCalorie,
  ``evScale, ``barScale, ``atmScale, ``angstromScale, ``kJPerMolScale, ``kcalPerMolScale,
  ``bohrScale, ``hartreeScale, ``wavenumberScale, ``singleBaseScale, ``thermochemScale,
  ``Chemlib.Foundations.UnitSystems.toUnits, ``ofUnits, ``siScale]

private meta def hasReading (e : Expr) : Bool :=
  (e.find? fun t =>
    t.isAppOfArity ``Quantity.value 2 || t.isAppOfArity ``dimScale 2 ||
    t.isAppOfArity ``UnitScale.scale 2 || t.isAppOfArity ``Quantity 1 ||
    (t.constName?.any readings.contains)).isSome

-- Follow only listed dependencies, e.g. evScale → electronVolt → elementaryCharge.
-- Keep dimScale opaque so that coherent products reduce before any real powers appear.
private meta def normalizeReading (goal : MVarId) : MetaM (Option MVarId) := goal.withContext do
  let mut pending := (← instantiateMVars (← goal.getType)).getUsedConstants
  let mut seen : NameSet := {}
  let mut rules : SimpTheorems := {}
  for _ in [:readings.size] do
    let some n := pending.find? (fun n => readings.contains n && !seen.contains n) | break
    seen := seen.insert n
    rules ← rules.addDeclToUnfold n
    if let some body := (← getConstInfo n).value? then
      pending := pending ++ body.getUsedConstants
  for n in #[``Quantity.ext_iff, ``Quantity.le_iff, ``Quantity.lt_iff, ``Quantity.cast_value,
      ``Quantity.smul_value, ``Quantity.nsmul_value, ``Quantity.zsmul_value, ``Quantity.mul_value,
      ``Quantity.div_value, ``Quantity.add_value, ``Quantity.sub_value, ``Quantity.zero_value,
      ``Quantity.neg_value, ``Quantity.inv_value, ``Quantity.pow_value, ``Quantity.zpow_value,
      ``two_smul, ``dimScale_zero, ``dimScale_si, ``dimScale_base, ``dimScale_add, ``dimScale_sub,
      ``dimScale_neg, ``dimScale_mul_scale, ``dimScale_inv_scale] do
    rules ← rules.addConst n
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simpGoal goal ctx
  return result.map Prod.snd

private meta def solveReading (arith : TSyntax `tactic) : TacticM Unit := do
  let some goal ← normalizeReading (← getMainGoal) | replaceMainGoal []; return
  replaceMainGoal [goal]
  -- Expand dimensions after dependent Quantity projections have been eliminated.
  let factors ← `(tactic| try simp only [chemlib_dim, two_smul, dimScale_zero, dimScale_base,
    dimScale_si, dimScale_add, dimScale_sub, dimScale_neg])
  evalTactic (← `(tactic| $factors:tactic <;> $arith:tactic))

/-- Prove coherent unit conversions and exact SI identities. Molarizing a particle energy
requires an explicit Avogadro factor. Atomic calibrations remain symbolic. -/
elab (name := chemlibConvert) "chemlib_convert" : tactic => withMainContext do
  let target := (← getMainTarget).consumeMData
  let some (α, _, _) := target.eq? | throwError "chemlib_convert expects a unit equality"
  if ← withReducible (isDefEq α (mkConst ``Dimension)) then
    evalTactic (← `(tactic| solve | dim_eq))
    return
  if α.isConstOf ``BaseDimension then
    evalTactic (← `(tactic| chemlib_units))
    return
  unless (α.isAppOf ``Quantity || α.isConstOf ``Real || α.isConstOf ``UnitScale) &&
      (hasReading target || α.isConstOf ``UnitScale) do
    throwError "chemlib_convert expects quantities, scales or exact SI readings"
  let arith ← `(tactic| solve
    | norm_num <;> first | chemlib_pos | ring1 | (field_simp (disch := chemlib_pos) <;> ring1))
  unless ← tryTactic (withoutRecover (solveReading arith)) do
    evalTactic (← `(tactic| chemlib_units))

private meta partial def solveInterval : TacticM Unit := withMainContext do
  let target := (← getMainTarget).consumeMData
  let isInterval := target.isAppOfArity ``Membership.mem 5 && Id.run do
    let set := target.appFn!.appArg!.consumeMData
    return set.isAppOf ``Set.Icc || set.isAppOf ``Set.Ioo
  if target.isAppOf ``And || isInterval then
    let goals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels ``And.intro)
    replaceMainGoal goals
    for _ in goals do solveInterval
    return
  unless (target.isAppOf ``LT.lt || target.isAppOf ``LE.le) && hasReading target do
    throwError "chemlib_interval expects a chemistry reading in each bound"
  solveReading (← `(tactic| solve | norm_num <;> first | chemlib_pos | linarith | nlinarith))

/-- Certify strict or weak bounds, conjunctions and open or closed chemistry intervals. -/
elab (name := chemlibInterval) "chemlib_interval" : tactic => solveInterval

/-- Close numerical bounds, including pairs of interval endpoints and symbolic sign goals. -/
syntax (name := chemlibBound) "chemlib_bound" : tactic

macro_rules
  | `(tactic| chemlib_bound) =>
    `(tactic| solve
      | ((try simp only [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo]) <;>
          (repeat' apply And.intro) <;>
          first | (solve | norm_num) | chemlib_pos | nlinarith))

/-- Discharge dimension equalities and homogeneous quantity type constraints. -/
syntax (name := dimCheck) "dim_check" : tactic

macro_rules
  | `(tactic| dim_check) =>
    `(tactic| solve | dim_eq | chemlib_units)

/-- Normalize coherent-unit conversions, including named chemistry scales. -/
syntax (name := unitConvert) "unit_convert" : tactic

macro_rules
  | `(tactic| unit_convert) =>
    `(tactic| solve
      | chemlib_convert
      | ((try simp only [toUnits_ofUnits, ofUnits_toUnits, toUnits_si, toUnits_dimensionless,
          chemlib_simp]) <;>
          (try field_simp (disch := chemlib_pos)) <;> ring1))

/-- An electronvolt is the energy unit of the electronvolt scale. -/
theorem electronVolt_reading : toUnits evScale electronVolt = 1 := by chemlib_convert

/-- Energy calibration for a photon of wavenumber one inverse centimetre. -/
theorem wavenumber_energy (p : PlanckConstant) :
    dimScale (wavenumberScale p) Energy = p.h * 299792458 * 100 := by chemlib_convert

/-- The atomic length unit is precisely the calibrated Bohr radius. -/
theorem bohr_length (a : AtomicUnits) : dimScale (bohrScale a) (base .length) = a.bohr := by
  simp [bohrScale, dimScale_base, singleBaseScale]

/-- A multiple of the calibrated Hartree energy retains its coefficient. -/
theorem hartree_reading (a : AtomicUnits) (x : ℝ) :
    toUnits (hartreeScale a) (ofUnits siScale Energy (a.hartree * x)) = x := by
  chemlib_convert

end

end Chemlib.Foundations.UnitSystems
