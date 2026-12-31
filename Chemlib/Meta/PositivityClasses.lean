/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Foundations.ChemicalSystemClass
public import Mathlib.Util.Qq
public import Mathlib.Tactic.Positivity.Core

/-!
# Positivity rules for certified model interfaces

Only signs stated by an interface are exposed to `positivity`.  Conditional laws
also ask the core evaluator for the sign of their explicit physical argument.

## Physical Scope

- **Premise structure**: Interface fields are used as their certified signs.
- **Validity regime**: Conditional responses retain their argument hypotheses.
- **Failure modes**: An absent class field or sign premise leaves a goal open.
- **Regime-independent results**: The extensions only elaborate checked proofs.
-/

@[expose] public section

namespace Chemlib.Meta.PositivityClasses

open Lean Meta Qq Mathlib.Meta.Positivity
open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Thermodynamics
open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations

/-- Evaluates positivity of a canonical partition function. -/
@[positivity CanonicalEnsemble.partitionZ _]
meta def evalPartitionZ : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(@CanonicalEnsemble.partitionZ $M $inst $m) =>
        assertInstancesCommute
        pure (.positive q(CanonicalEnsemble.partitionZ_pos $m))
      | _, _, _ => pure .none
/-- Evaluates nonnegativity of canonical energy variance. -/
@[positivity CanonicalEnsemble.energyVariance _]
meta def evalEnergyVariance : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(@CanonicalEnsemble.energyVariance $M $inst $m) =>
        assertInstancesCommute
        pure (.nonnegative q(CanonicalEnsemble.energyVariance_nonneg $m))
      | _, _, _ => pure .none
/-- Evaluates nonnegativity of canonical heat capacity. -/
@[positivity CanonicalEnsemble.heatCapacity _]
meta def evalHeatCapacity : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(@CanonicalEnsemble.heatCapacity $M $inst $m) =>
        assertInstancesCommute
        pure (.nonnegative q(Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacity_nonneg $m))
      | _, _, _ => pure .none
/-- Evaluates positivity of a phase molar volume. -/
@[positivity @Chemlib.Thermodynamics.ThermodynamicPhase.molarVolume _ _ _ _ _ _]
meta def evalMolarVolume : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ),
          ~q(@ThermodynamicPhase.molarVolume $P $S $instS $instM $instP $p) =>
        assertInstancesCommute
        pure (.positive q(@ThermodynamicPhase.volume_pos $P $S $instS $instM $instP $p))
      | _, _, _ => pure .none
/-- Evaluates positivity of an activated rate under positive temperature. -/
@[positivity @Chemlib.Kinetics.ActivatedRateClass.ActivatedRateLaw.rate _ _ _ _]
meta def evalActivatedRate : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@ActivatedRateLaw.rate $M $inst $m $T) =>
        let some hT := (← core q(inferInstance) (some q(inferInstance)) T).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(@rate_pos $M $inst $m $T $hT))
      | _, _, _ => pure .none
/-- Evaluates nonnegativity of adsorption coverage. -/
@[positivity @Chemlib.SurfaceAndCatalysis.IsothermClass.AdsorptionIsotherm.coverage _ _ _ _]
meta def evalCoverage : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@AdsorptionIsotherm.coverage $M $inst $m $p) =>
        let some hp := (← core q(inferInstance) (some q(inferInstance)) p).toNonneg
          | return .none
        assertInstancesCommute
        pure (.nonnegative q(@AdsorptionIsotherm.coverage_nonneg $M $inst $m $p $hp))
      | _, _, _ => pure .none
/-- Evaluates nonnegativity of an equation-of-state minimum volume. -/
@[positivity @Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.minVolume _ _ _]
meta def evalMinVolume : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@EquationOfState.minVolume $M $inst $m) =>
        assertInstancesCommute
        pure (.nonnegative q(@EquationOfState.minVolume_nonneg $M $inst $m))
      | _, _, _ => pure .none
/-- Evaluates positivity of an equation-of-state gas constant. -/
@[positivity @Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.gasConstant _ _ _]
meta def evalEquationGasConstant : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@EquationOfState.gasConstant $M $inst $m) =>
        assertInstancesCommute
        pure (.positive q(@EquationOfState.gasConstant_pos $M $inst $m))
      | _, _, _ => pure .none
/-- Evaluates positivity of a mixture activity. -/
@[positivity @Chemlib.Foundations.ChemicalMixture.activity _ _ _ _ _ _]
meta def evalActivity : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@ChemicalMixture.activity $M $S $instS $instM $m $i) =>
        assertInstancesCommute
        pure (.positive q(@ChemicalMixture.activity_pos $M $S $instS $instM $m $i))
      | _, _, _ => pure .none
/-- Evaluates nonnegativity of a mixture amount. -/
@[positivity @Chemlib.Foundations.ChemicalMixture.moles _ _ _ _ _ _]
meta def evalMoles : PositivityExt where
  eval {u α} _ p? e :=
    match p? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@ChemicalMixture.moles $M $S $instS $instM $m $i) =>
        assertInstancesCommute
        pure (.nonnegative q(@ChemicalMixture.moles_nonneg $M $S $instS $instM $m $i))
      | _, _, _ => pure .none

/-- A canonical ensemble has a strictly positive partition function. -/
theorem canonical_partitionZ_pos {M : Type*} [CanonicalEnsemble M] (m : M) :
    0 < CanonicalEnsemble.partitionZ m :=
  CanonicalEnsemble.partitionZ_pos m

end Chemlib.Meta.PositivityClasses
