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
@[positivity @Chemlib.Thermodynamics.ThermodynamicPhase.temperature _ _ _ _]
meta def evalTemperature : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Thermodynamics.ThermodynamicPhase.pressure _ _ _ _]
meta def evalPressure : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Thermodynamics.ThermodynamicPhase.molarVolume _ _ _ _]
meta def evalMolarVolume : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Kinetics.ActivatedRateClass.ActivatedRateLaw.rate _ _]
meta def evalActivatedRate : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.SurfaceAndCatalysis.IsothermClass.AdsorptionIsotherm.coverage _ _]
meta def evalCoverage : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.minVolume _]
meta def evalMinVolume : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.gasConstant _]
meta def evalEquationGasConstant : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Foundations.ChemicalMixture.activity _ _ _]
meta def evalActivity : PositivityExt where
  eval {_ _} _ _ _ := pure .none
@[positivity @Chemlib.Foundations.ChemicalMixture.moles _ _ _]
meta def evalMoles : PositivityExt where
  eval {_ _} _ _ _ := pure .none
end Chemlib.Meta.PositivityClasses
