/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Qq
import Mathlib.Util.Qq
import Mathlib.Tactic.Positivity.Core
import Chemlib.Foundations.Units
import Chemlib.Thermodynamics.ChemicalPotential
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.StatisticalMechanics.BoltzmannGibbs
import Chemlib.ChemicalEngineering.HenryLaw
import Chemlib.Electrochemistry.ButlerVolmer
import Chemlib.Electrochemistry.NernstEquation
import Chemlib.Foundations.UnitSystems
import Chemlib.StatisticalMechanics.EnsembleCore
import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
import Chemlib.Electrochemistry.InterfaceKinetics
import Chemlib.Foundations.DimensionalLaws
import Chemlib.StatisticalMechanics.FinsetEnsemble
import Chemlib.Electrochemistry.LimitingCurrent
import Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
import Chemlib.Kinetics.ActivatedRateClass
import Chemlib.StatisticalMechanics.CanonicalSystem

/-!
# Positivity of quantities and chemical expressions

## ModelAssumptions

- **Premise structure**: Sign hypotheses are local to each expression. Partition sums use nonempty
  state spaces with finite or summable weights. Finite sets need a local proof of nonemptiness.
- **Physical idealizations**: Each rule inherits the assumptions of its scalar or dimensional law.
- **Validity regime**: Thermal laws use positive temperatures and ensemble laws use positive
  inverse temperatures. The sign tactic itself follows the algebra of each expression.
- **Failure modes**: A vanishing prefactor can prevent strict positivity. An empty state
  space has zero partition sum.
- **Regime-independent results**: Real exponentials are positive and absolute values are
  nonnegative in every dimension. The canonical ensemble supplies partition positivity.
-/

namespace Chemlib.Meta.Positivity

open Lean Meta Qq Mathlib.Meta.Positivity
open Chemlib.Foundations.Units

section ScalarLaws

open Chemlib.Thermodynamics.ChemicalPotential
open Chemlib.Kinetics.ArrheniusLaw Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
open Chemlib.StatisticalMechanics.BoltzmannGibbs Chemlib.ChemicalEngineering.HenryLaw
open Chemlib.Electrochemistry Chemlib.Electrochemistry.NernstEquation

open Chemlib.Foundations.UnitSystems Chemlib.StatisticalMechanics.EnsembleCore
open Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
open Chemlib.Electrochemistry.InterfaceKinetics

private theorem Z_pos_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) : 0 < Z β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem boltz_pos_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) (i : ι) : 0 < boltz β E i :=
  div_pos (Real.exp_pos _) (Z_pos_of_nonempty β E)

/-- Reuse the arithmetic sign rules after checking the defining expression. -/
private meta def evalFormula {α : Q(Type)} (z : Q(Zero $α))
    (po : Q(PartialOrder $α))
    (e : Q($α)) (formula : Q(ℝ)) :
    MetaM (Strictness z e (some po)) := do
  let rhs : Q($α) := formula
  let ⟨_eq⟩ ← withDefault <| assertDefEqQ e rhs
  match ← core z (some po) rhs with
  | .positive h => pure (.positive h)
  | .nonnegative h => pure (.nonnegative h)
  | .nonzero h => pure (.nonzero h)
  | .none => pure .none

/-- Determine the sign of `Quantity.value`. -/
@[positivity Chemlib.Foundations.Units.Quantity.value _]
meta def evalQuantityValue : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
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
      | _, _, _ => pure .none

/-- Determine the sign of `Quantity.exp`. -/
@[positivity Chemlib.Foundations.Units.Quantity.exp _]
meta def evalQuantityExp : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Dimensionless), ~q(Quantity.exp $x) =>
        assertInstancesCommute
        pure (.positive q(Quantity.exp_pos $x))
      | _, _, _ => pure .none

/-- Determine the sign of `Quantity.abs`. -/
@[positivity Chemlib.Foundations.Units.Quantity.abs _]
meta def evalQuantityAbs : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity $_d), _ =>
        match e with
        | ~q(Quantity.abs $x) =>
          assertInstancesCommute
          pure (.nonnegative q(Quantity.abs_nonneg $x))
        | _ => pure .none
      | _, _, _ => pure .none

/-- Determine the sign of `partitionConstant`. -/
@[positivity Chemlib.Thermodynamics.ChemicalPotential.partitionConstant _ _ _ _]
meta def evalPartitionConstant : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(partitionConstant $R $T $a $b) =>
        evalFormula z po e q(Real.exp (($b - $a) / ($R * $T)))
      | _, _, _ => pure .none

/-- Determine the sign of `arrhenius`. -/
@[positivity Chemlib.Kinetics.ArrheniusLaw.arrhenius _ _ _ _]
meta def evalArrhenius : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(arrhenius $A $Ea $R $T) =>
        evalFormula z po e q($A * Real.exp (-($Ea / ($R * $T))))
      | _, _, _ => pure .none

/-- Determine the sign of `coverage`. -/
@[positivity Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage _ _]
meta def evalLangmuirCoverage : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(coverage $K $p) =>
        evalFormula z po e q($K * $p / (1 + $K * $p))
      | _, _, _ => pure .none

/-- Determine the sign of `langmuirK`. -/
@[positivity Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.langmuirK _ _]
meta def evalLangmuirK : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(langmuirK $ka $kd) =>
        evalFormula z po e q($ka / $kd)
      | _, _, _ => pure .none

/-- Determine the sign of `henryConstant`. -/
@[positivity Chemlib.ChemicalEngineering.HenryLaw.henryConstant _ _ _ _ _]
meta def evalHenryConstant : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(henryConstant $R $T $pRef $gas $liq) =>
        evalFormula z po e q($pRef * partitionConstant $R $T $gas $liq)
      | _, _, _ => pure .none

/-- Determine the sign of `bvForward`. -/
@[positivity Chemlib.Electrochemistry.bvForward _ _ _ _]
meta def evalBvForward : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(bvForward $k $a $f $η) =>
        evalFormula z po e q($k * Real.exp ($a * $f * $η))
      | _, _, _ => pure .none

/-- Determine the sign of `bvReverse`. -/
@[positivity Chemlib.Electrochemistry.bvReverse _ _ _ _]
meta def evalBvReverse : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(bvReverse $k $a $f $η) =>
        evalFormula z po e q($k * Real.exp (-(1 - $a) * $f * $η))
      | _, _, _ => pure .none

/-- Determine the sign of `equilibriumConstantFromE0`. -/
@[positivity Chemlib.Electrochemistry.NernstEquation.equilibriumConstantFromE0 _ _ _ _ _]
meta def evalEquilibriumConstantFromE0 : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(equilibriumConstantFromE0 $E $R $T $n $F) =>
        evalFormula z po e q(Real.exp ($n * $F * $E / ($R * $T)))
      | _, _, _ => pure .none

/-- Determine the sign of `nernstSlope`. -/
@[positivity Chemlib.Electrochemistry.NernstEquation.nernstSlope _ _ _ _]
meta def evalNernstSlope : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(nernstSlope $R $T $n $F) =>
        evalFormula z po e q($R * $T / ($n * $F))
      | _, _, _ => pure .none

/-- Determine the sign of `Z`. -/
@[positivity Chemlib.StatisticalMechanics.BoltzmannGibbs.Z _ _]
meta def evalBoltzmannZ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@Z $ι $inst $β $E) =>
        let some ne ← synthInstanceQ? q(Nonempty $ι) | return .none
        assertInstancesCommute
        pure (.positive q(@Z_pos_of_nonempty $ι $inst $ne $β $E))
      | _, _, _ => pure .none

/-- Determine the sign of `boltz`. -/
@[positivity Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz _ _ _]
meta def evalBoltzmannBoltz : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@boltz $ι $inst $β $E $i) =>
        let some ne ← synthInstanceQ? q(Nonempty $ι) | return .none
        assertInstancesCommute
        pure (.positive q(@boltz_pos_of_nonempty $ι $inst $ne $β $E $i))
      | _, _, _ => pure .none

/-- Determine the sign of `dimScale`. -/
@[positivity Chemlib.Foundations.UnitSystems.dimScale _ _]
meta def evalDimScale : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(dimScale $v $d) =>
        assertInstancesCommute
        pure (.positive q(dimScale_pos $v $d))
      | _, _, _ => pure .none

/-- Determine the sign of `partitionZ`. -/
@[positivity Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ _]
meta def evalPartitionZ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@SummableEnsemble.partitionZ $ι $β $E) =>
        assertInstancesCommute
        pure (.positive q(@SummableEnsemble.partitionZ_pos $ι $β $E))
      | _, _, _ => pure .none

/-- Determine the sign of `prob`. -/
@[positivity Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob _ _]
meta def evalProb : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@SummableEnsemble.prob $ι $β $E $i) =>
        assertInstancesCommute
        pure (.positive q(@SummableEnsemble.prob_pos $ι $β $E $i))
      | _, _, _ => pure .none

/-- Determine the sign of `excitationPartition`. -/
@[positivity Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition _]
meta def evalExcitationPartition : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(excitationPartition $x) =>
        let some hx := (← core q(inferInstance) (some q(inferInstance)) x).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(excitationPartition_pos $hx))
      | _, _, _ => pure .none

/-- Determine the sign of `inverseThermalVoltage`. -/
@[positivity Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage _ _ _ _]
meta def evalInverseThermalVoltage : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(inverseThermalVoltage $n $F $R $T) =>
        evalFormula z po e q($n * $F / ($R * $T))
      | _, _, _ => pure .none

/-- Determine the sign of `activatedRate`. -/
@[positivity Chemlib.Electrochemistry.InterfaceKinetics.activatedRate _ _ _]
meta def evalActivatedRate : PositivityExt where
  eval {u α} z pα? e :=
    match pα? with
    | none => pure .none
    | some po => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(activatedRate $A $g $rt) =>
        evalFormula z po e q($A * Real.exp (-$g / $rt))
      | _, _, _ => pure .none

/-- Every coherent dimension scale is positive. -/
theorem dimScale_pos_by_positivity (u : UnitScale) (d : Dimension) :
    0 < dimScale u d := by positivity

/-- At positive inverse temperature, summable ensemble weights have positive total mass. -/
theorem partitionZ_pos_by_positivity {ι : Type*} {β : ℝ} (E : SummableEnsemble ι β)
    (_hβ : 0 < β) :
    0 < E.partitionZ := by positivity

/-- Each state has positive normalized weight at positive inverse temperature. -/
theorem prob_pos_by_positivity {ι : Type*} {β : ℝ} (E : SummableEnsemble ι β) (i : ι)
    (_hβ : 0 < β) :
    0 < E.prob i := by positivity

/-- Positive excitation spacing gives a positive oscillator partition sum. -/
theorem excitationPartition_pos_by_positivity {x : ℝ} (hx : 0 < x) :
    0 < excitationPartition x := by positivity

/-- Positive electrochemical parameters give positive inverse thermal voltage. -/
theorem inverseThermalVoltage_pos_by_positivity {n F R T : ℝ}
    (hn : 0 < n) (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    0 < inverseThermalVoltage n F R T := by positivity

/-- Positive prefactor and thermal energy give a positive activated rate. -/
theorem activatedRate_pos_by_positivity {A : ℝ} (hA : 0 < A) (g rt : ℝ)
    (_hrt : 0 < rt) :
    0 < activatedRate A g rt := by positivity

/-- All six SI constants have positive numerical values. -/
theorem siConstants_pos_by_positivity :
    0 < avogadroConstant.value ∧ 0 < boltzmannConstant.value ∧
    0 < elementaryCharge.value ∧ 0 < planckConstant.value ∧
    0 < gasConstant.value ∧ 0 < faradayConstant.value :=
  ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- A dimensionless exponential is positive. -/
theorem quantity_exp_pos_by_positivity (x : Quantity Dimensionless) :
    0 < Quantity.exp x := by positivity

/-- Absolute value is nonnegative for every dimension. -/
theorem quantity_abs_nonneg_by_positivity {d : Dimension} (x : Quantity d) :
    0 ≤ Quantity.abs x := by positivity

/-- The partition constant is positive for positive gas constant and temperature. -/
theorem partitionConstant_pos_by_positivity (R T a b : ℝ)
    (_hR : 0 < R) (_hT : 0 < T) :
    0 < partitionConstant R T a b := by positivity

/-- At positive R and T a positive prefactor gives a positive rate. -/
theorem arrhenius_pos_by_positivity {A : ℝ} (hA : 0 < A) (Ea R T : ℝ)
    (_hR : 0 < R) (_hT : 0 < T) :
    0 < arrhenius A Ea R T := by positivity

/-- At positive R and T a nonnegative prefactor gives a nonnegative rate. -/
theorem arrhenius_nonneg_by_positivity {A : ℝ} (hA : 0 ≤ A) (Ea R T : ℝ)
    (_hR : 0 < R) (_hT : 0 < T) :
    0 ≤ arrhenius A Ea R T := by positivity

/-- Positive pressure and affinity give positive coverage. -/
theorem langmuir_coverage_pos_by_positivity {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    0 < coverage K p := by positivity

/-- Coverage remains nonnegative at zero pressure or affinity. -/
theorem langmuir_coverage_nonneg_by_positivity {K p : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) :
    0 ≤ coverage K p := by positivity

/-- Positive adsorption and desorption rates give positive affinity. -/
theorem langmuirK_pos_by_positivity {ka kd : ℝ} (ha : 0 < ka) (hd : 0 < kd) :
    0 < langmuirK ka kd := by positivity

/-- At positive β the finite partition sum and each normalized weight are positive. -/
theorem boltzmann_Z_and_boltz_pos_by_positivity {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) (i : ι)
    (_hβ : 0 < β) : 0 < Z β E ∧ 0 < boltz β E i :=
  ⟨by positivity, by positivity⟩

/-- Positive reference pressure, gas constant and temperature give a positive Henry constant. -/
theorem henryConstant_pos_by_positivity {pRef : ℝ} (hp : 0 < pRef) (R T gas liq : ℝ)
    (_hR : 0 < R) (_hT : 0 < T) :
    0 < henryConstant R T pRef gas liq := by positivity

/-- Both rates are positive for positive exchange rate and f with 0 < a < 1. -/
theorem butlerVolmer_branches_pos_by_positivity {k : ℝ} (hk : 0 < k) (a f η : ℝ)
    (_ha : 0 < a) (_ha1 : a < 1) (_hf : 0 < f) :
    0 < bvForward k a f η ∧ 0 < bvReverse k a f η :=
  ⟨by positivity, by positivity⟩

/-- Positive parameters give a positive slope and equilibrium constant. -/
theorem nernstSlope_and_equilibriumConstant_pos_by_positivity {R T n F : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (E : ℝ) :
    0 < nernstSlope R T n F ∧ 0 < equilibriumConstantFromE0 E R T n F :=
  ⟨by positivity, by positivity⟩

/-- Arrhenius adsorption and desorption give positive coverage at positive T and p. -/
theorem composite_chemistry_pos_by_positivity {A B p : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < p) (Ea Ed T : ℝ)
    (_hT : 0 < T) :
    0 < coverage (langmuirK (arrhenius A Ea gasConstant.value T)
      (arrhenius B Ed gasConstant.value T)) p := by positivity

end ScalarLaws

section DimensionalLawsAndEnsembles

open Chemlib.Foundations.DimensionalLaws
open Chemlib.StatisticalMechanics.FinsetEnsemble
open Chemlib.Electrochemistry.LimitingCurrent
open Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.StatisticalMechanics.CanonicalSystem

private theorem thermal_energy_pos {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < thermalEnergy T :=
  mul_pos boltzmannConstant_pos (Quantity.pos_iff T |>.mp hT)

private theorem retardation_pos {θ ρ K : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    0 < retardation θ ρ K :=
  zero_lt_one.trans_le (one_le_retardation hθ hρ hK)

/-- Infer strict positivity of `molarThermalEnergy` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.molarThermalEnergy _]
meta def evalMolarThermalEnergy : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity MolarEnergy), ~q(molarThermalEnergy $T) =>
        let some hT := (← core q(inferInstance) (some q(inferInstance)) T).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(molarThermalEnergy_pos $hT))
      | _, _, _ => pure .none

/-- Infer strict positivity of `thermalEnergy` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.thermalEnergy _]
meta def evalThermalEnergy : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Energy), ~q(thermalEnergy $T) =>
        let some hT := (← core q(inferInstance) (some q(inferInstance)) T).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(thermal_energy_pos $hT))
      | _, _, _ => pure .none

/-- Infer strict positivity of `arrheniusRate` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.arrheniusRate _ _ _]
meta def evalArrheniusRate : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Frequency), ~q(arrheniusRate $A $E $T) =>
        let some hA := (← core q(inferInstance) (some q(inferInstance)) A).toPositive
          | return .none
        let some hT := (← core q(inferInstance) (some q(inferInstance)) T).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(arrheniusRate_pos $hA $E $T $hT))
      | _, _, _ => pure .none

/-- Infer strict positivity of `langmuirCoverage` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.langmuirCoverage _ _]
meta def evalLangmuirCoverageQ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Dimensionless), ~q(langmuirCoverage $K $p) =>
        let some hK := (← core q(inferInstance) (some q(inferInstance)) K).toPositive
          | return .none
        let some hp := (← core q(inferInstance) (some q(inferInstance)) p).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(langmuirCoverage_pos $hK $hp))
      | _, _, _ => pure .none

/-- Infer strict positivity of `henryConstantQ` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.henryConstantQ _ _ _ _]
meta def evalHenryConstantQ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Pressure), ~q(henryConstantQ $T $p $g $l) =>
        let some hp := (← core q(inferInstance) (some q(inferInstance)) p).toPositive
          | return .none
        let some hT := (← core q(inferInstance) (some q(inferInstance)) T).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(henryConstantQ_pos $T $hp $g $l $hT))
      | _, _, _ => pure .none

/-- Infer strict positivity of `bvForwardQ` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.bvForwardQ _ _ _ _]
meta def evalBvForwardQ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity (base .current - Area)), ~q(bvForwardQ $i $a $f $η) =>
        let some hi := (← core q(inferInstance) (some q(inferInstance)) i).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(bvForwardQ_pos $a $f $η $hi))
      | _, _, _ => pure .none

/-- Infer strict positivity of `bvReverseQ` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.bvReverseQ _ _ _ _]
meta def evalBvReverseQ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity (base .current - Area)), ~q(bvReverseQ $i $a $f $η) =>
        let some hi := (← core q(inferInstance) (some q(inferInstance)) i).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(bvReverseQ_pos $a $f $η $hi))
      | _, _, _ => pure .none

/-- Infer strict positivity of `limitingCurrentQ` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.limitingCurrentQ _ _ _ _]
meta def evalLimitingCurrentQ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity (base .current - Area)), ~q(limitingCurrentQ $n $D $δ $c) =>
        let some hn := (← core q(inferInstance) (some q(inferInstance)) n).toPositive
          | return .none
        let some hD := (← core q(inferInstance) (some q(inferInstance)) D).toPositive
          | return .none
        let some hδ := (← core q(inferInstance) (some q(inferInstance)) δ).toPositive
          | return .none
        let some hc := (← core q(inferInstance) (some q(inferInstance)) c).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(limitingCurrentQ_pos $hn $hD $hδ $hc))
      | _, _, _ => pure .none

/-- Infer strict positivity of `eyringGibbsRateQ` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.eyringGibbsRateQ _ _]
meta def evalEyringGibbsRateQ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(Quantity Frequency), ~q(eyringGibbsRateQ $T $G) =>
        let some hT := (← core q(inferInstance) (some q(inferInstance)) T).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(eyringGibbsRateQ_pos $hT $G))
      | _, _, _ => pure .none

/-- Infer strict positivity of `limitingCurrent` from its defining sign conditions. -/
@[positivity Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent _ _ _ _ _]
meta def evalLimitingCurrent : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(limitingCurrent $n $F $D $δ $c) =>
        let some hn := (← core q(inferInstance) (some q(inferInstance)) n).toPositive
          | return .none
        let some hF := (← core q(inferInstance) (some q(inferInstance)) F).toPositive
          | return .none
        let some hD := (← core q(inferInstance) (some q(inferInstance)) D).toPositive
          | return .none
        let some hδ := (← core q(inferInstance) (some q(inferInstance)) δ).toPositive
          | return .none
        let some hc := (← core q(inferInstance) (some q(inferInstance)) c).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(limitingCurrent_pos $hn $hF $hD $hδ $hc))
      | _, _, _ => pure .none

/-- Infer strict positivity of `retardation` from its defining sign conditions. -/
@[positivity Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.retardation _ _ _]
meta def evalRetardation : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(retardation $θ $ρ $K) =>
        let some hθ := (← core q(inferInstance) (some q(inferInstance)) θ).toPositive
          | return .none
        let some hρ := (← core q(inferInstance) (some q(inferInstance)) ρ).toNonneg
          | return .none
        let some hK := (← core q(inferInstance) (some q(inferInstance)) K).toNonneg
          | return .none
        assertInstancesCommute
        pure (.positive q(retardation_pos $hθ $hρ $hK))
      | _, _, _ => pure .none

/-- Infer strict positivity of `ActivatedRateLaw.rate` from its defining sign conditions. -/
@[positivity Chemlib.Kinetics.ActivatedRateClass.ActivatedRateLaw.rate _ _]
meta def evalRate : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@ActivatedRateLaw.rate $ι $inst $m $rt) =>
        let some hrt := (← core q(inferInstance) (some q(inferInstance)) rt).toPositive
          | return .none
        assertInstancesCommute
        pure (.positive q(@rate_pos $ι $inst $m $rt $hrt))
      | _, _, _ => pure .none

/-- Infer strict positivity of `CanonicalEnsemble.partitionZ` from its defining sign conditions. -/
@[positivity Chemlib.StatisticalMechanics.CanonicalSystem.CanonicalEnsemble.partitionZ _]
meta def evalCanonicalPartitionZ : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@CanonicalEnsemble.partitionZ $ι $inst $m) =>
        assertInstancesCommute
        pure (.positive q(@CanonicalEnsemble.partitionZ_pos $ι $inst $m))
      | _, _, _ => pure .none

/-- Infer strict positivity of `partition` from its defining sign conditions. -/
@[positivity Chemlib.StatisticalMechanics.FinsetEnsemble.partition _ _ _]
meta def evalPartition : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@partition $ι $s $β $H) =>
        let some hs ← findLocalDeclWithTypeQ? q(Finset.Nonempty $s) | return .none
        assertInstancesCommute
        pure (.positive q(partition_pos $hs $β $H))
      | _, _, _ => pure .none

/-- Infer strict positivity of `weight` from its defining sign conditions. -/
@[positivity Chemlib.StatisticalMechanics.FinsetEnsemble.weight _ _ _ _]
meta def evalWeight : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with
    | none => pure .none
    | some _ => do
      assertInstancesCommute
      match u, α, e with
      | 0, ~q(ℝ), ~q(@weight $ι $s $β $H $x) =>
        let some hs ← findLocalDeclWithTypeQ? q(Finset.Nonempty $s) | return .none
        assertInstancesCommute
        pure (.positive q(weight_pos $hs $β $H $x))
      | _, _, _ => pure .none

/-- Positive temperature gives both thermal scales and a positive Eyring rate. -/
theorem thermal_scales_pos {T : Quantity (base .temperature)} (hT : 0 < T)
    (G : Quantity MolarEnergy) :
    0 < molarThermalEnergy T ∧ 0 < thermalEnergy T ∧ 0 < eyringGibbsRateQ T G :=
  ⟨by positivity, by positivity, by positivity⟩

/-- Henry pressure feeds the Langmuir law at positive temperature and reference pressure. -/
theorem adsorption_and_rate_pos {A : Quantity Frequency} {K : Quantity InversePressure}
    {p : Quantity Pressure} (hA : 0 < A) (hK : 0 < K) (hp : 0 < p)
    (T : Quantity (base .temperature)) (g l : Quantity MolarEnergy) (hT : 0 < T) :
    0 < arrheniusRate A g T ∧ 0 < langmuirCoverage K (henryConstantQ T p g l) :=
  ⟨by positivity, by positivity⟩

/-- Both partial currents are positive for 0 < a < 1 and positive f and limiting current. -/
theorem partial_currents_pos {n : Quantity Dimensionless} {D : Quantity (Area - base .time)}
    {δ : Quantity (base .length)} {c : Quantity Concentration}
    (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c)
    (a : Quantity Dimensionless) (f : Quantity (-ElectricPotential))
    (η : Quantity ElectricPotential)
    (_ha : 0 < a.value) (_ha1 : a.value < 1) (_hf : 0 < f) :
    0 < bvForwardQ (limitingCurrentQ n D δ c) a f η ∧
      0 < bvReverseQ (limitingCurrentQ n D δ c) a f η :=
  ⟨by positivity, by positivity⟩

/-- Positive transport parameters give a positive current and retardation factor. -/
theorem transport_factors_pos {n F D δ c θ ρ K : ℝ} (hn : 0 < n) (hF : 0 < F)
    (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c) (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    0 < limitingCurrent n F D δ c * retardation θ ρ K := by positivity

/-- The product is positive at positive thermal energy and inverse temperature. -/
theorem ensemble_rate_product_pos {α γ ι : Type*} [CanonicalEnsemble α] [ActivatedRateLaw γ]
    (m : α) (r : γ) {rt : ℝ} (hrt : 0 < rt) {s : Finset ι} (hs : s.Nonempty)
    (β : ℝ) (H : ι → ℝ) (x : ι)
    (_hβ : 0 < β) :
    0 < CanonicalEnsemble.partitionZ m * ActivatedRateLaw.rate r rt *
      partition s β H * weight s β H x := by positivity

end DimensionalLawsAndEnsembles

end Chemlib.Meta.Positivity
