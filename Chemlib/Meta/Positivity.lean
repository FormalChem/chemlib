/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Qq
import Mathlib.Tactic.Positivity.Core
import Chemlib.Foundations.Units
import Chemlib.Thermodynamics.ChemicalPotential
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.StatisticalMechanics.BoltzmannGibbs
import Chemlib.ChemicalEngineering.HenryLaw
import Chemlib.Electrochemistry.ButlerVolmer
import Chemlib.Electrochemistry.NernstEquation

/-!
# Positivity of quantities and chemical expressions

## ModelAssumptions

- **Premise structure**: Sign hypotheses are local to each expression. The partition sum
  requires a nonempty finite state space.
- **Physical idealizations**: The extensions use the real-valued laws as defined.
- **Validity regime**: The sign rules apply wherever the stated algebraic hypotheses hold.
- **Failure modes**: A vanishing prefactor can prevent strict positivity. An empty state
  space has zero partition sum.
- **Regime-independent results**: Real exponentials are positive and absolute values are
  nonnegative in every dimension.
-/

namespace Chemlib.Meta.Positivity

open Lean Meta Qq Mathlib.Meta.Positivity
open Chemlib.Foundations.Units Chemlib.Thermodynamics.ChemicalPotential
open Chemlib.Kinetics.ArrheniusLaw Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
open Chemlib.StatisticalMechanics.BoltzmannGibbs Chemlib.ChemicalEngineering.HenryLaw
open Chemlib.Electrochemistry Chemlib.Electrochemistry.NernstEquation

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

/-- The partition constant is positive for all real inputs. -/
theorem partitionConstant_pos_by_positivity (R T a b : ℝ) :
    0 < partitionConstant R T a b := by positivity

/-- A positive prefactor gives a positive rate. -/
theorem arrhenius_pos_by_positivity {A : ℝ} (hA : 0 < A) (Ea R T : ℝ) :
    0 < arrhenius A Ea R T := by positivity

/-- A nonnegative prefactor gives a nonnegative rate. -/
theorem arrhenius_nonneg_by_positivity {A : ℝ} (hA : 0 ≤ A) (Ea R T : ℝ) :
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

/-- The finite partition sum and each normalized weight are positive. -/
theorem boltzmann_Z_and_boltz_pos_by_positivity {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ℝ) (E : ι → ℝ) (i : ι) : 0 < Z β E ∧ 0 < boltz β E i :=
  ⟨by positivity, by positivity⟩

/-- Positive reference pressure gives a positive Henry constant. -/
theorem henryConstant_pos_by_positivity {pRef : ℝ} (hp : 0 < pRef) (R T gas liq : ℝ) :
    0 < henryConstant R T pRef gas liq := by positivity

/-- Both Butler–Volmer rates are positive for positive exchange rate. -/
theorem butlerVolmer_branches_pos_by_positivity {k : ℝ} (hk : 0 < k) (a f η : ℝ) :
    0 < bvForward k a f η ∧ 0 < bvReverse k a f η :=
  ⟨by positivity, by positivity⟩

/-- Positive parameters give a positive slope and equilibrium constant. -/
theorem nernstSlope_and_equilibriumConstant_pos_by_positivity {R T n F : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (E : ℝ) :
    0 < nernstSlope R T n F ∧ 0 < equilibriumConstantFromE0 E R T n F :=
  ⟨by positivity, by positivity⟩

/-- Langmuir coverage with two Arrhenius rates at positive pressure is positive. -/
theorem composite_chemistry_pos_by_positivity {A B p : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < p) (Ea Ed T : ℝ) :
    0 < coverage (langmuirK (arrhenius A Ea gasConstant.value T)
      (arrhenius B Ed gasConstant.value T)) p := by positivity

end Chemlib.Meta.Positivity
