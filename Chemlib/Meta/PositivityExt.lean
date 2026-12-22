/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Qq
import Mathlib.Util.Qq
import Chemlib.Meta.Positivity
import Chemlib.Foundations.DimensionalLaws
import Chemlib.Foundations.DimensionalLawsExt
import Chemlib.StatisticalMechanics.FinsetEnsemble
import Chemlib.Electrochemistry.LimitingCurrent
import Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
import Chemlib.Kinetics.ActivatedRateClass
import Chemlib.StatisticalMechanics.CanonicalSystem

/-!
# Sign inference for dimensional laws and ensembles

## ModelAssumptions

- **Premise structure**: Sign conditions come from local hypotheses or recursive inference.
  Finite ensembles require an explicit nonemptiness hypothesis for the same set.
- **Physical idealizations**: Each rule inherits the constitutive law of its source module.
- **Validity regime**: Rates require positive prefactors or the thermal scale of the rate law.
- **Failure modes**: Zero prefactors and empty state spaces can give zero rates or sums.
- **Regime-independent results**: The canonical ensemble interface supplies partition positivity.
-/

namespace Chemlib.Meta.PositivityExt

open Lean Meta Qq Mathlib.Meta.Positivity
open Chemlib.Foundations.Units
open Chemlib.Foundations.DimensionalLaws
open Chemlib.Foundations.DimensionalLawsExt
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
        assertInstancesCommute
        pure (.positive q(arrheniusRate_pos $hA $E $T))
      | _, _, _ => pure .none

/-- Infer strict positivity of `langmuirCoverage` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLaws.langmuirCoverage _ _]
meta def evalLangmuirCoverage : PositivityExt where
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
        assertInstancesCommute
        pure (.positive q(henryConstantQ_pos $T $hp $g $l))
      | _, _, _ => pure .none

/-- Infer strict positivity of `bvForwardQ` from its defining sign conditions. -/
@[positivity Chemlib.Foundations.DimensionalLawsExt.bvForwardQ _ _ _ _]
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
@[positivity Chemlib.Foundations.DimensionalLawsExt.bvReverseQ _ _ _ _]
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
@[positivity Chemlib.Foundations.DimensionalLawsExt.limitingCurrentQ _ _ _ _]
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
@[positivity Chemlib.Foundations.DimensionalLawsExt.eyringGibbsRateQ _ _]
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
meta def evalPartitionZ : PositivityExt where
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

/-- Henry pressure feeds the Langmuir law at positive reference pressure. -/
theorem adsorption_and_rate_pos {A : Quantity Frequency} {K : Quantity InversePressure}
    {p : Quantity Pressure} (hA : 0 < A) (hK : 0 < K) (hp : 0 < p)
    (T : Quantity (base .temperature)) (g l : Quantity MolarEnergy) :
    0 < arrheniusRate A g T ∧ 0 < langmuirCoverage K (henryConstantQ T p g l) :=
  ⟨by positivity, by positivity⟩

/-- Both partial currents are positive at a positive diffusion-limited current scale. -/
theorem partial_currents_pos {n : Quantity Dimensionless} {D : Quantity (Area - base .time)}
    {δ : Quantity (base .length)} {c : Quantity Concentration}
    (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c)
    (a : Quantity Dimensionless) (f : Quantity (-ElectricPotential))
    (η : Quantity ElectricPotential) :
    0 < bvForwardQ (limitingCurrentQ n D δ c) a f η ∧
      0 < bvReverseQ (limitingCurrentQ n D δ c) a f η :=
  ⟨by positivity, by positivity⟩

/-- Positive transport parameters give a positive current and retardation factor. -/
theorem transport_factors_pos {n F D δ c θ ρ K : ℝ} (hn : 0 < n) (hF : 0 < F)
    (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < c) (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    0 < limitingCurrent n F D δ c * retardation θ ρ K := by positivity

/-- A canonical partition, activated rate and finite ensemble factors have positive product. -/
theorem ensemble_rate_product_pos {α γ ι : Type*} [CanonicalEnsemble α] [ActivatedRateLaw γ]
    (m : α) (r : γ) {rt : ℝ} (hrt : 0 < rt) {s : Finset ι} (hs : s.Nonempty)
    (β : ℝ) (H : ι → ℝ) (x : ι) :
    0 < CanonicalEnsemble.partitionZ m * ActivatedRateLaw.rate r rt *
      partition s β H * weight s β H x := by positivity

end Chemlib.Meta.PositivityExt
