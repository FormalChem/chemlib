/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer
public import Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection
public import Chemlib.ComputationalChemistry.MetropolisMonteCarlo

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.FinsetEnsemble
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Conformational ensembles and Boltzmann averaging

## Physical scope

For positive thermal energy, a nonempty finite ensemble of fixed conformers assigns each a
Boltzmann weight, the exponential of minus its energy in units of the thermal energy, and
normalises by the partition function. The Boltzmann average of an observable is then a
convex combination of its conformer values, so it lies between the extreme conformer
values, and the ensemble free energy is minus the thermal energy times the logarithm of the
partition function. This free energy is at most the lowest conformer energy. Energy shifts that
are common to all conformers cancel from the average, and the weight of a conformer decays
exponentially in its energy gap above the minimum.
Conformational entropy inside a single basin, and any coupling between conformers, are
outside the model.
-/

@[expose] public section

namespace Chemlib.ComputationalChemistry.ConformationalAveraging

noncomputable section
open Chemlib.StatisticalMechanics

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Boltzmann weight of one conformer. -/
abbrev weight (E : ι → ℝ) (kT : ℝ) (i : ι) : ℝ :=
  FinsetEnsemble.boltzmannWeight E kT i

/-- Partition function of the ensemble. -/
abbrev partition (E : ι → ℝ) (kT : ℝ) : ℝ :=
  FinsetEnsemble.fintypePartition E kT

/-- Boltzmann average of an observable over the ensemble. -/
abbrev average (O E : ι → ℝ) (kT : ℝ) : ℝ :=
  FinsetEnsemble.fintypeAverage O E kT

/-- Ensemble free energy. -/
abbrev freeEnergy (E : ι → ℝ) (kT : ℝ) : ℝ :=
  FinsetEnsemble.fintypeFreeEnergy E kT

omit [Fintype ι] in
theorem weight_pos (E : ι → ℝ) (kT : ℝ) (i : ι) (hkT : 0 < kT) : 0 < weight E kT i :=
  FinsetEnsemble.boltzmannWeight_pos E kT i hkT

omit [Fintype ι] in
theorem weight_ratio {E : ι → ℝ} {kT : ℝ} (i j : ι) (hkT : 0 < kT) :
    weight E kT i / weight E kT j = Real.exp (-(E i - E j) / kT) :=
  FinsetEnsemble.boltzmannWeight_ratio i j hkT

open Chemlib.Foundations.Premises in
omit [Fintype ι] in
/-- Relative populations at thermal energy kB T. -/
theorem weight_ratio_at_temperature (k : BoltzmannConstant) (t : PositiveTemperature)
    (E : ι → ℝ) (i j : ι) :
    weight E (k.kB * t.T) i / weight E (k.kB * t.T) j =
      Real.exp (-(E i - E j) / (k.kB * t.T)) :=
  weight_ratio i j (mul_pos k.kB_pos t.T_pos)

omit [Fintype ι] in
theorem weight_le_of_energy_le {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) {i j : ι}
    (h : E i ≤ E j) : weight E kT j ≤ weight E kT i :=
  FinsetEnsemble.boltzmannWeight_le_of_energy_le hkT h

omit [Fintype ι] in
theorem weight_lt_one_of_pos {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) {i : ι} (h : 0 < E i) :
    weight E kT i < 1 :=
  FinsetEnsemble.boltzmannWeight_lt_one_of_pos hkT h

theorem partition_antitone {E E' : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (h : ∀ i, E i ≤ E' i) :
    partition E' kT ≤ partition E kT := by
  unfold partition FinsetEnsemble.fintypePartition
  refine Finset.sum_le_sum fun i _ => ?_
  unfold FinsetEnsemble.boltzmannWeight
  exact Real.exp_le_exp.mpr (by
    rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
    exact h i)

theorem partition_pos {E : ι → ℝ} {kT : ℝ} (hne : Nonempty ι) (hkT : 0 < kT) :
    0 < partition E kT :=
  FinsetEnsemble.fintypePartition_pos hne hkT

theorem partition_ge_lowest {E : ι → ℝ} {kT : ℝ} (i₀ : ι) (hkT : 0 < kT) :
    weight E kT i₀ ≤ partition E kT :=
  FinsetEnsemble.fintypePartition_ge_lowest i₀ hkT

theorem freeEnergy_le_energy {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (hne : Nonempty ι)
    (i₀ : ι) : freeEnergy E kT ≤ E i₀ :=
  FinsetEnsemble.fintypeFreeEnergy_le_energy hkT hne i₀

theorem partition_le_card_mul {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT)
    {i₀ : ι} (hmin : ∀ i, E i₀ ≤ E i) :
    partition E kT ≤ (Fintype.card ι : ℝ) * Real.exp (-(E i₀) / kT) := by
  unfold partition FinsetEnsemble.fintypePartition
  calc ∑ i, weight E kT i ≤ ∑ _i : ι, Real.exp (-(E i₀) / kT) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold weight FinsetEnsemble.boltzmannWeight
        exact Real.exp_le_exp.mpr (by
          rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
          exact hmin i)
    _ = (Fintype.card ι : ℝ) * Real.exp (-(E i₀) / kT) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Lower free-energy bound from the partition-function estimate `Z ≤ N exp(-E_min/kT)`. -/
theorem freeEnergy_ge_min {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (hne : Nonempty ι)
    {i₀ : ι} (hmin : ∀ i, E i₀ ≤ E i) :
    E i₀ - kT * Real.log (Fintype.card ι) ≤ freeEnergy E kT := by
  have hZ : 0 < partition E kT := partition_pos hne hkT
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  have hle := partition_le_card_mul hkT hmin
  have hlog := Real.log_le_log hZ hle
  have hlogcard : Real.log ((Fintype.card ι : ℝ) * Real.exp (-(E i₀) / kT)) =
      Real.log (Fintype.card ι) + (-(E i₀) / kT) := by
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hlogcard] at hlog
  have hmul : -kT * (Real.log (Fintype.card ι) + (-(E i₀) / kT)) ≤
      -kT * Real.log (partition E kT) :=
    mul_le_mul_of_nonpos_left hlog (by linarith)
  have heq : -kT * (Real.log (Fintype.card ι) + (-(E i₀) / kT)) =
      E i₀ - kT * Real.log (Fintype.card ι) := by
    field_simp [hkT.ne']
    ring
  unfold freeEnergy FinsetEnsemble.fintypeFreeEnergy
  linarith [hmul, heq]

theorem weights_sum_one {E : ι → ℝ} {kT : ℝ} (hne : Nonempty ι) (hkT : 0 < kT) :
    (∑ i, weight E kT i / partition E kT) = 1 :=
  FinsetEnsemble.fintypeWeights_sum_one hne hkT

theorem partition_shift (E : ι → ℝ) (kT c : ℝ) :
    partition (fun i => E i + c) kT = Real.exp (-c / kT) * partition E kT := by
  unfold partition FinsetEnsemble.fintypePartition FinsetEnsemble.boltzmannWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem average_shift (O E : ι → ℝ) (kT c : ℝ) (hne : Nonempty ι) (hkT : 0 < kT) :
    average O (fun i => E i + c) kT = average O E kT := by
  have hZ : partition E kT ≠ 0 := (partition_pos hne hkT).ne'
  have hnum : (∑ i, O i * weight (fun i => E i + c) kT i) =
      Real.exp (-c / kT) * ∑ i, O i * weight E kT i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : Real.exp (-(E i + c) / kT) =
        Real.exp (-c / kT) * Real.exp (-E i / kT) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold weight FinsetEnsemble.boltzmannWeight
    dsimp only
    rw [hexp]
    ring
  unfold average FinsetEnsemble.fintypeAverage
  rw [hnum, show FinsetEnsemble.fintypePartition _ _ = _ from partition_shift E kT c]
  field_simp

theorem freeEnergy_shift (E : ι → ℝ) (kT c : ℝ) (hkT : 0 < kT) (hne : Nonempty ι) :
    freeEnergy (fun i => E i + c) kT = freeEnergy E kT + c := by
  have hZ : 0 < partition E kT := partition_pos hne hkT
  have he : 0 < Real.exp (-c / kT) := Real.exp_pos _
  unfold freeEnergy FinsetEnsemble.fintypeFreeEnergy
  rw [show FinsetEnsemble.fintypePartition _ _ = _ from partition_shift E kT c,
    Real.log_mul he.ne' hZ.ne', Real.log_exp]
  field_simp
  ring

theorem average_const (E : ι → ℝ) (kT c : ℝ) (hne : Nonempty ι) (hkT : 0 < kT) :
    average (fun _ => c) E kT = c :=
  FinsetEnsemble.fintypeAverage_const E kT c hne hkT

theorem average_bounds {E O : ι → ℝ} {kT m M : ℝ} (hne : Nonempty ι)
    (hm : ∀ i, m ≤ O i) (hM : ∀ i, O i ≤ M) (hkT : 0 < kT) :
    m ≤ average O E kT ∧ average O E kT ≤ M :=
  FinsetEnsemble.fintypeAverage_bounds hne hm hM hkT

omit [Fintype ι] in
theorem gap_decay {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (i₀ i : ι) (Δ : ℝ)
    (h : E i - E i₀ ≥ Δ) : weight E kT i ≤ weight E kT i₀ * Real.exp (-Δ / kT) := by
  have hpos : 0 < weight E kT i₀ := weight_pos E kT i₀ hkT
  have hratio : weight E kT i / weight E kT i₀ = Real.exp (-(E i - E i₀) / kT) :=
    weight_ratio i i₀ hkT
  have hle : Real.exp (-(E i - E i₀) / kT) ≤ Real.exp (-Δ / kT) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
    exact h
  rw [← hratio, div_le_iff₀ hpos] at hle
  simpa [mul_comm] using hle

/-- Explicit bound on the contribution of high-energy conformers to an ensemble average:
each conformer above the gap `Δ` contributes at most `M exp(-Δ/kT)`, so a subset `S` of
`S.card` conformers contributes at most `S.card * M * exp(-Δ/kT)` after normalisation. -/
theorem average_highEnergy_contribution {E O : ι → ℝ} {kT M Δ : ℝ} (hkT : 0 < kT)
    (hne : Nonempty ι) {i₀ : ι} (hO : ∀ i, |O i| ≤ M)
    (S : Finset ι) (hS : ∀ i ∈ S, E i₀ + Δ ≤ E i) :
    |(S.sum (fun i => O i * weight E kT i)) / partition E kT| ≤
      (S.card : ℝ) * M * Real.exp (-Δ / kT) := by
  have hZ : 0 < partition E kT := partition_pos hne hkT
  have hbound : ∀ i ∈ S, |O i * weight E kT i| ≤
      M * (partition E kT * Real.exp (-Δ / kT)) := by
    intro i hi
    have hgap : weight E kT i ≤ weight E kT i₀ * Real.exp (-Δ / kT) :=
      gap_decay hkT i₀ i Δ (by linarith [hS i hi])
    have hwi₀ : weight E kT i₀ ≤ partition E kT := partition_ge_lowest i₀ hkT
    have hexp : 0 < Real.exp (-Δ / kT) := Real.exp_pos _
    have hw : weight E kT i ≤ partition E kT * Real.exp (-Δ / kT) :=
      hgap.trans (mul_le_mul_of_nonneg_right hwi₀ hexp.le)
    rw [abs_mul, abs_of_pos (weight_pos E kT i hkT)]
    exact mul_le_mul (hO i) hw (weight_pos E kT i hkT).le (by
      have := le_abs_self M
      nlinarith [hO i, abs_nonneg (O i)])
  have hnum : |S.sum (fun i => O i * weight E kT i)| ≤
      (S.card : ℝ) * (M * (partition E kT * Real.exp (-Δ / kT))) := by
    calc |S.sum (fun i => O i * weight E kT i)| ≤ S.sum (fun i => |O i * weight E kT i|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.sum (fun _ => M * (partition E kT * Real.exp (-Δ / kT))) :=
          Finset.sum_le_sum hbound
      _ = (S.card : ℝ) * (M * (partition E kT * Real.exp (-Δ / kT))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |S.sum (fun i => O i * weight E kT i)| ≤
        (S.card : ℝ) * (M * (partition E kT * Real.exp (-Δ / kT))) := hnum
    _ = (S.card : ℝ) * M * Real.exp (-Δ / kT) * partition E kT := by ring

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

open Chemlib.Foundations.Premises
open Chemlib.StatisticalMechanics.CanonicalSystem

/-- Conformer energy relative to the molar thermal energy. -/
def reducedEnergy (e : Quantity MolarEnergy) (s : ThermalState) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (e / molarThermalEnergyQuantity s)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem reducedEnergy_value (e : Quantity MolarEnergy) (s : ThermalState) :
    (reducedEnergy e s).value = e.value / (s.R * s.T) := by
  unfold reducedEnergy
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_reducedEnergy (u : UnitScale)
    (e : Quantity MolarEnergy) (s : ThermalState) :
    toUnits u (reducedEnergy e s) =
      toUnits u e / toUnits u (molarThermalEnergyQuantity s) := by
  rw [reducedEnergy, toUnits_cast, toUnits_div]

/-- An ensemble with the same partition sum gives the conformational free energy. -/
theorem conformer_freeEnergy {α : Type*} [CanonicalEnsemble α] (m : α)
    (E : ι → Quantity MolarEnergy) (s : ThermalState)
    (hβ : CanonicalEnsemble.invTemp m = 1 / (s.R * s.T))
    (hz : CanonicalEnsemble.partitionZ m = partition (fun i => (E i).value) (s.R * s.T)) :
    CanonicalEnsemble.freeEnergy m = freeEnergy (fun i => (E i).value) (s.R * s.T) := by
  rw [freeEnergy_eq_of_thermalState m s hβ, hz]
  rfl

open Chemlib.SpectroscopyAndPhotochemistry Chemlib.Foundations

omit [Fintype ι] in
/-- A symmetric proposal is accepted according to the ratio of conformer weights. -/
theorem conformer_acceptance (E : ι → ℝ) {kT : ℝ} (ht : 0 < kT) (i j : ι) :
    MetropolisMonteCarlo.acceptance E kT i j = min 1 (weight E kT j / weight E kT i) := by
  rw [MetropolisMonteCarlo.acceptance_energy _ _ ht, weight_ratio j i ht]

/-- A line forbidden in every conformation remains dark after thermal averaging. -/
theorem dark_average {n : ℕ} (line : ι → DipoleSelection.RotorLine n)
    (a : ∀ k, (line k).i.val ≠ (line k).j.val + 1)
    (b : ∀ k, (line k).j.val ≠ (line k).i.val + 1)
    (E : ι → ℝ) (x : ℝ) {kT : ℝ} (hne : Nonempty ι) (ht : 0 < kT) :
    average (fun k => LinearTransportLaw.J (line k) x) E kT = 0 := by
  simp_rw [fun k => DipoleSelection.RotorLine.dark (line k) x (a k) (b k)]
  exact average_const E kT 0 hne ht

/-- Ensemble transfer efficiency stays in the probability interval. -/
theorem transfer_average (E R : ι → ℝ) {R₀ kT : ℝ} (h₀ : 0 < R₀) (hr : ∀ i, 0 < R i)
    (hne : Nonempty ι) (ht : 0 < kT) :
    average (fun i => ResonanceEnergyTransfer.efficiency R₀ (R i)) E kT ∈ Set.Icc 0 1 :=
  average_bounds hne (fun i => (ResonanceEnergyTransfer.efficiency_bounds h₀ (hr i)).1.le)
    (fun i => (ResonanceEnergyTransfer.efficiency_bounds h₀ (hr i)).2.le) ht

end

end

end Chemlib.ComputationalChemistry.ConformationalAveraging
