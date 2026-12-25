/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Meta.SimpSets
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
/-!
# Discrete canonical ensembles

## Physical scope

Summability supplies canonical observables at fixed β. Physical free energy uses β > 0.

## ModelAssumptions

- **Premise structure**: A nonempty spectrum has summable weights and weighted moments
  through order two at the specified inverse temperature.
- **Physical idealizations**: States have fixed energies. Independent systems add energies.
- **Validity regime**: Helmholtz free energy here assumes `0 < β`. The exponent `β * E`
  is dimensionless. Use molar energies and free energies with `β = 1 / (R * T)`, as in the
  phase-equilibrium bridge, or per-particle values with `β = 1 / (k_B * T)` throughout.
  The oscillator also requires positive reduced spacing.
- **Failure modes**: Divergent spectra cannot supply the summability proofs. At `β = 0`,
  Lean evaluates `1 / 0` and hence `freeEnergy` to zero, with no thermodynamic interpretation.
- **Regime-independent results**: A common energy shift preserves probabilities and variance.
-/
@[expose] public section
namespace Chemlib.StatisticalMechanics.EnsembleCore

noncomputable section

open Chemlib.Thermodynamics HarmonicOscillatorEnsemble

variable {ι κ : Type*} {β : ℝ}

/-- A discrete state space with real energies. -/
@[ext]
structure DiscreteEnsemble (ι : Type*) where
  /-- Energy of each microstate. -/
  energy : ι → ℝ

/-- Unnormalized canonical weight. -/
def boltzmannWeight (E : DiscreteEnsemble ι) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-(β * E.energy i))

/-- A canonical ensemble admitting first and second energy moments. -/
structure SummableEnsemble (ι : Type*) (β : ℝ) extends DiscreteEnsemble ι where
  /-- At least one state contributes to the partition sum. -/
  nonempty : Nonempty ι
  /-- The partition sum converges. -/
  summable_weight : Summable (boltzmannWeight toDiscreteEnsemble β)
  /-- The unnormalized first moment converges. -/
  summable_energy : Summable (fun i => boltzmannWeight toDiscreteEnsemble β i * energy i)
  /-- The unnormalized second moment converges. -/
  summable_sq : Summable (fun i => boltzmannWeight toDiscreteEnsemble β i * (energy i) ^ 2)

namespace SummableEnsemble

variable (E : SummableEnsemble ι β)

/-- Canonical partition sum. -/
def partitionZ : ℝ := ∑' i, boltzmannWeight E.toDiscreteEnsemble β i

/-- Probability of a microstate. -/
def prob (i : ι) : ℝ := boltzmannWeight E.toDiscreteEnsemble β i / E.partitionZ

/-- Expected energy. -/
def meanEnergy : ℝ := ∑' i, E.prob i * E.energy i

/-- Expected squared energy. -/
def secondMoment : ℝ := ∑' i, E.prob i * (E.energy i) ^ 2

/-- Expected squared deviation from the mean energy. -/
def energyVariance : ℝ := ∑' i, E.prob i * (E.energy i - E.meanEnergy) ^ 2

/-- Helmholtz free energy for `0 < β`, in the same units as each energy level.
Use `1 / (R * T)` for molar energies and `1 / (k_B * T)` for per-particle energies.
At `β = 0`, the value zero comes solely from Lean's convention `1 / 0 = 0`. -/
def freeEnergy : ℝ := -(1 / β) * Real.log E.partitionZ

/-- Dimensionless reduced heat capacity: `C_V / k_B` for per-particle energies with
`β = 1 / (k_B * T)`, or `C_{V,m} / R` for molar energies with `β = 1 / (R * T)`. -/
def heatCapacity : ℝ := β ^ 2 * E.energyVariance

/-- The partition sum is positive because at least one state exists. -/
theorem partitionZ_pos : 0 < E.partitionZ := by
  obtain ⟨i⟩ := E.nonempty
  exact E.summable_weight.tsum_pos (fun _ => (Real.exp_pos _).le) i (Real.exp_pos _)

/-- At positive inverse temperature, the free energy recovers the partition sum. -/
theorem freeEnergy_physical (hβ : 0 < β) :
    Real.exp (-(β * E.freeEnergy)) = E.partitionZ := by
  rw [freeEnergy, ← mul_assoc, mul_neg, mul_one_div_cancel hβ.ne', neg_one_mul,
    neg_neg, Real.exp_log E.partitionZ_pos]

/-- Every microstate has positive probability. -/
theorem prob_pos (i : ι) : 0 < E.prob i := div_pos (Real.exp_pos _) E.partitionZ_pos

/-- Canonical probabilities sum to one. -/
theorem tsum_prob_eq_one : ∑' i, E.prob i = 1 := by
  unfold prob
  rw [tsum_div_const]
  exact div_self E.partitionZ_pos.ne'

/-- The variance is a sum of nonnegative terms. -/
theorem energyVariance_nonneg : 0 ≤ E.energyVariance :=
  tsum_nonneg fun i => mul_nonneg (E.prob_pos i).le (sq_nonneg _)

open CanonicalSystem CanonicalSystem.CanonicalEnsemble in
/-- A carrier matching a summable spectrum has its partition representation of entropy. -/
theorem canonicalEntropy_eq {α : Type*} [CanonicalEnsemble α] (m : α)
    (hβ : β ≠ 0) (ht : invTemp m = β) (hz : CanonicalEnsemble.partitionZ m = E.partitionZ)
    (he : CanonicalEnsemble.meanEnergy m = E.meanEnergy) :
    canonicalEntropy m = Real.log E.partitionZ + β * E.meanEnergy := by
  rw [canonicalEntropy_eq_log_partition_add_meanEnergy m (ht.trans_ne hβ), ht, hz, he]

/-- Canonical heat capacity is nonnegative. -/
theorem heatCapacity_nonneg : 0 ≤ E.heatCapacity :=
  mul_nonneg (sq_nonneg _) E.energyVariance_nonneg

/-- Per-particle heat capacity for a spectrum in per-particle energy units. -/
def heatCapacityPerParticle (kB : ℝ) : ℝ := kB * E.heatCapacity

/-- Molar heat capacity for a spectrum in molar energy units. -/
def heatCapacityMolar (R : ℝ) : ℝ := R * E.heatCapacity

theorem heatCapacityPerParticle_nonneg {kB : ℝ} (hkB : 0 < kB) :
    0 ≤ E.heatCapacityPerParticle kB :=
  mul_nonneg hkB.le E.heatCapacity_nonneg

theorem heatCapacityMolar_nonneg {R : ℝ} (hR : 0 < R) :
    0 ≤ E.heatCapacityMolar R :=
  mul_nonneg hR.le E.heatCapacity_nonneg

/-- Convert the same reduced heat capacity between thermal units. -/
theorem heatCapacityMolar_eq_mul_perParticle {R N_A kB : ℝ} (h : R = N_A * kB) :
    E.heatCapacityMolar R = N_A * E.heatCapacityPerParticle kB := by
  rw [heatCapacityMolar, heatCapacityPerParticle, h, mul_assoc]

theorem heatCapacityPerParticle_eq_div_sq {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = 1 / (kB * T)) :
    E.heatCapacityPerParticle kB = E.energyVariance / (kB * T ^ 2) := by
  subst β
  unfold heatCapacityPerParticle heatCapacity
  field_simp

theorem heatCapacityMolar_eq_div_sq {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hβ : β = 1 / (R * T)) :
    E.heatCapacityMolar R = E.energyVariance / (R * T ^ 2) :=
  E.heatCapacityPerParticle_eq_div_sq hR hT hβ

open Chemlib.Foundations.Premises in
/-- Molar heat capacity in the thermal state defining the inverse temperature. -/
theorem heatCapacityMolar_thermalState (s : ThermalState) (hβ : β = 1 / (s.R * s.T)) :
    E.heatCapacityMolar s.R = E.energyVariance / (s.R * s.T ^ 2) :=
  E.heatCapacityMolar_eq_div_sq s.R_pos s.T_pos hβ

/-- The probability ratio depends only on the energy gap. -/
theorem prob_ratio_eq_exp (i j : ι) :
    E.prob i / E.prob j = Real.exp (-(β * (E.energy i - E.energy j))) := by
  rw [prob, prob, div_div_div_cancel_right₀ E.partitionZ_pos.ne', boltzmannWeight,
    boltzmannWeight, ← Real.exp_sub]
  congr 1
  ring

private theorem prob_sum : Summable E.prob := E.summable_weight.div_const _

private theorem mean_sum : Summable (fun i => E.prob i * E.energy i) := by
  simp only [prob, div_mul_eq_mul_div]
  exact E.summable_energy.div_const _

/-- The centered second moment equals the raw second moment minus the squared mean. -/
theorem energyVariance_eq_secondMoment_sub_sq :
    E.energyVariance = E.secondMoment - E.meanEnergy ^ 2 := by
  have hs : Summable (fun i => E.prob i * E.energy i ^ 2) := by
    simp only [prob, div_mul_eq_mul_div]
    exact E.summable_sq.div_const _
  have h := (hs.hasSum.sub (E.mean_sum.hasSum.mul_right (2 * E.meanEnergy))).add
    (E.prob_sum.hasSum.mul_right (E.meanEnergy ^ 2))
  rw [E.tsum_prob_eq_one] at h
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro i
    ring
  · unfold secondMoment meanEnergy
    ring

private theorem weight_add (a b : ℝ) :
    Real.exp (-(β * (a + b))) = Real.exp (-(β * a)) * Real.exp (-(β * b)) := by
  rw [mul_add, neg_add, Real.exp_add]

/-- Add a common energy offset to all levels. -/
def shiftEnergy (c : ℝ) : SummableEnsemble ι β where
  energy i := E.energy i + c
  nonempty := E.nonempty
  summable_weight := by
    apply (E.summable_weight.mul_right (Real.exp (-(β * c)))).congr
    intro i
    exact (weight_add _ _).symm
  summable_energy := by
    apply ((E.summable_energy.add (E.summable_weight.mul_right c)).mul_right
      (Real.exp (-(β * c)))).congr
    intro i
    simp only [boltzmannWeight, weight_add]
    ring
  summable_sq := by
    apply (((E.summable_sq.add (E.summable_energy.mul_right (2 * c))).add
      (E.summable_weight.mul_right (c ^ 2))).mul_right (Real.exp (-(β * c)))).congr
    intro i
    simp only [boltzmannWeight, weight_add]
    ring

/-- The partition sum acquires the Boltzmann factor of the offset. -/
theorem partitionZ_shift (c : ℝ) :
    (E.shiftEnergy c).partitionZ = E.partitionZ * Real.exp (-(β * c)) := by
  simp only [partitionZ, shiftEnergy, boltzmannWeight, weight_add, tsum_mul_right]

/-- A common offset cancels under normalization. -/
theorem prob_shift (c : ℝ) (i : ι) : (E.shiftEnergy c).prob i = E.prob i := by
  rw [prob, partitionZ_shift, prob]
  simp only [shiftEnergy, boltzmannWeight, weight_add,
    mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Free energy shifts by the common offset at nonzero inverse temperature. -/
theorem freeEnergy_shift (c : ℝ) (hβ : β ≠ 0) :
    (E.shiftEnergy c).freeEnergy = E.freeEnergy + c := by
  rw [freeEnergy, partitionZ_shift, Real.log_mul E.partitionZ_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, freeEnergy]
  field_simp
  ring

/-- Centering cancels a common energy offset. -/
theorem energyVariance_shift (c : ℝ) :
    (E.shiftEnergy c).energyVariance = E.energyVariance := by
  have hm : (E.shiftEnergy c).meanEnergy = E.meanEnergy + c := by
    simp only [meanEnergy, prob_shift, show (E.shiftEnergy c).energy = fun i => E.energy i + c
      from rfl, mul_add, E.mean_sum.tsum_add (E.prob_sum.mul_right c), tsum_mul_right,
      E.tsum_prob_eq_one, one_mul]
  unfold energyVariance
  apply tsum_congr
  intro i
  rw [hm, prob_shift]
  exact congrArg (fun x => E.prob i * x ^ 2) (add_sub_add_right_eq_sub _ _ _)

/-- A common energy offset leaves the heat capacity unchanged. -/
theorem heatCapacity_shift (c : ℝ) : (E.shiftEnergy c).heatCapacity = E.heatCapacity := by
  rw [heatCapacity, energyVariance_shift, heatCapacity]

private theorem summable_pair {f : ι → ℝ} {g : κ → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1 * g p.2) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs, abs_mul]
  exact hf.abs.mul_of_nonneg hg.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)

variable (D : SummableEnsemble κ β)

/-- Independent systems at the same inverse temperature have additive energies. -/
def prodEnsemble : SummableEnsemble (ι × κ) β where
  energy p := E.energy p.1 + D.energy p.2
  nonempty := Nonempty.map2 Prod.mk E.nonempty D.nonempty
  summable_weight := by
    apply (summable_pair E.summable_weight D.summable_weight).congr
    intro p
    exact (weight_add _ _).symm
  summable_energy := by
    apply ((summable_pair E.summable_energy D.summable_weight).add
      (summable_pair E.summable_weight D.summable_energy)).congr
    intro p
    simp only [boltzmannWeight, weight_add]
    ring
  summable_sq := by
    apply (((summable_pair E.summable_sq D.summable_weight).add
      ((summable_pair E.summable_energy D.summable_energy).mul_right 2)).add
      (summable_pair E.summable_weight D.summable_sq)).congr
    intro p
    simp only [boltzmannWeight, weight_add]
    ring

/-- Partition sums multiply for independent systems. -/
theorem partitionZ_prod :
    (E.prodEnsemble D).partitionZ = E.partitionZ * D.partitionZ := by
  unfold partitionZ
  rw [E.summable_weight.tsum_mul_tsum D.summable_weight
    (summable_pair E.summable_weight D.summable_weight)]
  exact tsum_congr fun _ => weight_add _ _

/-- Free energies add for independent systems at nonzero inverse temperature. -/
theorem freeEnergy_prod (hβ : β ≠ 0) :
    (E.prodEnsemble D).freeEnergy = E.freeEnergy + D.freeEnergy := by
  unfold freeEnergy
  rw [partitionZ_prod, Real.log_mul E.partitionZ_pos.ne' D.partitionZ_pos.ne']
  field_simp
  ring

/-- Independent systems have additive expected energy. -/
theorem meanEnergy_prod :
    (E.prodEnsemble D).meanEnergy = E.meanEnergy + D.meanEnergy := by
  have hp (p : ι × κ) : (E.prodEnsemble D).prob p = E.prob p.1 * D.prob p.2 := by
    rw [prob, partitionZ_prod, prob, prob, div_mul_div_comm]
    exact congrArg (· / (E.partitionZ * D.partitionZ)) (weight_add _ _)
  have h₁ := summable_pair E.mean_sum D.prob_sum
  have h₂ := summable_pair E.prob_sum D.mean_sum
  calc
    _ = ∑' p : ι × κ, (E.prob p.1 * E.energy p.1 * D.prob p.2 +
        E.prob p.1 * (D.prob p.2 * D.energy p.2)) := by
      apply tsum_congr
      intro p
      rw [hp]
      change _ * (E.energy p.1 + D.energy p.2) = _
      ring
    _ = _ := by
      rw [h₁.tsum_add h₂, ← E.mean_sum.tsum_mul_tsum D.prob_sum h₁,
        ← E.prob_sum.tsum_mul_tsum D.mean_sum h₂, E.tsum_prob_eq_one, D.tsum_prob_eq_one,
        mul_one, one_mul]
      rfl

section Finite

variable [Fintype ι] [Nonempty ι] (β : ℝ) (e : ι → ℝ)

/-- Every nonempty finite spectrum has summable weighted moments. -/
def ofFintype : SummableEnsemble ι β where
  energy := e
  nonempty := inferInstance
  summable_weight := (hasSum_fintype _).summable
  summable_energy := (hasSum_fintype _).summable
  summable_sq := (hasSum_fintype _).summable

/-- The finite partition sum agrees with the Boltzmann–Gibbs definition. -/
theorem ofFintype_partitionZ_eq : (ofFintype β e).partitionZ = BoltzmannGibbs.Z β e := by
  rw [partitionZ, tsum_fintype]
  rfl

/-- The finite probabilities are the Boltzmann probabilities. -/
theorem ofFintype_prob_eq (i : ι) : (ofFintype β e).prob i = BoltzmannGibbs.boltz β e i := by
  rw [prob, ofFintype_partitionZ_eq]
  rfl

/-- The finite first moment agrees with the Boltzmann mean. -/
theorem ofFintype_meanEnergy_eq : (ofFintype β e).meanEnergy = BoltzmannGibbs.meanE β e := by
  simp only [meanEnergy, tsum_fintype, ofFintype_prob_eq]
  rfl

/-- The finite centered second moment agrees with the Boltzmann variance. -/
theorem ofFintype_varE_eq : (ofFintype β e).energyVariance = BoltzmannGibbs.varE β e := by
  simp only [energyVariance, tsum_fintype, ofFintype_prob_eq, ofFintype_meanEnergy_eq]
  rfl

/-- The finite Helmholtz free energies agree at positive inverse temperature. -/
theorem ofFintype_freeEnergy_eq (_hβ : 0 < β) :
    (ofFintype β e).freeEnergy = BoltzmannGibbs.freeEnergy β e := by
  rw [freeEnergy, ofFintype_partitionZ_eq]
  rfl

/-- The finite fluctuation formulas for heat capacity agree. -/
theorem ofFintype_heatCapacity_eq :
    (ofFintype β e).heatCapacity = BoltzmannGibbs.heatCapacity β e := by
  rw [heatCapacity, ofFintype_varE_eq]
  rfl

end Finite

variable {ε : ℝ}

private theorem oscillator_weight (β ε : ℝ) (n : ℕ) :
    Real.exp (-(β * (ε * n))) = Real.exp (-(n : ℝ) * (β * ε)) := by
  congr 1
  ring

private theorem oscillator_moment (hβε : 0 < β * ε) (k : ℕ) :
    Summable (fun n : ℕ => Real.exp (-(β * (ε * n))) * (ε * n) ^ k) := by
  have hr : ‖Real.exp (-(β * ε))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hβε
  apply ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left (ε ^ k)).congr
  intro n
  rw [← Real.exp_nat_mul, oscillator_weight, neg_mul, mul_neg, mul_pow]
  ring

/-- Oscillator levels measured from the ground state, with positive reduced spacing. -/
@[no_expose] def ofHarmonicOscillator (hβε : 0 < β * ε) : SummableEnsemble ℕ β where
  energy n := ε * n
  nonempty := inferInstance
  summable_weight := (excitation_hasSum hβε).summable.congr fun n =>
    (oscillator_weight β ε n).symm
  summable_energy := by
    simpa only [pow_one, boltzmannWeight] using oscillator_moment hβε 1
  summable_sq := oscillator_moment hβε 2

/-- The oscillator partition sum counts excitations above the ground state. -/
theorem ofHarmonicOscillator_partitionZ_eq (hβε : 0 < β * ε) :
    (ofHarmonicOscillator hβε).partitionZ = excitationPartition (β * ε) :=
  tsum_congr (oscillator_weight β ε)

/-- The oscillator mean energy is the level spacing times the mean occupation. -/
theorem ofHarmonicOscillator_meanEnergy_eq (hβε : 0 < β * ε) :
    (ofHarmonicOscillator hβε).meanEnergy = ε * meanOccupation (β * ε) := by
  unfold meanEnergy meanOccupation
  rw [← tsum_div_const, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [prob, ofHarmonicOscillator_partitionZ_eq]
  simp only [boltzmannWeight, ofHarmonicOscillator, oscillator_weight]
  ring

/-- The difference in molar free energies gives the ratio of partition sums. -/
theorem partitionConstant_of_freeEnergy_diff {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (EA : SummableEnsemble ι (1 / (R * T))) (EB : SummableEnsemble κ (1 / (R * T))) :
    ChemicalPotential.partitionConstant R T EA.freeEnergy EB.freeEnergy =
      EA.partitionZ / EB.partitionZ := by
  rw [ChemicalPotential.partitionConstant, freeEnergy, freeEnergy,
    ← Real.exp_log (div_pos EA.partitionZ_pos EB.partitionZ_pos),
    Real.log_div EA.partitionZ_pos.ne' EB.partitionZ_pos.ne']
  congr 1
  field_simp
  ring

/-- At phase equilibrium the activity ratio equals the ratio of partition sums. -/
theorem phaseEquilibrium_activity_ratio_eq_partitionZ_ratio {R T aA aB : ℝ}
    (hR : 0 < R) (hT : 0 < T) (haA : 0 < aA) (haB : 0 < aB)
    (EA : SummableEnsemble ι (1 / (R * T))) (EB : SummableEnsemble κ (1 / (R * T)))
    (heq : ChemicalPotential.PhaseEquilibrium R T EA.freeEnergy EB.freeEnergy aA aB) :
    aA / aB = EA.partitionZ / EB.partitionZ :=
  (ChemicalPotential.activity_ratio_of_phaseEquilibrium hR hT haA haB heq).trans
    (partitionConstant_of_freeEnergy_diff hR hT EA EB)

/-- A two-level spectrum with unit gap at unit inverse temperature. -/
def twoLevelEnsemble : SummableEnsemble (Fin 2) 1 := ofFintype 1 fun i => i.val

/-- A concrete two-level system witnesses consistency of the summability assumptions. -/
theorem summableEnsemble_nonempty : Nonempty (SummableEnsemble (Fin 2) 1) :=
  ⟨twoLevelEnsemble⟩

end SummableEnsemble

end

end Chemlib.StatisticalMechanics.EnsembleCore

namespace Chemlib.StatisticalMechanics.EnsembleCore

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Absolute heat capacity of a summable ensemble. -/
@[chemlib_thermo_simp] theorem particleCapacityQuantity
    {A : Type*} {b : ℝ} (m : SummableEnsemble A b) (k : Quantity Entropy) :
    (⟨m.heatCapacityPerParticle k.value⟩ : Quantity Entropy) =
      m.heatCapacity • k := by
  unfold SummableEnsemble.heatCapacityPerParticle
  chemlib_units

/-- Unit conversion for `particleCapacityQuantity`. -/
@[chemlib_simp] theorem toUnits_particleCapacityQuantity (u : UnitScale)
    {A : Type*} {b : ℝ} (m : SummableEnsemble A b) (k : Quantity Entropy) :
    toUnits u (⟨m.heatCapacityPerParticle k.value⟩ : Quantity Entropy) =
      m.heatCapacity * toUnits u k := by
  rw [particleCapacityQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.EnsembleCore
