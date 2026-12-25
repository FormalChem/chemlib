/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.EnsembleCore
public import Chemlib.StatisticalMechanics.GrandCanonical
public import Chemlib.StatisticalMechanics.IdealGasAndEnsembles
public import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Thermodynamics.ChemicalEquilibrium

/-!
# Canonical fluctuations, shell weights and chemical equilibrium

## ModelAssumptions

- **Premise structure**: Finite spectra support the temperature derivatives. Each chemical
  species may have its own summable spectrum at the common molar inverse temperature.
- **Physical idealizations**: Energy levels are temperature independent. The chemical bridge
  assumes standard-state conventions under which each standard chemical potential equals
  the corresponding molar ensemble free energy.
- **Validity regime**: Thermal constants and absolute temperature are positive. Activities
  are dimensionless and positive. Particle counts in the gas model range from zero to n.
- **Failure modes**: An empty shell has no normalized uniform law. A Helmholtz free energy
  alone does not determine a standard chemical potential without the standard-state premise.
- **Regime-independent results**: The finite gas identities are algebraic. Equal energies
  give equal canonical weights within a shell, without any thermodynamic limit.
-/

@[expose] public section

namespace Chemlib.StatisticalMechanics.EnsembleBridge

open EnsembleCore EnsembleCore.SummableEnsemble
open Chemlib.Thermodynamics ChemicalEquilibrium

section Canonical

open BoltzmannGibbs

variable {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) {kB R T : ℝ}

theorem meanE_hasDerivAt_perParticle (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (fun t => meanE (1 / (kB * t)) E)
      (varE (1 / (kB * T)) E / (kB * T ^ 2)) T := by
  have h : HasDerivAt (fun t : ℝ => kB * t) kB T := by
    simpa using (hasDerivAt_id' T).const_mul kB
  apply ((heatCapacity_eq_derivT (kB * T) E (mul_pos hkB hT)).comp T h).congr_deriv
  rw [mul_comm, ← ofFintype_heatCapacity_eq]
  exact (ofFintype _ E).heatCapacityPerParticle_eq_div_sq hkB hT rfl |>.trans
    (by rw [ofFintype_varE_eq])

theorem meanE_hasDerivAt_molar (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun t => meanE (1 / (R * t)) E)
      (varE (1 / (R * T)) E / (R * T ^ 2)) T :=
  meanE_hasDerivAt_perParticle E hR hT

theorem ofFintype_eq_boltzmann {β : ℝ} (hβ : 0 < β) :
    (ofFintype β E).partitionZ = Z β E ∧
    (ofFintype β E).meanEnergy = meanE β E ∧
    (ofFintype β E).energyVariance = varE β E ∧
    (ofFintype β E).freeEnergy = BoltzmannGibbs.freeEnergy β E :=
  ⟨ofFintype_partitionZ_eq β E, ofFintype_meanEnergy_eq β E, ofFintype_varE_eq β E,
    ofFintype_freeEnergy_eq β E hβ⟩

theorem ofFintype_eq_grandCanonical {β : ℝ} (hβ : 0 < β) :
    (ofFintype β E).partitionZ =
      GrandCanonical.partition (fun _ => 1) (fun (_ : Unit) i => -E i) (fun _ => β) ∧
    (ofFintype β E).meanEnergy =
      GrandCanonical.mean (fun _ => 1) (fun (_ : Unit) i => -E i) E (fun _ => β) ∧
    (ofFintype β E).energyVariance =
      GrandCanonical.variance (fun _ => 1) (fun (_ : Unit) i => -E i) E (fun _ => β) := by
  obtain ⟨hz, hm, hv⟩ := GrandCanonical.boltzmann_specialization E β hβ
  rw [ofFintype_partitionZ_eq, ofFintype_meanEnergy_eq, ofFintype_varE_eq, hz, hm, hv]
  exact ⟨rfl, rfl, rfl⟩

end Canonical

section Gas

open IdealGasAndEnsembles GrandCanonical

variable (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ)

theorem grandZ_eq_partition :
    grandZ β μ n E = partition (fun i => Real.exp (-(β * E i)))
      (fun (_ : Unit) i => (i.val : ℝ)) (fun _ => β * μ) := by
  unfold grandZ partition moment
  apply Finset.sum_congr rfl
  intro i _
  simp [weight, mul_comm]

private theorem grandMean_eq_sum (f : Fin (n + 1) → ℝ) :
    mean (fun i => Real.exp (-(β * E i))) (fun (_ : Unit) i => (i.val : ℝ)) f
      (fun _ => β * μ) = ∑ i, grandW β μ n E i * f i := by
  rw [mean, ← grandZ_eq_partition, moment, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [grandW, div_mul_eq_mul_div]
  change _ = Real.exp (β * μ * i.val) * Real.exp (-(β * E i)) * f i / _
  simp [weight, mul_comm]

theorem grandMeanN_eq_mean :
    grandMeanN β μ n E = mean (fun i => Real.exp (-(β * E i)))
      (fun (_ : Unit) i => (i.val : ℝ)) (fun i => (i.val : ℝ)) (fun _ => β * μ) :=
  (grandMean_eq_sum β μ n E _).symm

theorem grandVarN_eq_variance :
    grandVarN β μ n E = variance (fun i => Real.exp (-(β * E i)))
      (fun (_ : Unit) i => (i.val : ℝ)) (fun i => (i.val : ℝ)) (fun _ => β * μ) := by
  rw [variance, covariance, ← grandMeanN_eq_mean, grandMean_eq_sum]
  simp only [grandVarN, sq]

end Gas

open MicrocanonicalEnsemble in
/-- The contribution of a nonempty energy shell to the canonical partition sum. -/
theorem shellWeight_eq_exp_entropy {ι : Type*} (states : Finset ι) (E : ι → ℝ)
    (β u : ℝ) {k : ℝ} (hk : 0 < k) (hs : (energyShell states E u).Nonempty) :
    ∑ i ∈ energyShell states E u, Real.exp (-(β * E i)) =
      Real.exp (shellEntropy k (energyShell states E u) / k - β * u) := by
  rw [boltzmann_entropy hs, mul_div_cancel_left₀ _ hk.ne', sub_eq_add_neg, Real.exp_add,
    Real.exp_log (by exact_mod_cast Finset.card_pos.mpr hs)]
  calc
    _ = ∑ _i ∈ energyShell states E u, Real.exp (-(β * u)) :=
      Finset.sum_congr rfl fun _ hi => by rw [(mem_energyShell.mp hi).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open MicrocanonicalEnsemble in
/-- Normalize the shell weight by the full partition sum to obtain its probability. -/
theorem shellProbability_eq_exp_div_partition {ι : Type*} {β : ℝ}
    (S : SummableEnsemble ι β) (states : Finset ι) (u : ℝ) {k : ℝ} (hk : 0 < k)
    (hs : (energyShell states S.energy u).Nonempty) :
    ∑ i ∈ energyShell states S.energy u, S.prob i =
      Real.exp (shellEntropy k (energyShell states S.energy u) / k - β * u) / S.partitionZ := by
  rw [← shellWeight_eq_exp_entropy states S.energy β u hk hs, Finset.sum_div]
  rfl

section Reaction

variable {σ : Type*} {Ω : σ → Type*} {R T : ℝ}
  (S : ∀ i, SummableEnsemble (Ω i) (1 / (R * T))) (ν μ₀ : σ → ℝ)

/-- Activity relative to the species partition sum sets the chemical potential. -/
theorem chemicalPotential_eq_log_activity_div_partition (i : σ) {a : ℝ} (ha : 0 < a)
    (hμ : μ₀ i = (S i).freeEnergy) :
    ChemicalPotential.chemicalPotential (μ₀ i) R T a =
      R * T * Real.log (a / (S i).partitionZ) := by
  have hscale : 1 / (1 / (R * T)) = R * T := by simp only [one_div, inv_inv]
  rw [ChemicalPotential.chemicalPotential, hμ, SummableEnsemble.freeEnergy, hscale,
    Real.log_div ha.ne' (S i).partitionZ_pos.ne']
  ring

variable [Fintype σ]

theorem standardReactionGibbs_eq_log_partition (hμ : ∀ i, μ₀ i = (S i).freeEnergy) :
    standardReactionGibbs ν μ₀ =
      -(R * T) * Real.log (reactionQuotient (fun i => (S i).partitionZ) ν) := by
  rw [standardReactionGibbs, log_reactionQuotient _ _ (fun i => (S i).partitionZ_pos),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hscale : 1 / (1 / (R * T)) = R * T := by simp only [one_div, inv_inv]
  rw [hμ, SummableEnsemble.freeEnergy, hscale, mul_left_comm]

theorem equilibriumConstant_eq_partition (hR : 0 < R) (hT : 0 < T)
    (hμ : ∀ i, μ₀ i = (S i).freeEnergy) :
    equilibriumConstant (standardReactionGibbs ν μ₀) R T =
      reactionQuotient (fun i => (S i).partitionZ) ν := by
  rw [equilibriumConstant, standardReactionGibbs_eq_log_partition S ν μ₀ hμ,
    neg_mul, neg_neg, mul_div_cancel_left₀ _ (mul_pos hR hT).ne',
    Real.exp_log (reactionQuotient_pos _ _ (fun i => (S i).partitionZ_pos))]

theorem equilibriumConstant_eq_partition_ratio (prod react : σ → ℕ)
    (hR : 0 < R) (hT : 0 < T) (hμ : ∀ i, μ₀ i = (S i).freeEnergy) :
    equilibriumConstant (standardReactionGibbs (fun i => (prod i : ℝ) - react i) μ₀) R T =
      ChemicalPotential.reactionQuotientNatRatio (fun i => (S i).partitionZ) prod react := by
  rw [ChemicalPotential.reactionQuotientNatRatio_eq_real _ _ _ (fun i => (S i).partitionZ_pos),
    equilibriumConstant_eq_partition S _ μ₀ hR hT hμ]

theorem reactionGibbs_eq_zero_iff_partition (a : σ → ℝ) (ha : ∀ i, 0 < a i)
    (hR : 0 < R) (hT : 0 < T) (hμ : ∀ i, μ₀ i = (S i).freeEnergy) :
    reactionGibbs ν μ₀ a R T = 0 ↔
      reactionQuotient a ν = reactionQuotient (fun i => (S i).partitionZ) ν := by
  rw [reactionGibbs_eq_zero_iff ν μ₀ a R T ha hR hT,
    equilibriumConstant_eq_partition S ν μ₀ hR hT hμ]

end Reaction

open CanonicalSystem MicrocanonicalEnsemble Chemlib.Foundations.Premises

variable {ι : Type*}

/-- Restrict a canonical bath to the occupied shell. -/
noncomputable def shellCanonical (s : CanonicalShell ι) : FinsetCanonical ι :=
  ⟨energyShell s.states s.energy s.level, s.occupied, 1 / (s.k.kB * s.bath.T), s.energy⟩

/-- Conditioning fixes the canonical mean energy. -/
theorem shellCanonical_meanEnergy (s : CanonicalShell ι) :
    CanonicalEnsemble.meanEnergy (shellCanonical s) = s.level := by
  let b := 1 / (s.k.kB * s.bath.T)
  change FinsetEnsemble.expectation _ b s.energy s.energy = _
  exact (Finset.sum_congr rfl fun i hi =>
    congrArg (FinsetEnsemble.weight _ b s.energy i * ·) (mem_energyShell.mp hi).2).trans
      (FinsetEnsemble.expectation_const s.occupied b s.energy s.level)

/-- A fixed shell has no energy fluctuations and hence no canonical heat capacity. -/
theorem shellCanonical_heatCapacity (s : CanonicalShell ι) :
    CanonicalEnsemble.heatCapacity (shellCanonical s) = 0 := by
  let m := shellCanonical s
  rw [CanonicalEnsemble.heatCapacity_eq]
  refine mul_eq_zero_of_right _ ?_
  change FinsetEnsemble.variance m.states m.β s.energy s.energy = 0
  have hmean : FinsetEnsemble.expectation m.states m.β s.energy s.energy = s.level :=
    shellCanonical_meanEnergy s
  rw [FinsetEnsemble.variance_eq_centered m.nonempty, hmean]
  apply Finset.sum_eq_zero
  intro i hi
  have he : s.energy i = s.level := (mem_energyShell.mp hi).2
  simp [he]

/-- Bath temperature cancels from the conditioned entropy, leaving Boltzmann's law. -/
theorem shellCanonical_entropy (s : CanonicalShell ι) :
    s.k.kB * canonicalEntropy (shellCanonical s) =
      shellEntropy s.k.kB (energyShell s.states s.energy s.level) := by
  have hb : 0 < CanonicalEnsemble.invTemp (shellCanonical s) :=
    one_div_pos.mpr (mul_pos s.k.kB_pos s.bath.T_pos)
  rw [canonicalEntropy_eq_log_partition_add_meanEnergy _ hb.ne', shellCanonical_meanEnergy,
    boltzmann_entropy s.occupied]
  let b := 1 / (s.k.kB * s.bath.T)
  change s.k.kB * (Real.log (∑ i ∈ energyShell s.states s.energy s.level,
    Real.exp (-b * s.energy i)) + b * s.level) = _
  have hc : (0 : ℝ) < (energyShell s.states s.energy s.level).card := by
    exact_mod_cast Finset.card_pos.mpr s.occupied
  rw [s.partition_eq, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, neg_mul,
    add_assoc, neg_add_cancel, add_zero]

/-- A finite canonical spectrum has the molar response predicted by its variance. -/
theorem canonical_molar_response [Fintype ι] (t : ThermalState) (m : BoltzmannCanonical ι)
    (hb : m.β = 1 / (t.R * t.T)) :
    HasDerivAt (fun u => BoltzmannGibbs.meanE (1 / (t.R * u)) m.energy)
      (heatCapacityMolar m t.R) t.T := by
  let _ := m.nonempty
  rw [show heatCapacityMolar m t.R = BoltzmannGibbs.varE m.β m.energy / (t.R * t.T ^ 2) from
    CanonicalSystem.heatCapacityPerParticle_eq_div_sq m t.R_pos t.T_pos hb]
  rw [hb]
  exact meanE_hasDerivAt_molar m.energy t.R_pos t.T_pos

end Chemlib.StatisticalMechanics.EnsembleBridge

namespace Chemlib.StatisticalMechanics.EnsembleBridge

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Entropy of a shell in its canonical representation. -/
@[chemlib_thermo_simp] theorem shellEntropyCanonical
    {A : Type*} (s : MicrocanonicalEnsemble.CanonicalShell A) :
    (⟨MicrocanonicalEnsemble.shellEntropy s.k.kB
      (MicrocanonicalEnsemble.energyShell s.states s.energy s.level)⟩ : Quantity Entropy) =
      CanonicalSystem.canonicalEntropy (shellCanonical s) • (boltzmannQuantity s.k) := by
  rw [← shellCanonical_entropy]
  unfold boltzmannQuantity
  chemlib_units

/-- Unit conversion for `shellEntropyCanonical`. -/
@[chemlib_simp] theorem toUnits_shellEntropyCanonical (u : UnitScale)
    {A : Type*} (s : MicrocanonicalEnsemble.CanonicalShell A) :
    toUnits u (⟨MicrocanonicalEnsemble.shellEntropy s.k.kB
      (MicrocanonicalEnsemble.energyShell s.states s.energy s.level)⟩ : Quantity Entropy) =
      CanonicalSystem.canonicalEntropy (shellCanonical s) * toUnits u (boltzmannQuantity s.k) := by
  rw [shellEntropyCanonical, toUnits_smul]

end Chemlib.StatisticalMechanics.EnsembleBridge
