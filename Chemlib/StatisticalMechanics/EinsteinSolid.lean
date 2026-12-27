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
public import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
public import Chemlib.MaterialsAndSolidState.DulongPetit
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
/-!
# Einstein solid, harmonic partition function and Dulong-Petit limit

## Physical scope

The Einstein model describes the heat capacity of a solid at fixed volume.
Ordinary frequency ν and angular frequency ω give the same spacing hν = ℏω.
The absolute partition includes the zero-point energy. The shifted partition omits it.

## ModelAssumptions

A positive number of distinguishable sites have three independent harmonic modes each,
with the same positive frequency. Planck's reduced constant and Boltzmann's constant
are positive. The canonical formulas apply at positive inverse temperature or positive
absolute temperature. Volume and frequency are fixed in the temperature derivative.

- **Premise structure**: The site count, frequency and both physical constants are positive.
- **Physical idealizations**: Each site contributes three identical independent oscillators.
- **Validity regime**: The canonical sums converge at positive inverse temperature.
- **Failure modes**: A single frequency misses gapless acoustic excitations.
- **Regime-independent results**: Counting occupations at fixed quantum number requires no bath
  temperature.

Reference: Pathria and Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 3.
-/
@[expose] public section
namespace Chemlib.StatisticalMechanics.EinsteinSolid

open Chemlib.Foundations.Premises
open Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

noncomputable section
open Filter Topology Real Set
open Chemlib.MaterialsAndSolidState.DulongPetit
open Chemlib.StatisticalMechanics.MicrocanonicalEnsemble (shellEntropy boltzmann_entropy)

/-- Site count and positive constants for identical harmonic oscillators. -/
structure ModelAssumptions extends BoltzmannConstant where
  /-- Number of lattice sites, each with three harmonic modes. -/
  N : ℕ
  /-- Reduced Planck constant. -/
  hbar : ℝ
  /-- Angular frequency shared by all harmonic modes. -/
  omega : ℝ
  sites_pos : 0 < N
  hbar_pos : 0 < hbar
  omega_pos : 0 < omega

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{ N := 1, hbar := 1, omega := 1, kB := 1
     sites_pos := one_pos, hbar_pos := one_pos, omega_pos := one_pos, kB_pos := one_pos }⟩

variable (M : ModelAssumptions)

/-- Energy of one excitation quantum. -/
def quantum := M.hbar * M.omega

/-- Einstein temperature. -/
def theta := quantum M / M.kB

/-- Inverse thermal energy at temperature T. -/
def inverseTemperature (T : ℝ) := 1 / (M.kB * T)

/-- The offset is zero for excitation energies and one half for absolute energies. -/
def level (offset : ℝ) (n : ℕ) := quantum M * (n + offset)

/-- Partition sum of one oscillator with the specified energy offset. -/
def modeSum (offset β : ℝ) := ∑' n : ℕ, exp (-β * level M offset n)

/-- Independent modes contribute one partition factor per mode. -/
def partition (offset β : ℝ) := ∏ _ : Fin (3 * M.N), modeSum M offset β

/-- Mean energy from the logarithmic derivative of the partition function. -/
def meanEnergy (offset β : ℝ) := -deriv (fun b => log (partition M offset b)) β

/-- Temperature derivative of the mean energy at fixed volume. -/
def heatCapacity (T : ℝ) := deriv (fun t => meanEnergy M (1 / 2) (inverseTemperature M t)) T

theorem quantum_pos : 0 < quantum M := mul_pos M.hbar_pos M.omega_pos

theorem theta_pos : 0 < theta M := div_pos (quantum_pos M) M.kB_pos

/-- Convert ordinary frequency to angular frequency and h to the reduced Planck constant. -/
def ofFrequency (N : ℕ) (hN : 0 < N) (k : BoltzmannConstant) (p : PlanckConstant)
    (ν : ℝ) (hν : 0 < ν) : ModelAssumptions where
  N := N
  sites_pos := hN
  toBoltzmannConstant := k
  hbar := p.h / (2 * π)
  omega := 2 * π * ν
  hbar_pos := div_pos p.h_pos (mul_pos two_pos pi_pos)
  omega_pos := mul_pos (mul_pos two_pos pi_pos) hν

theorem quantum_ofFrequency (N : ℕ) (hN : 0 < N) (k : BoltzmannConstant) (p : PlanckConstant)
    (ν : ℝ) (hν : 0 < ν) :
    quantum (ofFrequency N hN k p ν hν) = p.h * ν := by
  change p.h / (2 * π) * (2 * π * ν) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos two_pos pi_pos).ne']

/-- The unit ordinary-frequency example has unit Einstein temperature. -/
theorem unitFrequency_witness :
    theta (ofFrequency 1 one_pos ⟨1, one_pos⟩ ⟨1, one_pos⟩ 1 one_pos) = 1 := by
  rw [theta, quantum_ofFrequency]
  change 1 * (1 : ℝ) / 1 = 1
  norm_num

/-- Excitation occupations with a prescribed sum of quanta. -/
def occupationShell (q : ℕ) :=
  (Finset.univ : Finset (Fin (3 * M.N))).finsuppAntidiag q

theorem occupationShell_card (q : ℕ) :
    (occupationShell M q).card = (q + 3 * M.N - 1).choose q := by
  simp [occupationShell, Finset.card_finsuppAntidiag_nat_eq_choose, Nat.add_comm]

theorem occupationShell_entropy (q : ℕ) :
    shellEntropy M.kB (occupationShell M q) = M.kB * log ((q + 3 * M.N - 1).choose q) := by
  have hN := M.sites_pos
  have hcard : 0 < (occupationShell M q).card := by
    rw [occupationShell_card]
    exact Nat.choose_pos (by omega)
  rw [boltzmann_entropy (Finset.card_pos.mp hcard), occupationShell_card]

private theorem shifted_sum (β : ℝ) :
    modeSum M 0 β = excitationPartition (β * quantum M) := by
  simp only [modeSum, level, add_zero, excitationPartition, neg_mul, ← mul_assoc]
  exact tsum_congr fun n => by rw [mul_comm (β * quantum M), mul_assoc]

private theorem absolute_sum (β : ℝ) :
    modeSum M (1 / 2) β = zpePartition (β * quantum M) := by
  simp only [modeSum, level, zpePartition, neg_mul, mul_assoc]

theorem modeSum_shifted {β : ℝ} (hβ : 0 < β) :
    modeSum M 0 β = (1 - exp (-(β * quantum M)))⁻¹ := by
  rw [shifted_sum, excitationPartition_eq (mul_pos hβ (quantum_pos M))]

theorem modeSum_absolute {β : ℝ} (hβ : 0 < β) :
    modeSum M (1 / 2) β = exp (-(β * quantum M) / 2) / (1 - exp (-(β * quantum M))) := by
  rw [absolute_sum, zpePartition_eq (mul_pos hβ (quantum_pos M))]

theorem partition_shifted {β : ℝ} (hβ : 0 < β) :
    partition M 0 β = ((1 - exp (-(β * quantum M)))⁻¹) ^ (3 * M.N) := by
  simp [partition, modeSum_shifted M hβ]

theorem partition_absolute {β : ℝ} (hβ : 0 < β) :
    partition M (1 / 2) β =
      (exp (-(β * quantum M) / 2) / (1 - exp (-(β * quantum M)))) ^ (3 * M.N) := by
  simp only [partition, modeSum_absolute M hβ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem log_partition (offset β : ℝ) :
    log (partition M offset β) = 3 * M.N * log (modeSum M offset β) := by
  simp [partition, Real.log_pow]

theorem meanEnergy_shifted {β : ℝ} (hβ : 0 < β) :
    meanEnergy M 0 β = 3 * M.N * quantum M / (exp (β * quantum M) - 1) := by
  have hx := mul_pos hβ (quantum_pos M)
  have hd := ((log_excitationPartition_hasDerivAt hx).comp β
    ((hasDerivAt_id β).mul_const (quantum M))).const_mul (3 * (M.N : ℝ))
  simp only [Function.comp_def, id_eq, meanOccupation_eq hx] at hd
  simp_rw [meanEnergy, log_partition, shifted_sum, hd.deriv]
  ring

theorem logPartition_hasDerivAt {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    HasDerivAt (fun u => log (zpePartition (u * e)))
      (-(e * (1 / 2 + 1 / (exp (b * e) - 1)))) b := by
  have hx := mul_pos hb he
  have h := (log_zpePartition_hasDerivAt hx).comp b
    ((hasDerivAt_id b).mul_const e)
  rw [meanOccupation_eq hx] at h
  exact h.congr_deriv (by ring)

theorem oscillatorEnergy_eq {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    zpeMeanEnergy e b = e * (1 / 2 + 1 / (exp (b * e) - 1)) := by
  rw [zpeMeanEnergy, (logPartition_hasDerivAt he hb).deriv, neg_neg]

theorem meanEnergy_absolute {β : ℝ} (hβ : 0 < β) :
    meanEnergy M (1 / 2) β =
      (3 / 2) * M.N * quantum M + 3 * M.N * quantum M / (exp (β * quantum M) - 1) := by
  have hadd : meanEnergy M (1 / 2) β = 3 * M.N * zpeMeanEnergy (quantum M) β := by
    simp_rw [meanEnergy, log_partition, absolute_sum, zpeMeanEnergy, deriv_const_mul_field,
      mul_neg]
  rw [hadd, oscillatorEnergy_eq (quantum_pos M) hβ]
  ring

private theorem inverseTemperature_mul_quantum (t : ℝ) :
    inverseTemperature M t * quantum M = theta M / t := by
  unfold inverseTemperature theta
  ring

/-- Absolute internal energy as a function of the bath temperature. -/
theorem internalEnergy_eq {T : ℝ} (hT : 0 < T) :
    meanEnergy M (1 / 2) (inverseTemperature M T) =
      3 * M.N * quantum M * (1 / 2 + 1 / (exp (theta M / T) - 1)) := by
  have hb : 0 < inverseTemperature M T := div_pos one_pos (mul_pos M.kB_pos hT)
  rw [meanEnergy_absolute M hb, inverseTemperature_mul_quantum]
  ring

theorem meanEnergy_hasDerivAt_temperature {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => meanEnergy M (1 / 2) (inverseTemperature M t))
      (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (theta M / T) /
        (exp (theta M / T) - 1) ^ 2) T := by
  have hd := (hasDerivAt_modeMeanEnergy (kB := M.kB) (theta_pos M) hT).const_mul
    (3 * (M.N : ℝ))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    3 * (M.N : ℝ) * modeMeanEnergy M.kB (theta M) t) ?_ ?_
  · convert hd using 1
    unfold modeHeatCapacity
    ring
  · filter_upwards [lt_mem_nhds hT] with t ht
    rw [internalEnergy_eq M ht, modeMeanEnergy,
      show M.kB * theta M = quantum M by
        unfold theta
        field_simp [M.kB_pos.ne']]
    ring

theorem heatCapacity_eq {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = 3 * M.N * M.kB * (theta M / T) ^ 2 * exp (theta M / T) /
      (exp (theta M / T) - 1) ^ 2 :=
  (meanEnergy_hasDerivAt_temperature M hT).deriv

/-- Ordinary-frequency form of the fixed-volume heat capacity. -/
theorem heatCapacity_ofFrequency (N : ℕ) (hN : 0 < N) (k : BoltzmannConstant)
    (p : PlanckConstant) (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 < T) :
    heatCapacity (ofFrequency N hN k p ν hν) T =
      3 * N * k.kB * (p.h * ν / k.kB / T) ^ 2 * exp (p.h * ν / k.kB / T) /
        (exp (p.h * ν / k.kB / T) - 1) ^ 2 := by
  rw [heatCapacity_eq _ hT, theta, quantum_ofFrequency]
  rfl

private theorem classical_pos : 0 < 3 * (M.N : ℝ) * M.kB :=
  mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr M.sites_pos)) M.kB_pos

theorem heatCapacity_bounds {T : ℝ} (hT : 0 < T) :
    0 < heatCapacity M T ∧ heatCapacity M T < 3 * M.N * M.kB := by
  have hx := div_pos (theta_pos M) hT
  have hden := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hscale := classical_pos M
  rw [heatCapacity_eq M hT]
  constructor
  · positivity
  · have h := mul_lt_of_lt_one_right hscale (einsteinFactor_lt_one hx)
    simpa only [einsteinFactor, mul_div_assoc, mul_assoc] using h

/-- The half-argument form separates the temperature dependence from the classical limit. -/
private theorem capacity_sinh {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = 3 * M.N * M.kB *
      ((theta M / T / 2) / sinh (theta M / T / 2))^2 := by
  rw [heatCapacity_eq M hT, ← singleModeHeatCapacity_eq_sinh
    (div_pos (theta_pos M) hT), singleModeHeatCapacity]
  ring

private theorem sinh_div_strictMono : StrictMonoOn (fun y : ℝ => sinh y / y) (Ioi 0) := by
  have hgap : StrictMonoOn (fun y : ℝ => y * cosh y - sinh y) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      have hd := ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
      rw [show deriv (fun y : ℝ => y * cosh y - sinh y) y = _ from hd.deriv]
      simpa using mul_pos hy (sinh_pos_iff.mpr hy)
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact continuous_sinh.continuousOn.div continuous_id.continuousOn fun _ hy => ne_of_gt hy
  · intro y hy
    rw [isOpen_Ioi.interior_eq, mem_Ioi] at hy
    have hg := hgap (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) hy.le hy
    simp only [zero_mul, sinh_zero, sub_zero] at hg
    have hd := (hasDerivAt_sinh y).div (hasDerivAt_id y) hy.ne'
    rw [show deriv (fun y : ℝ => sinh y / y) y = _ from hd.deriv]
    simpa [mul_comm] using div_pos hg (sq_pos_of_pos hy)

theorem heatCapacity_strictMonoOn :
    StrictMonoOn (heatCapacity M) (Ioi 0) := by
  intro T hT S hS hTS
  rw [capacity_sinh M hT, capacity_sinh M hS]
  have h₁ := half_pos (div_pos (theta_pos M) hT)
  have h₂ := half_pos (div_pos (theta_pos M) hS)
  have hlt := div_lt_div_of_pos_right (div_lt_div_of_pos_left (theta_pos M) hT hTS) zero_lt_two
  have hr := sinh_div_strictMono h₂ h₁ hlt
  have hi := one_div_lt_one_div_of_lt (div_pos (sinh_pos_iff.mpr h₂) h₂) hr
  simp only [one_div_div] at hi
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hi (div_pos h₁ (sinh_pos_iff.mpr h₁)).le
    (by decide : (2 : ℕ) ≠ 0)) (classical_pos M)

theorem modelAssumptions_bridge {T : ℝ} (hT : 0 < T) :
    0 < heatCapacity M T ∧ heatCapacity M T < 3 * M.N * M.kB ∧
      StrictMonoOn (heatCapacity M) (Ioi 0) :=
  ⟨(heatCapacity_bounds M hT).1, (heatCapacity_bounds M hT).2, heatCapacity_strictMonoOn M⟩

open CanonicalSystem

/-- One absolute-energy oscillator at the bath temperature. -/
def crystalMode (t : PositiveTemperature) : HarmonicCanonical :=
  HarmonicCanonical.ofTemperature M.toBoltzmannConstant t (quantum M) (quantum_pos M)

/-- The absolute partition factors over all three polarizations per atom. -/
theorem crystal_partition (t : PositiveTemperature) :
    partition M (1 / 2) (inverseTemperature M t.T) =
      CanonicalEnsemble.partitionZ (crystalMode M t) ^ (3 * M.N) := by
  simp only [partition, Finset.prod_const, Finset.card_univ, Fintype.card_fin, absolute_sum]
  rfl

/-- The calorimetric response sums the canonical mode heat capacities. -/
theorem heatCapacity_eq_canonical (t : PositiveTemperature) :
    heatCapacity M t.T =
      3 * (M.N : ℝ) * heatCapacityPerParticle (crystalMode M t) M.kB := by
  rw [heatCapacity_eq M t.T_pos, heatCapacityPerParticle, HarmonicCanonical.heatCapacity_eq]
  change _ = 3 * (M.N : ℝ) *
    (M.kB * singleModeHeatCapacity (inverseTemperature M t.T * quantum M))
  rw [inverseTemperature_mul_quantum, singleModeHeatCapacity]
  ring

/-- In the high-temperature limit the exponential difference quotient tends to one. -/
theorem heatCapacity_tendsto_dulongPetit :
    Tendsto (heatCapacity M) atTop (𝓝 (3 * M.N * M.kB)) := by
  have hx : Tendsto (fun T : ℝ => theta M / T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (theta M)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using div_pos (theta_pos M) hT
  have h := (singleModeHeatCapacity_tendsto_one.comp hx).const_mul (3 * M.N * M.kB)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, singleModeHeatCapacity, heatCapacity_eq M hT, mul_div_assoc,
    mul_assoc]

private theorem tendsto_theta_div :
    Tendsto (fun T : ℝ => theta M / T) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero : Tendsto (fun T : ℝ => T⁻¹) (𝓝[>] 0) atTop).const_mul_atTop
      (theta_pos M)

private theorem correction_tendsto_one :
    Tendsto (fun T => ((1 - exp (-(theta M / T))) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_theta_div M)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 2
  simpa using h.inv₀ (by norm_num)

theorem heatCapacity_expForm {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (-(theta M / T))) *
      ((1 - exp (-(theta M / T))) ^ 2)⁻¹ := by
  rw [heatCapacity_eq M hT, Real.exp_neg]
  have hx := Real.one_lt_exp_iff.mpr (div_pos (theta_pos M) hT)
  have he := Real.exp_ne_zero (theta M / T)
  have hd := (sub_pos.mpr hx).ne'
  have _hi : 1 - (exp (theta M / T))⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (theta_pos M) hT)))).ne'
  field_simp

/-- The leading low-temperature term, including its prefactor, is asymptotically exact. -/
theorem heatCapacity_lowTemperature_ratio :
    Tendsto (fun T => heatCapacity M T /
      (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (-(theta M / T)))) (𝓝[>] 0) (𝓝 1) := by
  refine (correction_tendsto_one M).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hx := div_pos (theta_pos M) (show 0 < T from hT)
  have hn : 0 < (M.N : ℝ) := by exact_mod_cast M.sites_pos
  have hk := M.kB_pos
  rw [heatCapacity_expForm M hT, mul_div_cancel_left₀ _ (by positivity)]

theorem heatCapacity_tendsto_zero :
    Tendsto (heatCapacity M) (𝓝[>] 0) (𝓝 0) := by
  have h := (singleModeHeatCapacity_tendsto_zero.comp (tendsto_theta_div M)).const_mul
    (3 * M.N * M.kB)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  simp only [Function.comp_apply, singleModeHeatCapacity, heatCapacity_eq M hT, mul_div_assoc,
    mul_assoc]

end

end Chemlib.StatisticalMechanics.EinsteinSolid

namespace Chemlib.StatisticalMechanics.EinsteinSolid

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

/-- Einstein characteristic temperature from the oscillator quantum. -/
def einsteinTemperature (ε : Quantity Energy) (k : Quantity Entropy) :
    Quantity (base .temperature) :=
  Quantity.cast (by dim_eq)
    (ε / k)

@[chemlib_simp] theorem einsteinTemperature_value
    (ε : Quantity Energy) (k : Quantity Entropy) :
    (einsteinTemperature ε k).value =
      ε.value / k.value := by
  unfold einsteinTemperature
  chemlib_units

@[chemlib_simp] theorem einsteinTemperature_toUnits
    (u : UnitScale) (ε : Quantity Energy) (k : Quantity Entropy) :
    toUnits u (einsteinTemperature ε k) =
      toUnits u ε / toUnits u k := by
  simp only [einsteinTemperature, toUnits_cast, toUnits_div]

end

/-- The characteristic temperature converts the cutoff or oscillator quantum to kelvin. -/
@[chemlib_thermo_simp] theorem einsteinTemperatureQuantity (m : ModelAssumptions) :
    (⟨theta m⟩ : Quantity (base .temperature)) =
      einsteinTemperature ⟨quantum m⟩ (boltzmannQuantity m.toBoltzmannConstant) := rfl

/-- The characteristic temperature is the ratio of energy and entropy readings. -/
@[chemlib_simp] theorem toUnits_einsteinTemperature (u : UnitScale) (m : ModelAssumptions) :
    toUnits u (⟨theta m⟩ : Quantity (base .temperature)) =
      toUnits u (⟨quantum m⟩ : Quantity Energy) /
        toUnits u (boltzmannQuantity m.toBoltzmannConstant) := by
  rw [einsteinTemperatureQuantity, einsteinTemperature_toUnits]

end Chemlib.StatisticalMechanics.EinsteinSolid

noncomputable section

namespace Chemlib.StatisticalMechanics.EinsteinSolid

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- Einstein crystal with the zero-point energy subtracted. -/
structure CrystalBath extends ModelAssumptions where
  /-- Inverse thermal energy. -/
  β : ℝ
  β_pos : 0 < β

/-- The heat capacity of the crystal sums the fluctuations of its 3N modes. -/
instance : CanonicalEnsemble CrystalBath where
  invTemp m := m.β
  partitionZ m := partition m.toModelAssumptions 0 m.β
  meanEnergy m := meanEnergy m.toModelAssumptions 0 m.β
  energyVariance m := 3 * m.N * (m.hbar * m.omega) ^ 2 * Real.exp (m.β * (m.hbar * m.omega)) /
    (Real.exp (m.β * (m.hbar * m.omega)) - 1) ^ 2
  freeEnergy m := -(1 / m.β) * Real.log (partition m.toModelAssumptions 0 m.β)
  heatCapacity m := 3 * m.N *
    HarmonicOscillatorEnsemble.singleModeHeatCapacity (m.β * (m.hbar * m.omega))
  partitionZ_pos m := by
    rw [partition_shifted _ m.β_pos]
    exact pow_pos (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos m.β_pos (mul_pos m.hbar_pos m.omega_pos)))))) _
  energyVariance_nonneg _ := by chemlib_pos
  heatCapacity_eq _ := by unfold HarmonicOscillatorEnsemble.singleModeHeatCapacity; ring
  freeEnergy_eq _ := rfl

/-- Multiplicity appears as an exponent in the partition function. -/
@[chemlib_simp] theorem CrystalBath.partitionZ (m : CrystalBath) :
    CanonicalEnsemble.partitionZ m =
      ((1 - Real.exp (-(m.β * quantum m.toModelAssumptions)))⁻¹) ^ (3 * m.N) :=
  partition_shifted _ m.β_pos

end Chemlib.StatisticalMechanics.EinsteinSolid

end
