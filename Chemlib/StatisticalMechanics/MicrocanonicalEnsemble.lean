/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# The microcanonical ensemble

Counting measure conditioned on a nonempty finite energy shell gives the
microstate probabilities. Their Gibbs entropy yields Boltzmann's formula.
For independent systems with separately fixed energies the shell is a product.

Temperature is the energy derivative with respect to entropy at fixed external
parameters. For discrete spectra its differential interpretation requires a
specified interpolation of the shell counts. The discrete values alone do not determine
a derivative. For a fixed positive differentiable density of states Ω (in fixed reference
units), β = d log Ω / dE is unique and equals 1 / (k T) when a regular caloric inverse exists.
Local monotonicity gives β ≥ 0. Strict positivity requires a positive slope at the level.
An unbounded spectrum
alone need not have increasing multiplicities. Two distinguishable oscillator
modes in units of one energy quantum give an exact growing example; energies
are measured above the ground state.

Reference: Pathria and Beale, Statistical Mechanics, 3rd ed., Chapters 1-2.

## ModelAssumptions

- **Dimensions and positivity**: Boltzmann constant `k` (`J·K⁻¹`, `k_pos : 0 < k`), discrete shell
  energies `energy` and caloric function `caloric` (`J`), interpolated microstate count
  `count` (dimensionless) with positive derivative `slope` (`J⁻¹`, `growth : 0 < slope`), discrete
  shell family `shells : ℕ → Finset State` with `occupied : (shells level).Nonempty`, and
  dimensionless index `level : ℕ`, giving `shellEntropy` (`J·K⁻¹`) and `temperature` (`K`).
- **Model choices**: Finite discrete energy shells carry uniform counting measure
  (`shellProbability`, `equal_a_priori`), yielding Boltzmann entropy
  `shellEntropy k s = k * log s.card` (`boltzmann_entropy`) and additive entropy for independent
  product shells (`independent_entropy_add`). Microcanonical temperature (`temperature`) requires a
  differentiable interpolation `count` of discrete shell cardinalities (`interpolates`,
  `count_deriv`, `growth`) and a differentiable local caloric inverse (`caloric_regular`,
  `caloric_inverse`), excluding non-equilibrium ensembles and negative-temperature (`slope < 0`)
  regimes inside `ModelAssumptions`.
- **Validity window**: No independent dimensionless thermodynamic-limit parameter (such as particle
  number `N`) is formalized in `ModelAssumptions`; differentiability and positive temperature
  hold at any level satisfying `occupied`, `growth`, `caloric_regular`, and `caloric_inverse` (as
  witnessed by the two-oscillator model `oscillator_temperature` for all `E ≥ 0`).
- **Failure modes**: If `occupied` fails (`shells level = ∅`), `shell_probability_normalized` fails
  (the uniform shell probability is not normalized, though `boltzmann_entropy` still reduces
  vacuously to `0 = 0` under Lean's `Real.log 0 = 0` convention); if `growth : 0 < slope` or
  `caloric_inverse` fails, `temperature_pos_of_count_growth` and `modelAssumptions_bridge` break.
  Independently of `count` and `caloric`, all discrete shell theorems (`equal_a_priori`,
  `shell_probability_normalized`, `boltzmann_entropy`, `independent_probability_mul`,
  `independent_entropy_add`) still hold for any nonempty finite shells, and
  `temperature_eq_inv_entropy_deriv` holds whenever `U` and `S` are differentiable at `S E` and `E`
  respectively with `U ∘ S =ᶠ[𝓝 E] id`, regardless of the sign of `slope`.
- **Prerequisite structure**: `ModelAssumptions` (15 local fields; `no parent`).
-/
@[expose] public section
namespace Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

noncomputable section

open scoped Topology
variable {α β : Type*}

/-- The exact energy fiber in a finite collection of microstates. -/
def energyShell (states : Finset α) (energy : α → ℝ) (E : ℝ) : Finset α :=
  states.filter fun x => energy x = E

theorem mem_energyShell {states : Finset α} {energy : α → ℝ} {E : ℝ} {x : α} :
    x ∈ energyShell states energy E ↔ x ∈ states ∧ energy x = E :=
  Finset.mem_filter

/-- The fraction of shell states belonging to a given event. -/
def shellProbability (shell event : Finset α) : ℝ := by
  classical
  exact ((event ∩ shell).card : ℝ) / shell.card

theorem singleton_probability {s : Finset α} {x : α} (hx : x ∈ s) :
    shellProbability s {x} = (s.card : ℝ)⁻¹ := by
  classical
  simp [shellProbability, Finset.singleton_inter_of_mem hx, one_div]

theorem probability_outside_shell {s : Finset α} {x : α} (hx : x ∉ s) :
    shellProbability s {x} = 0 := by
  classical
  simp [shellProbability, hx]

theorem equal_a_priori {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    shellProbability s {x} = shellProbability s {y} :=
  (singleton_probability hx).trans (singleton_probability hy).symm

theorem shell_probability_normalized {s : Finset α} (hs : s.Nonempty) :
    ∑ x ∈ s, shellProbability s {x} = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  calc
    _ = ∑ _x ∈ s, (s.card : ℝ)⁻¹ := Finset.sum_congr rfl fun _ hx => singleton_probability hx
    _ = 1 := by simp [nsmul_eq_mul, hc]

/-- Gibbs entropy of the conditional counting distribution. -/
def shellEntropy (k : ℝ) (s : Finset α) : ℝ :=
  -k * ∑ x ∈ s, shellProbability s {x} * Real.log (shellProbability s {x})

theorem boltzmann_entropy {s : Finset α} (hs : s.Nonempty) (k : ℝ) :
    shellEntropy k s = k * Real.log s.card := by
  unfold shellEntropy
  have hsum : (∑ x ∈ s, shellProbability s {x} * Real.log (shellProbability s {x})) =
      ∑ x ∈ s, shellProbability s {x} * (-Real.log s.card) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [singleton_probability hx, Real.log_inv]
  rw [hsum, ← Finset.sum_mul, shell_probability_normalized hs]
  ring

theorem independent_probability_mul (s a : Finset α) (t b : Finset β) :
    shellProbability (s ×ˢ t) (a ×ˢ b) = shellProbability s a * shellProbability t b := by
  classical
  calc
    _ = (((a ∩ s) ×ˢ (b ∩ t)).card : ℝ) / (s ×ˢ t).card := by
      unfold shellProbability
      congr 3
      ext p
      simp only [Finset.mem_inter, Finset.mem_product]
      tauto
    _ = _ := by
      simp only [shellProbability, Finset.card_product, Nat.cast_mul]
      ring

theorem independent_entropy_add {s : Finset α} {t : Finset β}
    (hs : s.Nonempty) (ht : t.Nonempty) (k : ℝ) :
    shellEntropy k (s ×ˢ t) = shellEntropy k s + shellEntropy k t := by
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  rw [boltzmann_entropy (hs.product ht), boltzmann_entropy hs, boltzmann_entropy ht,
    Finset.card_product, Nat.cast_mul, Real.log_mul hs' ht', mul_add]

/-- Entropy on a real energy coordinate for a chosen multiplicity interpolation. -/
def entropyProfile (k : ℝ) (count : ℝ → ℝ) (E : ℝ) : ℝ := k * Real.log (count E)

/-- The caloric derivative dU/dS at fixed external parameters. -/
def temperature (energyOfEntropy : ℝ → ℝ) (S : ℝ) : ℝ := deriv energyOfEntropy S

theorem entropyProfile_hasDerivAt {count : ℝ → ℝ} {E slope : ℝ} (k : ℝ)
    (hc : HasDerivAt count slope E) (hpos : 0 < count E) :
    HasDerivAt (entropyProfile k count) (k * (slope / count E)) E :=
  (hc.log hpos.ne').const_mul k

/-- For a fixed density of states, the logarithmic derivative is uniquely determined.
Monotonicity on a neighborhood gives its sign, even at a point of zero slope. -/
theorem inverseTemperature_unique {Ω : ℝ → ℝ} {E : ℝ} {s : Set ℝ}
    (hΩ : 0 < Ω E) (hd : DifferentiableAt ℝ Ω E)
    (hs : s ∈ 𝓝 E) (hm : MonotoneOn Ω s) :
    (∃! b : ℝ, HasDerivAt (fun x => Real.log (Ω x)) b E) ∧
      deriv (fun x => Real.log (Ω x)) E = deriv Ω E / Ω E ∧ 0 ≤ deriv Ω E / Ω E := by
  have hlog := hd.hasDerivAt.log hΩ.ne'
  refine ⟨⟨_, hlog, fun _ hb => hb.unique hlog⟩, hlog.deriv, div_nonneg ?_ hΩ.le⟩
  rw [← derivWithin_of_mem_nhds hs]
  exact hm.derivWithin_nonneg

theorem temperature_eq_inv_entropy_deriv {U S : ℝ → ℝ} {E : ℝ}
    (hU : DifferentiableAt ℝ U (S E)) (hS : DifferentiableAt ℝ S E)
    (hinv : U ∘ S =ᶠ[𝓝 E] id) :
    temperature U (S E) = (deriv S E)⁻¹ := by
  have h := (hU.hasDerivAt.comp E hS.hasDerivAt).congr_of_eventuallyEq hinv.symm
  have hmul := h.unique (hasDerivAt_id E)
  exact eq_inv_of_mul_eq_one_left hmul

theorem temperature_pos_of_count_growth {k E slope : ℝ} {count U : ℝ → ℝ}
    (hk : 0 < k) (hc : HasDerivAt count slope E) (hcount : 0 < count E) (hg : 0 < slope)
    (hU : DifferentiableAt ℝ U (entropyProfile k count E))
    (hinv : U ∘ entropyProfile k count =ᶠ[𝓝 E] id) :
    0 < temperature U (entropyProfile k count E) := by
  have hS := entropyProfile_hasDerivAt k hc hcount
  rw [temperature_eq_inv_entropy_deriv hU hS.differentiableAt hinv, hS.deriv]
  exact inv_pos.mpr (mul_pos hk (div_pos hg hcount))

/-- Two oscillator occupation numbers with fixed total excitation. -/
def oscillatorShell (n : ℕ) : Finset (ℕ × ℕ) := Finset.antidiagonal n

theorem oscillator_spectrum_unbounded (B : ℝ) :
    ∃ (n : ℕ) (p : ℕ × ℕ), B < n ∧ p ∈ oscillatorShell n ∧ p.1 + p.2 = n := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact ⟨n, (n, 0), hn, by simp [oscillatorShell], Nat.add_zero n⟩

theorem oscillator_shell_card (n : ℕ) : (oscillatorShell n).card = n + 1 := by
  simp [oscillatorShell]

theorem oscillator_entropy_interpolation (k : ℝ) (n : ℕ) :
    shellEntropy k (oscillatorShell n) = entropyProfile k (fun E => E + 1) n := by
  have h : (oscillatorShell n).Nonempty := Finset.card_pos.mp (by rw [oscillator_shell_card]; omega)
  rw [boltzmann_entropy h, oscillator_shell_card]
  simp [entropyProfile]

/-- Energy coordinate obtained by inverting the oscillator entropy profile. -/
def oscillatorEnergy (k S : ℝ) : ℝ := Real.exp (S / k) - 1

theorem oscillator_temperature {k E : ℝ} (hk : 0 < k) (hE : 0 ≤ E) :
    temperature (oscillatorEnergy k) (entropyProfile k (fun x => x + 1) E) = (E + 1) / k ∧
    0 < temperature (oscillatorEnergy k) (entropyProfile k (fun x => x + 1) E) := by
  have hpos : 0 < E + 1 := by linarith
  have hcount : HasDerivAt (fun x : ℝ => x + 1) 1 E := (hasDerivAt_id E).add_const 1
  have hS := entropyProfile_hasDerivAt k hcount hpos
  have hU : Differentiable ℝ (oscillatorEnergy k) := by unfold oscillatorEnergy; fun_prop
  have hinv : oscillatorEnergy k ∘ entropyProfile k (fun x => x + 1) =ᶠ[𝓝 E] id := by
    filter_upwards [lt_mem_nhds (show -1 < E by linarith)] with x hx
    simp [Function.comp_apply, oscillatorEnergy, entropyProfile, hk.ne',
      Real.exp_log (show 0 < x + 1 by linarith)]
  rw [temperature_eq_inv_entropy_deriv (hU _) hS.differentiableAt hinv, hS.deriv]
  constructor
  · simp [div_eq_mul_inv, mul_comm]
  · exact inv_pos.mpr (mul_pos hk (div_pos one_pos hpos))

/-- A family of discrete shells, its count interpolation, and a local caloric coordinate. -/
structure ModelAssumptions where
  /-- Type of microscopic states. -/
  State : Type
  /-- Finite sets of states at each indexed level. -/
  shells : ℕ → Finset State
  /-- Energy assigned to each level. -/
  energy : ℕ → ℝ
  /-- Level selected for the thermodynamic calculation. -/
  level : ℕ
  occupied : (shells level).Nonempty
  /-- Boltzmann constant. -/
  k : ℝ
  k_pos : 0 < k
  /-- Real interpolation of shell cardinality as a function of energy. -/
  count : ℝ → ℝ
  interpolates : ∀ n, count (energy n) = (shells n).card
  /-- Derivative of the interpolated count at the selected energy. -/
  slope : ℝ
  count_deriv : HasDerivAt count slope (energy level)
  growth : 0 < slope
  /-- Energy as a function of entropy. -/
  caloric : ℝ → ℝ
  caloric_regular : DifferentiableAt ℝ caloric (entropyProfile k count (energy level))
  caloric_inverse : caloric ∘ entropyProfile k count =ᶠ[𝓝 (energy level)] id

/-- The two-oscillator shell at unit excitation has a smooth inverse caloric coordinate. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨{
    State := ℕ × ℕ
    shells := oscillatorShell
    energy := Nat.cast
    level := 1
    occupied := Finset.card_pos.mp (by simp [oscillator_shell_card])
    k := 1
    k_pos := one_pos
    count := fun E => E + 1
    interpolates := fun n => by simp [oscillator_shell_card]
    slope := 1
    count_deriv := (hasDerivAt_id _).add_const 1
    growth := one_pos
    caloric := oscillatorEnergy 1
    caloric_regular := by unfold oscillatorEnergy; fun_prop
    caloric_inverse := ?_ }⟩
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < (1 : ℕ) by norm_num)] with x hx
  simp [Function.comp_apply, oscillatorEnergy, entropyProfile,
      Real.exp_log (by linarith : 0 < x + 1)]

/-- The chosen count interpolation matches the discrete entropy at the sampled energy
and its positive slope gives positive caloric temperature. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    shellEntropy M.k (M.shells M.level) = entropyProfile M.k M.count (M.energy M.level) ∧
    0 < temperature M.caloric (shellEntropy M.k (M.shells M.level)) := by
  have heq : shellEntropy M.k (M.shells M.level) = entropyProfile M.k M.count
      (M.energy M.level) := by
    rw [boltzmann_entropy M.occupied, entropyProfile, M.interpolates]
  have hpos : 0 < M.count (M.energy M.level) := by
    rw [M.interpolates]
    exact_mod_cast M.occupied.card_pos
  exact ⟨heq, heq ▸ temperature_pos_of_count_growth M.k_pos M.count_deriv hpos M.growth
    M.caloric_regular M.caloric_inverse⟩

/-- For the specified interpolation the logarithmic slope is the physical inverse
temperature at the occupied level, including the Boltzmann factor. -/
theorem inverseTemperature_eq_inv_kT (M : ModelAssumptions) :
    HasDerivAt (fun E => Real.log (M.count E))
      (M.k * temperature M.caloric (shellEntropy M.k (M.shells M.level)))⁻¹
      (M.energy M.level) := by
  have hp : 0 < M.count (M.energy M.level) := by
    rw [M.interpolates]
    exact_mod_cast M.occupied.card_pos
  have hd := entropyProfile_hasDerivAt M.k M.count_deriv hp
  rw [(modelAssumptions_bridge M).1,
    temperature_eq_inv_entropy_deriv M.caloric_regular hd.differentiableAt M.caloric_inverse,
    hd.deriv, mul_inv_rev, inv_inv, mul_right_comm, mul_inv_cancel₀ M.k_pos.ne', one_mul]
  exact M.count_deriv.log hp.ne'

open Chemlib.Foundations.Premises

/-- A nonempty shell in contact with a bath, with energies measured per particle. -/
structure CanonicalShell (ι : Type*) where
  /-- Available states before conditioning. -/
  states : Finset ι
  /-- Energy of each state. -/
  energy : ι → ℝ
  /-- Energy selected by conditioning. -/
  level : ℝ
  occupied : (energyShell states energy level).Nonempty
  /-- Boltzmann constant in the chosen units. -/
  k : BoltzmannConstant
  /-- Bath temperature. -/
  bath : PositiveTemperature

/-- A singleton ground state is an occupied shell. -/
theorem canonicalShell_nonempty : Nonempty (CanonicalShell Unit) := by
  refine ⟨⟨{()}, fun _ => 0, 0, ⟨(), ?_⟩, ⟨1, one_pos⟩, ⟨1, one_pos⟩⟩⟩
  exact mem_energyShell.mpr ⟨Finset.mem_singleton_self _, rfl⟩

/-- The restricted partition sum factors into multiplicity and one Boltzmann weight. -/
theorem CanonicalShell.partition_eq (s : CanonicalShell α) (b : ℝ) :
    ∑ i ∈ energyShell s.states s.energy s.level, Real.exp (-b * s.energy i) =
      (energyShell s.states s.energy s.level).card * Real.exp (-b * s.level) := by
  calc
    _ = ∑ _i ∈ energyShell s.states s.energy s.level, Real.exp (-b * s.level) :=
      Finset.sum_congr rfl fun _ hi => by rw [(mem_energyShell.mp hi).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end

end Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

namespace Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Shell entropy from the multiplicity. -/
@[chemlib_thermo_simp] theorem shellEntropyQuantity
    {A : Type*} {s : Finset A} (hs : s.Nonempty) (k : Quantity Entropy) :
    (⟨shellEntropy k.value s⟩ : Quantity Entropy) =
      Real.log s.card • k := by
  rw [boltzmann_entropy hs]
  chemlib_units

/-- Unit conversion for `shellEntropyQuantity`. -/
@[chemlib_simp] theorem toUnits_shellEntropyQuantity (u : UnitScale)
    {A : Type*} {s : Finset A} (hs : s.Nonempty) (k : Quantity Entropy) :
    toUnits u (⟨shellEntropy k.value s⟩ : Quantity Entropy) =
      Real.log s.card * toUnits u k := by
  rw [shellEntropyQuantity hs, toUnits_smul]

end Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

noncomputable section

namespace Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- A conditioned shell has one energy with multiplicity equal to the shell size. -/
instance {ι : Type*} : CanonicalEnsemble (CanonicalShell ι) where
  invTemp s := (s.k.kB * s.bath.T)⁻¹
  partitionZ s := ∑ i ∈ energyShell s.states s.energy s.level,
    Real.exp (-(s.k.kB * s.bath.T)⁻¹ * s.energy i)
  meanEnergy s := s.level
  energyVariance _ := 0
  freeEnergy s := -(1 / (s.k.kB * s.bath.T)⁻¹) * Real.log
    (∑ i ∈ energyShell s.states s.energy s.level, Real.exp (-(s.k.kB * s.bath.T)⁻¹ * s.energy i))
  heatCapacity _ := 0
  partitionZ_pos s := Finset.sum_pos (fun _ _ => Real.exp_pos _) s.occupied
  energyVariance_nonneg _ := le_rfl
  heatCapacity_eq _ := (mul_zero _).symm
  freeEnergy_eq _ := rfl

/-- The canonical entropy of a conditioned shell counts only its degeneracy. -/
@[chemlib_simp] theorem CanonicalShell.entropy {ι : Type*} (s : CanonicalShell ι) :
    canonicalEntropy s = Real.log (energyShell s.states s.energy s.level).card := by
  have hb : CanonicalEnsemble.invTemp s ≠ 0 :=
    (inv_pos.mpr (mul_pos s.k.kB_pos s.bath.T_pos)).ne'
  rw [canonicalEntropy_eq_log_partition_add_meanEnergy s hb]
  change Real.log (∑ i ∈ energyShell s.states s.energy s.level,
    Real.exp (-CanonicalEnsemble.invTemp s * s.energy i)) +
      CanonicalEnsemble.invTemp s * s.level = _
  rw [s.partition_eq, Real.log_mul (Nat.cast_ne_zero.mpr s.occupied.card_pos.ne')
    (Real.exp_pos _).ne', Real.log_exp, neg_mul, neg_add_cancel_right]

/-- Convert the shell entropy to physical units with the bath's Boltzmann constant. -/
@[chemlib_simp] theorem CanonicalShell.entropy_reading {ι : Type*} (s : CanonicalShell ι)
    (u : UnitScale) :
    toUnits u (⟨shellEntropy s.k.kB (energyShell s.states s.energy s.level)⟩ : Quantity Entropy) =
      canonicalEntropy s * toUnits u (boltzmannQuantity s.k) := by
  rw [s.entropy]
  exact toUnits_shellEntropyQuantity u s.occupied (boltzmannQuantity s.k)

end Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

end
