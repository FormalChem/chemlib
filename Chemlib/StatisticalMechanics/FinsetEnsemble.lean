/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Canonical ensembles on finite state spaces

## ModelAssumptions

- **Premises** — There is no `ModelAssumptions` structure. Energies and observables are real
  functions on a finite set or a finite type with counting measure.
- **Physical idealizations** — Each state contributes one Boltzmann factor. Averages are exact
  sums over the specified states.
- **Validity regime** — Normalization requires a nonempty ensemble. Positive temperatures
  correspond to `0 < β` with `β = 1 / kT` and `0 < kT`.
- **Failure modes** — The physical definition of `freeEnergy` uses `1 / β` and requires `0 < β`.
  Lean's total division at zero gives no physical free energy there.
- **Regime-independent results** — Algebraic identities and differentiation of the partition
  function and energy moments hold for every real `β`. The Zwanzig identity, variational bounds,
  and free energy derivative along a Hamiltonian path assume positive inverse temperature.
-/

@[expose] public section

noncomputable section

namespace Chemlib.StatisticalMechanics.FinsetEnsemble

open Chemlib.StatisticalMechanics.MicrocanonicalEnsemble

variable {α : Type*}

/-- Canonical partition function for counting measure on the given microstates. -/
def partition (s : Finset α) (β : ℝ) (H : α → ℝ) : ℝ :=
  ∑ x ∈ s, Real.exp (-β * H x)

/-- The canonical mass of a state in the ensemble. Used only for states in `s`. -/
def weight (s : Finset α) (β : ℝ) (H : α → ℝ) (x : α) : ℝ :=
  Real.exp (-β * H x) / partition s β H

/-- Canonical mean of an observable. -/
def expectation (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  ∑ x ∈ s, weight s β H x * A x

/-- Helmholtz free energy at inverse temperature `β`. -/
def freeEnergy (s : Finset α) (β : ℝ) (H : α → ℝ) : ℝ :=
  -(1 / β) * Real.log (partition s β H)

/-- Variance in its second-moment form. -/
def variance (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  expectation s β H (fun x => A x ^ 2) - expectation s β H A ^ 2

variable {s : Finset α} {β : ℝ}

/-- The partition function of a nonempty ensemble is positive. -/
theorem partition_pos (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) : 0 < partition s β H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

/-- Every normalized Boltzmann factor is positive for a nonempty ensemble. -/
theorem weight_pos (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) (x : α) :
    0 < weight s β H x := div_pos (Real.exp_pos _) (partition_pos hs β H)

/-- The canonical masses sum to one. -/
theorem weight_sum (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) : ∑ x ∈ s, weight s β H x = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (partition_pos hs β H).ne'

/-- At constant energy the canonical weights agree with the upstream shell distribution. -/
theorem weight_on_shell {H : α → ℝ} {E : ℝ} (β : ℝ) {x : α}
    (hx : x ∈ energyShell s H E) :
    weight (energyShell s H E) β H x =
      shellProbability (energyShell s H E) {x} := by
  let t := energyShell s H E
  have hz : partition t β H = t.card * Real.exp (-β * E) := by
    unfold partition
    calc
      _ = ∑ _y ∈ t, Real.exp (-β * E) :=
        Finset.sum_congr rfl fun _ hy => by rw [(mem_energyShell.mp hy).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [singleton_probability hx]
  change Real.exp (-β * H x) / partition t β H = _
  rw [hz, (mem_energyShell.mp hx).2]
  field_simp [Real.exp_ne_zero]
  rfl

/-- Unnormalized first moment of an observable. -/
def moment (s : Finset α) (β : ℝ) (H A : α → ℝ) : ℝ :=
  ∑ x ∈ s, Real.exp (-β * H x) * A x

private theorem expectation_ratio (s : Finset α) (β : ℝ) (H A : α → ℝ) :
    expectation s β H A = moment s β H A / partition s β H := by
  unfold expectation weight moment
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Scaling an observable scales its expectation by the same factor. -/
theorem expectation_scale (s : Finset α) (β : ℝ) (H A : α → ℝ) (c : ℝ) :
    expectation s β H (fun x => c * A x) = c * expectation s β H A := by
  unfold expectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The canonical mean preserves constants. -/
theorem expectation_const (hs : s.Nonempty) (β : ℝ) (H : α → ℝ) (c : ℝ) :
    expectation s β H (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, weight_sum hs, one_mul]

/-- Exponential reweighting gives the ratio of the two partition functions. -/
theorem reweight (s : Finset α) (β : ℝ) (H K : α → ℝ) :
    expectation s β H (fun x => Real.exp (-β * (K x - H x))) =
      partition s β K / partition s β H := by
  rw [expectation_ratio]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exponential averaging gives the free energy difference at positive inverse temperature. -/
theorem zwanzig (hs : s.Nonempty) (β : ℝ) (H K : α → ℝ) (_hβ : 0 < β) :
    freeEnergy s β K - freeEnergy s β H = -(1 / β) *
      Real.log (expectation s β H (fun x => Real.exp (-β * (K x - H x)))) := by
  rw [reweight, Real.log_div (partition_pos hs β K).ne' (partition_pos hs β H).ne']
  unfold freeEnergy
  ring

/-- The initial mean energy change bounds the free energy change from above. -/
theorem gibbs_upper (hs : s.Nonempty) (hβ : 0 < β) (H K : α → ℝ) :
    let D := fun x => K x - H x
    let dF := freeEnergy s β K - freeEnergy s β H
    dF ≤ expectation s β H D ∧
      (dF = expectation s β H D ↔ ∃ c, ∀ x ∈ s, D x = c) := by
  intro D dF
  let p := fun x => -β * D x
  have hpos := fun x (_ : x ∈ s) => weight_pos hs β H x
  have hmem := fun x (_ : x ∈ s) => Set.mem_univ (p x)
  have hj := strictConvexOn_exp.convexOn.map_sum_le (fun x hx => (hpos x hx).le)
    (weight_sum hs β H) hmem
  have he := strictConvexOn_exp.map_sum_eq_iff_of_pos hpos (weight_sum hs β H) hmem
  change Real.exp (expectation s β H p) ≤ expectation s β H (fun x => Real.exp (p x)) at hj
  change Real.exp (expectation s β H p) = expectation s β H (fun x => Real.exp (p x)) ↔ _ at he
  have hex : expectation s β H (fun x => Real.exp (p x)) = Real.exp (-β * dF) := by
    change _ = Real.exp (-β * (freeEnergy s β K - freeEnergy s β H))
    rw [zwanzig hs β H K hβ]
    rw [show ∀ y : ℝ, -β * (-(1 / β) * y) = y by intro y; field_simp]
    apply Eq.symm
    apply Real.exp_log
    rw [reweight]
    exact div_pos (partition_pos hs β K) (partition_pos hs β H)
  rw [hex, Real.exp_le_exp, expectation_scale] at hj
  rw [hex, Real.exp_eq_exp, expectation_scale] at he
  refine ⟨le_of_not_gt (fun h => hj.not_gt (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hβ))), ?_⟩
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hs
    refine ⟨D a, fun x hx => ?_⟩
    have hp : p x = p a := he.mp (by rw [h]) hx ha
    exact mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') hp
  · rintro ⟨c, hc⟩
    have h := he.mpr (fun {x} hx {y} hy => by simp only [p, hc x hx, hc y hy])
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') h).symm

/-- Both variational bounds, including the equality condition for each endpoint. -/
theorem gibbs_bogoliubov (hs : s.Nonempty) (hβ : 0 < β) (H D : α → ℝ) :
    let K := fun x => H x + D x
    let dF := freeEnergy s β K - freeEnergy s β H
    expectation s β K D ≤ dF ∧ dF ≤ expectation s β H D ∧
      (expectation s β K D = dF ↔ ∃ c, ∀ x ∈ s, D x = c) ∧
      (dF = expectation s β H D ↔ ∃ c, ∀ x ∈ s, D x = c) := by
  intro K dF
  have hf := gibbs_upper hs hβ H K
  have hr := gibbs_upper hs hβ K H
  simp only [K, add_sub_cancel_left] at hf
  have hd : (fun x => H x - K x) = fun x => (-1 : ℝ) * D x := by funext x; dsimp [K]; ring
  dsimp only at hr
  rw [hd, expectation_scale] at hr
  change expectation s β K D ≤ freeEnergy s β K - freeEnergy s β H ∧ _
  refine ⟨by linarith [hr.1], hf.1, ?_, hf.2⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hr.2.mp (by dsimp [dF] at h; linarith)
    exact ⟨-c, fun x hx => by linarith [hc x hx]⟩
  · rintro ⟨c, hc⟩
    have h := hr.2.mpr ⟨-c, fun x hx => by dsimp [K]; rw [hc x hx]; ring⟩
    dsimp [dF]
    linarith

/-- The variance is the mean squared deviation from the canonical mean. -/
theorem variance_eq_centered (hs : s.Nonempty) (β : ℝ) (H A : α → ℝ) :
    variance s β H A = expectation s β H (fun x => (A x - expectation s β H A) ^ 2) := by
  let m := expectation s β H A
  have expand (x : α) : weight s β H x * (A x - m) ^ 2 =
      weight s β H x * A x ^ 2 - 2 * m * (weight s β H x * A x) +
        weight s β H x * m ^ 2 := by ring
  change variance s β H A = ∑ x ∈ s, weight s β H x * (A x - m) ^ 2
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, weight_sum hs]
  unfold variance expectation
  dsimp [m, expectation]
  ring

/-- The canonical variance is a weighted sum of nonnegative squares. -/
theorem variance_nonneg (hs : s.Nonempty) (β : ℝ) (H A : α → ℝ) :
    0 ≤ variance s β H A := by
  rw [variance_eq_centered hs, expectation]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (weight_pos hs β H x).le (sq_nonneg _)

/-- Differentiate the partition function along a path of Hamiltonians. -/
theorem partition_hasDerivAt {P : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ}
    (β : ℝ) (h : ∀ x ∈ s, HasDerivAt (fun u => P u x) (v x) t) :
    HasDerivAt (fun u => partition s β (P u)) (-β * moment s β (P t) v) t := by
  unfold partition moment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro x hx
  convert ((h x hx).const_mul (-β)).exp using 1
  ring

/-- Kirkwood's derivative along an arbitrary pointwise differentiable path. -/
theorem freeEnergy_path_hasDerivAt (hs : s.Nonempty) (hβ : 0 < β)
    {P : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ}
    (h : ∀ x ∈ s, HasDerivAt (fun u => P u x) (v x) t) :
    HasDerivAt (fun u => freeEnergy s β (P u)) (expectation s β (P t) v) t := by
  have hd := ((partition_hasDerivAt β h).log (partition_pos hs β (P t)).ne').const_mul (-(1 / β))
  simp only [expectation_ratio, freeEnergy]
  convert hd using 1
  field_simp [hβ.ne', (partition_pos hs β (P t)).ne']

/-- Differentiating an unnormalized moment inserts a factor of minus the energy. -/
theorem moment_hasDerivAt_beta (s : Finset α) (H A : α → ℝ) (b : ℝ) :
    HasDerivAt (fun t => moment s t H A) (-moment s b H (fun x => A x * H x)) b := by
  unfold moment
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro x _
  convert (((hasDerivAt_id b).neg.mul_const (H x)).exp.mul_const (A x)) using 1 <;>
    simp [Pi.neg_apply]
  ring

/-- The inverse temperature derivative of the partition function is minus the energy sum. -/
theorem partition_hasDerivAt_beta (s : Finset α) (H : α → ℝ) (b : ℝ) :
    HasDerivAt (fun t => partition s t H) (-moment s b H H) b := by
  simpa only [moment, partition, mul_one, one_mul] using
    moment_hasDerivAt_beta s H (fun _ => 1) b

/-- The log partition function has derivative equal to minus the mean energy. -/
theorem log_partition_hasDerivAt_beta (hs : s.Nonempty) (H : α → ℝ) (b : ℝ) :
    HasDerivAt (fun t => Real.log (partition s t H)) (-expectation s b H H) b := by
  simpa only [expectation_ratio, neg_div] using
    (partition_hasDerivAt_beta s H b).log (partition_pos hs b H).ne'

/-- The mean energy has inverse temperature derivative equal to minus its variance. -/
theorem expectation_energy_hasDerivAt_beta (hs : s.Nonempty) (H : α → ℝ) (b : ℝ) :
    HasDerivAt (fun t => expectation s t H H) (-variance s b H H) b := by
  simp only [variance, expectation_ratio, sq]
  convert (moment_hasDerivAt_beta s H H b).div (partition_hasDerivAt_beta s H b)
    (partition_pos hs b H).ne' using 1
  field_simp [(partition_pos hs b H).ne']
  ring

variable {ι : Type*}

/-- Unnormalized weight of one state at thermal energy `kT`. -/
def boltzmannWeight (E : ι → ℝ) (kT : ℝ) (i : ι) : ℝ := Real.exp (-(E i) / kT)

/-- Every Boltzmann factor is positive. -/
theorem boltzmannWeight_pos (E : ι → ℝ) (kT : ℝ) (i : ι) (_hkT : 0 < kT) :
    0 < boltzmannWeight E kT i :=
  Real.exp_pos _

/-- The ratio of two weights depends only on the energy difference. -/
theorem boltzmannWeight_ratio {E : ι → ℝ} {kT : ℝ} (i j : ι) (_hkT : 0 < kT) :
    boltzmannWeight E kT i / boltzmannWeight E kT j = Real.exp (-(E i - E j) / kT) := by
  unfold boltzmannWeight
  rw [← Real.exp_sub]
  congr 1
  ring

/-- At positive temperature a higher energy gives a smaller or equal weight. -/
theorem boltzmannWeight_le_of_energy_le {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) {i j : ι}
    (h : E i ≤ E j) : boltzmannWeight E kT j ≤ boltzmannWeight E kT i := by
  unfold boltzmannWeight
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_div_iff_of_pos_right hkT, neg_le_neg_iff]
  exact h

/-- Positive energies have weight below one at positive temperature. -/
theorem boltzmannWeight_lt_one_of_pos {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) {i : ι} (h : 0 < E i) :
    boltzmannWeight E kT i < 1 := by
  unfold boltzmannWeight
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith) hkT

variable [Fintype ι]

/-- Partition function of the ensemble. -/
def fintypePartition (E : ι → ℝ) (kT : ℝ) : ℝ := ∑ i, boltzmannWeight E kT i

/-- Boltzmann average of an observable over the ensemble. -/
def fintypeAverage (O E : ι → ℝ) (kT : ℝ) : ℝ :=
  (∑ i, O i * boltzmannWeight E kT i) / fintypePartition E kT

/-- Ensemble free energy. -/
def fintypeFreeEnergy (E : ι → ℝ) (kT : ℝ) : ℝ := -kT * Real.log (fintypePartition E kT)

/-- The partition sum is positive on a nonempty type. -/
theorem fintypePartition_pos {E : ι → ℝ} {kT : ℝ} (hne : Nonempty ι) (_hkT : 0 < kT) :
    0 < fintypePartition E kT := by
  unfold fintypePartition
  exact Finset.sum_pos (fun i _ => boltzmannWeight_pos E kT i _hkT) ⟨hne.some, Finset.mem_univ _⟩

/-- The partition sum dominates each individual Boltzmann factor. -/
theorem fintypePartition_ge_lowest {E : ι → ℝ} {kT : ℝ} (i₀ : ι) (_hkT : 0 < kT) :
    boltzmannWeight E kT i₀ ≤ fintypePartition E kT := by
  unfold fintypePartition
  exact Finset.single_le_sum (f := fun i => boltzmannWeight E kT i)
    (fun i _ => (boltzmannWeight_pos E kT i _hkT).le) (Finset.mem_univ i₀)

/-- At positive temperature the free energy is at most every state energy. -/
theorem fintypeFreeEnergy_le_energy {E : ι → ℝ} {kT : ℝ} (hkT : 0 < kT) (hne : Nonempty ι)
    (i₀ : ι) : fintypeFreeEnergy E kT ≤ E i₀ := by
  have _hZ : 0 < fintypePartition E kT := fintypePartition_pos hne hkT
  have hle : boltzmannWeight E kT i₀ ≤ fintypePartition E kT :=
    fintypePartition_ge_lowest i₀ hkT
  have hlog : Real.log (boltzmannWeight E kT i₀) ≤ Real.log (fintypePartition E kT) :=
    Real.log_le_log (boltzmannWeight_pos E kT i₀ hkT) hle
  have hw : Real.log (boltzmannWeight E kT i₀) = -(E i₀) / kT := by
    unfold boltzmannWeight
    rw [Real.log_exp]
  unfold fintypeFreeEnergy
  rw [hw] at hlog
  have : -kT * Real.log (fintypePartition E kT) ≤ -kT * (-(E i₀) / kT) :=
    mul_le_mul_of_nonpos_left hlog (by linarith)
  have heq : -kT * (-(E i₀) / kT) = E i₀ := by
    field_simp
  linarith [this, heq.le, heq.ge]

/-- The normalized weights sum to one. -/
theorem fintypeWeights_sum_one {E : ι → ℝ} {kT : ℝ} (hne : Nonempty ι) (_hkT : 0 < kT) :
    (∑ i, boltzmannWeight E kT i / fintypePartition E kT) = 1 := by
  have hZ : fintypePartition E kT ≠ 0 := (fintypePartition_pos hne _hkT).ne'
  rw [← Finset.sum_div]
  exact div_self hZ

/-- The Boltzmann average preserves constants. -/
theorem fintypeAverage_const (E : ι → ℝ) (kT c : ℝ) (hne : Nonempty ι) (_hkT : 0 < kT) :
    fintypeAverage (fun _ => c) E kT = c := by
  have hZ : 0 < fintypePartition E kT := fintypePartition_pos hne _hkT
  unfold fintypeAverage
  rw [← Finset.mul_sum, ← fintypePartition]
  field_simp

/-- Pointwise bounds on an observable also bound its Boltzmann average. -/
theorem fintypeAverage_bounds {E O : ι → ℝ} {kT m M : ℝ} (hne : Nonempty ι)
    (hm : ∀ i, m ≤ O i) (hM : ∀ i, O i ≤ M) (_hkT : 0 < kT) :
    m ≤ fintypeAverage O E kT ∧ fintypeAverage O E kT ≤ M := by
  have hZ : 0 < fintypePartition E kT := fintypePartition_pos hne _hkT
  have hw : ∀ i, 0 ≤ boltzmannWeight E kT i := fun i => (boltzmannWeight_pos E kT i _hkT).le
  have hsum : ∑ i, boltzmannWeight E kT i = fintypePartition E kT := rfl
  constructor
  · rw [fintypeAverage, le_div_iff₀ hZ]
    calc m * fintypePartition E kT = ∑ i, m * boltzmannWeight E kT i := by
          rw [← Finset.mul_sum, hsum]
      _ ≤ ∑ i, O i * boltzmannWeight E kT i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (hw i)
  · rw [fintypeAverage, div_le_iff₀ hZ]
    calc ∑ i, O i * boltzmannWeight E kT i ≤ ∑ i, M * boltzmannWeight E kT i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (hw i)
      _ = M * fintypePartition E kT := by rw [← Finset.mul_sum, hsum]

end Chemlib.StatisticalMechanics.FinsetEnsemble

namespace Chemlib.StatisticalMechanics.FinsetEnsemble

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Helmholtz energy at thermal energy q. -/
@[chemlib_thermo_simp] theorem helmholtzQuantity
    {A : Type*} (s : Finset A) (H : A → ℝ)
    (q : Quantity Energy) :
    (⟨freeEnergy s q.value⁻¹ H⟩ : Quantity Energy) =
      (-Real.log (partition s q.value⁻¹ H)) • q := by
  simp only [freeEnergy, div_inv_eq_mul, one_mul]
  chemlib_units

/-- Unit conversion for `helmholtzQuantity`. -/
@[chemlib_simp] theorem toUnits_helmholtzQuantity (u : UnitScale)
    {A : Type*} (s : Finset A) (H : A → ℝ)
    (q : Quantity Energy) :
    toUnits u (⟨freeEnergy s q.value⁻¹ H⟩ : Quantity Energy) =
      (-Real.log (partition s q.value⁻¹ H)) * toUnits u q := by
  rw [helmholtzQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.FinsetEnsemble

noncomputable section

namespace Chemlib.StatisticalMechanics.FinsetEnsemble

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- Canonical observables for models with a finite, state-dependent spectrum. -/
@[instance_reducible] def ofSpectrum {M ι : Type*} (states : M → Finset ι)
    (hne : ∀ m, (states m).Nonempty)
    (β : M → ℝ) (H : M → ι → ℝ) : CanonicalEnsemble M where
  invTemp := β
  partitionZ m := partition (states m) (β m) (H m)
  meanEnergy m := expectation (states m) (β m) (H m) (H m)
  energyVariance m := variance (states m) (β m) (H m) (H m)
  freeEnergy m := freeEnergy (states m) (β m) (H m)
  heatCapacity m := β m ^ 2 * variance (states m) (β m) (H m) (H m)
  partitionZ_pos m := partition_pos (hne m) _ _
  energyVariance_nonneg m := variance_nonneg (hne m) _ _ _
  heatCapacity_eq _ := rfl
  freeEnergy_eq _ := rfl

/-- A finite spectrum selected by an energy window. -/
structure EnergyWindow (ι : Type*) where
  /-- States before energy selection. -/
  states : Finset ι
  /-- Energy of a state. -/
  H : ι → ℝ
  /-- Accepted energy set. -/
  band : Set ℝ
  /-- Inverse temperature. -/
  β : ℝ
  occupied : ∃ i ∈ states, H i ∈ band

open scoped Classical in
/-- Restrict the canonical sum to accepted energies and renormalize. -/
instance {ι : Type*} : CanonicalEnsemble (EnergyWindow ι) :=
  ofSpectrum (fun m => m.states.filter fun i => m.H i ∈ m.band)
    (fun m => by
      obtain ⟨i, hi, h⟩ := m.occupied
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩) EnergyWindow.β EnergyWindow.H

/-- Free energy of a window as a logarithm of its restricted partition sum. -/
@[chemlib_simp] theorem EnergyWindow.thermal_freeEnergy {ι : Type*} (m : EnergyWindow ι)
    (s : ThermalState) (h : m.β = 1 / (s.R * s.T)) :
    CanonicalEnsemble.freeEnergy m = -(s.R * s.T) * Real.log (CanonicalEnsemble.partitionZ m) :=
  freeEnergy_eq_of_thermalState m s h


/-- A molar energy gap in thermal units controls the relative weight of two levels. -/
def reducedGap (gap : Quantity MolarEnergy) (s : ThermalState) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (gap / molarThermalEnergyQuantity s)

/-- Relative Boltzmann suppression does not depend on the energy unit. -/
@[chemlib_simp] theorem reducedGap_reading (u : UnitScale) (gap : Quantity MolarEnergy)
    (s : ThermalState) :
    toUnits u (reducedGap gap s) = gap.value / (s.R * s.T) := by
  rw [reducedGap, toUnits_cast, toUnits_div, dimensionless_ratio_unit_invariant]
  rfl

end Chemlib.StatisticalMechanics.FinsetEnsemble

end
