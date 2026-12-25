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
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Field

/-!
# Boltzmann probabilities and Gibbs entropy

## Physical scope

Finite Gibbs entropy agrees with canonical entropy for matching β, Z and mean energy.

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; a finite nonempty microstate type `ι`, a
  real energy function `E` and a positive inverse temperature `β` supply the hypotheses.
- **Physical idealizations**: Canonical ensemble at fixed volume with units chosen so that
  `k_B = 1` and `β = 1/T`; microstates carry only the Boltzmann weight, and energies may coincide.
- **Validity regime**: At least one microstate and `β > 0`, which makes the partition function
  positive; the Gibbs inequality compares an arbitrary probability distribution with a strictly
  positive one.
- **Failure modes**: The partition function `Z = ∑ i, exp (-(β * E i))` is strictly positive for
  every real `β`, and at `β = 0` it equals the number of microstates; what fails outside `β > 0` is
  the interpretation as a positive absolute temperature, and the free energy `-(1/β) log Z` remains
  undefined at `β = 0`.
- **Regime-independent results**: `boltz_sum_one` and `boltz_ratio` follow from the partition
  function alone for every positive `β`, and `entropy_eq_beta_energy_sub_logZ` relates entropy,
  energy and the partition function.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Chemlib.StatisticalMechanics.BoltzmannGibbs

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical partition function. -/
def Z (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, Real.exp (-(β * E i))

/-- Canonical probability of a microstate. -/
def boltz (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ := Real.exp (-(β * E i)) / Z β E

/-- Mean energy in the canonical ensemble. -/
def meanE (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, boltz β E i * E i

/-- Mean squared fluctuation about the canonical mean. -/
def varE (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, boltz β E i * (E i - meanE β E) ^ 2

/-- Canonical Gibbs entropy in units of the Boltzmann constant. -/
def entropy (β : ℝ) (E : ι → ℝ) : ℝ := -∑ i, boltz β E i * Real.log (boltz β E i)

/-- Helmholtz free energy. -/
def freeEnergy (β : ℝ) (E : ι → ℝ) : ℝ := -(1 / β) * Real.log (Z β E)

/-- Constant-volume heat capacity in terms of the energy fluctuation. -/
def heatCapacity (β : ℝ) (E : ι → ℝ) : ℝ := β ^ 2 * varE β E

theorem Z_pos (β : ℝ) (E : ι → ℝ) (_hβ : 0 < β) : 0 < Z β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem boltz_pos (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (i : ι) : 0 < boltz β E i :=
  div_pos (Real.exp_pos _) (Z_pos β E hβ)

theorem boltz_sum_one (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) : ∑ i, boltz β E i = 1 := by
  simp only [boltz, ← Finset.sum_div]
  exact div_self (Z_pos β E hβ).ne'

theorem boltz_ratio (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (i j : ι) :
    boltz β E i / boltz β E j = Real.exp (-(β * (E i - E j))) := by
  rw [boltz, boltz, div_div_div_cancel_right₀ (Z_pos β E hβ).ne', ← Real.exp_sub]
  congr 1
  ring

theorem boltz_ratio_strictAnti (_β : ℝ) (E : ι → ℝ) (i j : ι) (hE : E i < E j) :
    StrictAntiOn (fun β => boltz β E j / boltz β E i) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change boltz y E j / boltz y E i < boltz x E j / boltz x E i
  rw [boltz_ratio y E hy, boltz_ratio x E hx, Real.exp_lt_exp]
  exact neg_lt_neg (mul_lt_mul_of_pos_right hxy (sub_pos.mpr hE))

private theorem gibbs_gap_pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - p + q ∧ (p * Real.log (p / q) - p + q = 0 ↔ p = q) := by
  rcases hp.eq_or_lt with heq | hp
  · subst p
    simp [hq.le, hq.ne', hq.ne]
  have hr := div_pos hq hp
  have hgap : p * Real.log (p / q) - p + q = p * ((q / p - 1) - Real.log (q / p)) := by
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    field_simp
    ring
  rw [hgap]
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hr)), ?_⟩
  constructor
  · intro h
    by_contra hne
    have hr1 : q / p ≠ 1 := fun he => hne ((div_eq_one_iff_eq hp.ne').mp he).symm
    exact (mul_pos hp (sub_pos.mpr (Real.log_lt_sub_one_of_pos hr hr1))).ne' h
  · rintro rfl
    simp [hp.ne']

theorem gibbs_inequality {ι : Type*} [Fintype ι] (p q :
    ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => (gibbs_gap_pointwise (hp i) (hq i)).1)
  simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1] using h

theorem gibbs_inequality_eq_iff {ι : Type*} [Fintype ι] (p q :
    ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, p i * Real.log (p i / q i) = 0 ↔ p = q) := by
  constructor
  · intro h
    have hsum : ∑ i, (p i * Real.log (p i / q i) - p i + q i) = 0 := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, h]
    have heq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => (gibbs_gap_pointwise (hp i) (hq i)).1)).mp hsum
    exact funext fun i => (gibbs_gap_pointwise (hp i) (hq i)).2.mp (heq i (Finset.mem_univ i))
  · rintro rfl
    simp [fun i => (hq i).ne']

private theorem cross_entropy (β : ℝ) (E p : ι → ℝ) (hβ : 0 < β) (hp1 : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (boltz β E i) = β * (∑ i, p i * E i) + Real.log (Z β E) := by
  calc
    _ = ∑ i, (β * (p i * E i) + p i * Real.log (Z β E)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [boltz, Real.log_div (Real.exp_pos _).ne' (Z_pos β E hβ).ne', Real.log_exp]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]

theorem entropy_eq_beta_energy_sub_logZ (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    entropy β E = β * meanE β E + Real.log (Z β E) :=
  cross_entropy β E _ hβ (boltz_sum_one β E hβ)

theorem entropy_le_boltz (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hU : ∑ i, p i * E i = meanE β E) :
    -∑ i, p i * Real.log (p i) ≤ entropy β E := by
  have h := gibbs_inequality p _ hp (boltz_pos β E hβ) hp1 (boltz_sum_one β E hβ)
  have hterm (i : ι) : p i * Real.log (p i / boltz β E i) =
      p i * Real.log (p i) - p i * Real.log (boltz β E i) := by
    rcases (hp i).eq_or_lt with hz | hpos
    · simp [← hz]
    · rw [Real.log_div hpos.ne' (boltz_pos β E hβ i).ne', mul_sub]
  simp only [hterm, Finset.sum_sub_distrib] at h
  rw [entropy_eq_beta_energy_sub_logZ β E hβ, ← hU, ← cross_entropy β E p hβ hp1]
  linarith

private theorem varE_eq (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    varE β E = (∑ i, boltz β E i * E i ^ 2) - meanE β E ^ 2 := by
  calc
    _ = ∑ i, (boltz β E i * E i ^ 2 - (boltz β E i * E i) * (2 * meanE β E) +
        boltz β E i * meanE β E ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        boltz_sum_one β E hβ]
      change _ - meanE β E * _ + 1 * _ = _
      ring

private theorem weight_hasDerivAt (β e : ℝ) :
    HasDerivAt (fun x => Real.exp (-(x * e))) (Real.exp (-(β * e)) * (-e)) β := by
  simpa using (((hasDerivAt_id β).mul_const e).neg.exp)

private theorem Z_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun x => Z x E) (-(meanE β E) * Z β E) β := by
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => weight_hasDerivAt β (E i))).congr_deriv
  rw [meanE, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold boltz
  field_simp [(Z_pos β E hβ).ne']

private theorem boltz_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (i : ι) :
    HasDerivAt (fun x => boltz x E i) (boltz β E i * (meanE β E - E i)) β := by
  have hz := (Z_pos β E hβ).ne'
  apply ((weight_hasDerivAt β (E i)).fun_div (Z_hasDerivAt β E hβ) hz).congr_deriv
  unfold boltz
  field_simp
  ring

theorem meanE_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun β => meanE β E) (-(varE β E)) β := by
  apply (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (boltz_hasDerivAt β E hβ i).mul_const (E i))).congr_deriv
  calc
    _ = ∑ i, ((boltz β E i * E i) * meanE β E - boltz β E i * E i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, varE_eq β E hβ]
      change meanE β E * _ - _ = _
      ring

theorem varE_nonneg (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) : 0 ≤ varE β E :=
  Finset.sum_nonneg fun i _ => mul_nonneg (boltz_pos β E hβ i).le (sq_nonneg _)

theorem varE_eq_zero_iff (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    varE β E = 0 ↔ ∀ i j, E i = E j := by
  constructor
  · intro hz
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (boltz_pos β E hβ i).le (sq_nonneg (E i - meanE β E)))).mp hz
    have he (i : ι) : E i = meanE β E := by
      have hi := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (boltz_pos β E hβ i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact fun i j => (he i).trans (he j).symm
  · intro h
    have hm (i : ι) : meanE β E = E i := by
      calc
        _ = ∑ j, boltz β E j * E i := Finset.sum_congr rfl fun j _ => congrArg _ (h j i)
        _ = E i := by rw [← Finset.sum_mul, boltz_sum_one β E hβ, one_mul]
    unfold varE
    exact Finset.sum_eq_zero fun i _ => by simp [hm i]

theorem heatCapacity_nonneg (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) : 0 ≤ heatCapacity β E :=
  mul_nonneg (sq_nonneg β) (varE_nonneg β E hβ)

theorem heatCapacity_eq_zero_iff (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    heatCapacity β E = 0 ↔ ∀ i j, E i = E j := by
  simp [heatCapacity, hβ.ne', varE_eq_zero_iff β E hβ]

open Chemlib.Foundations.Premises in
/-- At positive temperature heat capacity vanishes exactly for a constant spectrum. -/
theorem heatCapacity_zero_at_temperature_iff (k : BoltzmannConstant) (t : PositiveTemperature)
    (E : ι → ℝ) :
    heatCapacity (k.kB * t.T)⁻¹ E = 0 ↔ ∀ i j, E i = E j :=
  heatCapacity_eq_zero_iff _ E (inv_pos.mpr (mul_pos k.kB_pos t.T_pos))

/-- The first derivative of log Z with respect to inverse temperature. -/
theorem logZ_hasDerivAt (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun β => Real.log (Z β E)) (-(meanE β E)) β := by
  apply ((Z_hasDerivAt β E hβ).log (Z_pos β E hβ).ne').congr_deriv
  exact mul_div_cancel_right₀ _ (Z_pos β E hβ).ne'

/-- The derivative of the slope of log Z is the energy variance. -/
theorem logZ_second_deriv (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    HasDerivAt (fun β => -(meanE β E)) (varE β E) β := by
  simpa only [neg_neg] using (meanE_hasDerivAt β E hβ).fun_neg

theorem freeEnergy_eq_energy_sub_entropy (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) :
    freeEnergy β E = meanE β E - entropy β E / β := by
  rw [freeEnergy, entropy_eq_beta_energy_sub_logZ β E hβ]
  field_simp
  ring

theorem heatCapacity_eq_derivT (t : ℝ) (E : ι → ℝ) (ht : 0 < t) :
    HasDerivAt (fun T => meanE (1 / T) E) (heatCapacity (1 / t) E) t := by
  have hinv : HasDerivAt (fun T : ℝ => 1 / T) (-(1 / t) ^ 2) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  apply ((meanE_hasDerivAt (1 / t) E (one_div_pos.mpr ht)).comp t hinv).congr_deriv
  unfold heatCapacity
  ring

omit [Nonempty ι] in
/-- Equal levels contribute identical terms to the partition sum. -/
@[simp, chemlib_simp]
theorem Z_const (β c : ℝ) :
    Z β (fun _ : ι => c) = Fintype.card ι * Real.exp (-(β * c)) := by
  simp [Z]

omit [Nonempty ι] in
/-- A constant energy gives the uniform distribution. -/
@[simp, chemlib_simp]
theorem boltz_const (β c : ℝ) (i : ι) :
    boltz β (fun _ => c) i = (Fintype.card ι : ℝ)⁻¹ := by
  rw [boltz, Z_const, mul_comm (Fintype.card ι : ℝ), ← div_div,
    div_self (Real.exp_pos _).ne', one_div]

/-- The mean of a constant energy is that energy. -/
@[simp, chemlib_simp]
theorem meanE_const (β c : ℝ) : meanE β (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [meanE, hn]

/-- Equal levels have no energy fluctuations. -/
@[simp, chemlib_simp]
theorem varE_const (β c : ℝ) : varE β (fun _ : ι => c) = 0 := by
  simp [varE]

/-- The degeneracy of a common energy contributes a logarithmic entropy term. -/
@[simp, chemlib_simp]
theorem freeEnergy_const (β c : ℝ) (hβ : β ≠ 0) :
    freeEnergy β (fun _ : ι => c) = c - Real.log (Fintype.card ι) / β := by
  rw [freeEnergy, Z_const, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- A constant spectrum has zero heat capacity. -/
@[simp, chemlib_simp]
theorem heatCapacity_const (β c : ℝ) : heatCapacity β (fun _ : ι => c) = 0 := by
  simp [heatCapacity]

open CanonicalSystem CanonicalSystem.CanonicalEnsemble in
/-- A finite Gibbs distribution realizes the entropy of a matching canonical carrier. -/
theorem entropy_eq_canonicalEntropy {α : Type*} [CanonicalEnsemble α] (m : α)
    (β : ℝ) (E : ι → ℝ) (hβ : 0 < β) (ht : invTemp m = β)
    (hz : partitionZ m = Z β E) (he : meanEnergy m = meanE β E) :
    entropy β E = canonicalEntropy m := by
  rw [entropy_eq_beta_energy_sub_logZ β E hβ,
    canonicalEntropy_eq_log_partition_add_meanEnergy m (ht.trans_ne hβ.ne'),
    ht, hz, he, add_comm]

end Chemlib.StatisticalMechanics.BoltzmannGibbs

namespace Chemlib.StatisticalMechanics.BoltzmannGibbs

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Helmholtz energy at thermal energy q. -/
@[chemlib_thermo_simp] theorem helmholtzQuantity
    {A : Type*} [Fintype A] (H : A → ℝ)
    (q : Quantity Energy) :
    (⟨freeEnergy q.value⁻¹ H⟩ : Quantity Energy) =
      (-Real.log (Z q.value⁻¹ H)) • q := by
  simp only [freeEnergy, div_inv_eq_mul, one_mul]
  chemlib_units

/-- Unit conversion for `helmholtzQuantity`. -/
@[chemlib_simp] theorem toUnits_helmholtzQuantity (u : UnitScale)
    {A : Type*} [Fintype A] (H : A → ℝ)
    (q : Quantity Energy) :
    toUnits u (⟨freeEnergy q.value⁻¹ H⟩ : Quantity Energy) =
      (-Real.log (Z q.value⁻¹ H)) * toUnits u q := by
  rw [helmholtzQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.BoltzmannGibbs
