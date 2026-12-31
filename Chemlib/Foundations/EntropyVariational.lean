/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.JensenConvexity
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Entropy variational principles

Finite probability vectors provide the Gibbs relative-entropy identity and the equilibrium
free-energy lower bound. The Boltzmann distribution is normalized on every finite nonempty state
space, and the exponential convexity estimate supplies the perturbative bound.

## Physical Scope

- **Physical idealizations**: The state space is finite and probabilities are dimensionless.
- **Validity regime**: Positive inverse temperature and strictly positive reference weights.
- **Failure modes**: Zero inverse temperature or a non-normalized vector removes the free-energy
  interpretation.
- **Regime-independent results**: The relative-entropy inequality is finite-dimensional.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Foundations.EntropyVariational

open Set
open scoped BigOperators
open Chemlib.Foundations.JensenConvexity

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A finite nonnegative vector with unit total mass. -/
def IsProbDist (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Relative entropy of two finite probability vectors. -/
def klDivergence (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- Shannon entropy of a finite probability vector. -/
def shannonEntropy (p : ι → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

/-- The finite canonical partition sum. -/
def partitionFn (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, Real.exp (-β * E i)

/-- The normalized Boltzmann weight. -/
def boltzmannDist (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-β * E i) / partitionFn β E

/-- Equilibrium free energy from the partition sum. -/
def equilibriumFreeEnergy (β : ℝ) (E : ι → ℝ) : ℝ :=
  -(1 / β) * Real.log (partitionFn β E)

/-- Gibbs free energy of a trial distribution. -/
def gibbsFreeEnergy (β : ℝ) (E p : ι → ℝ) : ℝ :=
  (∑ i, p i * E i) - (1 / β) * shannonEntropy p

private theorem partitionFn_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    0 < partitionFn β E := by
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

private theorem kl_gap_pointwise {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - p + q ∧
      (p * Real.log (p / q) - p + q = 0 ↔ p = q) := by
  rcases hp.eq_or_lt with heq | hp
  · subst p
    simp [hq.le, hq.ne', hq.ne]
  · have hr : 0 < q / p := div_pos hq hp
    have hgap : p * Real.log (p / q) - p + q =
        p * ((q / p - 1) - Real.log (q / p)) := by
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

theorem boltzmannDist_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) :
    0 < boltzmannDist β E i := by
  exact div_pos (Real.exp_pos _) (partitionFn_pos β E)

theorem boltzmannDist_isProbDist [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    IsProbDist (boltzmannDist β E) := by
  refine ⟨fun i => (boltzmannDist_pos β E i).le, ?_⟩
  simp only [boltzmannDist, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [show (∑ i, Real.exp (-β * E i)) = partitionFn β E from rfl]
  exact mul_inv_cancel₀ (partitionFn_pos β E).ne'

theorem klDivergence_nonneg {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqpos : ∀ i, 0 < q i) : 0 ≤ klDivergence p q := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => (kl_gap_pointwise (hp.1 i) (hqpos i)).1)
  simpa [klDivergence, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2] using h

theorem klDivergence_eq_zero_iff {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqpos : ∀ i, 0 < q i) : klDivergence p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsum : ∑ i, (p i * Real.log (p i / q i) - p i + q i) = 0 := by
      calc
        _ = klDivergence p q - ∑ i, p i + ∑ i, q i := by
          simp [klDivergence, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 0 := by rw [h, hp.2, hq.2]; ring
    have heq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => (kl_gap_pointwise (hp.1 i) (hqpos i)).1)).mp hsum
    exact funext fun i => (kl_gap_pointwise (hp.1 i) (hqpos i)).2.mp
      (heq i (Finset.mem_univ i))
  · rintro rfl
    simp [klDivergence, (hqpos _).ne']

private theorem cross_entropy [Nonempty ι] (β : ℝ) (E p : ι → ℝ)
    (hp : IsProbDist p) :
    -∑ i, p i * Real.log (boltzmannDist β E i) =
      β * (∑ i, p i * E i) + Real.log (partitionFn β E) := by
  calc
    _ = ∑ i, (β * (p i * E i) + p i * Real.log (partitionFn β E)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [boltzmannDist, Real.log_div (Real.exp_pos _).ne'
        (partitionFn_pos β E).ne', Real.log_exp]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]

theorem gibbsFreeEnergy_eq_equilibrium_add_kl [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (E p : ι → ℝ) (hp : IsProbDist p) :
    gibbsFreeEnergy β E p = equilibriumFreeEnergy β E +
      (1 / β) * klDivergence p (boltzmannDist β E) := by
  have hq := boltzmannDist_isProbDist β E
  have hqpos : ∀ i, 0 < boltzmannDist β E i := boltzmannDist_pos β E
  have hcross := cross_entropy β E p hp
  have hsplit : klDivergence p (boltzmannDist β E) =
      ∑ i, p i * Real.log (p i) -
        ∑ i, p i * Real.log (boltzmannDist β E i) := by
    unfold klDivergence
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rcases hp.1 i |>.eq_or_lt with hz | hz
    · rw [hz.symm]
      simp
    · rw [Real.log_div hz.ne' (hqpos i).ne', mul_sub]
  unfold gibbsFreeEnergy equilibriumFreeEnergy shannonEntropy
  rw [hsplit]
  have hcross' : ∑ i, p i * Real.log (boltzmannDist β E i) =
      -(β * (∑ i, p i * E i) + Real.log (partitionFn β E)) := by
    linarith [hcross]
  rw [hcross']
  field_simp [hβ.ne']
  ring

theorem gibbsFreeEnergy_ge_equilibrium [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (E p : ι → ℝ) (hp : IsProbDist p) :
    equilibriumFreeEnergy β E ≤ gibbsFreeEnergy β E p := by
  rw [gibbsFreeEnergy_eq_equilibrium_add_kl hβ E p hp]
  exact le_add_of_nonneg_right
    (mul_nonneg (one_div_pos.mpr hβ).le (klDivergence_nonneg hp
      (boltzmannDist_isProbDist β E) (boltzmannDist_pos β E)))

theorem gibbsFreeEnergy_eq_equilibrium_iff [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (E p : ι → ℝ) (hp : IsProbDist p) :
    gibbsFreeEnergy β E p = equilibriumFreeEnergy β E ↔
      p = boltzmannDist β E := by
  rw [gibbsFreeEnergy_eq_equilibrium_add_kl hβ E p hp]
  have hkl := klDivergence_eq_zero_iff hp (boltzmannDist_isProbDist β E)
    (boltzmannDist_pos β E)
  constructor
  · intro h
    apply hkl.mp
    nlinarith [h, one_div_pos.mpr hβ]
  · intro h
    subst p
    have hz : klDivergence (boltzmannDist β E) (boltzmannDist β E) = 0 :=
      hkl.mpr rfl
    rw [hz, mul_zero, add_zero]

theorem jensen_free_energy_bound {p x : ι → ℝ} (hp : IsProbDist p) :
    Real.exp (∑ i, p i * x i) ≤ ∑ i, p i * Real.exp (x i) := by
  simpa [smul_eq_mul] using
    JensenConvexity.jensen (E := ℝ) convexOn_exp p x hp.1 hp.2 (fun _ => mem_univ _)

theorem bogoliubov_upper_bound [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (E₀ V : ι → ℝ) :
    equilibriumFreeEnergy β (fun i => E₀ i + V i) ≤
      equilibriumFreeEnergy β E₀ + ∑ i, boltzmannDist β E₀ i * V i := by
  let q := boltzmannDist β E₀
  have hq : IsProbDist q := boltzmannDist_isProbDist β E₀
  have hfree := gibbsFreeEnergy_ge_equilibrium hβ (fun i => E₀ i + V i) q hq
  have hbase := gibbsFreeEnergy_eq_equilibrium_add_kl hβ E₀ q hq
  have hzero : klDivergence q (boltzmannDist β E₀) = 0 :=
    klDivergence_eq_zero_iff hq (boltzmannDist_isProbDist β E₀)
      (boltzmannDist_pos β E₀) |>.mpr rfl
  rw [hzero, mul_zero, add_zero] at hbase
  have hshift : gibbsFreeEnergy β (fun i => E₀ i + V i)
      (boltzmannDist β E₀) =
      gibbsFreeEnergy β E₀ (boltzmannDist β E₀) +
        ∑ i, boltzmannDist β E₀ i * V i := by
    unfold gibbsFreeEnergy
    simp only [Pi.add_apply]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    ring
  calc
    equilibriumFreeEnergy β (fun i => E₀ i + V i) ≤
        gibbsFreeEnergy β (fun i => E₀ i + V i) (boltzmannDist β E₀) := hfree
    _ = gibbsFreeEnergy β E₀ (boltzmannDist β E₀) +
        ∑ i, boltzmannDist β E₀ i * V i := hshift
    _ = equilibriumFreeEnergy β E₀ +
        ∑ i, boltzmannDist β E₀ i * V i := by rw [hbase]

end

end Chemlib.Foundations.EntropyVariational
