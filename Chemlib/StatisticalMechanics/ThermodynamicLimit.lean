/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.TwoLevelSystem
public import Chemlib.StatisticalMechanics.EnsembleEquivalence
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Subadditive thermodynamic limits

## Physical scope

A linear stability bound rules out collapse of a subadditive extensive quantity.
Monotonicity and convexity pass to its density when they hold in finite volume.
The example uses reduced pressure (log grand partition function per site), with
chemical potential and repulsion measured in thermal units. Pair interactions are
restricted to disjoint nearest-neighbor dimers, leaving one free site at odd size.
-/

@[expose] public section

noncomputable section

namespace Chemlib.StatisticalMechanics.ThermodynamicLimit

open Filter Set Real
open scoped Topology

/-- An extensive sequence with subadditivity and a uniform stability constant. -/
structure StableSequence where
  /-- Extensive quantity at size N. -/
  F : ℕ → ℝ
  /-- Joining volumes does not increase their combined value. -/
  subadditive : Subadditive F
  /-- Stability constant per site. -/
  C : ℝ
  /-- Lower bound linear in size. -/
  stable : ∀ n : ℕ, -C * n ≤ F n

namespace StableSequence

variable (s : StableSequence)

/-- The limiting density given by the infimum of positive-size densities. -/
def density : ℝ := s.subadditive.lim

/-- Stability controls every positive-size density. -/
theorem finite_lower {n : ℕ} (hn : 0 < n) : -s.C ≤ s.F n / n :=
  (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr (s.stable n)

private theorem bounded : BddBelow (range fun n : ℕ => s.F n / n) := by
  refine ⟨min 0 (-s.C), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · simp [hn]
  exact (min_le_right _ _).trans (s.finite_lower (Nat.pos_of_ne_zero hn))

/-- Fekete's lemma yields convergence to a finite real number. -/
theorem tendsto_density : Tendsto (fun n : ℕ => s.F n / n) atTop (𝓝 s.density) :=
  s.subadditive.tendsto_lim s.bounded

/-- Stability survives the infinite-volume limit. -/
theorem density_lower : -s.C ≤ s.density :=
  ge_of_tendsto s.tendsto_density ((eventually_gt_atTop 0).mono fun _ hn => s.finite_lower hn)

/-- Each finite volume gives a rigorous upper bound. -/
theorem density_upper {n : ℕ} (hn : n ≠ 0) : s.density ≤ s.F n / n :=
  s.subadditive.lim_le_div s.bounded hn

/-- Comparison of two systems from eventual comparison of their extensive quantities. -/
theorem density_le (r : StableSequence) (h : ∀ᶠ n in atTop, s.F n ≤ r.F n) :
    s.density ≤ r.density := by
  apply le_of_tendsto_of_tendsto s.tendsto_density r.tendsto_density
  filter_upwards [h] with n hn
  exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg n)

end StableSequence

/-- Monotone finite-volume pressures yield a monotone limiting pressure. -/
theorem density_monotone (p : ℝ → StableSequence)
    (h : ∀ n, Monotone fun μ => (p μ).F n) : Monotone fun μ => (p μ).density :=
  fun _ _ hμ => StableSequence.density_le _ _ (Eventually.of_forall fun n => h n hμ)

/-- Pass the two-point convexity inequality through the pointwise thermodynamic limit. -/
theorem density_convex (p : ℝ → StableSequence) {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ n, ConvexOn ℝ s fun μ => (p μ).F n) :
    ConvexOn ℝ s fun μ => (p μ).density := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto' (p (a * x + b * y)).tendsto_density
    (((p x).tendsto_density.const_mul a).add ((p y).tendsto_density.const_mul b))
  intro n
  have hc := (h n).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc
  simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)

namespace DimerGas

/-- Empty, singly occupied (two choices), and doubly occupied dimer weights.
The bounded pair energy is zero or J. -/
def partition (J μ : ℝ) : ℝ := 1 + 2 * exp μ + exp (2 * μ - J)

/-- A nonnegative pair cost can only lower the partition function. -/
theorem partition_le {J : ℝ} (hJ : 0 ≤ J) (μ : ℝ) :
    partition J μ ≤ (1 + exp μ) ^ 2 := by
  have h := exp_le_exp.mpr (sub_le_self (2 * μ) hJ)
  rw [two_mul, exp_add] at h
  rw [partition, two_mul μ]
  nlinarith

/-- The log partition function for a finite open chain paired from the left. -/
def extensive (J μ : ℝ) (n : ℕ) : ℝ :=
  (↑(n / 2) : ℝ) * log (partition J μ) + (↑(n % 2) : ℝ) * log (1 + exp μ)

private theorem count (n : ℕ) : (↑(n % 2) : ℝ) = (n : ℝ) - 2 * ↑(n / 2) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div n 2

/-- Joining two odd chains replaces two free sites by one repulsive dimer. -/
theorem subadditive {J : ℝ} (hJ : 0 ≤ J) (μ : ℝ) : Subadditive (extensive J μ) := by
  have h := log_le_log (by unfold partition; positivity) (partition_le hJ μ)
  rw [log_pow, Nat.cast_ofNat] at h
  intro m n
  have hk : (↑(m / 2) : ℝ) + ↑(n / 2) ≤ ↑((m + n) / 2) := by
    exact_mod_cast (show m / 2 + n / 2 ≤ (m + n) / 2 from Nat.div_add_div_le_add_div)
  simp only [extensive, count, Nat.cast_add]
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]

/-- The empty configuration contributes one, so zero is a stability bound. -/
def gas (J : ℝ) (hJ : 0 ≤ J) (μ : ℝ) : StableSequence where
  F := extensive J μ
  subadditive := subadditive hJ μ
  C := 0
  stable n := by
    rw [neg_zero, zero_mul]
    have hp : 1 ≤ partition J μ := by
      unfold partition
      linarith [exp_pos μ, exp_pos (2 * μ - J)]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hp))
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (le_add_of_nonneg_right (exp_pos μ).le)))

/-- Even volumes evaluate the full limit, including odd volumes. -/
theorem pressure (J : ℝ) (hJ : 0 ≤ J) (μ : ℝ) :
    (gas J hJ μ).density = log (partition J μ) / 2 := by
  have ht : Tendsto (fun n : ℕ => n * 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ n * 2; omega) tendsto_id
  apply tendsto_nhds_unique ((gas J hJ μ).tendsto_density.comp ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ = extensive J μ (n * 2) / ↑(n * 2)
  simp [extensive]
  field_simp

/-- At zero coupling the ideal single-site result is recovered. -/
theorem independent_pressure (μ : ℝ) :
    (gas 0 le_rfl μ).density = log (1 + exp μ) := by
  have he : partition 0 μ = (1 + exp μ) ^ 2 := by
    rw [partition, sub_zero, two_mul μ, exp_add]
    ring
  rw [pressure, he, log_pow]
  norm_num

/-- The dimer pressure is increasing in reduced chemical potential. -/
theorem pressure_monotone (J : ℝ) (hJ : 0 ≤ J) :
    Monotone fun μ => (gas J hJ μ).density := by
  apply density_monotone
  intro n x y hxy
  change extensive J x n ≤ extensive J y n
  unfold extensive partition
  gcongr

/-- Convexity from the normalized Boltzmann weights of the three occupancy classes. -/
theorem pressure_convex (J : ℝ) (hJ : 0 ≤ J) :
    ConvexOn ℝ univ fun μ => (gas J hJ μ).density := by
  simp_rw [pressure]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a * x + b * y
  let c := a * log (partition J x) + b * log (partition J y)
  have bound (k d : ℝ) :
      exp (k * z - d) / exp c ≤ a * (exp (k * x - d) / partition J x) +
        b * (exp (k * y - d) / partition J y) := by
    have hc := convexOn_exp.2 (mem_univ (k * x - d - log (partition J x)))
      (mem_univ (k * y - d - log (partition J y))) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [show a * (k * x - d - log (partition J x)) +
        b * (k * y - d - log (partition J y)) = k * z - d - c by
          unfold z c
          linear_combination -d * hab,
      exp_sub, exp_sub (k * x - d), exp_sub (k * y - d),
      exp_log (by unfold partition; positivity), exp_log (by unfold partition; positivity)] at hc
    exact hc
  have norm (u : ℝ) : 1 / partition J u + 2 * (exp u / partition J u) +
      exp (2 * u - J) / partition J u = 1 := by
    have hp : 0 < partition J u := by unfold partition; positivity
    field_simp
    unfold partition
    ring
  have h₀ := bound 0 0
  have h₁ := bound 1 0
  simp only [zero_mul, one_mul, sub_zero, exp_zero] at h₀ h₁
  have h : log (partition J z) ≤ c := by
    rw [log_le_iff_le_exp (by unfold partition; positivity), ← div_le_one (exp_pos c)]
    rw [partition, add_div, add_div, mul_div_assoc]
    linarith only [h₀, h₁, bound 2 J, congrArg (a * ·) (norm x),
      congrArg (b * ·) (norm y), hab]
  unfold z c at h
  linarith

end DimerGas

end Chemlib.StatisticalMechanics.ThermodynamicLimit

namespace Chemlib.StatisticalMechanics.ThermodynamicLimit

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Grand potential per site in the dimer limit. -/
@[chemlib_thermo_simp] theorem dimerPotentialQuantity
    (q : Quantity Energy) (J : ℝ) (hJ : 0 ≤ J) (μ : ℝ) :
    (⟨-q.value * (DimerGas.gas J hJ μ).density⟩ : Quantity Energy) =
      (-Real.log (DimerGas.partition J μ) / 2) • q := by
  rw [DimerGas.pressure]
  chemlib_units

/-- Unit conversion for `dimerPotentialQuantity`. -/
@[chemlib_simp] theorem toUnits_dimerPotentialQuantity (u : UnitScale)
    (q : Quantity Energy) (J : ℝ) (hJ : 0 ≤ J) (μ : ℝ) :
    toUnits u (⟨-q.value * (DimerGas.gas J hJ μ).density⟩ : Quantity Energy) =
      (-Real.log (DimerGas.partition J μ) / 2) * toUnits u q := by
  rw [dimerPotentialQuantity, toUnits_smul]

end Chemlib.StatisticalMechanics.ThermodynamicLimit

noncomputable section

namespace Chemlib.StatisticalMechanics.ThermodynamicLimit.DimerGas

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- A dimer with pair cost J and chemical potential μ in energy units. -/
structure Dimer where
  /-- Pair energy. -/
  J : ℝ
  /-- Reservoir chemical potential. -/
  μ : ℝ
  /-- Inverse temperature. -/
  β : ℝ

/-- Effective energies E − μN for the four dimer configurations. -/
def Dimer.energy (m : Dimer) : Bool × Bool → ℝ
  | (false, false) => 0
  | (true, true) => m.J - 2 * m.μ
  | _ => -m.μ

/-- Canonical realization of the grand sum using the effective energy. -/
instance : CanonicalEnsemble Dimer :=
  FinsetEnsemble.ofSpectrum (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
    Dimer.β Dimer.energy

/-- The four-state sum reduces to the partition polynomial in reduced variables. -/
@[chemlib_simp] theorem Dimer.partitionZ (m : Dimer) :
    CanonicalEnsemble.partitionZ m = partition (m.β * m.J) (m.β * m.μ) := by
  change (∑ x : Bool × Bool, Real.exp (-m.β * m.energy x)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Dimer.energy, mul_zero, Real.exp_zero, neg_mul_neg, partition,
    show -m.β * (m.J - 2 * m.μ) = 2 * (m.β * m.μ) - m.β * m.J by ring]
  ring

/-- Independent sites have the same pressure as a single two-level partition sum. -/
@[chemlib_simp] theorem pressure_of_gap (β Δ : ℝ) :
    (gas 0 le_rfl (-(β * Δ))).density = Real.log (TwoLevelSystem.singlePartition Δ β) := by
  rw [independent_pressure, TwoLevelSystem.singlePartition_eq]

/-- Subtracting the occupation term from binary entropy gives the reduced pressure. -/
theorem pressure_from_entropy (β : ℝ) :
    (gas 0 le_rfl (-β)).density =
      Real.binEntropy (EnsembleEquivalence.meanEnergy EnsembleEquivalence.binaryEnergy β) -
        β * EnsembleEquivalence.meanEnergy EnsembleEquivalence.binaryEnergy β := by
  rw [independent_pressure, EnsembleEquivalence.binary_canonical_entropy, add_sub_cancel_right]
  simp [EnsembleEquivalence.partition, FinsetEnsemble.partition,
    EnsembleEquivalence.binaryEnergy, add_comm]

/-- Grand energy density per site in physical units. -/
def sitePotential (J μ : ℝ) (h : 0 ≤ J) (s : ThermalState) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((⟨-(gas J h μ).density⟩ : Quantity Dimensionless) *
    molarThermalEnergyQuantity s)

/-- Recover reduced pressure by scaling the grand potential with RT. -/
@[chemlib_simp] theorem sitePotential_ratio (J μ : ℝ) (h : 0 ≤ J) (s : ThermalState)
    (u : UnitScale) :
    toUnits u (sitePotential J μ h s) / toUnits u (molarThermalEnergyQuantity s) =
      -(gas J h μ).density := by
  rw [dimensionless_ratio_unit_invariant]
  exact mul_div_cancel_right₀ _ (mul_pos s.R_pos s.T_pos).ne'

end Chemlib.StatisticalMechanics.ThermodynamicLimit.DimerGas

end
