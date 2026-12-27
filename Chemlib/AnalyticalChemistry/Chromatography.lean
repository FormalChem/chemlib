/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! # Plate height and resolution in chromatography

## ModelAssumptions

- **Dimensions and positivity**: Column length `L > 0` and eddy term `A ≥ 0` are in metres.
  Longitudinal diffusion `B > 0` is in m²/s, mass-transfer resistance `C > 0` in seconds,
  and velocity `u > 0` in m/s. Selectivity `α > 1` and retention `k > 0` are dimensionless.
- **Model choices**: The van Deemter law `H(u) = A + B / u + C * u` uses fixed coefficients.
  The Purnell equation uses efficiency `N = L / H` for closely eluting Gaussian peaks.
- **Validity window**: With linear isotherms, diffusion controls the decreasing branch below
  `uOpt = √(B / C)` and mass transfer controls the increasing branch above it. No numerical
  cutoff for overloading or flow regime is assumed.
- **Failure modes**: At `C = 0` no positive velocity minimizes height. At `B = 0` strict
  convexity fails. Resolution need not increase with plate count outside `α > 1` and `k > 0`.
- **Regime-independent results**: Both derivatives hold for all real coefficients at `u > 0`.
  Positive `B` suffices for strict convexity. At fixed `N > 0`, resolution increases with
  selectivity for `k > 0` and with retention for `α > 1`.
-/
@[expose] public section
namespace Chemlib.AnalyticalChemistry.Chromatography

noncomputable section

open Set

/-- Van Deemter plate height at linear velocity `u`. -/
def vanDeemter (A B C u : ℝ) : ℝ := A + B / u + C * u

/-- Velocity balancing longitudinal diffusion and mass transfer. -/
def uOpt (B C : ℝ) : ℝ := Real.sqrt (B / C)

/-- Plate height at the positive optimum for positive `B` and `C`. -/
def hMin (A B C : ℝ) : ℝ := A + 2 * Real.sqrt (B * C)

/-- Column length divided by plate height. -/
def plateNumber (L H : ℝ) : ℝ := L / H

/-- Purnell resolution from plate count, selectivity and retention factor. -/
def purnellResolution (N α k : ℝ) : ℝ := (Real.sqrt N / 4) * ((α - 1) / α) * (k / (1 + k))

/-- Purnell resolution with the velocity-dependent Van Deemter plate height. -/
def resolutionOfVelocity (L A B C α k u : ℝ) : ℝ :=
  purnellResolution (plateNumber L (vanDeemter A B C u)) α k

variable {L A B C α k u : ℝ}

private theorem uOpt_pos (hB : 0 < B) (hC : 0 < C) : 0 < uOpt B C :=
  Real.sqrt_pos.2 (div_pos hB hC)

private theorem uOpt_sq_mul (hB : 0 < B) (hC : 0 < C) : (uOpt B C) ^ 2 * C = B := by
  rw [uOpt, Real.sq_sqrt (div_pos hB hC).le, div_mul_cancel₀ _ hC.ne']

/-- The excess plate height is a square measuring the imbalance of the two rate terms. -/
theorem vanDeemter_sub_hMin (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    vanDeemter A B C u - hMin A B C =
      (Real.sqrt (B / u) - Real.sqrt (C * u)) ^ 2 := by
  have hcross : Real.sqrt (B / u) * Real.sqrt (C * u) = Real.sqrt (B * C) := by
    rw [← Real.sqrt_mul (div_pos hB hu).le]
    congr 1
    field_simp
  unfold vanDeemter hMin
  nlinarith only [Real.sq_sqrt (div_pos hB hu).le, Real.sq_sqrt (mul_pos hC hu).le, hcross]

/-- Every positive flow velocity gives at least the minimum plate height. -/
theorem hMin_le_vanDeemter (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    hMin A B C ≤ vanDeemter A B C u := by
  apply sub_nonneg.mp
  rw [vanDeemter_sub_hMin hB hC hu]
  exact sq_nonneg _

/-- The Van Deemter curve stays above the optimal plate height. -/
alias vanDeemter_ge_hMin := hMin_le_vanDeemter

/-- Only the optimal velocity attains the minimum height. -/
theorem vanDeemter_eq_hMin_iff (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    vanDeemter A B C u = hMin A B C ↔ u = uOpt B C := by
  rw [← sub_eq_zero, vanDeemter_sub_hMin hB hC hu, sq_eq_zero_iff, sub_eq_zero,
    Real.sqrt_inj (div_pos hB hu).le (mul_pos hC hu).le, div_eq_iff hu.ne']
  unfold uOpt
  rw [eq_comm (b := Real.sqrt _), Real.sqrt_eq_iff_eq_sq (div_pos hB hC).le hu.le,
    div_eq_iff hC.ne']
  ring_nf

/-- The minimum height is positive for a physical column. -/
theorem hMin_pos (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) : 0 < hMin A B C :=
  add_pos_of_nonneg_of_pos hA (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hB hC)))

/-- A column with positive rate coefficients has positive plate height. -/
theorem vanDeemter_pos (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) :
    0 < vanDeemter A B C u :=
  (hMin_pos hA hB hC).trans_le (hMin_le_vanDeemter hB hC hu)

/-- The plate-height slope balances mass transfer against longitudinal diffusion. -/
theorem hasDerivAt_vanDeemter (A B C : ℝ) (hu : 0 < u) :
    HasDerivAt (vanDeemter A B C) (-B / u ^ 2 + C) u := by
  have hquot := (hasDerivAt_const u B).div (hasDerivAt_id u) hu.ne'
  change HasDerivAt (fun x => A + B / x + C * x) _ u
  simpa [Pi.add_def, id] using (hquot.const_add A).add ((hasDerivAt_id u).const_mul C)

/-- The plate-height slope vanishes at the optimum. -/
theorem deriv_vanDeemter_uOpt (A : ℝ) (hB : 0 < B) (hC : 0 < C) :
    deriv (vanDeemter A B C) (uOpt B C) = 0 := by
  rw [(hasDerivAt_vanDeemter A B C (uOpt_pos hB hC)).deriv, neg_div, add_comm, ← sub_eq_add_neg,
    sub_eq_zero, eq_comm (a := C), div_eq_iff (pow_ne_zero 2 (uOpt_pos hB hC).ne')]
  simpa [mul_comm] using (uOpt_sq_mul hB hC).symm

/-- Differentiate the plate-height slope on the positive velocity axis. -/
theorem hasDerivAt_vanDeemter_deriv (A B C : ℝ) (hu : 0 < u) :
    HasDerivAt (deriv (vanDeemter A B C)) (2 * B / u ^ 3) u := by
  have hpow := (hasDerivAt_id u).pow 2
  have hquot := ((hasDerivAt_const u (-B)).div hpow (pow_ne_zero 2 hu.ne')).add_const C
  have h : HasDerivAt (fun x : ℝ => -B / x ^ 2 + C) (2 * B / u ^ 3) u := by
    convert hquot using 1 <;> simp [id]
    field_simp
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with x hx
  exact (hasDerivAt_vanDeemter A B C hx).deriv

/-- Longitudinal diffusion gives strictly positive curvature. -/
theorem deriv2_vanDeemter_pos (A C : ℝ) (hB : 0 < B) (hu : 0 < u) :
    0 < deriv (deriv (vanDeemter A B C)) u := by
  rw [(hasDerivAt_vanDeemter_deriv A B C hu).deriv]
  positivity

/-- The plate-height curve is strictly convex for positive velocities. -/
theorem strictConvexOn_vanDeemter (A C : ℝ) (hB : 0 < B) :
    StrictConvexOn ℝ (Ioi 0) (vanDeemter A B C) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
  · exact fun x hx => (hasDerivAt_vanDeemter A B C hx).continuousAt.continuousWithinAt
  · exact fun x hx => deriv2_vanDeemter_pos A C hB (interior_subset hx)

/-- Increasing flow lowers plate height up to the optimum. -/
theorem strictAntiOn_vanDeemter_left (A : ℝ) (hB : 0 < B) (hC : 0 < C) :
    StrictAntiOn (vanDeemter A B C) (Ioc 0 (uOpt B C)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun x hx => (hasDerivAt_vanDeemter A B C hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_vanDeemter A B C hx.1).deriv, neg_div, add_comm, ← sub_eq_add_neg, sub_neg,
      lt_div_iff₀ (sq_pos_of_pos hx.1), ← uOpt_sq_mul hB hC, mul_comm C]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx.2 hx.1.le (by decide)) hC

/-- Increasing flow raises plate height beyond the optimum. -/
theorem strictMonoOn_vanDeemter_right (A : ℝ) (hB : 0 < B) (hC : 0 < C) :
    StrictMonoOn (vanDeemter A B C) (Ici (uOpt B C)) := by
  have hopt := uOpt_pos hB hC
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (hasDerivAt_vanDeemter A B C
        (hopt.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_vanDeemter A B C (hopt.trans hx)).deriv,
        neg_div, add_comm, ← sub_eq_add_neg, sub_pos,
      div_lt_iff₀ (sq_pos_of_pos (hopt.trans hx)), ← uOpt_sq_mul hB hC, mul_comm C]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx hopt.le (by decide)) hC

/-- More theoretical plates improve resolution at fixed selectivity and retention. -/
theorem purnellResolution_strictMono_N (hα : 1 < α) (hk : 0 < k) :
    StrictMonoOn (fun N => purnellResolution N α k) (Ici 0) := by
  intro x hx y _ hxy
  have ha := div_pos (sub_pos.mpr hα) (zero_lt_one.trans hα)
  have hr := div_pos hk (by linarith : 0 < 1 + k)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hx hxy) (by norm_num)) ha) hr

/-- Increasing selectivity improves resolution at fixed efficiency and retention. -/
theorem purnellResolution_strictMono_alpha {N : ℝ} (hN : 0 < N) (hk : 0 < k) :
    StrictMonoOn (fun α => purnellResolution N α k) (Ioi 1) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_right _ (div_pos hk (by linarith : 0 < 1 + k))
  apply mul_lt_mul_of_pos_left _ (div_pos (Real.sqrt_pos.2 hN) (by norm_num))
  apply (div_lt_div_iff₀ (zero_lt_one.trans hx) (zero_lt_one.trans hy)).2
  linarith

/-- Increasing retention improves resolution for a selective column. -/
theorem purnellResolution_strictMono_k {N : ℝ} (hN : 0 < N) (hα : 1 < α) :
    StrictMonoOn (fun k => purnellResolution N α k) (Ioi 0) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_left _ (mul_pos (div_pos (Real.sqrt_pos.2 hN) (by norm_num))
    (div_pos (sub_pos.mpr hα) (zero_lt_one.trans hα)))
  apply (div_lt_div_iff₀ (add_pos zero_lt_one hx) (add_pos zero_lt_one hy)).2
  linarith

private theorem resolutionOfVelocity_strict_of_ne
    (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hα : 1 < α) (hk : 0 < k)
    (hu : 0 < u) (hne : u ≠ uOpt B C) :
    resolutionOfVelocity L A B C α k u < resolutionOfVelocity L A B C α k (uOpt B C) := by
  have hopt := uOpt_pos hB hC
  have hheight {v : ℝ} (hv : 0 < v) := vanDeemter_pos hA hB hC hv
  have heq {v : ℝ} (hv : 0 < v) := vanDeemter_eq_hMin_iff (A := A) hB hC hv
  have hlt : vanDeemter A B C (uOpt B C) < vanDeemter A B C u := by
    rw [(heq hopt).2 rfl]
    exact lt_of_le_of_ne (hMin_le_vanDeemter hB hC hu)
      (fun e => hne ((heq hu).1 e.symm))
  apply purnellResolution_strictMono_N hα hk
    (div_pos hL (hheight hu)).le (div_pos hL (hheight hopt)).le
  exact (div_lt_div_iff_of_pos_left hL (hheight hu) (hheight hopt)).2 hlt

/-- The minimum-height velocity maximizes resolution. -/
theorem resolutionOfVelocity_le_opt
    (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hα : 1 < α) (hk : 0 < k)
    (hu : 0 < u) :
    resolutionOfVelocity L A B C α k u ≤ resolutionOfVelocity L A B C α k (uOpt B C) := by
  rcases eq_or_ne u (uOpt B C) with rfl | hne
  · exact le_rfl
  · exact (resolutionOfVelocity_strict_of_ne hL hA hB hC hα hk hu hne).le

/-- The resolution maximum uniquely determines the flow velocity. -/
theorem resolutionOfVelocity_eq_opt_iff
    (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hα : 1 < α) (hk : 0 < k)
    (hu : 0 < u) :
    resolutionOfVelocity L A B C α k u = resolutionOfVelocity L A B C α k (uOpt B C) ↔
      u = uOpt B C := by
  constructor
  · intro heq
    by_contra hne
    exact (resolutionOfVelocity_strict_of_ne hL hA hB hC hα hk hu hne).ne heq
  · rintro rfl
    rfl

open Chemlib.Foundations.Premises Chemlib.SurfaceAndCatalysis.IsothermClass

/-- Linear partition at fixed temperature as the stationary-to-mobile volume ratio varies. -/
structure RetentionIsotherm extends PositiveTemperature where
  /-- Stationary-to-mobile concentration ratio. -/
  partition : ℝ
  /-- The partition coefficient is positive. -/
  partition_pos : 0 < partition

/-- Equal concentrations in both phases give a unit partition coefficient. -/
theorem retentionIsotherm_nonempty : Nonempty RetentionIsotherm := ⟨⟨⟨1, one_pos⟩, 1, one_pos⟩⟩

/-- Linear partition gives a Langmuir isotherm in the phase volume ratio. -/
instance : AdsorptionIsotherm RetentionIsotherm :=
  AdsorptionIsotherm.comap fun m => LangmuirSite.mk m.partition m.partition_pos

/-- Stationary-to-mobile amount odds are the retention factor. -/
theorem RetentionIsotherm.odds_eq (m : RetentionIsotherm) {ratio : ℝ} (h : 0 ≤ ratio) :
    occupancyOdds m ratio = m.partition * ratio :=
  LangmuirSite.occupancyOdds_eq ⟨_, m.partition_pos⟩ h

/-- The retention term in the Purnell equation is the stationary-phase fraction. -/
theorem RetentionIsotherm.resolution_eq (m : RetentionIsotherm) (N selectivity ratio : ℝ) :
    purnellResolution N selectivity (m.partition * ratio) =
      Real.sqrt N / 4 * ((selectivity - 1) / selectivity) *
        AdsorptionIsotherm.coverage m ratio := rfl

/-- Independent spatial variance contributions accumulate over the column.
Diffusion scales with transit time and mass transfer with velocity times length. -/
theorem plateHeight_of_variances {σ σA σB σC : ℝ} (hL : 0 < L)
    (hsum : σ ^ 2 = σA ^ 2 + σB ^ 2 + σC ^ 2)
    (ha : σA ^ 2 = A * L) (hb : σB ^ 2 = B * (L / u)) (hc : σC ^ 2 = C * u * L) :
    σ ^ 2 / L = vanDeemter A B C u := by
  rw [hsum, ha, hb, hc, div_eq_iff hL.ne', vanDeemter]
  ring

/-- The squared column length in band standard deviations counts theoretical plates. -/
theorem plateNumber_of_variances {σ σA σB σC : ℝ} (hL : 0 < L)
    (hsum : σ ^ 2 = σA ^ 2 + σB ^ 2 + σC ^ 2)
    (ha : σA ^ 2 = A * L) (hb : σB ^ 2 = B * (L / u)) (hc : σC ^ 2 = C * u * L) :
    plateNumber L (vanDeemter A B C u) = (L / σ) ^ 2 := by
  rw [← plateHeight_of_variances hL hsum ha hb hc, plateNumber, div_div_eq_mul_div,
    div_pow, sq L]

/-- Purnell resolution using the later peak's Gaussian base width as the common width.
The retention factors are measured relative to the same mobile-phase transit time. -/
theorem purnell_of_gaussian_width {t₀ t₁ t₂ σ w N k₁ : ℝ}
    (ht : 0 < t₀) (hs : 0 < σ) (hk : 0 < k) (hα : 1 < α)
    (h₁ : t₁ = t₀ * (1 + k₁)) (h₂ : t₂ = t₀ * (1 + k))
    (hsel : k = α * k₁) (hw : w = 4 * σ) (hN : N = (t₂ / σ) ^ 2) :
    (t₂ - t₁) / w = purnellResolution N α k := by
  have ha : 0 < α := lt_trans zero_lt_one hα
  have hp : 0 < 1 + k := by positivity
  have ht₂ : 0 < t₂ := h₂.symm ▸ mul_pos ht hp
  have hret : k₁ = k / α := (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans hsel.symm)
  rw [purnellResolution, hN, Real.sqrt_sq (div_pos ht₂ hs).le, hw, h₂, h₁, hret]
  field_simp
  ring

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Plate count from bed length and plate height. -/
noncomputable def columnPlateCount
    (bed : Quantity (base .length)) (height : Quantity (base .length)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (bed / height)

/-- SI reading of plate count from bed length and plate height. -/
@[chemlib_simp] theorem columnPlateCount_value
    (bed : Quantity (base .length)) (height : Quantity (base .length)) :
    (columnPlateCount bed height).value =
      bed.value / height.value := by
  unfold columnPlateCount
  chemlib_units

/-- Coherent unit conversion for plate count from bed length and plate height. -/
@[chemlib_simp] theorem columnPlateCount_toUnits (u : UnitScale)
    (bed : Quantity (base .length)) (height : Quantity (base .length)) :
    toUnits u (columnPlateCount bed height) =
      toUnits u bed / toUnits u height := by
  simp only [columnPlateCount, toUnits_cast, toUnits_div]

/-- The measured plate number is independent of the length unit. -/
theorem plateNumber_in_units (u : UnitScale) (bed height : Quantity (base .length)) :
    plateNumber (toUnits u bed) (toUnits u height) = (columnPlateCount bed height).value := by
  unfold plateNumber
  chemlib_simp_all

/-- Retention time at a constant band velocity. -/
noncomputable def bandRetentionTime
    (bed : Quantity (base .length)) (speed : Quantity Velocity) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (bed / speed)

/-- SI reading of retention time at a constant band velocity. -/
@[chemlib_simp] theorem bandRetentionTime_value
    (bed : Quantity (base .length)) (speed : Quantity Velocity) :
    (bandRetentionTime bed speed).value =
      bed.value / speed.value := by
  unfold bandRetentionTime
  chemlib_units

/-- Coherent unit conversion for retention time at a constant band velocity. -/
@[chemlib_simp] theorem bandRetentionTime_toUnits (u : UnitScale)
    (bed : Quantity (base .length)) (speed : Quantity Velocity) :
    toUnits u (bandRetentionTime bed speed) =
      toUnits u bed / toUnits u speed := by
  simp only [bandRetentionTime, toUnits_cast, toUnits_div]

end Chemlib.AnalyticalChemistry.Chromatography
