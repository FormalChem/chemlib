/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Competitive Langmuir adsorption and separation selectivity

Two species compete for one type of homogeneous site. At steady state, the adsorption and
desorption rates balance for each species. Together with site conservation, these balances give
the coverages `θᵢ = Kᵢ pᵢ / (1 + K₁ p₁ + K₂ p₂)`. At positive affinities and partial pressures
the coverages sum to less than one. Each coverage increases with its own partial pressure and
decreases with its competitor's partial pressure.

The raw coverage ratio is `θ₁ / θ₂ = (K₁ p₁) / (K₂ p₂)`. Even when `K₁ = K₂`, this ratio varies
linearly with `p₁ / p₂`, equalling the partial-pressure ratio itself. The pressure-normalised
selectivity satisfies `(θ₁ / θ₂) / (p₁ / p₂) = K₁ / K₂`. This is the ratio of the Henry
constants, since each affinity is the slope of the single-component isotherm at zero pressure.

The model treats surface coverages for an ideal gas mixture with independent adsorption on
identical sites. It excludes lateral interactions, adsorbate ordering and multisite adsorption.

## Physical scope

- **Physical idealizations**: Two species adsorb reversibly on the same homogeneous sites without
  lateral interactions.
- **Validity regime**: Positive dimensionless products `K1 * p1` and `K2 * p2` give interior
  coverages.
- **Failure modes**: Zero pressure of one species removes its coverage and may make a selectivity
  ratio undefined.
- **Regime-independent results**: For nonzero common denominator and `K2 * p2 ≠ 0`, the ratio
  of coverages is `K1 * p1 / (K2 * p2)` independently of the vacancy fraction.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir

noncomputable section

open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm (competitiveCoverage coverage)

/-- Coverage of species 1 in a binary competitive isotherm. -/
def coverage1 (K1 K2 p1 p2 : ℝ) : ℝ := K1 * p1 / (1 + K1 * p1 + K2 * p2)

/-- Coverage of species 2 in a binary competitive isotherm. -/
def coverage2 (K1 K2 p1 p2 : ℝ) : ℝ := K2 * p2 / (1 + K1 * p1 + K2 * p2)

/-- Raw coverage ratio: the ratio of the two surface coverages, which equals the ratio of the
affinity-pressure products because both coverages share the site-balance denominator. -/
def coverageRatio (K1 K2 p1 p2 : ℝ) : ℝ := (K1 * p1) / (K2 * p2)

/-- Pressure-normalised surface selectivity: the raw coverage ratio divided by the partial-pressure
ratio. -/
def normalizedSelectivity (K1 K2 p1 p2 : ℝ) : ℝ :=
  coverage1 K1 K2 p1 p2 / coverage2 K1 K2 p1 p2 / (p1 / p2)

/-- Henry constant of a single-component isotherm: the slope of the isotherm at zero pressure. -/
noncomputable def henryConstant (K : ℝ) : ℝ := deriv (fun p => coverage K p) 0

/-- Henry constant ratio of the two species. -/
noncomputable def henryRatio (K1 K2 : ℝ) : ℝ := henryConstant K1 / henryConstant K2

/-- Affinity vectors for the two-component system, indexed by `Fin 2`. -/
def affinityVector (K1 K2 : ℝ) : Fin 2 → ℝ := ![K1, K2]

/-- Partial-pressure vectors for the two-component system, indexed by `Fin 2`. -/
def pressureVector (p1 p2 : ℝ) : Fin 2 → ℝ := ![p1, p2]

theorem coverage1_eq_competitiveCoverage {K1 K2 p1 p2 : ℝ} :
    coverage1 K1 K2 p1 p2 =
      competitiveCoverage (affinityVector K1 K2) (pressureVector p1 p2) 0 := by
  simp [coverage1, competitiveCoverage, Fin.sum_univ_two, affinityVector, pressureVector,
    add_assoc]

theorem coverage2_eq_competitiveCoverage {K1 K2 p1 p2 : ℝ} :
    coverage2 K1 K2 p1 p2 =
      competitiveCoverage (affinityVector K1 K2) (pressureVector p1 p2) 1 := by
  simp [coverage2, competitiveCoverage, Fin.sum_univ_two, affinityVector, pressureVector,
    add_assoc]

/-- The species-1 coverage follows from the adsorption-desorption steady state together with
conservation of the number of sites, not from a postulated closed form. -/
theorem coverage1_eq_of_siteBalance {ka kd p theta : Fin 2 → ℝ} {thetaV : ℝ}
    (hkd : ∀ i, kd i ≠ 0) (hsite : (∑ i, theta i) + thetaV = 1)
    (hbal : ∀ i, ka i * p i * thetaV = kd i * theta i) :
    theta 0 = coverage1 (ka 0 / kd 0) (ka 1 / kd 1) (p 0) (p 1) := by
  have h := LangmuirIsotherm.competitive_coverage_eq_of_site_balance ka kd p theta thetaV
    hkd hsite hbal 0
  simpa [competitiveCoverage, Fin.sum_univ_two, coverage1, add_assoc] using h

theorem coverage2_eq_of_siteBalance {ka kd p theta : Fin 2 → ℝ} {thetaV : ℝ}
    (hkd : ∀ i, kd i ≠ 0) (hsite : (∑ i, theta i) + thetaV = 1)
    (hbal : ∀ i, ka i * p i * thetaV = kd i * theta i) :
    theta 1 = coverage2 (ka 0 / kd 0) (ka 1 / kd 1) (p 0) (p 1) := by
  have h := LangmuirIsotherm.competitive_coverage_eq_of_site_balance ka kd p theta thetaV
    hkd hsite hbal 1
  simpa [competitiveCoverage, Fin.sum_univ_two, coverage2, add_assoc] using h

theorem coverage1_pos {K1 K2 p1 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hp1 : 0 < p1)
    (hp2 : 0 < p2) :
    0 < coverage1 K1 K2 p1 p2 := by
  unfold coverage1
  positivity

theorem coverage2_pos {K1 K2 p1 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hp1 : 0 < p1)
    (hp2 : 0 < p2) :
    0 < coverage2 K1 K2 p1 p2 := by
  unfold coverage2
  positivity

theorem coverage_sum_lt_one {K1 K2 p1 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hp1 : 0 < p1)
    (hp2 : 0 < p2) :
    coverage1 K1 K2 p1 p2 + coverage2 K1 K2 p1 p2 < 1 := by
  unfold coverage1 coverage2
  rw [← add_div]
  exact (div_lt_one (by positivity)).2 (by linarith)

/-- The ratio of the two coverages is the raw coverage ratio; the common site-balance denominator
is positive on the physical domain, so no degenerate division occurs. -/
theorem coverage1_div_coverage2_eq_coverageRatio {K1 K2 p1 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    coverage1 K1 K2 p1 p2 / coverage2 K1 K2 p1 p2 = coverageRatio K1 K2 p1 p2 := by
  unfold coverage1 coverage2 coverageRatio
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- The Henry constant of a single-component isotherm is the slope of that isotherm at zero
pressure, which is the affinity itself. -/
theorem henryConstant_eq {K : ℝ} : henryConstant K = K := by
  have h : HasDerivAt (fun p : ℝ => K * p) K 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul K
  have hd := h.div (h.const_add 1) (by simp)
  simpa [henryConstant, coverage, Pi.div_def] using hd.deriv

/-- The pressure-normalised selectivity is the ratio of the Henry constants: the common denominator
and the partial-pressure ratio cancel, so no operating pressure enters. -/
theorem normalizedSelectivity_eq_henryRatio {K1 K2 p1 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    normalizedSelectivity K1 K2 p1 p2 = henryRatio K1 K2 := by
  rw [normalizedSelectivity, coverage1_div_coverage2_eq_coverageRatio hK1 hK2 hp1 hp2,
    henryRatio, henryConstant_eq, henryConstant_eq, coverageRatio]
  field_simp

theorem coverage1_strictMono_pressure {K1 K2 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hp2 : 0 < p2) :
    StrictMonoOn (coverage1 K1 K2 · p2) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  unfold coverage1
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_lt_mul_of_pos_left hxy (show 0 < K1 * (1 + K2 * p2) by positivity)
  linarith only [h]

theorem coverage1_strictAnti_competitor {K1 K2 p1 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hp1 : 0 < p1) :
    StrictAntiOn (fun p2 => coverage1 K1 K2 p1 p2) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y _ hxy
  unfold coverage1
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left hxy hK2) _)

theorem coverage2_strictMono_pressure {K1 K2 p1 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hp1 : 0 < p1) :
    StrictMonoOn (coverage2 K1 K2 p1 ·) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  unfold coverage2
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_lt_mul_of_pos_left hxy (show 0 < K2 * (1 + K1 * p1) by positivity)
  linarith only [h]

theorem coverage2_strictAnti_competitor {K1 K2 p2 : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hp2 : 0 < p2) :
    StrictAntiOn (fun p1 => coverage2 K1 K2 p1 p2) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y _ hxy
  unfold coverage2
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_left (add_lt_add_right (mul_lt_mul_of_pos_left hxy hK1) _) _)

theorem coverage1_eq_langmuir_of_zero_competitor {K1 K2 p1 : ℝ} :
    coverage1 K1 K2 p1 0 = coverage K1 p1 := by
  simp [coverage1, coverage]

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Amount of the first species adsorbed on competing sites. -/
def firstLoading (N : Quantity (base .amount))
    (K L : Quantity InversePressure) (p q : Quantity Pressure) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq)
    ((⟨coverage1 K.value L.value p.value q.value⟩ : Quantity Dimensionless) * N)

/-- SI formula for amount of the first species adsorbed on competing sites. -/
@[chemlib_simp] theorem firstLoading_value (N : Quantity (base .amount))
    (K L : Quantity InversePressure) (p q : Quantity Pressure) :
    (firstLoading N K L p q).value =
      coverage1 K.value L.value p.value q.value * N.value := by
  unfold firstLoading
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_firstLoading (u : UnitScale)
    (N : Quantity (base .amount))
    (K L : Quantity InversePressure) (p q : Quantity Pressure) :
    toUnits u (firstLoading N K L p q) =
      coverage1 (toUnits u K) (toUnits u L) (toUnits u p) (toUnits u q) * toUnits u N := by
  unfold firstLoading
  simp only [coverage1, LangmuirIsotherm.siteActivity_in_units, LangmuirIsotherm.siteActivity_value]
  chemlib_units

/-- Nonzero gas supplies and capacity give a positive loading. -/
theorem firstLoading_pos (N : Quantity (base .amount)) (K L : Quantity InversePressure)
    (p q : Quantity Pressure) (hN : 0 < N.value) (hK : 0 < K.value) (hL : 0 < L.value)
    (hp : 0 < p.value) (hq : 0 < q.value) : 0 < (firstLoading N K L p q).value := by
  rw [firstLoading_value]
  exact mul_pos (coverage1_pos hK hL hp hq) (by chemlib_pos)

open IsothermClass

/-- Without the competitor, a site with linear odds realizes the same loading. -/
theorem firstLoading_single {α : Type*} [AdsorptionIsotherm α] (m : α)
    (N : Quantity (base .amount)) (K L : Quantity InversePressure) (p : Quantity Pressure)
    (hp : 0 ≤ p.value) (hs : AdsorptionIsotherm.coverage m p.value < 1)
    (ho : occupancyOdds m p.value = K.value * p.value) :
    (firstLoading N K L p 0).value = AdsorptionIsotherm.coverage m p.value * N.value := by
  rw [firstLoading_value, Quantity.zero_value, coverage1_eq_langmuir_of_zero_competitor,
    LangmuirIsotherm.coverage_eq_of_linear_odds m hp hs ho]

end

end Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir
