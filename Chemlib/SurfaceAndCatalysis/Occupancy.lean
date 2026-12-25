/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Chemlib.SurfaceAndCatalysis.Simplex
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir
/-!
# Equilibrium occupancy of a shared population of sites

Each species balances adsorption onto vacant sites against desorption from its own sites.
Summing these balances after division by the desorption coefficients determines the vacancy
and hence every coverage. The resulting fractions also satisfy the original balances.

## ModelAssumptions

- **Premise structure**: `IsSiteEquilibrium ka kd p θ` has five fields, `ka_pos`, `kd_pos`,
  `p_pos`, `simplex` and `balance`. The vacancy is determined by the occupied fractions.
- **Physical idealizations**: A finite set of species competes for identical independent sites.
  Each molecule occupies one site and adsorption is proportional to its partial pressure.
- **Validity regime**: Positive adsorption and desorption coefficients and `p i > 0` for every
  species give an interior solution. `ReducedOpenSimplex θ` requires strictly positive fractions
  for all species and for vacant sites.
- **Failure modes**: At `p i = 0` and positive desorption rate, balance forces `θ i = 0`.
  This boundary solution and states with no vacancies lie outside the open simplex.
- **Regime-independent results**: The one- and two-species formulas agree algebraically with
  the Langmuir and competitive Langmuir isotherms without positivity assumptions.
-/
@[expose] public section
namespace Chemlib.SurfaceAndCatalysis.Occupancy

noncomputable section

/-- Ratio of the adsorption and desorption coefficients of species `i`. -/
def siteEquilibriumK {ι : Type*} (ka kd : ι → ℝ) (i : ι) : ℝ := ka i / kd i

variable {ι : Type*} [Fintype ι]

/-- Total weight of the vacant state and all occupied states. -/
def competitiveDenom (K p : ι → ℝ) : ℝ := 1 + ∑ i, K i * p i

/-- Fraction of all sites occupied by species `i`. -/
def competitiveCoverage (K p : ι → ℝ) (i : ι) : ℝ := K i * p i / competitiveDenom K p

/-- Interior equilibrium with adsorption and desorption balanced for each species. -/
structure IsSiteEquilibrium (ka kd p θ : ι → ℝ) : Prop where
  ka_pos : ∀ i, 0 < ka i
  kd_pos : ∀ i, 0 < kd i
  p_pos : ∀ i, 0 < p i
  simplex : ReducedOpenSimplex θ
  balance : ∀ i, ka i * p i * vacancy θ = kd i * θ i

variable {K ka kd p θ : ι → ℝ}

theorem competitiveDenom_pos (hK : ∀ i, 0 < K i) (hp : ∀ i, 0 < p i) :
    0 < competitiveDenom K p :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (mul_pos (hK i) (hp i)).le)

theorem competitiveCoverage_pos (hK : ∀ i, 0 < K i) (hp : ∀ i, 0 < p i) (i : ι) :
    0 < competitiveCoverage K p i :=
  div_pos (mul_pos (hK i) (hp i)) (competitiveDenom_pos hK hp)

theorem vacancy_competitiveCoverage (hK : ∀ i, 0 < K i) (hp : ∀ i, 0 < p i) :
    vacancy (competitiveCoverage K p) = (competitiveDenom K p)⁻¹ := by
  unfold vacancy competitiveCoverage
  rw [← Finset.sum_div, one_sub_div (competitiveDenom_pos hK hp).ne',
    competitiveDenom, add_sub_cancel_right, one_div]

private theorem balance_iff (hkd : ∀ i, 0 < kd i) (i : ι) :
    ka i * p i * vacancy θ = kd i * θ i ↔
      siteEquilibriumK ka kd i * p i * vacancy θ = θ i := by
  rw [siteEquilibriumK, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (hkd i).ne',
    mul_comm (θ i)]

/-- Site conservation fixes the common vacancy fraction. -/
theorem vacancy_eq_inv_denom (h : IsSiteEquilibrium ka kd p θ) :
    vacancy θ = (competitiveDenom (siteEquilibriumK ka kd) p)⁻¹ := by
  have hθ (i : ι) := (balance_iff h.kd_pos i).mp (h.balance i)
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [competitiveDenom, add_mul, one_mul, Finset.sum_mul]
  simp only [hθ]
  rw [vacancy, sub_add_cancel]

/-- Every equilibrium has the same coverage at each species. -/
theorem coverage_eq_competitive (h : IsSiteEquilibrium ka kd p θ) (i : ι) :
    θ i = competitiveCoverage (siteEquilibriumK ka kd) p i := by
  rw [← (balance_iff h.kd_pos i).mp (h.balance i), vacancy_eq_inv_denom h,
    competitiveCoverage, div_eq_mul_inv]

/-- Positive coefficients and pressures give an interior solution of all site balances. -/
theorem competitiveCoverage_isSiteEquilibrium (hka : ∀ i, 0 < ka i) (hkd : ∀ i, 0 < kd i)
    (hp : ∀ i, 0 < p i) :
    IsSiteEquilibrium ka kd p (competitiveCoverage (siteEquilibriumK ka kd) p) := by
  have hK (i : ι) : 0 < siteEquilibriumK ka kd i := div_pos (hka i) (hkd i)
  refine ⟨hka, hkd, hp, ⟨competitiveCoverage_pos hK hp, ?_⟩, ?_⟩
  · rw [vacancy_competitiveCoverage hK hp]
    exact inv_pos.mpr (competitiveDenom_pos hK hp)
  · intro i
    rw [balance_iff hkd, vacancy_competitiveCoverage hK hp, competitiveCoverage, div_eq_mul_inv]

theorem competitiveCoverage_unit_eq_langmuir (ka kd p : Unit → ℝ) :
    competitiveCoverage (siteEquilibriumK ka kd) p () =
      LangmuirIsotherm.coverage (LangmuirIsotherm.langmuirK (ka ()) (kd ())) (p ()) := by
  rw [competitiveCoverage, competitiveDenom, Fintype.sum_unique]
  rfl

theorem competitiveCoverage_bool_true_eq (K p : Bool → ℝ) :
    competitiveCoverage K p true =
      CompetitiveLangmuir.coverage1 (K true) (K false) (p true) (p false) := by
  rw [competitiveCoverage, competitiveDenom, Fintype.sum_bool, ← add_assoc]
  rfl

theorem competitiveCoverage_bool_false_eq (K p : Bool → ℝ) :
    competitiveCoverage K p false =
      CompetitiveLangmuir.coverage2 (K true) (K false) (p true) (p false) := by
  rw [competitiveCoverage, competitiveDenom, Fintype.sum_bool, ← add_assoc]
  rfl

theorem isSiteEquilibrium_witness :
    ∃ ka kd p θ : Unit → ℝ, IsSiteEquilibrium ka kd p θ :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, _,
    competitiveCoverage_isSiteEquilibrium (fun _ => one_pos) (fun _ => one_pos)
      (fun _ => one_pos)⟩

open Chemlib.Foundations.Premises Chemlib.SurfaceAndCatalysis.IsothermClass

/-- Adsorption and desorption rates of one site family at fixed temperature. -/
structure KineticSite extends PositiveTemperature where
  /-- Adsorption rate coefficient. -/
  ka : ℝ
  /-- Desorption rate coefficient. -/
  kd : ℝ
  ka_pos : 0 < ka
  kd_pos : 0 < kd

/-- Equal unit rates give unit equilibrium affinity. -/
theorem kineticSite_nonempty : Nonempty KineticSite :=
  ⟨⟨⟨1, one_pos⟩, 1, 1, one_pos, one_pos⟩⟩

instance : AdsorptionIsotherm KineticSite :=
  AdsorptionIsotherm.comap fun m => LangmuirSite.mk (m.ka / m.kd) (div_pos m.ka_pos m.kd_pos)

/-- With a single adsorbate the competitive site balance gives this response curve. -/
theorem KineticSite.coverage_eq (m : KineticSite) (x : ℝ) :
    AdsorptionIsotherm.coverage m x =
      competitiveCoverage (siteEquilibriumK (fun _ => m.ka) (fun _ => m.kd)) (fun _ => x) () :=
  (competitiveCoverage_unit_eq_langmuir (fun _ => m.ka) (fun _ => m.kd) (fun _ => x)).symm

/-- The ratio of forward and reverse rate scales sets the odds. -/
theorem KineticSite.odds_eq (m : KineticSite) {x : ℝ} (hx : 0 ≤ x) :
    occupancyOdds m x = m.ka / m.kd * x :=
  LangmuirSite.occupancyOdds_eq ⟨_, div_pos m.ka_pos m.kd_pos⟩ hx

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Equilibrium affinity from elementary adsorption and desorption. -/
def equilibriumAffinity (ka : Quantity AdsorptionRateConst)
    (kd : Quantity Frequency) :
    Quantity InversePressure :=
  Quantity.cast (by dim_eq) (ka / kd)

/-- SI formula for equilibrium affinity from elementary adsorption and desorption. -/
@[chemlib_simp] theorem equilibriumAffinity_value (ka : Quantity AdsorptionRateConst)
    (kd : Quantity Frequency) :
    (equilibriumAffinity ka kd).value =
      ka.value / kd.value := by
  unfold equilibriumAffinity
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_equilibriumAffinity (u : UnitScale)
    (ka : Quantity AdsorptionRateConst)
    (kd : Quantity Frequency) :
    toUnits u (equilibriumAffinity ka kd) =
      toUnits u ka / toUnits u kd := by
  unfold equilibriumAffinity
  chemlib_units

/-- A kinetic site has positive equilibrium affinity for positive elementary rates. -/
theorem equilibriumAffinity_pos (ka : Quantity AdsorptionRateConst) (kd : Quantity Frequency)
    (ha : 0 < ka.value) (hd : 0 < kd.value) : 0 < (equilibriumAffinity ka kd).value := by
  rw [equilibriumAffinity_value]
  chemlib_pos

/-- Surface occupancy odds remain nonnegative for a physical pressure. -/
theorem siteOdds_nonneg {α : Type*} [IsothermClass.AdsorptionIsotherm α] (m : α)
    (p : Quantity Pressure) (hp : 0 ≤ p.value) : 0 ≤ IsothermClass.occupancyOdds m p.value :=
  IsothermClass.occupancyOdds_nonneg m hp

end

end Chemlib.SurfaceAndCatalysis.Occupancy
