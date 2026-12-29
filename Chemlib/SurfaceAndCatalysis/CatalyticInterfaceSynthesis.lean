module

public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.SurfaceAndCatalysis.AdsorptionRelaxation
public import Chemlib.SurfaceAndCatalysis.EleyRideal
public import Chemlib.SurfaceAndCatalysis.FowlerGuggenheim
public import Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood
public import Chemlib.SurfaceAndCatalysis.MarsVanKrevelen
public import Chemlib.SurfaceAndCatalysis.MetalDispersion
public import Chemlib.SurfaceAndCatalysis.SiteBlocking
public import Chemlib.SurfaceAndCatalysis.SurfaceDiffusion
public import Chemlib.SurfaceAndCatalysis.ThermalDesorption.Units
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Bridges.KineticsSurfaceBridge
public import Chemlib.Foundations.QuantityBridge

/-! # Site availability, thermal activation and supported catalysts
## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.CatalyticInterfaceSynthesis

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge
open Chemlib.Foundations.UnitSystems
open Chemlib.Bridges.KineticsSurfaceBridge Chemlib.Foundations.Premises
open IsothermClass SiteBlocking MarsVanKrevelen MetalDispersion
open ThermalDesorption SurfaceDiffusion

/-- Competitive optimal loading matches the reference point of an ideal lattice gas. -/
theorem optimum_matches_ideal (m : FowlerGuggenheim.IdealSurface)
    {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    CompetitiveLangmuir.coverage1 a b (LangmuirHinshelwood.optimalPressure a b p) p =
      AdsorptionIsotherm.coverage m m.p₀ :=
  (LangmuirHinshelwood.coverage1_at_optimalPressure ha hb hp).trans m.half_coverage.symm

/-- Half saturation reduces the mass rate by one factor of two per required free site. -/
theorem halfBlockedMassRate (m : LangmuirSite) (n : ℕ) {v a d : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hd : 0 < d) (k w M : ℝ) :
    massRate (fun _ => ensembleRate k (AdsorptionIsotherm.coverage m (1 / m.K)) n) v a d w M =
      (k * (1 / 2) ^ n * criticalDiameter v a * w / M * avogadroConstant.value) / d := by
  have h : AdsorptionIsotherm.coverage m (1 / m.K) = 1 / 2 := m.halfCoverage_at_inv_K
  rw [structureInsensitive_rate hv ha hd, ensembleRate_eq, h]
  norm_num

/-- At adsorption equilibrium, complete blocking is the only way to lose collision activity. -/
theorem collision_active_iff {k K : ℝ}
    (p q : Quantity Pressure) (hk : 0 < k) (hK : 0 < K)
    (hp : 0 < p.value) (hq : 0 < q.value) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {n : ℕ} (hn : 0 < n) :
    0 < ensembleRate (EleyRideal.rate k K p.value q.value)
      (AdsorptionRelaxation.equilibrium a b p.value) n ↔
      AdsorptionRelaxation.equilibrium a b p.value < 1 :=
  ensembleRate_pos_iff (by rw [EleyRideal.rate_eq]; chemlib_pos)
    (AdsorptionRelaxation.equilibrium_mem_unitInterval ha hb hp.le) hn

/-- A blocked redox cycle has nonnegative turnover relative to its clean cycle. -/
theorem redoxFraction_nonneg (u : UnitScale) {M : Type*} [AdsorptionIsotherm M] (m : M)
    (a b : Quantity Frequency) (ha : 0 < a.value) (hb : 0 < b.value)
    (p : Quantity Pressure) (hp : 0 ≤ p.value) (n : ℕ) :
    0 ≤ toUnits u (sameDimRatio (⟨ensembleRate (rate a.value b.value)
      (AdsorptionIsotherm.coverage m p.value) n⟩ : Quantity Frequency)
      ⟨rate a.value b.value⟩) := by
  have h := (rate_resistance_and_bounds ha hb).2.1
  have hc := (coverage_mem_Icc m hp).2
  rw [toUnits_dimensionless, sameDimRatio_value]
  refine div_nonneg ?_ h.le
  change 0 ≤ ensembleRate _ _ _
  rw [ensembleRate_eq]
  exact mul_nonneg h.le (pow_nonneg (sub_nonneg.mpr hc) _)

/-- An activated turnover remains positive after blocking precisely below saturation. -/
theorem activatedSites_iff {M : Type*} [AdsorptionIsotherm M] (m : M) (θ : ThermalState)
    (A : Quantity Frequency) (E H : Quantity MolarEnergy) (B : Quantity InversePressure)
    (p : Quantity Pressure) (hA : 0 < A.value) (hB : 0 < B.value) (hp : 0 < p.value)
    {n : ℕ} (hn : 0 < n) :
    0 < ensembleRate (turnover θ A E B H p).value (AdsorptionIsotherm.coverage m p.value) n ↔
      AdsorptionIsotherm.coverage m p.value < 1 :=
  ensembleRate_pos_iff (turnover_bounds θ E H hA hB hp).1
    (coverage_mem_Icc m hp.le) hn

/-- A positive heating ramp accelerates activated surface diffusion. -/
theorem diffusion_ramp {d : ℕ} {a ν E R : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hν : 0 < ν) (he : 0 < E) (hr : 0 < R) (T : Quantity (base .temperature))
    (β : Quantity HeatingRate) (t : Quantity (base .time))
    (ht : 0 < T.value) (hb : 0 < β.value) (hs : 0 < t.value) :
    activatedDiffusivity d a ν E R T.value <
      activatedDiffusivity d a ν E R (ramp T β t).value := by
  apply activated_strictMonoOn hd ha hν he hr ht (ramp_pos T β t ht hb hs.le)
  rw [ramp_value]
  exact lt_add_of_pos_right _ (by chemlib_pos)

section

open Chemlib.Kinetics ReactionNetworkSystem
variable {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]

open Chemlib.Bridges.NetworkRates

/-- Competing channels have composition-independent selectivity. -/
theorem selectivity (n : N) (x y : S → ℝ) (hx : IsPos x) (hy : IsPos y)
    (i j : ReactionLabel n) (h : (toNetwork n).source i = (toNetwork n).source j) :
    massActionFlux n x i / massActionFlux n x j =
      massActionFlux n y i / massActionFlux n y j := by
  rw [branch_ratio n x i j hx h, branch_ratio n y i j hy h]

/-- Equal branch fluxes identify equal kinetic coefficients. -/
theorem equalBranches (n : N) (x : S → ℝ) (hx : IsPos x)
    (i j : ReactionLabel n) (h : (toNetwork n).source i = (toNetwork n).source j) :
    massActionFlux n x i = massActionFlux n x j ↔ rateConst n i = rateConst n j := by
  rw [← balance_iff n x i j hx, branch_ratio n x i j hx h,
    div_eq_one_iff_eq (rateConst_pos n j).ne']

end

end Chemlib.SurfaceAndCatalysis.CatalyticInterfaceSynthesis
