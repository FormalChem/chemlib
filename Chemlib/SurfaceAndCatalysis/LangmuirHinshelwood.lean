module
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.SurfaceAndCatalysis.EleyRideal
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Langmuir-Hinshelwood bimolecular surface kinetics

## Physical scope

Quasi-equilibrated A and B compete for a single type of site. The rate of the
single rate-determining surface step is proportional to the product of their
coverages. The rate constant is coverage-independent. The model excludes
adsorbate ordering and product inhibition beyond explicit site competition.

Reference: I. Chorkendorff and J. W. Niemantsverdriet, Concepts of Modern
Catalysis and Kinetics (2003), Wiley-VCH, Chapter 4.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood

noncomputable section

open Filter Topology
open Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir (coverage1 coverage2)

/-- Mass action for the elementary step on the competitive adsorption surface. -/
def rate (k KA KB pA pB : ℝ) : ℝ :=
  k * coverage1 KA KB pA pB * coverage2 KA KB pA pB

/-- Pressure of A maximizing the rate at fixed positive pressure of B. -/
def optimalPressure (KA KB pB : ℝ) : ℝ := (1 + KB * pB) / KA

/-- Pressure elasticity, evaluated at fixed B pressure. -/
def apparentOrder (k KA KB pA pB : ℝ) : ℝ :=
  pA * deriv (fun p => rate k KA KB p pB) pA / rate k KA KB pA pB

variable {k KA KB pA pB : ℝ}

/-- The product of the coverages gives a squared adsorption denominator. -/
theorem rate_eq :
    rate k KA KB pA pB = k * KA * KB * pA * pB / (1 + KA * pA + KB * pB)^2 := by
  unfold rate coverage1 coverage2
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Site conservation and the two adsorption balances suffice to eliminate both coverages. -/
theorem rate_eq_of_siteBalance {ka kd p theta : Fin 2 → ℝ} {vacancy : ℝ}
    (hkd : ∀ i, kd i ≠ 0) (hsite : (∑ i, theta i) + vacancy = 1)
    (hbal : ∀ i, ka i * p i * vacancy = kd i * theta i) :
    k * theta 0 * theta 1 =
      k * (ka 0 / kd 0) * (ka 1 / kd 1) * p 0 * p 1 /
        (1 + (ka 0 / kd 0) * p 0 + (ka 1 / kd 1) * p 1)^2 := by
  rw [Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_of_siteBalance hkd hsite hbal,
    Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_eq_of_siteBalance hkd hsite hbal]
  exact rate_eq

/-- Adsorption on vacant sites minus desorption from sites occupied by species `i`. -/
def adsorptionNetRate (ka kd p θi θv : ℝ) : ℝ := ka * p * θv - kd * θi

/-- Both coverages are stationary at time `t` under competitive adsorption and desorption. -/
structure SteadyAdsorptionODE (ka kd p : Fin 2 → ℝ) (θ : Fin 2 → ℝ → ℝ) (t : ℝ) : Prop where
  ode : ∀ i : Fin 2, HasDerivAt (θ i)
    (adsorptionNetRate (ka i) (kd i) (p i) (θ i t) (1 - θ 0 t - θ 1 t)) t
  stationary : ∀ i : Fin 2, deriv (θ i) t = 0

/-- Stationarity fixes each adsorption equilibrium constant as the ratio of rate constants. -/
theorem rate_eq_of_steadyAdsorptionODE {ka kd p : Fin 2 → ℝ} {θ : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hkd : ∀ i : Fin 2, kd i ≠ 0) (h : SteadyAdsorptionODE ka kd p θ t) :
    k * θ 0 t * θ 1 t = rate k (ka 0 / kd 0) (ka 1 / kd 1) (p 0) (p 1) := by
  rw [rate_eq]
  refine rate_eq_of_siteBalance (theta := fun i => θ i t)
    (vacancy := 1 - θ 0 t - θ 1 t) hkd ?_ ?_
  · rw [Fin.sum_univ_two]
    ring
  · intro i
    exact sub_eq_zero.mp ((h.ode i).deriv.symm.trans (h.stationary i))

/-- Positive pressures and rate constants give a positive surface rate. -/
theorem rate_pos (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hx : 0 < pA) (hy : 0 < pB) :
    0 < rate k KA KB pA pB := by
  rw [rate_eq]
  positivity

/-- The pressure derivative contains the factor `1 + KB * pB - KA * pA`. -/
theorem rate_hasDerivAt (ha : 0 < KA) (hb : 0 < KB) (hx : 0 ≤ pA) (hy : 0 < pB) :
    HasDerivAt (fun p => rate k KA KB p pB)
      (k * KA * KB * pB * (1 + KB * pB - KA * pA) / (1 + KA * pA + KB * pB)^3) pA := by
  have hd : 1 + KA * pA + KB * pB ≠ 0 := by positivity
  have hlin : HasDerivAt (fun p : ℝ => KA * p) KA pA := by
    simpa using (hasDerivAt_id pA).const_mul KA
  have hn : HasDerivAt (fun p : ℝ => k * KA * KB * p) (k * KA * KB) pA := by
    simpa using (hasDerivAt_id pA).const_mul (k * KA * KB)
  simp only [rate_eq]
  convert ((hn.mul_const pB).div (((hlin.const_add 1).add_const (KB * pB)).pow 2)
    (pow_ne_zero 2 hd)) using 1
  dsimp
  field_simp [hd]
  ring

/-- The rate increases strictly up to the optimum pressure. -/
theorem rate_strictMonoOn (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    StrictMonoOn (fun p => rate k KA KB p pB) (Set.Icc 0 (optimalPressure KA KB pB)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · exact fun x hx => (rate_hasDerivAt ha hb hx.1 hy).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Icc] at hx
  have hx0 := hx.1
  have hs := (lt_div_iff₀ ha).mp hx.2
  rw [(rate_hasDerivAt ha hb hx0.le hy).deriv]
  exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)

/-- Beyond the optimum, additional A decreases the rate through site competition. -/
theorem rate_strictAntiOn (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    StrictAntiOn (fun p => rate k KA KB p pB) (Set.Ici (optimalPressure KA KB pB)) := by
  have hopt : 0 < optimalPressure KA KB pB := by unfold optimalPressure; positivity
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx => (rate_hasDerivAt ha hb (hopt.le.trans hx) hy).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici] at hx
  have hx0 := hopt.trans hx
  have hs : 1 + KB * pB < x * KA := (div_lt_iff₀ ha).mp hx
  rw [(rate_hasDerivAt ha hb hx0.le hy).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)

/-- Strict global peak on all nonnegative A pressures, including zero. -/
theorem rate_lt_at_optimalPressure (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 ≤ pA) (hy : 0 < pB) (hne : pA ≠ optimalPressure KA KB pB) :
    rate k KA KB pA pB < rate k KA KB (optimalPressure KA KB pB) pB := by
  rcases lt_or_gt_of_ne hne with hl | hr
  · exact rate_strictMonoOn hk ha hb hy ⟨hx, hl.le⟩ ⟨hx.trans hl.le, le_rfl⟩ hl
  · exact rate_strictAntiOn hk ha hb hy
      (show optimalPressure KA KB pB ≤ optimalPressure KA KB pB from le_rfl) hr.le hr

/-- The maximizing pressure balances A loading against vacancy and B loading. -/
theorem rate_maximal_iff (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 ≤ pA) (hy : 0 < pB) :
    (∀ p ≥ 0, rate k KA KB p pB ≤ rate k KA KB pA pB) ↔ KA * pA = 1 + KB * pB := by
  have hopt : 0 < optimalPressure KA KB pB := by unfold optimalPressure; positivity
  have heq : pA = optimalPressure KA KB pB ↔ KA * pA = 1 + KB * pB := by
    rw [optimalPressure, eq_div_iff ha.ne', mul_comm]
  constructor
  · intro hm
    apply heq.mp
    by_contra hn
    exact (rate_lt_at_optimalPressure hk ha hb hx hy hn).not_ge (hm _ hopt.le)
  · intro he p hp
    rw [← heq] at he
    subst pA
    rcases eq_or_ne p (optimalPressure KA KB pB) with rfl | hn
    · exact le_rfl
    · exact (rate_lt_at_optimalPressure hk ha hb hp hy hn).le

/-- A covers half the sites at the optimum pressure. -/
theorem coverage1_at_optimalPressure (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    coverage1 KA KB (optimalPressure KA KB pB) pB = 1 / 2 := by
  unfold coverage1 optimalPressure
  rw [mul_div_cancel₀ _ ha.ne']
  apply (div_eq_div_iff (by positivity) (by norm_num)).2
  ring

/-- The maximum rate depends on the fixed loading of B. -/
theorem rate_at_optimalPressure (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    rate k KA KB (optimalPressure KA KB pB) pB = k * KB * pB / (4 * (1 + KB * pB)) := by
  rw [rate, coverage1_at_optimalPressure ha hb hy]
  unfold coverage2 optimalPressure
  rw [mul_div_cancel₀ _ ha.ne']
  field_simp [show 1 + (1 + KB * pB) + KB * pB ≠ 0 by positivity,
    show 1 + KB * pB ≠ 0 by positivity]
  ring

/-- Finite loading keeps the rate strictly below one quarter of the rate constant. -/
theorem rate_lt_quarter (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 ≤ pA) (hy : 0 < pB) : rate k KA KB pA pB < k / 4 := by
  have hpeak : rate k KA KB pA pB ≤ rate k KA KB (optimalPressure KA KB pB) pB := by
    rcases eq_or_ne pA (optimalPressure KA KB pB) with rfl | hn
    · exact le_rfl
    · exact (rate_lt_at_optimalPressure hk ha hb hx hy hn).le
  apply hpeak.trans_lt
  rw [rate_at_optimalPressure ha hb hy]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  linarith

/-- The apparent order is the normalized imbalance between A and the remaining sites. -/
theorem apparentOrder_eq (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB)
    (hx : 0 < pA) (hy : 0 < pB) :
    apparentOrder k KA KB pA pB = (1 + KB * pB - KA * pA) / (1 + KA * pA + KB * pB) := by
  rw [apparentOrder, (rate_hasDerivAt ha hb hx.le hy).deriv, rate_eq]
  field_simp [show 1 + KA * pA + KB * pB ≠ 0 by positivity, hk.ne', ha.ne', hb.ne', hx.ne', hy.ne']

/-- The low-pressure limit is first order in A. -/
theorem apparentOrder_tendsto_low (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    Tendsto (fun p => apparentOrder k KA KB p pB) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun p : ℝ => (1 + KB * pB - KA * p) / (1 + KA * p + KB * pB)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · change 1 + KA * 0 + KB * pB ≠ 0
      positivity
  have hl : Tendsto (fun p : ℝ => (1 + KB * pB - KA * p) / (1 + KA * p + KB * pB))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt, div_self (show 1 + KB * pB ≠ 0 by positivity)] using
      hc.continuousWithinAt (s := Set.Ioi 0)
  apply Filter.Tendsto.congr' _ hl
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (apparentOrder_eq hk ha hb hp hy).symm

/-- At maximum rate the apparent order in A vanishes. -/
theorem apparentOrder_at_optimalPressure (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    apparentOrder k KA KB (optimalPressure KA KB pB) pB = 0 := by
  have hx : 0 < optimalPressure KA KB pB := by unfold optimalPressure; positivity
  rw [apparentOrder_eq hk ha hb hx hy, optimalPressure,
    mul_div_cancel₀ _ ha.ne', sub_self, zero_div]

/-- At high A pressure the apparent order tends to negative one. -/
theorem apparentOrder_tendsto_high (hk : 0 < k) (ha : 0 < KA) (hb : 0 < KB) (hy : 0 < pB) :
    Tendsto (fun p => apparentOrder k KA KB p pB) atTop (𝓝 (-1)) := by
  have hd : Tendsto (fun p : ℝ => 1 + KA * p + KB * pB) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id))
  have hl := ((tendsto_inv_atTop_zero.comp hd).const_mul (2 * (1 + KB * pB))).sub_const 1
  rw [mul_zero, zero_sub] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [apparentOrder_eq hk ha hb hp hy]
  change 2 * (1 + KB * pB) * (1 + KA * p + KB * pB)⁻¹ - 1 = _
  field_simp [show 1 + KA * p + KB * pB ≠ 0 by positivity]
  ring

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Pressure of A maximizing turnover at fixed B pressure. -/
def optimalPressureQ (K L : Quantity InversePressure)
    (p : Quantity Pressure) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) ((Quantity.one + LangmuirIsotherm.siteActivity L p) / K)

/-- SI formula for pressure of A maximizing turnover at fixed B pressure. -/
@[chemlib_simp] theorem optimalPressureQ_value (K L : Quantity InversePressure)
    (p : Quantity Pressure) :
    (optimalPressureQ K L p).value =
      optimalPressure K.value L.value p.value := by
  unfold optimalPressureQ
  unfold optimalPressure Quantity.one
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_optimalPressureQ (u : UnitScale)
    (K L : Quantity InversePressure)
    (p : Quantity Pressure) :
    toUnits u (optimalPressureQ K L p) =
      optimalPressure (toUnits u K) (toUnits u L) (toUnits u p) := by
  unfold optimalPressureQ
  unfold optimalPressure Quantity.one
  rw [LangmuirIsotherm.siteActivity_in_units]
  chemlib_units

/-- Positive affinities place the optimum at a positive pressure. -/
theorem optimalPressureQ_pos (K L : Quantity InversePressure) (p : Quantity Pressure)
    (hK : 0 < K.value) (hL : 0 < L.value) (hp : 0 ≤ p.value) :
    0 < (optimalPressureQ K L p).value := by
  rw [optimalPressureQ_value, optimalPressure]
  chemlib_pos

open IsothermClass
open CompetitiveLangmuir (coverage1)

/-- A calibrated competitive slice has equal occupancy and vacancy at optimal pressure. -/
theorem vacancy_at_optimum {α : Type*} [AdsorptionIsotherm α] (m : α)
    (K L : Quantity InversePressure) (p : Quantity Pressure) (ha : 0 < K.value)
    (hb : 0 < L.value) (hp : 0 < p.value)
    (h : ∀ x, AdsorptionIsotherm.coverage m x = coverage1 K.value L.value x p.value) :
    IsothermClass.vacancy m (optimalPressureQ K L p).value = 1 / 2 := by
  apply vacancy_eq_half_of_isHalfCoverage m (optimalPressureQ_pos K L p ha hb hp.le).le
  unfold IsHalfCoverage
  rw [h, optimalPressureQ_value, coverage1_at_optimalPressure ha hb hp]

end

end Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood

noncomputable section

namespace Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood

/-- At the Langmuir–Hinshelwood optimum the Eley–Rideal pressure order
remains positive when the two mechanisms share the adsorption constant. -/
theorem order_separation {k e A B p : ℝ} (hk : 0 < k) (he : 0 < e)
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < p) :
    apparentOrder k A B (optimalPressure A B p) p <
      EleyRideal.apparentOrder (fun x => EleyRideal.rate e A x p) (optimalPressure A B p) := by
  have hx : 0 < optimalPressure A B p := by unfold optimalPressure; positivity
  rw [apparentOrder_at_optimalPressure hk ha hb hp, EleyRideal.apparentOrder_pA_eq he ha hx hp]
  positivity

end Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood

end

noncomputable section

namespace Chemlib.Bridges

open Kinetics Kinetics.ReactionNetworkSystem SurfaceAndCatalysis

/-- A, B, vacancy, A*, B*. Products leave two vacant sites. -/
structure LangmuirHinshelwoodNetwork where
  /-- Adsorption coefficient of A. -/
  a : ℝ
  /-- Desorption coefficient of A. -/
  d : ℝ
  /-- Reaction coefficient. -/
  k : ℝ
  /-- Positive adsorption. -/
  ha : 0 < a
  /-- Positive desorption. -/
  hd : 0 < d
  /-- Positive reaction. -/
  hk : 0 < k
  /-- Adsorption coefficient of B. -/
  b : ℝ
  /-- Desorption coefficient of B. -/
  e : ℝ
  /-- Positive B adsorption. -/
  hb : 0 < b
  /-- Positive B desorption. -/
  he : 0 < e

instance LangmuirHinshelwoodNetwork.system :
    ReactionNetworkSystem LangmuirHinshelwoodNetwork (Fin 5) where
  ComplexLabel _ := Fin 6
  ReactionLabel _ := Fin 5
  toNetwork _ :=
    { complexVec := ![![1, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0],
        ![0, 1, 1, 0, 0],
        ![0, 0, 0, 0, 1],
        ![0, 0, 0, 1, 1],
        ![0, 0, 2, 0, 0]]
      source := ![0, 1, 2, 3, 4]
      target := ![1, 0, 3, 2, 5] }
  rateConst n := ![n.a, n.d, n.b, n.e, n.k]
  rateConst_pos n i := by
    fin_cases i
    · exact n.ha
    · exact n.hd
    · exact n.hb
    · exact n.he
    · exact n.hk

namespace LangmuirHinshelwoodNetwork

variable (n : LangmuirHinshelwoodNetwork) (x : Fin 5 → ℝ)

/-- Adsorption quasi-equilibrium balances only the two reversible adsorption pairs. -/
def adsorptionEquilibrium : Prop :=
  massActionFlux n x (0 : Fin 5) = massActionFlux n x (1 : Fin 5) ∧
    massActionFlux n x (2 : Fin 5) = massActionFlux n x (3 : Fin 5)

/-- With normalized sites and gas activities as pressures, channel four gives the rate. -/
theorem flux (hs : x 3 + x 4 + x 2 = 1) (h : n.adsorptionEquilibrium x) :
    massActionFlux n x (4 : Fin 5) =
      LangmuirHinshelwood.rate n.k (n.a / n.d) (n.b / n.e) (x 0) (x 1) := by
  rw [LangmuirHinshelwood.rate_eq]
  simp only [adsorptionEquilibrium, massActionFlux, rateConst, Fin.isValue,
    Matrix.cons_val_zero, toNetwork, Matrix.cons_val', Matrix.cons_val_fin_one,
    Fin.prod_univ_succ, pow_one, Matrix.cons_val_succ, Fin.succ_zero_eq_one, pow_zero,
    Fin.succ_one_eq_two, Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_const_one, mul_one, one_mul, ← mul_assoc, Matrix.cons_val_one,
    Matrix.cons_val, Finset.prod_singleton] at h ⊢
  apply LangmuirHinshelwood.rate_eq_of_siteBalance (ka := ![n.a, n.b]) (kd := ![n.d, n.e])
    (theta := ![x 3, x 4]) (vacancy := x 2) (p := ![x 0, x 1])
  · intro i
    fin_cases i
    · exact n.hd.ne'
    · exact n.he.ne'
  · simpa [Fin.sum_univ_two] using hs
  · intro i
    fin_cases i
    · exact h.1
    · exact h.2

end LangmuirHinshelwoodNetwork

end Chemlib.Bridges

end
