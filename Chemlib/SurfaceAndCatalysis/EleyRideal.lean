/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.SurfaceAndCatalysis.Occupancy

/-!
# Eley-Rideal kinetics

A occupies a single site in quasi-equilibrium with the gas. An incident gas-phase B
reacts immediately with adsorbed A. Thus the collision rate is proportional to the
B pressure and the occupied fraction. The model excludes precursor-mediated sticking,
adsorption of B and diffusion of A to the impact site. For comparison, the binary
Langmuir-Hinshelwood step requires both adsorbates on competing sites.

Reference: G. C. Bond, Catalysis by Metals (1962), Academic Press, Ch. 3.

## ModelAssumptions

- **Premise structure**: `rate_of_siteEquilibrium` uses `Occupancy.IsSiteEquilibrium` on
  `Unit` directly. A is the sole adsorbate and its coverage determines the vacancy.
  The collision coefficient and B pressure are separate arguments to the rate law.
- **Physical idealizations**: Gas-phase B reacts on impact with adsorbed A. Adsorption and
  desorption of A equilibrate rapidly compared with the consumption of A by impacts.
- **Validity regime**: Positive adsorption and desorption coefficients and positive A pressure
  give an interior coverage. The apparent orders also require positive `k` and B pressure.
- **Failure modes**: Zero A pressure puts the equilibrium on the boundary. At zero B pressure
  the impact rate vanishes and its logarithmic pressure derivative is undefined.
- **Regime-independent results**: At fixed A coverage the impact law is linear in B pressure,
  including at zero pressure.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.EleyRideal

noncomputable section

open Filter Topology
open LangmuirIsotherm (coverage langmuirK)

/-- Direct-impact rate after A equilibrates with the surface. -/
def rate (k KA pA pB : ℝ) : ℝ := k * coverage KA pA * pB

/-- Local pressure elasticity, evaluated at positive pressure and rate in the order laws. -/
def apparentOrder (r : ℝ → ℝ) (p : ℝ) : ℝ := p * deriv r p / r p

/-- Bimolecular surface reaction rate for a binary competitive Langmuir isotherm. -/
def langmuirHinshelwoodRate (k KA KB pA pB : ℝ) : ℝ :=
  k * CompetitiveLangmuir.coverage1 KA KB pA pB * CompetitiveLangmuir.coverage2 KA KB pA pB

theorem rate_eq (k KA pA pB : ℝ) :
    rate k KA pA pB = k * KA * pA * pB / (1 + KA * pA) := by
  unfold rate coverage
  ring

/-- The equilibrium coverage of A determines the direct-impact rate. -/
theorem rate_of_siteEquilibrium {ka kd pA θ : Unit → ℝ} {k pB : ℝ}
    (h : Occupancy.IsSiteEquilibrium ka kd pA θ) :
    k * θ () * pB = rate k (langmuirK (ka ()) (kd ())) (pA ()) pB := by
  rw [Occupancy.coverage_eq_competitive h (), Occupancy.competitiveCoverage_unit_eq_langmuir,
    rate]

/-- A single slope applies at every gas-phase B pressure, including zero. -/
theorem rate_linear_pB (k KA pA : ℝ) :
    rate k KA pA = fun pB => (k * KA * pA / (1 + KA * pA)) * pB := by
  funext pB
  rw [rate_eq]
  ring

theorem rate_strictMono_pB {k KA pA : ℝ} (hk : 0 < k) (hK : 0 < KA) (hp : 0 < pA) :
    StrictMono (rate k KA pA) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left hxy (mul_pos hk (LangmuirIsotherm.coverage_pos hK hp))

theorem rate_tendsto_atTop_pB {k KA pA : ℝ} (hk : 0 < k) (hK : 0 < KA) (hp : 0 < pA) :
    Tendsto (rate k KA pA) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos (mul_pos hk (LangmuirIsotherm.coverage_pos hK hp))).2 tendsto_id

theorem apparentOrder_pB_eq_one {k KA pA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hA : 0 < pA) (hB : 0 < pB) :
    apparentOrder (rate k KA pA) pB = 1 := by
  have hd : HasDerivAt (rate k KA pA) (k * coverage KA pA) pB := by
    change HasDerivAt (fun p : ℝ => k * coverage KA pA * p) _ pB
    simpa using (hasDerivAt_id pB).const_mul (k * coverage KA pA)
  rw [apparentOrder, hd.deriv, rate, mul_comm pB]
  exact div_self (mul_pos (mul_pos hk (LangmuirIsotherm.coverage_pos hK hA)) hB).ne'

theorem rate_strictMonoOn_pA {k KA pB : ℝ} (hk : 0 < k) (hK : 0 < KA) (hB : 0 < pB) :
    StrictMonoOn (fun pA => rate k KA pA pB) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  apply mul_lt_mul_of_pos_right _ hB
  apply mul_lt_mul_of_pos_left _ hk
  unfold coverage
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_lt_mul_of_pos_left hxy hK]

theorem rate_lt_saturation {k KA pA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hA : 0 ≤ pA) (hB : 0 < pB) : rate k KA pA pB < k * pB := by
  apply mul_lt_mul_of_pos_right _ hB
  apply mul_lt_of_lt_one_right hk
  exact (div_lt_one (by positivity : 0 < 1 + KA * pA)).2 (by linarith)

theorem rate_tendsto_saturation {k KA pB : ℝ} (hK : 0 < KA) :
    Tendsto (fun pA => rate k KA pA pB) atTop (𝓝 (k * pB)) := by
  simpa [rate] using ((LangmuirIsotherm.coverage_tendsto_one hK).const_mul k).mul_const pB

theorem rate_hasDerivAt_pA {k KA pA pB : ℝ} (hd : 1 + KA * pA ≠ 0) :
    HasDerivAt (fun p => rate k KA p pB) (k * KA * pB / (1 + KA * pA) ^ 2) pA := by
  have hn : HasDerivAt (fun p : ℝ => KA * p) KA pA := by
    simpa using (hasDerivAt_id pA).const_mul KA
  convert (((hn.div (hn.const_add 1) hd).const_mul k).mul_const pB) using 1
  · rfl
  · ring

theorem apparentOrder_pA_eq {k KA pA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hA : 0 < pA) (hB : 0 < pB) :
    apparentOrder (fun p => rate k KA p pB) pA = 1 / (1 + KA * pA) := by
  have hd : 1 + KA * pA ≠ 0 := by positivity
  rw [apparentOrder, (rate_hasDerivAt_pA hd).deriv, rate_eq]
  field_simp

theorem apparentOrder_pA_tendsto_one {k KA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hB : 0 < pB) :
    Tendsto (apparentOrder (fun p => rate k KA p pB)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun p : ℝ => 1 / (1 + KA * p)) 0 := by fun_prop (disch := norm_num)
  apply (show Tendsto (fun p : ℝ => 1 / (1 + KA * p)) (𝓝[>] 0) (𝓝 1) by
    simpa using hc.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp using (apparentOrder_pA_eq hk hK hp hB).symm

theorem apparentOrder_pA_tendsto_zero {k KA pB : ℝ} (hk : 0 < k) (hK : 0 < KA)
    (hB : 0 < pB) :
    Tendsto (apparentOrder (fun p => rate k KA p pB)) atTop (𝓝 0) := by
  have hd : Tendsto (fun p : ℝ => 1 + KA * p) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_const_mul_atTop_of_pos hK).2 tendsto_id)
  apply (tendsto_inv_atTop_zero.comp hd).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  simpa [one_div] using (apparentOrder_pA_eq hk hK hp hB).symm

/-- Competition displaces B at high A pressure. Its coverage bounds the LH rate divided by k. -/
theorem langmuirHinshelwoodRate_tendsto_zero {k KA KB pB : ℝ} (hk : 0 < k)
    (hA : 0 < KA) (hB : 0 < KB) (hp : 0 < pB) :
    Tendsto (fun p => langmuirHinshelwoodRate k KA KB p pB) atTop (𝓝 0) := by
  have hd : Tendsto (fun p : ℝ => 1 + KA * p + KB * pB) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      ((tendsto_const_mul_atTop_of_pos hA).2 tendsto_id))
  have hcov : Tendsto (fun p => CompetitiveLangmuir.coverage2 KA KB p pB) atTop (𝓝 0) := by
    simpa [CompetitiveLangmuir.coverage2, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hd).const_mul (KB * pB)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun p => k * CompetitiveLangmuir.coverage2 KA KB p pB) atTop (𝓝 0) by
      simpa using hcov.const_mul k)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p h
    exact (mul_pos (mul_pos hk (CompetitiveLangmuir.coverage1_pos hA hB h hp))
      (CompetitiveLangmuir.coverage2_pos hA hB h hp)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p h
    have hpos := CompetitiveLangmuir.coverage2_pos hA hB h hp
    apply mul_le_mul_of_nonneg_right _ hpos.le
    apply (mul_lt_of_lt_one_right hk _).le
    linarith [CompetitiveLangmuir.coverage_sum_lt_one hA hB h hp]

/-- The ER rate eventually exceeds the LH rate even for independently fitted constants. -/
theorem eventually_langmuirHinshelwoodRate_lt_rate {kER KER kLH KA KB pB : ℝ}
    (he : 0 < kER) (hE : 0 < KER) (hl : 0 < kLH) (hA : 0 < KA) (hB : 0 < KB)
    (hp : 0 < pB) :
    ∀ᶠ p in atTop, langmuirHinshelwoodRate kLH KA KB p pB < rate kER KER p pB :=
  (langmuirHinshelwoodRate_tendsto_zero hl hA hB hp).eventually_lt
    (rate_tendsto_saturation hE) (mul_pos he hp)

/-- At unit A pressure and affinity two, two thirds of sites carry A. With collision
coefficient three and B pressure two, the impact rate is four. -/
theorem eleyRideal_witness :
    ∃ θ : Unit → ℝ,
      Occupancy.IsSiteEquilibrium (fun _ => 2) (fun _ => 1) (fun _ => 1) θ ∧
      θ () = 2 / 3 ∧ 3 * θ () * 2 = rate 3 (langmuirK 2 1) 1 2 ∧
      rate 3 (langmuirK 2 1) 1 2 = 4 := by
  have h : Occupancy.IsSiteEquilibrium (ι := Unit) (fun _ => 2) (fun _ => 1) (fun _ => 1)
      (fun _ => 2 / 3) := by
    constructor <;> norm_num [ReducedOpenSimplex, vacancy, Fintype.sum_unique]
  refine ⟨_, h, rfl, rate_of_siteEquilibrium h, ?_⟩
  norm_num [rate, coverage, langmuirK]

open Chemlib.Foundations.Premises IsothermClass

/-- A reactive site at fixed temperature and standard gas pressure of one. -/
structure ReactiveSite extends ThermalState where
  /-- Standard molar adsorption free energy. -/
  G : ℝ
  /-- Rate coefficient for reaction with the gas phase. -/
  k : ℝ
  rate_pos : 0 < k

/-- A thermoneutral site with unit reaction coefficient. -/
theorem reactiveSite_nonempty : Nonempty ReactiveSite :=
  thermalState_nonempty.map fun s => ⟨s, 0, 1, one_pos⟩

/-- The standard adsorption free energy fixes the site affinity. -/
def ReactiveSite.site (m : ReactiveSite) : LangmuirSite :=
  ⟨Real.exp (-m.G / (m.R * m.T)), Real.exp_pos _⟩

instance : AdsorptionIsotherm ReactiveSite where
  coverage m := AdsorptionIsotherm.coverage m.site
  coverage_nonneg m := AdsorptionIsotherm.coverage_nonneg m.site
  coverage_le_one m := AdsorptionIsotherm.coverage_le_one m.site
  coverage_monoOn m := AdsorptionIsotherm.coverage_monoOn m.site
  coverage_zero m := AdsorptionIsotherm.coverage_zero m.site

/-- The reactive fraction multiplies the incident gas pressure. -/
theorem ReactiveSite.rate_eq (m : ReactiveSite) {pA pB : ℝ} (_ha : 0 ≤ pA) (_hb : 0 ≤ pB) :
    rate m.k m.site.K pA pB = m.k * AdsorptionIsotherm.coverage m pA * pB :=
  rfl

/-- Without adsorbate the reaction stops. -/
@[chemlib_simp] theorem rate_zero_adsorbate (k K pB : ℝ) : rate k K 0 pB = 0 := by
  simp [rate]

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Turnover due to gas impacts on occupied sites. -/
def collisionRate (k : Quantity AdsorptionRateConst)
    (K : Quantity InversePressure) (p q : Quantity Pressure) :
    Quantity Frequency :=
  LangmuirIsotherm.coverage K.value p.value • Quantity.cast (by dim_eq) (k * q)

/-- SI formula for turnover due to gas impacts on occupied sites. -/
@[chemlib_simp] theorem collisionRate_value (k : Quantity AdsorptionRateConst)
    (K : Quantity InversePressure) (p q : Quantity Pressure) :
    (collisionRate k K p q).value =
      rate k.value K.value p.value q.value := by
  unfold collisionRate
  unfold rate
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_collisionRate (u : UnitScale)
    (k : Quantity AdsorptionRateConst)
    (K : Quantity InversePressure) (p q : Quantity Pressure) :
    toUnits u (collisionRate k K p q) =
      rate (toUnits u k) (toUnits u K) (toUnits u p) (toUnits u q) := by
  unfold collisionRate
  unfold rate
  rw [LangmuirIsotherm.coverage_in_units]
  chemlib_units

/-- A positive collision coefficient and positive pressures yield positive turnover. -/
theorem collisionRate_pos (k : Quantity AdsorptionRateConst) (K : Quantity InversePressure)
    (p q : Quantity Pressure) (hk : 0 < k.value) (hK : 0 < K.value)
    (hp : 0 < p.value) (hq : 0 < q.value) : 0 < (collisionRate k K p q).value := by
  rw [collisionRate_value, rate]
  exact mul_pos (mul_pos hk (LangmuirIsotherm.coverage_pos hK hp)) (by chemlib_pos)

end

end Chemlib.SurfaceAndCatalysis.EleyRideal

noncomputable section

namespace Chemlib.Bridges

open Kinetics Kinetics.ReactionNetworkSystem SurfaceAndCatalysis

/-- A, B, vacancy, A*. Incoming B reacts directly with adsorbed A. -/
structure EleyRidealNetwork where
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

instance EleyRidealNetwork.system :
    ReactionNetworkSystem EleyRidealNetwork (Fin 4) where
  ComplexLabel _ := Fin 4
  ReactionLabel _ := Fin 3
  toNetwork _ :=
    { complexVec := ![![1, 0, 1, 0],
        ![0, 0, 0, 1],
        ![0, 1, 0, 1],
        ![0, 0, 1, 0]]
      source := ![0, 1, 2]
      target := ![1, 0, 3] }
  rateConst n := ![n.a, n.d, n.k]
  rateConst_pos n i := by
    fin_cases i
    · exact n.ha
    · exact n.hd
    · exact n.hk

namespace EleyRidealNetwork

variable (n : EleyRidealNetwork) (x : Fin 4 → ℝ)

/-- Adsorption quasi-equilibrium excludes the gas-surface reaction channel. -/
def adsorptionEquilibrium : Prop :=
  massActionFlux n x (0 : Fin 3) = massActionFlux n x (1 : Fin 3)

/-- The gas-surface channel is first order in gas B at adsorption quasi-equilibrium. -/
theorem flux (hs : x 3 + x 2 = 1) (h : n.adsorptionEquilibrium x) :
    massActionFlux n x (2 : Fin 3) = EleyRideal.rate n.k (n.a / n.d) (x 0) (x 1) := by
  simp only [adsorptionEquilibrium, massActionFlux, rateConst, Fin.isValue,
    Matrix.cons_val_zero, toNetwork, Matrix.cons_val', Matrix.cons_val_fin_one,
    Fin.prod_univ_succ, pow_one, Matrix.cons_val_succ, Fin.succ_zero_eq_one, pow_zero,
    Fin.succ_one_eq_two, Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_const_one, mul_one, one_mul, ← mul_assoc, Matrix.cons_val_one,
    Matrix.cons_val, Finset.prod_singleton] at h ⊢
  rw [LangmuirIsotherm.coverage_eq_of_site_balance n.hd.ne' hs h]
  unfold EleyRideal.rate LangmuirIsotherm.langmuirK
  ring

end EleyRidealNetwork

end Chemlib.Bridges

end
