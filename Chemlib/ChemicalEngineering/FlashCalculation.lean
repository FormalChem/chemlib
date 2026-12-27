/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.ChemicalEngineering.EquilibriumConversion
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.ChemicalEngineering.BubbleDewPoint
/-!
# Isothermal-isobaric flash calculation

The feed fractions are normalized and the distribution ratios are fixed at the
specified temperature and pressure. The vapor fraction ranges from zero (bubble
point) to one (dew point). The positive-denominator interval also accommodates
unbounded ends when all nonunit ratios lie on the same side of one.

Reference: Seader, Henley and Roper, *Separation Process Principles*, 3rd ed.
(2011), Ch. 4, §4.4.

## ModelAssumptions

- **Premise structure**: Root criteria assume positive feed fractions summing to one and
  positive distribution ratios.
- **Physical idealizations**: The feed splits at fixed temperature, pressure and distribution
  ratios.
- **Validity regime**: The physical vapor fraction lies in `[0,1]`, inside the
  positive-denominator interval.
- **Failure modes**: If all ratios equal one, the residual vanishes for every vapor fraction.
- **Regime-independent results**: The pole-free set is convex by affinity of each denominator.
-/
@[expose] public section
namespace Chemlib.ChemicalEngineering.FlashCalculation

open scoped BigOperators
open Set
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Component material-balance denominator at vapor fraction `β`. -/
def denominator (k β : ℝ) : ℝ := 1 + β * (k - 1)

/-- Vapor fractions giving strictly positive denominators for every component. -/
def poleFreeInterval (K : ι → ℝ) : Set ℝ := {β | ∀ i, 0 < denominator (K i) β}

/-- Liquid mole fraction recovered from the feed balance. -/
def liquid (z K : ι → ℝ) (β : ℝ) (i : ι) : ℝ := z i / denominator (K i) β

/-- Vapor mole fraction from the equilibrium distribution ratio. -/
def vapor (z K : ι → ℝ) (β : ℝ) (i : ι) : ℝ := K i * z i / denominator (K i) β

/-- Rachford–Rice residual for the vapor fraction. -/
def rachfordRice (z K : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, z i * (K i - 1) / denominator (K i) β

variable {z K : ι → ℝ} {β : ℝ}

omit [Fintype ι] in
/-- The lower end is determined by ratios above one and the upper end by
ratios below one. A unit ratio imposes no constraint. -/
theorem mem_poleFreeInterval_iff :
    β ∈ poleFreeInterval K ↔
      (∀ i, 1 < K i → -1 / (K i - 1) < β) ∧
      (∀ i, K i < 1 → β < 1 / (1 - K i)) := by
  constructor
  · intro h
    constructor
    · intro i hi
      apply (div_lt_iff₀ (sub_pos.mpr hi)).2
      linarith [show 0 < 1 + β * (K i - 1) from h i]
    · intro i hi
      apply (lt_div_iff₀ (sub_pos.mpr hi)).2
      linarith [show 0 < 1 + β * (K i - 1) from h i]
  · rintro ⟨lo, hi⟩ i
    unfold denominator
    rcases lt_trichotomy (K i) 1 with h | h | h
    · have := (lt_div_iff₀ (sub_pos.mpr h)).1 (hi i h)
      linarith
    · simp [h]
    · linarith [(div_lt_iff₀ (sub_pos.mpr h)).1 (lo i h)]

omit [Fintype ι] in
/-- For finitely many components the strict denominator constraints define an open set. -/
theorem poleFreeInterval_isOpen [Finite ι] : IsOpen (poleFreeInterval K) := by
  change IsOpen {b : ℝ | ∀ i, 0 < denominator (K i) b}
  rw [show {b : ℝ | ∀ i, 0 < denominator (K i) b} =
    ⋂ i, {b : ℝ | 0 < denominator (K i) b} by ext; simp]
  exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (by unfold denominator; fun_prop)

omit [Fintype ι] in
/-- Affine denominators stay positive along segments between admissible fractions. -/
theorem poleFreeInterval_convex : Convex ℝ (poleFreeInterval K) := by
  intro x hx y hy a b ha hb hab i
  change 0 < denominator (K i) (a * x + b * y)
  have he : denominator (K i) (a * x + b * y) =
      a * denominator (K i) x + b * denominator (K i) y := by
    unfold denominator
    linarith
  rw [he]
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h, zero_add] at hab
    simpa [← h, hab] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

omit [Fintype ι] in
/-- Positive ratios put every physical vapor fraction inside the pole-free interval. -/
theorem unitInterval_subset_poleFreeInterval (hK : ∀ i, 0 < K i) :
    Icc 0 1 ⊆ poleFreeInterval K := by
  intro b hb i
  unfold denominator
  rcases eq_or_lt_of_le hb.1 with h | h
  · simp [← h]
  · nlinarith only [hb.2, mul_pos h (hK i)]

omit [Fintype ι] in
/-- Solving the component material balance and phase equilibrium, in both directions. -/
theorem component_balance_iff (hβ : β ∈ poleFreeInterval K) (i : ι) (x y : ℝ) :
    (z i = (1 - β) * x + β * y ∧ y = K i * x) ↔
      x = liquid z K β i ∧ y = vapor z K β i := by
  have hd := (hβ i).ne'
  unfold liquid vapor
  constructor
  · rintro ⟨bal, rfl⟩
    have hx : x = z i / denominator (K i) β :=
      (eq_div_iff hd).2 (by unfold denominator; linarith)
    exact ⟨hx, by rw [hx, mul_div_assoc]⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hd]
      unfold denominator
      ring
    · ring

/-- The residual equals the difference in the two phase totals. Their
weighted average equals the normalized feed, including at either endpoint. -/
theorem phase_normalization_iff (hz : ∑ i, z i = 1) (hβ : β ∈ poleFreeInterval K) :
    ((∑ i, liquid z K β i) = 1 ∧ (∑ i, vapor z K β i) = 1) ↔ rachfordRice z K β = 0 := by
  have bal := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => ((component_balance_iff (z := z) hβ i _ _).2 ⟨rfl, rfl⟩).1)
  rw [hz, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at bal
  have diff : rachfordRice z K β = (∑ i, vapor z K β i) - ∑ i, liquid z K β i := by
    rw [rachfordRice, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold vapor liquid; ring
  rw [diff, sub_eq_zero]
  constructor
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
  · intro h
    rw [h] at bal ⊢
    constructor <;> linarith

/-- Differentiating the residual gives a negative sum of weighted squared ratios. -/
theorem rachfordRice_hasDerivAt (hβ : β ∈ poleFreeInterval K) :
    HasDerivAt (rachfordRice z K)
      (-(∑ i, z i * (K i - 1)^2 / (denominator (K i) β)^2)) β := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hd : HasDerivAt (denominator (K i)) (K i - 1) β := by
    unfold denominator
    simpa only [one_mul, id_eq] using (((hasDerivAt_id β).mul_const (K i - 1)).const_add 1)
  convert (hasDerivAt_const β (z i * (K i - 1))).div hd (hβ i).ne' using 1
  ring

/-- A nonunit distribution ratio makes the residual derivative strictly negative. -/
theorem rachfordRice_deriv_neg (hz : ∀ i, 0 < z i) (hn : ∃ i, K i ≠ 1)
    (hβ : β ∈ poleFreeInterval K) : deriv (rachfordRice z K) β < 0 := by
  rw [(rachfordRice_hasDerivAt hβ).deriv, neg_lt_zero]
  obtain ⟨j, hj⟩ := hn
  exact Finset.sum_pos' (fun i _ => div_nonneg (mul_nonneg (hz i).le (sq_nonneg _)) (sq_nonneg _))
    ⟨j, Finset.mem_univ _, div_pos (mul_pos (hz j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)))
      (sq_pos_of_pos (hβ j))⟩

private theorem continuousOn_rachfordRice : ContinuousOn (rachfordRice z K) (poleFreeInterval K) :=
  fun _ hb => (rachfordRice_hasDerivAt hb).continuousAt.continuousWithinAt

/-- The residual decreases strictly throughout the pole-free interval. -/
theorem rachfordRice_strictAntiOn (hz : ∀ i, 0 < z i) (hn : ∃ i, K i ≠ 1) :
    StrictAntiOn (rachfordRice z K) (poleFreeInterval K) :=
  strictAntiOn_of_deriv_neg poleFreeInterval_convex continuousOn_rachfordRice
    fun _ hb => rachfordRice_deriv_neg hz hn (interior_subset hb)

/-- At zero vapor fraction the residual measures the excess of the bubble sum over one. -/
theorem rachfordRice_zero (hz : ∑ i, z i = 1) :
    rachfordRice z K 0 = (∑ i, z i * K i) - 1 := by
  simp [rachfordRice, denominator, mul_sub, Finset.sum_sub_distrib, hz]

/-- At unit vapor fraction the residual is one minus the dew sum. -/
theorem rachfordRice_one (hz : ∑ i, z i = 1) (hK : ∀ i, 0 < K i) :
    rachfordRice z K 1 = 1 - ∑ i, z i / K i := by
  calc
    _ = ∑ i, (z i - z i / K i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hd : denominator (K i) 1 = K i := by unfold denominator; ring
      rw [hd]
      field_simp [(hK i).ne']
    _ = _ := by rw [Finset.sum_sub_distrib, hz]

/-- At an ideal-mixture bubble or dew point, the upstream pressure equations
give exactly the corresponding endpoint root with ratio saturation/total pressure. -/
theorem bubble_dew_endpoint_roots (m : BubbleDewPoint.ModelAssumptions ι) :
    rachfordRice m.x (fun i => m.sat i / m.P) 0 = 0 ∧
    rachfordRice m.y (fun i => m.sat i / m.P) 1 = 0 := by
  constructor
  · rw [rachfordRice_zero m.liquid_sum]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, BubbleDewPoint.bubble_equation, div_self m.pressure_pos.ne', sub_self]
  · rw [rachfordRice_one m.vapor_sum (fun i => div_pos (m.sat_pos i) m.pressure_pos)]
    simp_rw [div_div_eq_mul_div]
    rw [BubbleDewPoint.dew_equation, sub_self]

/-- If all ratios equal one, every vapor fraction solves the balance. -/
theorem rachfordRice_eq_zero_of_unit_ratios (h : ∀ i, K i = 1) :
    rachfordRice z K β = 0 := by simp [rachfordRice, h]

/-- The two weak endpoint inequalities characterize a unique physical root. -/
theorem unique_closed_root_iff (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) (hn : ∃ i, K i ≠ 1) :
    (∃! b, b ∈ Icc 0 1 ∧ rachfordRice z K b = 0) ↔
      1 ≤ (∑ i, z i * K i) ∧ 1 ≤ ∑ i, z i / K i := by
  have sub := unitInterval_subset_poleFreeInterval hK
  have anti := (rachfordRice_strictAntiOn hz hn).mono sub
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have endpoints := rachfordRice_zero (K := K) hsum
  have dew := rachfordRice_one hsum hK
  constructor
  · rintro ⟨b, ⟨hb, root⟩, _⟩
    exact ⟨by linarith [anti.antitoneOn h0 hb hb.1], by linarith [anti.antitoneOn hb h1 hb.2]⟩
  · rintro ⟨bubble, hd⟩
    obtain ⟨b, hb, root⟩ := intermediate_value_Icc' zero_le_one
      (continuousOn_rachfordRice.mono sub) (show 0 ∈ Icc (rachfordRice z K 1)
        (rachfordRice z K 0) from ⟨by linarith, by linarith⟩)
    exact ⟨b, ⟨hb, root⟩, fun _ h => anti.injOn h.1 hb (h.2.trans root.symm)⟩

/-- The two strict endpoint inequalities characterize a unique interior root. -/
theorem unique_interior_root_iff (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) (hn : ∃ i, K i ≠ 1) :
    (∃! b, b ∈ Ioo 0 1 ∧ rachfordRice z K b = 0) ↔
      1 < (∑ i, z i * K i) ∧ 1 < ∑ i, z i / K i := by
  have sub := unitInterval_subset_poleFreeInterval hK
  have anti := (rachfordRice_strictAntiOn hz hn).mono sub
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have endpoints := rachfordRice_zero (K := K) hsum
  have dew := rachfordRice_one hsum hK
  constructor
  · rintro ⟨b, ⟨hb, root⟩, _⟩
    have hc := Ioo_subset_Icc_self hb
    exact ⟨by linarith [anti h0 hc hb.1], by linarith [anti hc h1 hb.2]⟩
  · rintro ⟨bubble, hd⟩
    obtain ⟨b, hb, root⟩ := intermediate_value_Ioo' zero_le_one
      (continuousOn_rachfordRice.mono sub) (show 0 ∈ Ioo (rachfordRice z K 1)
        (rachfordRice z K 0) from ⟨by linarith, by linarith⟩)
    exact ⟨b, ⟨hb, root⟩, fun _ h => anti.injOn (Ioo_subset_Icc_self h.1)
      (Ioo_subset_Icc_self hb) (h.2.trans root.symm)⟩

/-- Binary flash root expressed in terms of the light feed fraction and the two ratios. -/
def binaryVaporFraction (light heavy u : ℝ) : ℝ :=
  (u * (light - heavy) + heavy - 1) / ((light - 1) * (1 - heavy))

/-- Clearing the two positive denominators gives a linear equation in β.
The two feed fractions are u and 1 − u. -/
theorem binary_root_iff {light heavy u : ℝ} (hl : 1 < light) (hh : heavy < 1)
    (hp : 0 < heavy) (hb : β ∈ Icc 0 1) :
    rachfordRice (fun i : Bool => if i then u else 1 - u)
      (fun i : Bool => if i then light else heavy) β = 0 ↔
      β = binaryVaporFraction light heavy u := by
  have hd := unitInterval_subset_poleFreeInterval
    (K := fun i : Bool => if i then light else heavy)
    (by intro i; cases i <;> simp [hp, zero_lt_one.trans hl]) hb
  have dl : denominator light β ≠ 0 := (hd true).ne'
  have dh : denominator heavy β ≠ 0 := (hd false).ne'
  simp only [rachfordRice, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [binaryVaporFraction, eq_div_iff (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh)).ne']
  field_simp [dl, dh]
  unfold denominator
  constructor <;> intro h <;> linarith only [h]

/-- Increasing the light fraction raises the binary vapor fraction. -/
theorem binaryVaporFraction_strictMono {light heavy : ℝ} (hl : 1 < light) (hh : heavy < 1) :
    StrictMono (binaryVaporFraction light heavy) := by
  intro u v huv
  exact (div_lt_div_iff_of_pos_right (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh))).2
    (by linarith [mul_lt_mul_of_pos_right huv (sub_pos.mpr (hh.trans hl))])

open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations.Premises

/-- At the bubble endpoint the residual compares Raoult pressure with ideal vapour pressure. -/
theorem bubble_residual_ideal_volume (t : ThermalState) {V : ℝ} (hv : 0 < V)
    (hz : ∑ i, z i = 1) (sat : ι → ℝ) :
    rachfordRice z (fun i =>
      sat i / EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V) 0 =
      (∑ i, z i * sat i) * V / (t.R * t.T) - 1 := by
  rw [rachfordRice_zero hz, Finset.sum_mul, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [idealGas_pressure_ofGasConstant]
  field_simp [t.R_pos.ne', t.T_pos.ne']

/-- At the dew endpoint the residual measures the relative excess over the dew volume. -/
theorem dew_residual_ideal_volume (t : ThermalState) {V : ℝ} (hv : 0 < V)
    (hz : ∑ i, z i = 1) {sat : ι → ℝ} (hs : ∀ i, 0 < sat i) :
    rachfordRice z (fun i =>
      sat i / EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V) 1 =
      1 - (∑ i, z i / sat i) * (t.R * t.T) / V := by
  simp only [idealGas_pressure_ofGasConstant]
  rw [rachfordRice_one hz (fun i => div_pos (hs i) (div_pos (mul_pos t.R_pos t.T_pos) hv)),
    Finset.sum_mul, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(hs i).ne', t.R_pos.ne', t.T_pos.ne']

/-- A unique two-phase split occurs between the ideal bubble and dew volume bounds. -/
theorem unique_flash_ideal_volume_iff (t : ThermalState) {V : ℝ} (hv : 0 < V)
    (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1) {sat : ι → ℝ} (hs : ∀ i, 0 < sat i)
    (hn : ∃ i, sat i / (t.R * t.T / V) ≠ 1) :
    (∃! b, b ∈ Ioo 0 1 ∧ rachfordRice z (fun i =>
      sat i / EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V) b = 0) ↔
      t.R * t.T < (∑ i, z i * sat i) * V ∧ V < (∑ i, z i / sat i) * (t.R * t.T) := by
  have hrt := mul_pos t.R_pos t.T_pos
  have hK := fun i => div_pos (hs i) (div_pos hrt hv)
  have hb := bubble_residual_ideal_volume t hv hsum sat
  have hd := dew_residual_ideal_volume t hv hsum hs
  simp only [idealGas_pressure_ofGasConstant] at hb hd ⊢
  rw [rachfordRice_zero hsum, sub_left_inj] at hb
  rw [rachfordRice_one hsum hK, sub_right_inj] at hd
  rw [unique_interior_root_iff hz hsum hK hn, hb, hd, lt_div_iff₀ hrt,
    lt_div_iff₀ hv, one_mul, one_mul]

variable [DecidableEq ι]

/-- Move δ of the feed from component j to component i. -/
def transferFeed (z : ι → ℝ) (i j : ι) (δ : ℝ) (k : ι) : ℝ :=
  z k + (if k = i then δ else 0) - (if k = j then δ else 0)

/-- An available transfer preserves positivity and normalization of the feed. -/
theorem transferFeed_model (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1)
    {i j : ι} {δ : ℝ} (hδ : 0 < δ) (havail : δ < z j) :
    (∀ k, 0 < transferFeed z i j δ k) ∧ ∑ k, transferFeed z i j δ k = 1 := by
  constructor
  · intro k
    unfold transferFeed
    by_cases hj : k = j
    · subst k
      split <;> simp <;> linarith
    · simp [hj]
      split <;> linarith [hz k]
  · simp [transferFeed, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]

/-- Exact residual change, valid throughout the positive-denominator interval. -/
theorem transfer_residual_change (i j : ι) (δ : ℝ) (hb : β ∈ poleFreeInterval K) :
    rachfordRice (transferFeed z i j δ) K β - rachfordRice z K β =
      δ * (K i - K j) / (denominator (K i) β * denominator (K j) β) := by
  let w := fun k => (K k - 1) / denominator (K k) β
  have diff : rachfordRice (transferFeed z i j δ) K β - rachfordRice z K β =
      ∑ k, ((if k = i then δ * w k else 0) - (if k = j then δ * w k else 0)) := by
    rw [rachfordRice, rachfordRice, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [transferFeed, w, mul_div_assoc]
    split <;> split <;> ring
  rw [diff, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, w]
  field_simp [(hb i).ne', (hb j).ne']
  unfold denominator
  ring

/-- Enriching a more volatile component makes the residual positive at the old root. -/
theorem transfer_residual_pos_at_root {i j : ι} {δ : ℝ} (hδ : 0 < δ) (hK : K j < K i)
    (hb : β ∈ poleFreeInterval K) (root : rachfordRice z K β = 0) :
    0 < rachfordRice (transferFeed z i j δ) K β := by
  have h := transfer_residual_change (z := z) i j δ hb
  rw [root, sub_zero] at h
  rw [h]
  exact div_pos (mul_pos hδ (sub_pos.mpr hK)) (mul_pos (hb i) (hb j))

/-- If the enriched feed still passes the dew inequality, its unique physical
root lies strictly above the original root. The bubble inequality follows from
the positive residual at the original root. -/
theorem transfer_increases_vapor_fraction (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1)
    (hpos : ∀ i, 0 < K i) {i j : ι} {δ : ℝ}
    (hδ : 0 < δ) (havail : δ < z j) (hK : K j < K i) (hb : β ∈ Icc 0 1)
    (root : rachfordRice z K β = 0) (dew : 1 ≤ ∑ k, transferFeed z i j δ k / K k) :
    (∃! b, b ∈ Icc 0 1 ∧ rachfordRice (transferFeed z i j δ) K b = 0) ∧
    ∀ b ∈ Icc 0 1, rachfordRice (transferFeed z i j δ) K b = 0 → β < b := by
  obtain ⟨hz', hsum'⟩ := transferFeed_model hz hsum hδ havail (i := i)
  have hn : ∃ k, K k ≠ 1 := by
    by_contra! h
    simp only [h, lt_self_iff_false] at hK
  have sub := unitInterval_subset_poleFreeInterval hpos
  have anti := ((rachfordRice_strictAntiOn hz' hn).mono sub).antitoneOn
  have pos := transfer_residual_pos_at_root hδ hK (sub hb) root
  constructor
  · apply (unique_closed_root_iff hz' hsum' hpos hn).2
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h := anti h0 hb hb.1
    rw [rachfordRice_zero hsum'] at h
    exact ⟨by linarith, dew⟩
  · intro b hmem hroot
    by_contra! h
    linarith [anti hmem hb h]

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Vapour molar flow from the flash fraction and feed. -/
noncomputable def vapourFlow
    (fraction : Quantity Dimensionless)
    (feed : Quantity (base .amount - base .time)) :
    Quantity (base .amount - base .time) :=
  Quantity.cast (by dim_eq) (fraction * feed)

/-- SI reading of vapour molar flow from the flash fraction and feed. -/
@[chemlib_simp] theorem vapourFlow_value
    (fraction : Quantity Dimensionless)
    (feed : Quantity (base .amount - base .time)) :
    (vapourFlow fraction feed).value =
      fraction.value * feed.value := by
  unfold vapourFlow
  chemlib_units

/-- Coherent unit conversion for vapour molar flow from the flash fraction and feed. -/
@[chemlib_simp] theorem vapourFlow_toUnits (u : UnitScale)
    (fraction : Quantity Dimensionless)
    (feed : Quantity (base .amount - base .time)) :
    toUnits u (vapourFlow fraction feed) =
      toUnits u fraction * toUnits u feed := by
  simp only [vapourFlow, toUnits_cast, toUnits_mul]

/-- The two outlet molar flows conserve feed at every flash fraction. -/
theorem flash_balance (β : Quantity Dimensionless) (feed : Quantity (base .amount - base .time)) :
    vapourFlow β feed + vapourFlow (Quantity.one - β) feed = feed := by
  chemlib_units

open Chemlib.Foundations

/-- A linear readout commutes with partitioning between liquid and vapor. -/
theorem vapor_readout {A : Type*} [LinearTransportLaw A] (a : A)
    {ι : Type*} (z K : ι → ℝ) (b : ℝ) (i : ι) :
    LinearTransportLaw.J a (vapor z K b i) =
      K i * LinearTransportLaw.J a (liquid z K b i) := by
  rw [vapor, liquid, mul_div_assoc, LinearTransportLaw.flux_smul]

/-- Higher equilibrium conversion increases vapor fraction when product is the light key. -/
theorem reactive_flash_mono {l h : ℝ} (hl : 1 < l) (hh : h < 1) :
    StrictMonoOn (fun k => binaryVaporFraction l h (EquilibriumConversion.equilibriumConversion k))
      (Set.Ioi 0) :=
  fun _ hx _ hy hxy => binaryVaporFraction_strictMono hl hh
    (EquilibriumConversion.equilibriumConversion_strictMonoOn hx hy hxy)

end Chemlib.ChemicalEngineering.FlashCalculation
