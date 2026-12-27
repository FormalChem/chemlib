module
public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Biochemistry.KineticProofreading
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Kinetics.ArrheniusLaw
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-!
# Enzyme temperature optima

The observable is the instantaneous catalytic activity after an isothermal
exposure of duration t. Catalysis and irreversible first-order loss each have
one Arrhenius rate. The surviving fraction solves the time-domain loss law
and starts at one. The temperature derivative changes sign exactly when
t * Ed * kd(T) crosses Ea. Since kd(T) ranges strictly between zero and Ad
at finite positive temperatures, the existence criterion is Ea < t * Ad * Ed.
Comparing the two activation energies alone is neither necessary nor sufficient.

For comparison, a loss rate linear in absolute temperature gives a surviving
fraction exp(-k*t*T) and a peak for every positive catalytic activation energy
at positive exposure and loss slope. Both models exclude aggregation and
multiple inactivation pathways. The equilibrium folded fraction and the
time-averaged assay signal are different observables.

For background see A. Cornish-Bowden, Fundamentals of Enzyme Kinetics
(4th ed., 2012), "Temperature Effects on Enzyme Activity".

## Physical scope

The Arrhenius model assumes positive absolute temperature, gas constant,
prefactors and activation energies, with nonnegative exposure time.
The linear loss model requires a positive loss slope and exposure time
for a finite optimum.

## ModelAssumptions

- **Premise structure**: `EnzymeThermalModel` fixes both Arrhenius prefactors and energies, the gas
  constant, exposure time and linear loss slope.
- **Physical idealizations**: Catalysis acts on surviving enzyme. The two loss laws describe
  separate experiments.
- **Validity regime**: Compare positive temperatures after nonnegative exposure. Linear loss
  needs positive exposure for a peak.
- **Failure modes**: At zero exposure there is no peak. Arrhenius loss also fails to give a peak
  when `t * Ad * Ed ≤ Ea` at positive exposure.
- **Regime-independent results**: `survival_initial_and_hasDerivAt` holds for all real rates and
  times.
-/
@[expose] public section
namespace Chemlib.Biochemistry.EnzymeTemperatureOptimum

open Chemlib.Kinetics.ArrheniusLaw Set

noncomputable section

/-- Finite positive temperature with strictly larger activity than every competitor. -/
def IsStrictOptimum (v : ℝ → ℝ) (u : ℝ) : Prop := 0 < u ∧ ∀ T, 0 < T → T ≠ u → v T < v u

/-- Strict increase up to the optimum, strict decrease afterwards, and global optimality. -/
def BellShapedAt (v : ℝ → ℝ) (u : ℝ) : Prop :=
  StrictMonoOn v (Ioc 0 u) ∧ StrictAntiOn v (Ici u) ∧ IsStrictOptimum v u

/-- Fraction that remains active after a constant first-order loss rate d acts for time t. -/
def survival (d t : ℝ) : ℝ := Real.exp (-t * d)

/-- Activity after exposure with first-order Arrhenius inactivation. -/
def irreversibleActivity (Ac Ea Ad Ed R t T : ℝ) : ℝ :=
  arrhenius Ac Ea R T * survival (arrhenius Ad Ed R T) t

/-- Closed form on the parameter region where the optimum exists. -/
def irreversibleOptimum (Ea Ad Ed R t : ℝ) : ℝ := Ed / (R * Real.log (t * Ad * Ed / Ea))

/-- Activity with an inactivation rate proportional to absolute temperature. -/
def linearActivity (Ac Ea R k t T : ℝ) : ℝ := arrhenius Ac Ea R T * survival (k * T) t

/-- Temperature at which catalytic gain balances linear inactivation. -/
def linearOptimum (Ea R k t : ℝ) : ℝ := Real.sqrt (Ea / (R * (t * k)))

private theorem bell_of_slopes {v : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hc : ContinuousOn v (Ioi 0))
    (hl : ∀ T, 0 < T → T < u → 0 < deriv v T)
    (hr : ∀ T, u < T → deriv v T < 0) : BellShapedAt v u := by
  have up : StrictMonoOn v (Ioc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..) (hc.mono fun _ h => h.1)
    rw [interior_Ioc]
    exact fun T h => hl T h.1 h.2
  have down : StrictAntiOn v (Ici u) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono fun _ h => hu.trans_le h)
    rw [interior_Ici]
    exact fun T h => hr T h
  refine ⟨up, down, hu, fun T hT hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact up ⟨hT, h.le⟩ ⟨hu, le_rfl⟩ h
  · exact down (Set.mem_Ici.mpr (le_refl u)) h.le h

private theorem unique_of_bell {v : ℝ → ℝ} {u : ℝ} (h : BellShapedAt v u) :
    ∃! T, IsStrictOptimum v T := by
  refine ⟨u, h.2.2, fun T hT => ?_⟩
  by_contra hn
  exact (h.2.2.2 T hT.1 hn).asymm (hT.2 u h.2.2.1 (Ne.symm hn))

variable {Ac Ea Ad Ed R t k T : ℝ}

/-- Survival starts at unity and obeys first-order decay. -/
theorem survival_initial_and_hasDerivAt (d t : ℝ) :
    survival d 0 = 1 ∧ HasDerivAt (survival d) (-d * survival d t) t := by
  refine ⟨by simp [survival], ?_⟩
  change HasDerivAt (fun s => Real.exp (-s * d)) _ t
  simpa [survival, mul_comm] using (((hasDerivAt_id t).neg.mul_const d).exp)

/-- The temperature derivative compares catalytic activation with accumulated damage. -/
theorem irreversibleActivity_hasDerivAt (hAc : 0 < Ac) (hAd : 0 < Ad) (hR : 0 < R)
    (hT : 0 < T) :
    HasDerivAt (irreversibleActivity Ac Ea Ad Ed R t)
      (irreversibleActivity Ac Ea Ad Ed R t T / (R * T ^ 2) *
        (Ea - t * Ed * arrhenius Ad Ed R T)) T := by
  have hd := arrhenius_hasDerivAt (Ea := Ed) hAd hR hT
  apply ((arrhenius_hasDerivAt (Ea := Ea) hAc hR hT).fun_mul
    ((hd.const_mul (-t)).exp)).congr_deriv
  unfold irreversibleActivity survival
  ring

private theorem irreversible_pos (hAc : 0 < Ac) :
    0 < irreversibleActivity Ac Ea Ad Ed R t T :=
  mul_pos (arrhenius_pos hAc) (Real.exp_pos _)

private theorem log_ratio_pos (hEa : 0 < Ea) (hpeak : Ea < t * Ad * Ed) :
    0 < Real.log (t * Ad * Ed / Ea) :=
  Real.log_pos ((one_lt_div hEa).2 hpeak)

/-- At the closed-form optimum the catalytic and loss terms balance. -/
theorem irreversibleOptimum_balance (hEa : 0 < Ea) (hEd : 0 < Ed) (hR : 0 < R)
    (hpeak : Ea < t * Ad * Ed) :
    0 < irreversibleOptimum Ea Ad Ed R t ∧
      t * Ed * arrhenius Ad Ed R (irreversibleOptimum Ea Ad Ed R t) = Ea := by
  have hlog := log_ratio_pos hEa hpeak
  refine ⟨div_pos hEd (mul_pos hR hlog), ?_⟩
  have hratio := div_pos (hEa.trans hpeak) hEa
  have hexp : Ed / (R * irreversibleOptimum Ea Ad Ed R t) = Real.log (t * Ad * Ed / Ea) := by
    unfold irreversibleOptimum
    field_simp
  rw [arrhenius, hexp, Real.exp_neg, Real.exp_log hratio]
  have hn := (hEa.trans hpeak).ne'
  have ht := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hAd := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  field_simp [ht, hAd]

/-- Activity rises then falls when the accumulated loss can offset activation. -/
theorem irreversibleActivity_bellShaped (hAc : 0 < Ac) (hEa : 0 < Ea) (hAd : 0 < Ad)
    (hEd : 0 < Ed) (hR : 0 < R) (hpeak : Ea < t * Ad * Ed) :
    BellShapedAt (irreversibleActivity Ac Ea Ad Ed R t) (irreversibleOptimum Ea Ad Ed R t) := by
  obtain ⟨hu, hbalance⟩ := irreversibleOptimum_balance hEa hEd hR hpeak
  have ht : 0 < t := by
    by_contra! hn
    exact (hEa.trans hpeak).not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hn hAd.le) hEd.le)
  have hmono := arrhenius_strictMonoOn_of_pos hAd hEd hR
  apply bell_of_slopes hu
  · exact fun _ hT =>
      (irreversibleActivity_hasDerivAt hAc hAd hR hT).continuousAt.continuousWithinAt
  · intro T hT hlt
    rw [(irreversibleActivity_hasDerivAt hAc hAd hR hT).deriv]
    apply mul_pos (div_pos (irreversible_pos hAc) (by positivity)) (sub_pos.mpr ?_)
    exact (mul_lt_mul_of_pos_left (hmono hT hu hlt) (mul_pos ht hEd)).trans_eq hbalance
  · intro T hlt
    rw [(irreversibleActivity_hasDerivAt hAc hAd hR (hu.trans hlt)).deriv]
    apply mul_neg_of_pos_of_neg (div_pos (irreversible_pos hAc) (mul_pos hR (sq_pos_of_pos
      (hu.trans hlt)))) (sub_neg.mpr ?_)
    exact hbalance.symm.trans_lt (mul_lt_mul_of_pos_left (hmono hu (hu.trans hlt) hlt)
      (mul_pos ht hEd))

/-- At and below the critical exposure, every finite temperature has positive slope. -/
theorem irreversibleActivity_no_peak (hAc : 0 < Ac) (hEa : 0 < Ea) (hAd : 0 < Ad)
    (hEd : 0 < Ed) (hR : 0 < R) (ht : 0 ≤ t) (h : t * Ad * Ed ≤ Ea) :
    StrictMonoOn (irreversibleActivity Ac Ea Ad Ed R t) (Ioi 0) ∧
      ∀ T, 0 < T → ¬ IsLocalMax (irreversibleActivity Ac Ea Ad Ed R t) T := by
  have slope (T : ℝ) (hT : 0 < T) : 0 < deriv (irreversibleActivity Ac Ea Ad Ed R t) T := by
    rw [(irreversibleActivity_hasDerivAt hAc hAd hR hT).deriv]
    apply mul_pos (div_pos (irreversible_pos hAc) (by positivity)) (sub_pos.mpr ?_)
    rcases ht.eq_or_lt with hz | hp
    · simpa [← hz] using hEa
    · calc t * Ed * arrhenius Ad Ed R T < t * Ed * Ad :=
             mul_lt_mul_of_pos_left (arrhenius_lt_preExp hAd hEd hR hT) (mul_pos hp hEd)
           _ = t * Ad * Ed := by ring
           _ ≤ Ea := h
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hT => (irreversibleActivity_hasDerivAt hAc hAd hR hT).continuousAt.continuousWithinAt)
    (fun T hT => slope T (interior_subset hT)), ?_⟩
  exact fun T hT hm => (slope T hT).ne' hm.deriv_eq_zero

/-- A unique finite optimum exists exactly above the exposure threshold. -/
theorem irreversibleActivity_unique_optimum_iff (hAc : 0 < Ac) (hEa : 0 < Ea)
    (hAd : 0 < Ad) (hEd : 0 < Ed) (hR : 0 < R) (ht : 0 ≤ t) :
    (∃! T, IsStrictOptimum (irreversibleActivity Ac Ea Ad Ed R t) T) ↔ Ea < t * Ad * Ed := by
  refine ⟨?_, fun hp => unique_of_bell (irreversibleActivity_bellShaped hAc hEa hAd hEd hR hp)⟩
  rintro ⟨T, hT, _⟩
  by_contra! hn
  have hm := (irreversibleActivity_no_peak hAc hEa hAd hEd hR ht hn).1
  have hh : T < T + 1 := by linarith
  exact (hm hT.1 (hT.1.trans hh) hh).asymm (hT.2 _ (hT.1.trans hh) hh.ne')

/-- With Ac, R and t fixed at one, (Ea, Ed, Ad) = (1, 2, 1/4) gives no local
maximum, whereas (2, 1, 4) gives a unique strict global optimum. -/
theorem irreversibleActivity_energy_comparison_counterexamples :
    (∀ T, 0 < T → ¬ IsLocalMax (irreversibleActivity 1 1 (1 / 4) 2 1 1) T) ∧
      (∃! T, IsStrictOptimum (irreversibleActivity 1 2 4 1 1 1) T) := by
  constructor
  · apply (irreversibleActivity_no_peak (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · rw [irreversibleActivity_unique_optimum_iff] <;> norm_num

private theorem optimum_lt_of_exposure_lt {t' Ad' : ℝ} (hEa : 0 < Ea)
    (hEd : 0 < Ed) (hR : 0 < R) (hp : Ea < t * Ad * Ed) (h : t * Ad < t' * Ad') :
    irreversibleOptimum Ea Ad' Ed R t' < irreversibleOptimum Ea Ad Ed R t := by
  apply div_lt_div_of_pos_left hEd (mul_pos hR (log_ratio_pos hEa hp))
  apply mul_lt_mul_of_pos_left _ hR
  exact Real.log_lt_log (div_pos (hEa.trans hp) hEa)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hEd) hEa)

/-- Longer exposure lowers the optimum wherever it exists. -/
theorem irreversibleOptimum_strictAnti_time (hEa : 0 < Ea) (hAd : 0 < Ad)
    (hEd : 0 < Ed) (hR : 0 < R) :
    StrictAntiOn (irreversibleOptimum Ea Ad Ed R) {s | Ea < s * Ad * Ed} :=
  fun _ hs _ _ h => optimum_lt_of_exposure_lt hEa hEd hR hs (mul_lt_mul_of_pos_right h hAd)

/-- A larger loss prefactor lowers the optimum wherever it exists. -/
theorem irreversibleOptimum_strictAnti_rate (hEa : 0 < Ea) (ht : 0 < t)
    (hEd : 0 < Ed) (hR : 0 < R) :
    StrictAntiOn (fun d => irreversibleOptimum Ea d Ed R t) {d | Ea < t * d * Ed} :=
  fun _ hd _ _ h => optimum_lt_of_exposure_lt hEa hEd hR hd (mul_lt_mul_of_pos_left h ht)

/-- Linear thermal loss gives a quadratic temperature term in the derivative. -/
theorem linearActivity_hasDerivAt (hAc : 0 < Ac) (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (linearActivity Ac Ea R k t)
      (linearActivity Ac Ea R k t T / (R * T ^ 2) * (Ea - R * (t * k) * T ^ 2)) T := by
  have h := ((((hasDerivAt_id T).const_mul k).const_mul (-t)).exp)
  apply ((arrhenius_hasDerivAt (Ea := Ea) hAc hR hT).fun_mul h).congr_deriv
  unfold linearActivity survival
  dsimp
  field_simp
  ring

/-- The positive optimum balances catalytic activation and linear thermal loss. -/
theorem linearOptimum_balance (hEa : 0 < Ea) (hR : 0 < R) (hk : 0 < k) (ht : 0 < t) :
    0 < linearOptimum Ea R k t ∧ R * (t * k) * linearOptimum Ea R k t ^ 2 = Ea := by
  have hden := mul_pos hR (mul_pos ht hk)
  refine ⟨Real.sqrt_pos.2 (div_pos hEa hden), ?_⟩
  rw [linearOptimum, Real.sq_sqrt (div_nonneg hEa.le hden.le)]
  field_simp

private theorem linear_pos (hAc : 0 < Ac) : 0 < linearActivity Ac Ea R k t T :=
  mul_pos (arrhenius_pos hAc) (Real.exp_pos _)

/-- Linear loss yields a peak with strictly increasing and decreasing sides. -/
theorem linearActivity_bellShaped (hAc : 0 < Ac) (hEa : 0 < Ea) (hR : 0 < R)
    (hk : 0 < k) (ht : 0 < t) :
    BellShapedAt (linearActivity Ac Ea R k t) (linearOptimum Ea R k t) := by
  obtain ⟨hu, hb⟩ := linearOptimum_balance hEa hR hk ht
  have hden := mul_pos hR (mul_pos ht hk)
  apply bell_of_slopes hu
  · exact fun _ hT => (linearActivity_hasDerivAt hAc hR hT).continuousAt.continuousWithinAt
  · intro T hT hlt
    rw [(linearActivity_hasDerivAt hAc hR hT).deriv]
    apply mul_pos (div_pos (linear_pos hAc) (by positivity)) (sub_pos.mpr ?_)
    exact (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hlt) hden).trans_eq hb
  · intro T hlt
    have hT := hu.trans hlt
    rw [(linearActivity_hasDerivAt hAc hR hT).deriv]
    apply mul_neg_of_pos_of_neg (div_pos (linear_pos hAc) (by positivity)) (sub_neg.mpr ?_)
    exact hb.symm.trans_lt (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hlt) hden)

/-- Every positive local maximum occurs at the explicit linear-loss optimum. -/
theorem linearActivity_localMax_iff (hAc : 0 < Ac) (hEa : 0 < Ea) (hR : 0 < R)
    (hk : 0 < k) (ht : 0 < t) (hT : 0 < T) :
    IsLocalMax (linearActivity Ac Ea R k t) T ↔ T = linearOptimum Ea R k t := by
  obtain ⟨hu, hb⟩ := linearOptimum_balance hEa hR hk ht
  constructor
  · intro hm
    have hz := hm.deriv_eq_zero
    rw [(linearActivity_hasDerivAt hAc hR hT).deriv] at hz
    have hv : 0 < linearActivity Ac Ea R k t T / (R * T ^ 2) :=
      div_pos (linear_pos hAc) (by positivity)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hv.ne')
    have hs := mul_left_cancel₀ (mul_pos hR (mul_pos ht hk)).ne' (hb.trans he)
    nlinarith
  · rintro rfl
    apply IsMaxOn.isLocalMax (s := Ioi 0) _ (Ioi_mem_nhds hu)
    apply isMaxOn_iff.mpr
    intro x hx
    rcases eq_or_ne x (linearOptimum Ea R k t) with rfl | h
    · exact le_rfl
    · exact ((linearActivity_bellShaped hAc hEa hR hk ht).2.2.2 x hx h).le

/-- Increasing the slope of thermal loss lowers the optimum temperature. -/
theorem linearOptimum_strictAnti_rate (hEa : 0 < Ea) (hR : 0 < R) (ht : 0 < t) :
    StrictAntiOn (fun d => linearOptimum Ea R d t) (Ioi 0) := by
  intro d hd e _ hde
  have hden := mul_pos hR (mul_pos ht hd)
  exact (Real.sqrt_lt_sqrt_iff_of_pos (div_pos hEa hden)).2
    (div_lt_div_of_pos_left hEa hden (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hde ht) hR))

/-- Longer exposure lowers the linear-loss optimum temperature. -/
theorem linearOptimum_strictAnti_time (hEa : 0 < Ea) (hR : 0 < R) (hk : 0 < k) :
    StrictAntiOn (linearOptimum Ea R k) (Ioi 0) := by
  intro s hs u _ hsu
  have hden := mul_pos hR (mul_pos hs hk)
  exact (Real.sqrt_lt_sqrt_iff_of_pos (div_pos hEa hden)).2
    (div_lt_div_of_pos_left hEa hden (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hsu hk) hR))

/-- Parameters for comparing two isothermal loss laws. -/
structure EnzymeThermalModel where
  /-- Catalytic prefactor in inverse time. -/
  Ac : ℝ
  /-- Catalytic energy barrier per mole. -/
  Ea : ℝ
  /-- Inactivation prefactor in inverse time. -/
  Ad : ℝ
  /-- Inactivation energy barrier per mole. -/
  Ed : ℝ
  /-- Gas constant in molar energy units per kelvin. -/
  R : ℝ
  /-- Exposure duration. -/
  t : ℝ
  /-- Linear loss slope in inverse time per kelvin. -/
  k : ℝ
  /-- Catalysis has a positive rate scale. -/
  Ac_pos : 0 < Ac
  /-- Catalysis has a positive barrier. -/
  Ea_pos : 0 < Ea
  /-- Loss has a positive rate scale. -/
  Ad_pos : 0 < Ad
  /-- Loss has a positive barrier. -/
  Ed_pos : 0 < Ed
  /-- Thermal energy increases with temperature. -/
  R_pos : 0 < R
  /-- The initial assay is included. -/
  t_nonneg : 0 ≤ t
  /-- Linear loss increases with temperature. -/
  k_pos : 0 < k

/-- An exposure above the peak threshold in scaled units. -/
theorem enzymeThermalModel_nonempty : Nonempty EnzymeThermalModel :=
  ⟨⟨1, 1, 2, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩⟩

/-- Exact exposure criterion for a unique optimum over positive temperatures. -/
theorem EnzymeThermalModel.unique_optimum_iff (m : EnzymeThermalModel) :
    (∃! T, IsStrictOptimum (irreversibleActivity m.Ac m.Ea m.Ad m.Ed m.R m.t) T) ↔
      m.Ea < m.t * m.Ad * m.Ed :=
  irreversibleActivity_unique_optimum_iff m.Ac_pos m.Ea_pos m.Ad_pos m.Ed_pos m.R_pos m.t_nonneg

/-- Above threshold, the balance temperature separates the two monotone branches. -/
theorem EnzymeThermalModel.arrhenius_peak (m : EnzymeThermalModel) (h : m.Ea < m.t * m.Ad * m.Ed) :
    BellShapedAt (irreversibleActivity m.Ac m.Ea m.Ad m.Ed m.R m.t)
      (irreversibleOptimum m.Ea m.Ad m.Ed m.R m.t) :=
  irreversibleActivity_bellShaped m.Ac_pos m.Ea_pos m.Ad_pos m.Ed_pos m.R_pos h

/-- Linear loss gives a peak for every strictly positive exposure. -/
theorem EnzymeThermalModel.linear_peak (m : EnzymeThermalModel) (ht : 0 < m.t) :
    BellShapedAt (linearActivity m.Ac m.Ea m.R m.k m.t) (linearOptimum m.Ea m.R m.k m.t) :=
  linearActivity_bellShaped m.Ac_pos m.Ea_pos m.R_pos m.k_pos ht

/-- The Arrhenius exposure threshold holds for any positive molar gas constant. -/
theorem unique_optimum_iff_of_gasConstant (g : Chemlib.Foundations.Premises.GasConstant)
    (hAc : 0 < Ac) (hEa : 0 < Ea) (hAd : 0 < Ad) (hEd : 0 < Ed) (ht : 0 ≤ t) :
    (∃! T, IsStrictOptimum (irreversibleActivity Ac Ea Ad Ed g.R t) T) ↔ Ea < t * Ad * Ed :=
  irreversibleActivity_unique_optimum_iff hAc hEa hAd hEd g.R_pos ht

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Integrated first-order inactivation hazard at fixed temperature. -/
noncomputable def exposure
    (rate : Quantity Frequency) (duration : Quantity (base .time)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (duration * rate)

/-- SI coordinate of the predicted quantity. -/
@[chemlib_simp] theorem exposure_value
    (rate : Quantity Frequency) (duration : Quantity (base .time)) :
    (exposure rate duration).value =
      duration.value * rate.value := by
  unfold exposure
  chemlib_units

/-- The same relation holds in any coherent system of units. -/
@[chemlib_simp] theorem exposure_toUnits (u : UnitScale)
    (rate : Quantity Frequency) (duration : Quantity (base .time)) :
    toUnits u (exposure rate duration) =
      toUnits u duration * toUnits u rate := by simp only [exposure, toUnits_cast, toUnits_mul]

/-- The active fraction is the exponential of the negative integrated hazard. -/
theorem survival_exposure (rate : Quantity Frequency) (duration : Quantity (base .time)) :
    survival rate.value duration.value = Real.exp (-(exposure rate duration).value) := by
  rw [exposure_value, survival, neg_mul]

open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

/-- The catalytic branch before thermal inactivation, with thermal energy as input. -/
noncomputable instance : ActivatedRateLaw EnzymeThermalModel where
  prefactor m := m.Ac
  barrier m := m.Ea
  prefactor_pos m := m.Ac_pos
  rate m rt := arrhenius m.Ac m.Ea 1 rt
  rate_eq m rt _ := by rw [arrhenius, one_mul, neg_div]

/-- Activation is strictly increasing before survival loss is applied. -/
theorem catalytic_increases (m : EnzymeThermalModel) :
    StrictMonoOn (rate m) (Set.Ioi 0) := rate_strictMonoOn_of_barrier_pos m m.Ea_pos

/-- At fixed temperature, the surviving catalytic supply is filtered by every
proofreading step with the same commitment probability. -/
@[chemlib_simp] theorem filtered_activity (m : EnzymeThermalModel)
    (trial : KineticProofreading.Trial) (T : ℝ) (n : ℕ) :
    KineticProofreading.current (irreversibleActivity m.Ac m.Ea m.Ad m.Ed m.R m.t T)
      trial.k trial.off n =
      rate m (m.R * T) * survival (arrhenius m.Ad m.Ed m.R T) m.t *
        Chemlib.Foundations.LinearTransportLaw.L trial ^ n := by
  rw [KineticProofreading.Trial.cascade, irreversibleActivity]
  change _ = arrhenius m.Ac m.Ea 1 (m.R * T) * _ * _
  simp only [arrhenius, one_mul]

end Chemlib.Biochemistry.EnzymeTemperatureOptimum
