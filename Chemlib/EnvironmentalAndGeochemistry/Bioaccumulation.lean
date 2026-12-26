/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
public import Chemlib.EnvironmentalAndGeochemistry.SolubilityProduct
public import Chemlib.EnvironmentalAndGeochemistry.SurfaceComplexation
public import Chemlib.EnvironmentalAndGeochemistry.IsotopeMixing

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.EnvironmentalAndGeochemistry.FugacityModel

/-!
# Bioaccumulation and biomagnification factors

## Physical scope

A single well-mixed organism takes up solute at a rate proportional to a constant
external concentration and eliminates it at a rate proportional to its own burden.
For bioconcentration the external compartment is water. For dietary exposure both
concentrations are expressed per unit lipid. Time zero marks the start of exposure
or depuration, and the differential balance is imposed only for nonnegative time.

Reference: Schwarzenbach, Gschwend and Imboden, *Environmental Organic Chemistry*,
2nd ed. (2003), Ch. 16.
-/

@[expose] public section

namespace Chemlib.EnvironmentalAndGeochemistry.Bioaccumulation

open Filter Topology Set
open Chemlib.EnvironmentalAndGeochemistry.FugacityModel

/-- The first-order uptake and elimination balance on the physical time domain. -/
def IsSolution (ku ke source : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici 0, HasDerivWithinAt c (ku * source - ke * c t) (Ici 0) t

/-- Equilibrium concentration for constant exposure and positive elimination rate. -/
noncomputable def steadyState (ku ke source : ℝ) : ℝ := (ku / ke) * source

/-- Concentration at time `t` under constant exposure and first-order elimination. -/
noncomputable def concentration (ku ke source initial t : ℝ) : ℝ :=
  steadyState ku ke source + (initial - steadyState ku ke source) * Real.exp (-ke * t)

/-- BCF for organism/water, or BMF for lipid-normalized predator/prey measurements. -/
noncomputable def concentrationFactor (receiver source : ℝ) : ℝ := receiver / source

variable {ku ke source initial : ℝ} {c : ℝ → ℝ}

/-- Setting the net flux to zero determines the steady concentration uniquely. -/
theorem steady_state_iff (he : 0 < ke) (x : ℝ) :
    ku * source - ke * x = 0 ↔ x = steadyState ku ke source := by
  unfold steadyState
  constructor
  · intro h
    field_simp [he.ne']
    linarith
  · rintro rfl
    field_simp [he.ne']
    ring

private theorem steady_balance (he : 0 < ke) :
    ku * source = ke * steadyState ku ke source :=
  sub_eq_zero.mp ((steady_state_iff he _).2 rfl)

theorem bcf_at_steady_state {x : ℝ} (he : 0 < ke) (hw : 0 < source)
    (h : ku * source - ke * x = 0) : concentrationFactor x source = ku / ke := by
  rw [(steady_state_iff he x).1 h, concentrationFactor, steadyState, mul_div_cancel_right₀ _ hw.ne']

private theorem exp_linear_deriv (a t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (a * u)) (Real.exp (a * t) * a) t := by
  simpa using ((hasDerivAt_id t).const_mul a).exp

/-- The explicit trajectory attains the initial value and satisfies the balance. -/
theorem concentration_solves (he : 0 < ke) :
    concentration ku ke source initial 0 = initial ∧
      IsSolution ku ke source (concentration ku ke source initial) := by
  refine ⟨by simp [concentration], ?_⟩
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  apply (((exp_linear_deriv (-ke) t).const_mul _).const_add _).congr_deriv
  unfold concentration
  rw [steady_balance (ku := ku) (source := source) he]
  ring

/-- Multiplying the signed displacement by exp(ke t) cancels elimination.
The resulting first integral fixes the trajectory even at the initial boundary. -/
theorem integrating_factor_constant (he : 0 < ke) (h : IsSolution ku ke source c)
    {t : ℝ} (ht : 0 ≤ t) :
    (c t - steadyState ku ke source) * Real.exp (ke * t) = c 0 - steadyState ku ke source := by
  let g := fun u => (c u - steadyState ku ke source) * Real.exp (ke * u)
  have hd (u : ℝ) (hu : u ∈ Ici 0) : HasDerivWithinAt g 0 (Ici 0) u := by
    apply (((h u hu).sub_const _).mul (exp_linear_deriv ke u).hasDerivWithinAt).congr_deriv
    rw [steady_balance (ku := ku) (source := source) he]
    ring
  have hb := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := 0) (fun _ _ => by simp) (le_refl (0 : ℝ)) ht
  have heq : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb))
  simpa [g] using heq

/-- Every forward solution with the given initial value agrees with the closed form. -/
theorem solution_unique (he : 0 < ke) (h : IsSolution ku ke source c) (hi : c 0 = initial) :
    EqOn c (concentration ku ke source initial) (Ici 0) := by
  intro t ht
  have hfactor := integrating_factor_constant he h ht
  rw [hi] at hfactor
  unfold concentration
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (sub_eq_iff_eq_add'.mp ((eq_div_iff (Real.exp_pos _).ne').2 hfactor))

/-- Starting below equilibrium gives strict increase without crossing equilibrium. -/
theorem uptake_from_below (he : 0 < ke) (hi : initial < steadyState ku ke source) :
    StrictMono (concentration ku ke source initial) ∧
      ∀ t, concentration ku ke source initial t < steadyState ku ke source := by
  constructor
  · intro s t hst
    unfold concentration
    apply add_lt_add_right
    apply mul_lt_mul_of_neg_left _ (sub_neg.mpr hi)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst (neg_neg_of_pos he))
  · intro t
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr hi) (Real.exp_pos _))

/-- Starting above equilibrium gives strict decrease without crossing equilibrium. -/
theorem clearance_from_above (he : 0 < ke) (hi : steadyState ku ke source < initial) :
    StrictAnti (concentration ku ke source initial) ∧
      ∀ t, steadyState ku ke source < concentration ku ke source initial t := by
  constructor
  · intro s t hst
    unfold concentration
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hi)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst (neg_neg_of_pos he))
  · intro t
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hi) (Real.exp_pos _))

theorem tendsto_steady_state (he : 0 < ke) :
    Tendsto (concentration ku ke source initial) atTop (𝓝 (steadyState ku ke source)) := by
  unfold concentration
  have hd := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop he)
  simpa [Function.comp_def, neg_mul] using
    (hd.const_mul (initial - steadyState ku ke source)).const_add (steadyState ku ke source)

/-- With the external source removed every trajectory decays exponentially. -/
theorem depuration (he : 0 < ke) (h : IsSolution ku ke 0 c) {t : ℝ} (ht : 0 ≤ t) :
    c t = c 0 * Real.exp (-ke * t) := by
  simpa [concentration, steadyState] using solution_unique he h rfl ht

/-- Time to halve the burden during depuration at positive elimination rate. -/
noncomputable def halfLife (ke : ℝ) : ℝ := Real.log 2 / ke

private theorem decay_over_half_life (he : 0 < ke) :
    Real.exp (-ke * halfLife ke) = (2 : ℝ)⁻¹ := by
  rw [halfLife, neg_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ he.ne', Real.exp_neg,
    Real.exp_log (by norm_num : 0 < (2 : ℝ))]

/-- From any sampling time, halving a positive burden singles out exactly one delay. -/
theorem depuration_half_life_iff (he : 0 < ke) (h : IsSolution ku ke 0 c)
    (hi : 0 < c 0) {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    c (t + d) = c t / 2 ↔ d = halfLife ke := by
  rw [depuration he h (add_nonneg ht hd), depuration he h ht, mul_add, Real.exp_add,
    ← mul_assoc, div_eq_mul_inv, ← decay_over_half_life he,
    mul_right_inj' (mul_pos hi (Real.exp_pos _)).ne', Real.exp_injective.eq_iff,
    mul_right_inj' (neg_ne_zero.mpr he.ne')]

/-- The specified delay is physically attainable and halves the concentration. -/
theorem depuration_at_half_life (he : 0 < ke) (h : IsSolution ku ke 0 c)
    (hi : 0 < c 0) {t : ℝ} (ht : 0 ≤ t) : c (t + halfLife ke) = c t / 2 :=
  (depuration_half_life_iff he h hi ht (div_nonneg (Real.log_nonneg (by norm_num)) he.le)).2 rfl

theorem uptake_after_half_lives (he : 0 < ke) (n : ℕ) :
    concentration ku ke source 0 (n * halfLife ke) =
      steadyState ku ke source * (1 - (2 : ℝ)⁻¹ ^ n) := by
  unfold concentration
  rw [mul_left_comm, Real.exp_nat_mul, decay_over_half_life he]
  ring

theorem uptake_at_half_life (he : 0 < ke) :
    concentration ku ke source 0 (halfLife ke) = steadyState ku ke source / 2 := by
  simpa using (uptake_after_half_lives (ku := ku) (source := source) he 1).trans (by ring)

/-- For a dietary steady state the observed lipid-normalized factor equals the
dietary uptake/elimination ratio and exceeds one exactly when uptake is faster. -/
theorem dietary_bmf {kd prey pred : ℝ} (he : 0 < ke) (hp : 0 < prey)
    (h : kd * prey - ke * pred = 0) :
    pred = (kd / ke) * prey ∧ concentrationFactor pred prey = kd / ke ∧
      (1 < concentrationFactor pred prey ↔ ke < kd) := by
  have hr := bcf_at_steady_state he hp h
  exact ⟨(steady_state_iff he _).1 h, hr, by rw [hr, one_lt_div he]⟩

/-- Identical dietary kinetics at successive trophic transfers generate a geometric profile. -/
theorem trophic_profile {kd : ℝ} {level : ℕ → ℝ} (he : 0 < ke)
    (h : ∀ n, kd * level n - ke * level (n + 1) = 0) (n : ℕ) :
    level n = (kd / ke) ^ n * level 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(steady_state_iff he _).1 (h n), steadyState, ih, pow_succ]
    ring

/-- With positive basal concentration the geometric profile increases at every
transfer exactly when the BMF exceeds one. -/
theorem trophic_amplification_iff {kd : ℝ} {level : ℕ → ℝ} (he : 0 < ke) (h0 : 0 < level 0)
    (h : ∀ n, kd * level n - ke * level (n + 1) = 0) :
    StrictMono level ↔ 1 < kd / ke := by
  constructor
  · intro hm
    have h01 := hm (Nat.zero_lt_succ 0)
    rw [trophic_profile he h 1, pow_one] at h01
    simpa using (lt_of_mul_lt_mul_right (show 1 * level 0 < kd / ke * level 0 by simpa using h01)
      h0.le)
  · intro hr i j hij
    rw [trophic_profile he h i, trophic_profile he h j]
    exact mul_lt_mul_of_pos_right (pow_right_strictMono₀ hr hij) h0

/-- Equality of chemical potentials in the fugacity model gives equal fugacities
and the capacity ratio as the organism/water equilibrium BCF. -/
theorem equilibrium_bcf {ι : Type*} [Fintype ι] {V Z : ι → ℝ} {M : ℝ}
    (s : EquilibriumState V Z M) (org water : ι) :
    s.f org = s.f water ∧ concentrationFactor (s.C org) (s.C water) = Z org / Z water :=
  ⟨fugacity_eq s org water, partition_coefficient s org water⟩

/-- Outside equilibrium, the constitutive law f = C/Z leaves an additional
fugacity ratio in the concentration factor. -/
theorem factor_from_fugacities {pred prey zPred zPrey : ℝ} (hpred : 0 < zPred)
    (hprey : 0 < zPrey) (hc : 0 < prey) :
    concentrationFactor pred prey = (zPred / zPrey) * ((pred / zPred) / (prey / zPrey)) := by
  unfold concentrationFactor
  field_simp [hpred.ne', hprey.ne', hc.ne']

/-- At equal lipid capacities a BMF above one is equivalent to a true increase
in fugacity from prey to predator. -/
theorem lipid_bmf_and_fugacity {pred prey zPred zPrey : ℝ} (hz : zPred = zPrey)
    (hZ : 0 < zPrey) (hc : 0 < prey) :
    (pred / zPred) / (prey / zPrey) = concentrationFactor pred prey ∧
      (prey / zPrey < pred / zPred ↔ 1 < concentrationFactor pred prey) := by
  subst zPred
  have hr := factor_from_fugacities (pred := pred) hZ hZ hc
  rw [div_self hZ.ne', one_mul] at hr
  exact ⟨hr.symm, by rw [hr, one_lt_div (div_pos hc hZ)]⟩

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Bioconcentration factor on a common volume basis. -/
noncomputable def bioconcentration
    (tissue : Quantity Concentration) (water : Quantity Concentration) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (tissue / water)

/-- SI reading of bioconcentration factor on a common volume basis. -/
@[chemlib_simp] theorem bioconcentration_value
    (tissue : Quantity Concentration) (water : Quantity Concentration) :
    (bioconcentration tissue water).value =
      tissue.value / water.value := by
  unfold bioconcentration
  chemlib_units

/-- Coherent unit conversion for bioconcentration factor on a common volume basis. -/
@[chemlib_simp] theorem bioconcentration_toUnits (u : UnitScale)
    (tissue : Quantity Concentration) (water : Quantity Concentration) :
    toUnits u (bioconcentration tissue water) =
      toUnits u tissue / toUnits u water := by
  simp only [bioconcentration, toUnits_cast, toUnits_div]

/-- A common change of concentration units leaves the measured factor unchanged. -/
theorem concentrationFactor_in_units (u : UnitScale) (tissue water : Quantity Concentration) :
    concentrationFactor (toUnits u tissue) (toUnits u water) =
      (bioconcentration tissue water).value := by
  unfold concentrationFactor
  chemlib_simp_all

open Chemlib.Foundations

open ContaminantTransport DarcyFlow

/-- Three site populations partition the steady burden of a common exposure. -/
theorem steady_site_partition (s : SurfaceComplexation.Sites) {h : ℝ} (hh : 0 < h)
    (ku ke c : ℝ) :
    steadyState ku ke (SurfaceComplexation.alphaPlus s h * c) +
      steadyState ku ke (SurfaceComplexation.alphaNeutral s h * c) +
      steadyState ku ke (SurfaceComplexation.alphaMinus s h * c) = steadyState ku ke c := by
  unfold steadyState
  rw [← mul_add, ← mul_add, ← add_mul, ← add_mul, SurfaceComplexation.fractions_sum s hh, one_mul]

/-- A linear uptake law commutes with mixing of two source concentrations. -/
theorem uptake_mix {A : Type*} [LinearTransportLaw A] (a : A) (f x y : ℝ) :
    LinearTransportLaw.J a (IsotopeMixing.mix f x y) =
      IsotopeMixing.mix f (LinearTransportLaw.J a x) (LinearTransportLaw.J a y) := by
  rw [IsotopeMixing.mix, IsotopeMixing.mix, LinearTransportLaw.flux_add,
    LinearTransportLaw.flux_smul, LinearTransportLaw.flux_smul]

/-- Retardation limits the steady burden for a source proportional to front speed. -/
theorem retarded_burden_le {K l x y θ ρ kd ku ke c : ℝ}
    (hk : 0 < K) (hl : 0 < l) (hxy : y < x) (ht : 0 < θ) (hr : 0 ≤ ρ)
    (hd : 0 ≤ kd) (hu : 0 ≤ ku) (he : 0 < ke) (hc : 0 ≤ c) :
    let v := seepageVelocity (columnDischarge K x y l) θ
    steadyState ku ke (c * frontVelocity v (retardation θ ρ kd)) ≤ steadyState ku ke (c * v) := by
  have hv := div_pos ((columnDischarge_pos_iff hk hl).mpr hxy) ht
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (frontVelocity_bounds hv ht hr hd).2 hc) (div_nonneg hu he.le)

/-- For a fixed counterion, a saturated 1:1 solution sets the steady exposure level. -/
theorem saturated_burden {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hs : SolubilityProduct.saturationIndex (x * y) k = 0) (ku ke : ℝ) :
    steadyState ku ke x = steadyState ku ke (k / y) := by
  have h := (SolubilityProduct.saturationIndex_zero_iff (mul_pos hx hy) hk).mp hs
  rw [← h, mul_div_cancel_right₀ _ hy.ne']

end Chemlib.EnvironmentalAndGeochemistry.Bioaccumulation
