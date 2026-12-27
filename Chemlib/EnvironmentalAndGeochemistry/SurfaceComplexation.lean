/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.Electrochemistry.GouyChapman
public import Chemlib.EnvironmentalAndGeochemistry.MetalSpeciation
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units

/-!
# Amphoteric surface sites and diffuse-layer charge

## Physical scope

A homogeneous population of sites can bind zero, one, or two protons, with
charges −1, 0, and +1 respectively. The intrinsic acid dissociation constants
are defined with the proton activity at the surface. Bulk and surface activities
use the same standard state. The electrolyte is symmetric and has no specific
adsorption. Positive charge has the wall sign used in the Grahame equation.

The site charge increases with proton activity
and strictly **decreases** with bulk pH, both at fixed potential and
along the unique diffuse-layer equilibrium. The arithmetic mean of the two pKa
values gives the bulk pH of zero charge at zero potential. An externally imposed
nonzero potential shifts that bulk pH through the Boltzmann factor.

Reference: Dzombak and Morel, *Surface Complexation Modeling: Hydrous Ferric
Oxide* (1990), chapter 3.
-/

@[expose] public section

namespace Chemlib.EnvironmentalAndGeochemistry.SurfaceComplexation

open Chemlib.Electrochemistry Chemlib.AnalyticalChemistry Chemlib.EnvironmentalAndGeochemistry
open Set

noncomputable section

/-- Intrinsic dissociation constants and total density of amphoteric sites. -/
structure Sites where
  /-- Dissociation constant of the positively charged site. -/
  ka1 : ℝ
  /-- Dissociation constant of the neutral site. -/
  ka2 : ℝ
  /-- Total surface site density. -/
  total : ℝ
  ka1_pos : 0 < ka1
  ka2_pos : 0 < ka2
  total_pos : 0 < total

variable (s : Sites) (p : GouyChapman.Parameters)

/-- Common denominator of the three site fractions at surface proton activity `h`. -/
def denominator (h : ℝ) : ℝ := h ^ 2 + s.ka1 * h + s.ka1 * s.ka2

/-- Fraction of positively charged sites. -/
def alphaPlus (h : ℝ) : ℝ := h ^ 2 / denominator s h
/-- Fraction of neutral sites. -/
def alphaNeutral (h : ℝ) : ℝ := s.ka1 * h / denominator s h
/-- Fraction of negatively charged sites. -/
def alphaMinus (h : ℝ) : ℝ := s.ka1 * s.ka2 / denominator s h

private theorem denom_pos {h : ℝ} (hh : 0 < h) : 0 < denominator s h := by
  unfold denominator
  positivity [s.ka1_pos, s.ka2_pos]

/-- The three protonation fractions exhaust the sites. -/
theorem fractions_sum {h : ℝ} (hh : 0 < h) :
    alphaPlus s h + alphaNeutral s h + alphaMinus s h = 1 := by
  rw [alphaPlus, alphaNeutral, alphaMinus, ← add_div, ← add_div]
  exact div_self (denom_pos s hh).ne'

/-- The site fractions obey both dissociation equilibria. -/
theorem fractions_satisfy_mass_action (h : ℝ) :
    s.ka1 * alphaPlus s h = h * alphaNeutral s h ∧
    s.ka2 * alphaNeutral s h = h * alphaMinus s h := by
  unfold alphaPlus alphaNeutral alphaMinus
  constructor <;> ring

/-- Site conservation and the two sequential dissociation equilibria determine
all three populations, with no assumed positivity of the individual measurements. -/
theorem speciation_of_mass_action {h plus neutral minus : ℝ} (hh : 0 < h)
    (balance : s.total = plus + neutral + minus)
    (first : s.ka1 * plus = h * neutral) (second : s.ka2 * neutral = h * minus) :
    plus = s.total * alphaPlus s h ∧ neutral = s.total * alphaNeutral s h ∧
      minus = s.total * alphaMinus s h := by
  have hd := (denom_pos s hh).ne'
  unfold alphaPlus alphaNeutral alphaMinus
  rw [balance]
  constructor
  · field_simp [hd]
    unfold denominator
    linear_combination (h + s.ka2) * first + h * second
  constructor
  · field_simp [hd]
    unfold denominator
    linear_combination -h * first + s.ka1 * second
  · field_simp [hd]
    unfold denominator
    linear_combination -s.ka2 * first - (h + s.ka1) * second

/-- Charge per unit area, from the difference in charged site populations. -/
def chargeOfH (h : ℝ) : ℝ := p.F * s.total * (alphaPlus s h - alphaMinus s h)

/-- Charged site populations determine the net surface charge. -/
theorem charge_from_populations {h plus neutral minus : ℝ} (hh : 0 < h)
    (balance : s.total = plus + neutral + minus)
    (first : s.ka1 * plus = h * neutral) (second : s.ka2 * neutral = h * minus) :
    chargeOfH s p h = p.F * (plus - minus) := by
  obtain ⟨hp, _, hm⟩ := speciation_of_mass_action s hh balance first second
  rw [hp, hm, chargeOfH]
  ring

/-- Zero charge is equivalent to equality of the two charged populations. -/
theorem charge_eq_zero_iff_populations_eq {h plus neutral minus : ℝ} (hh : 0 < h)
    (balance : s.total = plus + neutral + minus)
    (first : s.ka1 * plus = h * neutral) (second : s.ka2 * neutral = h * minus) :
    chargeOfH s p h = 0 ↔ plus = minus := by
  rw [charge_from_populations s p hh balance first second]
  simp [p.F_pos.ne', sub_eq_zero]

/-- The charge is a rational function of proton activity. -/
theorem charge_formula (h : ℝ) :
    chargeOfH s p h = p.F * s.total * ((h ^ 2 - s.ka1 * s.ka2) /
      (h ^ 2 + s.ka1 * h + s.ka1 * s.ka2)) := by
  rw [chargeOfH, alphaPlus, alphaMinus, ← sub_div, denominator]

/-- Cumulative formation constants, counted from the deprotonated site. -/
private def beta : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / s.ka2
  | _ + 2 => 1 / (s.ka1 * s.ka2)

private theorem beta_pos : ∀ i, 0 < i → i ≤ 2 → 0 < beta s i := by
  intro i hi hle
  interval_cases i <;> norm_num [beta] <;> positivity [s.ka1_pos, s.ka2_pos]

/-- Site valence is the mean bound proton count minus one. -/
theorem charge_eq_mean {h : ℝ} (hh : 0 < h) :
    chargeOfH s p h = p.F * s.total * (MetalSpeciation.mean 2 (fun
      | 0 => 1
      | 1 => 1 / s.ka2
      | _ + 2 => 1 / (s.ka1 * s.ka2)) h - 1) := by
  change chargeOfH s p h = p.F * s.total * (MetalSpeciation.mean 2 (beta s) h - 1)
  have hb : MetalSpeciation.bindingSum 2 (beta s) h =
      denominator s h / (s.ka1 * s.ka2) := by
    simp [MetalSpeciation.bindingSum, Finset.sum_range_succ, beta, denominator]
    field_simp [s.ka1_pos.ne', s.ka2_pos.ne']
    ring
  rw [charge_formula]
  congr 1
  change (_ / denominator s h) = _
  simp [MetalSpeciation.mean, MetalSpeciation.alpha, Finset.sum_range_succ, beta, hb]
  field_simp [s.ka1_pos.ne', s.ka2_pos.ne', (denom_pos s hh).ne']
  unfold denominator
  ring

/-- The binding-polynomial variance theorem gives strict response to protons. -/
theorem charge_strictMonoOn_h : StrictMonoOn (chargeOfH s p) (Ioi 0) := by
  intro a ha b hb hab
  rw [charge_eq_mean s p ha, charge_eq_mean s p hb]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (MetalSpeciation.strictMonoOn_mean (by decide) rfl (beta_pos s) ha hb hab) 1)
    (mul_pos p.F_pos s.total_pos)

/-- The charge magnitude is strictly below the fully charged site limit. -/
theorem charge_bounds {h : ℝ} (hh : 0 < h) :
    chargeOfH s p h ∈ Ioo (-(p.F * s.total)) (p.F * s.total) := by
  have hd := denom_pos s hh
  have hs := mul_pos p.F_pos s.total_pos
  have hk := mul_pos s.ka1_pos s.ka2_pos
  have hm := mul_pos s.ka1_pos hh
  have bounds : (h ^ 2 - s.ka1 * s.ka2) / denominator s h ∈ Ioo (-1) 1 := by
    constructor
    · apply (lt_div_iff₀ hd).mpr
      unfold denominator
      nlinarith [sq_nonneg h]
    · apply (div_lt_iff₀ hd).mpr
      unfold denominator
      linarith
  rw [charge_formula]
  exact ⟨by simpa [denominator] using mul_lt_mul_of_pos_left bounds.1 hs,
    by simpa [denominator] using mul_lt_mul_of_pos_left bounds.2 hs⟩

/-- At zero charge proton activity equals the geometric mean of the two acid constants. -/
theorem charge_zero_iff_h {h : ℝ} (hh : 0 < h) :
    chargeOfH s p h = 0 ↔ h = √(s.ka1 * s.ka2) := by
  rw [charge_formula]
  have hd := (denom_pos s hh).ne'
  change denominator s h ≠ 0 at hd
  change p.F * s.total * ((h ^ 2 - s.ka1 * s.ka2) / denominator s h) = 0 ↔ _
  simp only [mul_eq_zero, p.F_pos.ne', s.total_pos.ne', false_or, div_eq_zero_iff,
    hd, or_false, sub_eq_zero]
  simpa only [Real.sq_sqrt (mul_pos s.ka1_pos s.ka2_pos).le] using
    (sq_eq_sq₀ hh.le (Real.sqrt_nonneg (s.ka1 * s.ka2)))

/-- Intrinsic zero-charge pH. -/
def pzc : ℝ := (AcidBase.pKa s.ka1 + AcidBase.pKa s.ka2) / 2

private theorem ph_sqrt : AcidBase.pH (√(s.ka1 * s.ka2)) = pzc s := by
  unfold AcidBase.pH pzc AcidBase.pKa
  rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (mul_pos s.ka1_pos s.ka2_pos),
    Real.logb_mul s.ka1_pos.ne' s.ka2_pos.ne']
  ring

/-- Electrostatic enrichment of monovalent protons at prescribed wall potential. -/
def boltzmann (psi : ℝ) : ℝ := Real.exp (-(p.F * psi) / (p.R * p.T))

/-- Surface proton activity at the given bulk pH and wall potential. -/
def surfaceH (ph psi : ℝ) : ℝ := AcidBase.hOfPH ph * boltzmann p psi

private theorem surfaceH_pos (ph psi : ℝ) : 0 < surfaceH p ph psi :=
  mul_pos (AcidBase.hOfPH_pos ph) (Real.exp_pos _)

/-- Site charge density at the prescribed bulk pH and wall potential. -/
def siteCharge (ph psi : ℝ) : ℝ := chargeOfH s p (surfaceH p ph psi)

/-- Measured fractions at prescribed bulk pH and voltage, using the local
Boltzmann-corrected activity in both dissociation equilibria. -/
theorem surface_fractions_of_mass_action (ph psi : ℝ) {plus neutral minus : ℝ}
    (balance : s.total = plus + neutral + minus)
    (first : s.ka1 * plus = surfaceH p ph psi * neutral)
    (second : s.ka2 * neutral = surfaceH p ph psi * minus) :
    plus / s.total = alphaPlus s (surfaceH p ph psi) ∧
    neutral / s.total = alphaNeutral s (surfaceH p ph psi) ∧
    minus / s.total = alphaMinus s (surfaceH p ph psi) := by
  obtain ⟨hp, hn, hm⟩ := speciation_of_mass_action s (surfaceH_pos p ph psi) balance first second
  rw [hp, hn, hm]
  simp [mul_comm s.total, s.total_pos.ne']

/-- The charge law uses the local proton activity at the given potential and bulk pH. -/
theorem siteCharge_formula (ph psi : ℝ) :
    let h := surfaceH p ph psi
    siteCharge s p ph psi = p.F * s.total * ((h ^ 2 - s.ka1 * s.ka2) /
      (h ^ 2 + s.ka1 * h + s.ka1 * s.ka2)) :=
  charge_formula s p _

/-- Raising bulk pH at fixed potential lowers the surface charge. -/
theorem siteCharge_strictAnti_ph (psi : ℝ) : StrictAnti (fun ph => siteCharge s p ph psi) := by
  intro a b hab
  apply charge_strictMonoOn_h s p (surfaceH_pos p b psi) (surfaceH_pos p a psi)
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) (neg_lt_neg hab))
    (Real.exp_pos _)

/-- Raising potential at fixed bulk pH lowers the surface charge. -/
theorem siteCharge_strictAnti_potential (ph : ℝ) : StrictAnti (siteCharge s p ph) := by
  intro a b hab
  apply charge_strictMonoOn_h s p (surfaceH_pos p ph b) (surfaceH_pos p ph a)
  apply mul_lt_mul_of_pos_left _ (AcidBase.hOfPH_pos ph)
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
    (neg_lt_neg (mul_lt_mul_of_pos_left hab p.F_pos)) (mul_pos p.R_pos p.T_pos))

/-- Bulk pH required for zero site charge at an externally imposed potential. -/
def fixedPotentialPzc (psi : ℝ) : ℝ :=
  AcidBase.pH (√(s.ka1 * s.ka2) / boltzmann p psi)

/-- The potential-adjusted point of zero charge gives neutral sites. -/
theorem fixedPotentialPzc_zero : fixedPotentialPzc s p 0 = pzc s := by
  simpa [fixedPotentialPzc, boltzmann] using ph_sqrt s

private theorem siteCharge_at_pzc (psi : ℝ) :
    siteCharge s p (fixedPotentialPzc s p psi) psi = 0 := by
  apply (charge_zero_iff_h s p (surfaceH_pos p _ _)).mpr
  have hb : 0 < boltzmann p psi := Real.exp_pos _
  unfold surfaceH fixedPotentialPzc
  rw [AcidBase.hOfPH_pH (div_pos (Real.sqrt_pos.mpr (mul_pos s.ka1_pos s.ka2_pos))
    hb), div_mul_cancel₀ _ hb.ne']

private theorem signs_at_root {f : ℝ → ℝ} {r : ℝ} (hf : StrictAnti f) (hr : f r = 0) (x : ℝ) :
    (0 < f x ↔ x < r) ∧ (f x = 0 ↔ x = r) ∧ (f x < 0 ↔ r < x) := by
  rw [← hr]
  exact ⟨hf.lt_iff_gt, hf.injective.eq_iff, hf.lt_iff_gt⟩

/-- The adjusted point of zero charge separates the two charge signs. -/
theorem fixedPotential_signs (ph psi : ℝ) :
    (0 < siteCharge s p ph psi ↔ ph < fixedPotentialPzc s p psi) ∧
    (siteCharge s p ph psi = 0 ↔ ph = fixedPotentialPzc s p psi) ∧
    (siteCharge s p ph psi < 0 ↔ fixedPotentialPzc s p psi < ph) :=
  signs_at_root (siteCharge_strictAnti_ph s p psi) (siteCharge_at_pzc s p psi) ph

/-- At zero potential the intrinsic point of zero charge separates the two charge signs. -/
theorem zeroPotential_signs (ph : ℝ) :
    (0 < siteCharge s p ph 0 ↔ ph < pzc s) ∧
    (siteCharge s p ph 0 = 0 ↔ ph = pzc s) ∧
    (siteCharge s p ph 0 < 0 ↔ pzc s < ph) := by
  simpa only [fixedPotentialPzc_zero] using fixedPotential_signs s p ph 0

/-- The diffuse-layer capacitance is strictly positive at every voltage. -/
theorem grahame_strictMono : StrictMono (GouyChapman.surfaceCharge p) := by
  apply strictMono_of_deriv_pos
  intro psi
  rw [(GouyChapman.surfaceCharge_hasDerivAt p psi).deriv]
  exact mul_pos (mul_pos p.ε_pos (GouyChapman.kappa_pos p)) (Real.cosh_pos _)

/-- The Grahame relation spans all real surface charge densities. -/
theorem grahame_surjective : Function.Surjective (GouyChapman.surfaceCharge p) := by
  intro q
  let A := √(8 * p.R * p.T * p.ε * p.c)
  have hA : 0 < A := by dsimp [A]; positivity [p.R_pos, p.T_pos, p.ε_pos, p.c_pos]
  obtain ⟨x, hx⟩ := Real.sinh_surjective (q / A)
  refine ⟨x * (2 * p.R * p.T) / (p.z * p.F), ?_⟩
  rw [GouyChapman.grahame]
  have he : p.z * p.F * (x * (2 * p.R * p.T) / (p.z * p.F)) / (2 * p.R * p.T) = x := by
    field_simp [p.z_pos.ne', p.F_pos.ne', p.R_pos.ne', p.T_pos.ne']
  rw [he, hx]
  change A * (q / A) = q
  field_simp

private theorem siteCharge_continuous (ph : ℝ) : Continuous (siteCharge s p ph) := by
  have hc : Continuous (surfaceH p ph) := by unfold surfaceH boltzmann; fun_prop
  have hd : Continuous (fun psi => denominator s (surfaceH p ph psi)) := by
    unfold denominator
    fun_prop
  simp_rw [show siteCharge s p ph = fun psi => chargeOfH s p (surfaceH p ph psi) from rfl,
    charge_formula]
  apply continuous_const.mul
  exact ((hc.pow 2).sub continuous_const).div hd
    (fun psi => (denom_pos s (surfaceH_pos p ph psi)).ne')

/-- Bounded site charge and the surjective Grahame curve bracket an intersection.
Their opposite strict monotonicities exclude a second intersection. -/
theorem existsUnique_potential (ph : ℝ) :
    ∃! psi, siteCharge s p ph psi = GouyChapman.surfaceCharge p psi := by
  obtain ⟨lo, hlo⟩ := grahame_surjective p (-(p.F * s.total))
  obtain ⟨hi, hhi⟩ := grahame_surjective p (p.F * s.total)
  have hc : Continuous (GouyChapman.surfaceCharge p) := continuous_iff_continuousAt.mpr
    (fun psi => (GouyChapman.surfaceCharge_hasDerivAt p psi).continuousAt)
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ (siteCharge_continuous s p ph) hc
    (a := hi) (b := lo)
    (hhi ▸ (charge_bounds s p (surfaceH_pos p ph hi)).2.le)
    (hlo ▸ (charge_bounds s p (surfaceH_pos p ph lo)).1.le)
  refine ⟨x, hx, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with h | h | h
  · exact False.elim (((siteCharge_strictAnti_potential s p ph h).trans_le
      (hy.le.trans ((grahame_strictMono p h).le.trans hx.ge))).false)
  · exact h
  · exact False.elim (((siteCharge_strictAnti_potential s p ph h).trans_le
      (hx.le.trans ((grahame_strictMono p h).le.trans hy.ge))).false)

/-- Surface potential determined by site charge and the diffuse layer. -/
@[no_expose] def equilibriumPotential (ph : ℝ) : ℝ := (existsUnique_potential s p ph).exists.choose

/-- Surface charge density at the self-consistent diffuse-layer potential. -/
def equilibriumCharge (ph : ℝ) : ℝ := siteCharge s p ph (equilibriumPotential s p ph)

/-- At equilibrium the site charge agrees with the diffuse-layer relation. -/
theorem equilibrium_grahame (ph : ℝ) :
    equilibriumCharge s p ph = GouyChapman.surfaceCharge p (equilibriumPotential s p ph) :=
  (existsUnique_potential s p ph).exists.choose_spec

/-- Equilibrium potential decreases strictly with bulk pH. -/
theorem equilibriumPotential_strictAnti : StrictAnti (equilibriumPotential s p) := by
  intro a b hab
  by_contra! h
  have hsite := (siteCharge_strictAnti_ph s p (equilibriumPotential s p b) hab).trans_le
    ((siteCharge_strictAnti_potential s p a).antitone h)
  change equilibriumCharge s p b < equilibriumCharge s p a at hsite
  rw [equilibrium_grahame, equilibrium_grahame] at hsite
  exact hsite.not_ge ((grahame_strictMono p).monotone h)

/-- Equilibrium charge decreases strictly with bulk pH. -/
theorem equilibriumCharge_strictAnti : StrictAnti (equilibriumCharge s p) := by
  intro a b hab
  rw [equilibrium_grahame, equilibrium_grahame]
  exact grahame_strictMono p (equilibriumPotential_strictAnti s p hab)

/-- Equilibrium charge increases strictly with positive bulk proton activity. -/
theorem equilibriumCharge_strictMonoOn_bulkH :
    StrictMonoOn (fun h => equilibriumCharge s p (AcidBase.pH h)) (Ioi 0) := by
  intro a ha b hb hab
  exact equilibriumCharge_strictAnti s p
    (neg_lt_neg (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10) ha hb hab))

/-- At the intrinsic point of zero charge the equilibrium potential vanishes. -/
theorem equilibriumPotential_at_pzc : equilibriumPotential s p (pzc s) = 0 := by
  apply (existsUnique_potential s p (pzc s)).unique (equilibrium_grahame s p _)
  rw [GouyChapman.surfaceCharge_zero, ← fixedPotentialPzc_zero s p]
  exact siteCharge_at_pzc s p 0

/-- The intrinsic point of zero charge determines the equilibrium potential sign. -/
theorem equilibriumPotential_signs (ph : ℝ) :
    (0 < equilibriumPotential s p ph ↔ ph < pzc s) ∧
    (equilibriumPotential s p ph = 0 ↔ ph = pzc s) ∧
    (equilibriumPotential s p ph < 0 ↔ pzc s < ph) :=
  signs_at_root (equilibriumPotential_strictAnti s p) (equilibriumPotential_at_pzc s p) ph

/-- The intrinsic point of zero charge determines the equilibrium charge sign. -/
theorem equilibriumCharge_signs (ph : ℝ) :
    (0 < equilibriumCharge s p ph ↔ ph < pzc s) ∧
    (equilibriumCharge s p ph = 0 ↔ ph = pzc s) ∧
    (equilibriumCharge s p ph < 0 ↔ pzc s < ph) := by
  apply signs_at_root (equilibriumCharge_strictAnti s p)
  rw [equilibrium_grahame, equilibriumPotential_at_pzc, GouyChapman.surfaceCharge_zero]

/-- The equilibrium potential and charge have the same sign. -/
theorem equilibrium_potential_charge_signs (ph : ℝ) :
    (0 < equilibriumPotential s p ph ↔ 0 < equilibriumCharge s p ph) ∧
    (equilibriumPotential s p ph = 0 ↔ equilibriumCharge s p ph = 0) ∧
    (equilibriumPotential s p ph < 0 ↔ equilibriumCharge s p ph < 0) := by
  obtain ⟨hp, hz, hn⟩ := equilibriumPotential_signs s p ph
  obtain ⟨hp', hz', hn'⟩ := equilibriumCharge_signs s p ph
  exact ⟨hp.trans hp'.symm, hz.trans hz'.symm, hn.trans hn'.symm⟩

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Surface charge per area obtained from the net charged-site fraction. -/
def chargeDensity (h : PositiveActivity) : Quantity (Charge - Area) :=
  let sites : Quantity (base .amount - Area) := ⟨s.total⟩
  Quantity.cast (by dim_eq) (((⟨p.F⟩ : Quantity MolarCharge) * sites) *
    (⟨alphaPlus s h.a - alphaMinus s h.a⟩ : Quantity Dimensionless))

/-- The charge density has the same sign convention as the population balance. -/
@[chemlib_simp] theorem chargeDensity_value (h : PositiveActivity) :
    (chargeDensity s p h).value = chargeOfH s p h.a := rfl

/-- A neutral surface selects the geometric mean of the site dissociation constants. -/
theorem chargeDensity_zero_iff (h : PositiveActivity) :
    chargeDensity s p h = 0 ↔ h.a = √(s.ka1 * s.ka2) := by
  rw [← Quantity.value_injective.eq_iff, chargeDensity_value, Quantity.zero_value]
  exact charge_zero_iff_h s p h.a_pos

/-- Symmetric electrolyte built from a positive solution state and ionic parameters. -/
def electrolyte (θ : SolutionState) (f : FaradayConstant) {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    GouyChapman.Parameters :=
  ⟨θ.R, θ.T, f.F, ε, θ.c, z, θ.R_pos, θ.T_pos, f.F_pos, hε, θ.c_pos, hz⟩

/-- The potential giving a prescribed positive surface enrichment is independent
of the permittivity and electrolyte valence at fixed temperature. -/
theorem boltzmann_at_log_activity (θ : SolutionState) (f : FaradayConstant)
    {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) (a : PositiveActivity) :
    boltzmann (electrolyte θ f hε hz) (-(θ.R * θ.T) * Real.log a.a / f.F) = a.a := by
  have hrt := (mul_pos θ.R_pos θ.T_pos).ne'
  simp only [boltzmann, electrolyte]
  rw [mul_div_cancel₀ _ f.F_pos.ne', neg_mul, neg_neg, mul_div_cancel_left₀ _ hrt,
    Real.exp_log a.a_pos]

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Occupied fraction of the total surface site density. -/
noncomputable def siteCoverage
    (occupied : Quantity (base .amount - Area))
    (sites : Quantity (base .amount - Area)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (occupied / sites)

/-- SI reading of occupied fraction of the total surface site density. -/
@[chemlib_simp] theorem siteCoverage_value
    (occupied : Quantity (base .amount - Area))
    (sites : Quantity (base .amount - Area)) :
    (siteCoverage occupied sites).value =
      occupied.value / sites.value := by
  unfold siteCoverage
  chemlib_units

/-- Coherent unit conversion for occupied fraction of the total surface site density. -/
@[chemlib_simp] theorem siteCoverage_toUnits (u : UnitScale)
    (occupied : Quantity (base .amount - Area))
    (sites : Quantity (base .amount - Area)) :
    toUnits u (siteCoverage occupied sites) =
      toUnits u occupied / toUnits u sites := by
  simp only [siteCoverage, toUnits_cast, toUnits_div]

open Chemlib.SurfaceAndCatalysis.IsothermClass

/-- An adsorption isotherm bounds the measured fraction of occupied sites. -/
theorem siteCoverage_bounds {M : Type*} [AdsorptionIsotherm M] (m : M)
    (p : Quantity Pressure) (hp : 0 ≤ p.value)
    (occupied sites : Quantity (base .amount - Area))
    (h : occupied.value / sites.value = AdsorptionIsotherm.coverage m p.value) :
    (siteCoverage occupied sites).value ∈ Set.Icc (0 : ℝ) 1 := by
  rw [siteCoverage_value, h]
  exact coverage_mem_Icc_of_pressureQuantity m p hp

end Chemlib.EnvironmentalAndGeochemistry.SurfaceComplexation
