/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Chemlib.ComputationalChemistry.ImplicitSolvationContinuum
/-!
# Debye-Huckel activity coefficients and ionic strength

The charge-weighted ionic strength gives the screening coefficient in the
linearized Poisson–Boltzmann operator. In spherical symmetry, the point-source
boundary condition and decay at infinity uniquely determine the screened
potential. Charging a test ion holds the screening coefficient fixed.

Reference: P. Debye and E. Huckel, Zur Theorie der Elektrolyte,
Phys. Z. 24 (1923), 185-206.

## ModelAssumptions

- **Dimensions and positivity**: The absolute permittivity `eps` (F m⁻¹), thermal energy
  per particle `thermal` (J) and elementary charge `e` (C) are positive. Number densities
  `c i` (m⁻³) are nonnegative and valences `z i` are dimensionless. The radial problem uses
  a positive inverse length `k` (m⁻¹), signed source charge `q` (C) and potential `psi` (V).
- **Model choices**: In a uniform dielectric, set `u(r) = r psi(r)` for `r > 0`. The
  linearized spherical equation becomes `u″ = k² u`. Gauss's law for a point source fixes
  the Coulomb coefficient `u(0) = q / (4 π eps)`, and `u` tends to zero at infinity.
  The point-ion approximation neglects excluded volume. The reversible charging integral
  holds the background susceptibility fixed. With `beta = 1 / thermal` and charges `e * z i`,
  `inverseDebyeLength_sq_eq_pb_screening` identifies `k²` in the linearized operator.
- **Validity window**: Linearization about a neutral bath requires small electrostatic
  energies relative to `thermal`. The limiting law assumes an ion radius small compared
  with the Debye length. The point-source singularity idealizes the near field, where
  the small-potential approximation can fail. No numerical dilution cutoff is imposed.
- **Failure modes**: Without decay the growing mode is unconstrained by the source alone.
  At zero ionic strength the unscreened Coulomb profile has constant `u` and fails the
  decay condition for nonzero charge. The activity limit at zero strength still holds.
  Finite ion size and ion pairing can change the charging work outside the dilute regime.
  The physical screening law `inverseDebyeLength_eq_of_nonneg` requires nonnegative
  densities. The single-ion and mean activity laws apply for `0 ≤ I`, including dilution
  to zero. Signed density increments in the linear functional can give negative strength.
  A zero charge unit removes strict decrease of the mean activity coefficient.
- **Prerequisite structure**:
  `IsLinearizedSphericalPB` has nine fields for positive `eps` and `k`, the radial reduction,
  regularity of `u` and its derivative up to zero, the ODE and both boundary conditions.
-/
@[expose] public section
namespace Chemlib.Electrochemistry.DebyeHuckelActivity

noncomputable section

open Chemlib.ComputationalChemistry
open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Half the sum of concentrations weighted by squared valences. -/
def ionicStrength (z c : ι → ℝ) : ℝ := (∑ i, c i * z i ^ 2) / 2

theorem ionicStrength_nonneg (z : ι → ℝ) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ionicStrength z c := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)) (by norm_num)

/-- Converting valences to physical charges supplies the square of the charge unit. -/
theorem ionicStrength_mul_charge_sq_eq (e : ℝ) (z c : ι → ℝ) :
    e ^ 2 * ionicStrength z c = ImplicitSolvationContinuum.ionicStrength c (fun i => e * z i) := by
  unfold ionicStrength ImplicitSolvationContinuum.ionicStrength
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The concentration domain of the linear functional also allows signed increments. -/
theorem ionicStrength_linear (z c d : ι → ℝ) (a b : ℝ) :
    ionicStrength z (fun i => a * c i + b * d i) =
      a * ionicStrength z c + b * ionicStrength z d := by
  simp only [ionicStrength, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Neutral components can share species: their number densities add pointwise. -/
theorem neutralComponents_add (z c d : ι → ℝ)
    (hc : ∑ i, c i * z i = 0) (hd : ∑ i, d i * z i = 0) :
    (∑ i, (c i + d i) * z i) = 0 ∧
      ionicStrength z (fun i => c i + d i) = ionicStrength z c + ionicStrength z d := by
  exact ⟨by simp [add_mul, Finset.sum_add_distrib, hc, hd],
    by simpa using ionicStrength_linear z c d 1 1⟩

/-- The argument c in the binary examples counts formula units per volume. -/
theorem ionicStrength_one_one (c : ℝ) : ionicStrength ![1, -1] ![c, c] = c := by
  simp [ionicStrength, Fin.sum_univ_two]

/-- Either choice of sign for the divalent ion gives the same strength. -/
theorem ionicStrength_one_two (c : ℝ) :
    ionicStrength ![1, -2] ![2 * c, c] = 3 * c ∧
      ionicStrength ![2, -1] ![c, 2 * c] = 3 * c := by
  constructor <;> simp [ionicStrength, Fin.sum_univ_two] <;> ring

theorem ionicStrength_two_two (c : ℝ) : ionicStrength ![2, -2] ![c, c] = 4 * c := by
  simp [ionicStrength, Fin.sum_univ_two]
  ring

/-- Potential of a point charge in a uniform dielectric. -/
def coulombPotential (eps q r : ℝ) : ℝ := q / (4 * Real.pi * eps * r)

/-- Coulomb potential attenuated by exponential screening. -/
def screenedPotential (eps k q r : ℝ) : ℝ :=
  coulombPotential eps q r * Real.exp (-k * r)

/-- Reduced spherical Poisson–Boltzmann equation with a point charge at the origin.
The potential may be singular at zero, where `u` and its derivative are continuous. -/
structure IsLinearizedSphericalPB (eps k q : ℝ) (psi u : ℝ → ℝ) : Prop where
  eps_pos : 0 < eps
  k_pos : 0 < k
  u_eq : ∀ r > 0, u r = r * psi r
  continuous_u : ContinuousOn u (Set.Ici 0)
  continuous_deriv_u : ContinuousOn (deriv u) (Set.Ici 0)
  hasDerivAt_u : ∀ r ≥ 0, HasDerivAt u (deriv u r) r
  ode : ∀ r > 0, HasDerivAt (deriv u) (k ^ 2 * u r) r
  point_charge_bc : u 0 = q / (4 * Real.pi * eps)
  decay_at_infinity : Tendsto u atTop (𝓝 0)

/-- The screened Coulomb potential solves the reduced equation and both boundary conditions. -/
theorem screenedPotential_isLinearizedSphericalPB {eps k : ℝ} (hε : 0 < eps) (hk : 0 < k)
    (q : ℝ) : IsLinearizedSphericalPB eps k q (screenedPotential eps k q)
      (fun r => (q / (4 * Real.pi * eps)) * Real.exp (-k * r)) := by
  let A := q / (4 * Real.pi * eps)
  have hd (a r : ℝ) : HasDerivAt (fun t => a * Real.exp (-k * t))
      (a * (-k) * Real.exp (-k * r)) r := by
    apply ((((hasDerivAt_id r).const_mul (-k)).exp).const_mul a).congr_deriv
    dsimp
    ring
  have hdA : deriv (fun r => A * Real.exp (-k * r)) =
      fun r => A * (-k) * Real.exp (-k * r) := funext fun r => (hd A r).deriv
  refine ⟨hε, hk, ?_, fun r _ => (hd A r).continuousAt.continuousWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    unfold screenedPotential coulombPotential
    rw [← div_div _ _ r, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
  · rw [hdA]
    exact fun r _ => (hd (A * (-k)) r).continuousAt.continuousWithinAt
  · intro r _
    rw [hdA]
    exact hd A r
  · intro r _
    rw [hdA]
    apply (hd (A * (-k)) r).congr_deriv
    dsimp [A]
    ring
  · simp
  · have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    simpa [Function.comp_def, neg_mul, A] using he.const_mul A

/-- For the difference `w` of two reduced profiles with derivative `p`, the product
`w p` is nondecreasing from zero. Hence `w²` is nondecreasing with limit zero. -/
private theorem zero_of_decaying_difference {k : ℝ} {w p : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Ici 0)) (hp : ContinuousOn p (Set.Ici 0))
    (hd : ∀ r ≥ 0, HasDerivAt w (p r) r) (hdd : ∀ r > 0, HasDerivAt p (k ^ 2 * w r) r)
    (hzero : w 0 = 0) (hlim : Tendsto w atTop (𝓝 0)) (r : ℝ) (hr : 0 ≤ r) : w r = 0 := by
  have hg : MonotoneOn (fun t => w t * p t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (hw.mul hp)
      (f' := fun t => p t ^ 2 + k ^ 2 * w t ^ 2)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (((hd t ht.le).fun_mul (hdd t ht)).congr_deriv (by ring)).hasDerivWithinAt
    · intro t _
      positivity
  have hs : MonotoneOn (fun t => w t ^ 2) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (hw.pow 2)
      (f' := fun t => 2 * (w t * p t))
    · intro t ht
      exact (((hd t (interior_subset ht)).fun_pow 2).congr_deriv
        (by norm_num; ring)).hasDerivWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      have h := hg Set.self_mem_Ici ht' ht'
      exact mul_nonneg zero_le_two (by simpa [hzero] using h)
  have hs0 : Tendsto (fun t => w t ^ 2) atTop (𝓝 0) := by simpa using hlim.pow 2
  apply sq_eq_zero_iff.mp
  exact le_antisymm (ge_of_tendsto hs0 ((eventually_ge_atTop r).mono fun t ht =>
    hs hr (hr.trans ht) ht)) (sq_nonneg _)

/-- The reduced profile is unique on the closed half-line and fixes the potential for `r > 0`. -/
theorem linearizedSphericalPB_unique {eps k q : ℝ} {psi u : ℝ → ℝ}
    (h : IsLinearizedSphericalPB eps k q psi u) :
    (∀ r ≥ 0, u r = (q / (4 * Real.pi * eps)) * Real.exp (-k * r)) ∧
      (∀ r > 0, psi r = screenedPotential eps k q r) := by
  have s := screenedPotential_isLinearizedSphericalPB h.eps_pos h.k_pos q
  have hu (r : ℝ) (hr : 0 ≤ r) : u r = (q / (4 * Real.pi * eps)) * Real.exp (-k * r) := by
    apply sub_eq_zero.mp
    refine zero_of_decaying_difference (k := k) (h.continuous_u.sub s.continuous_u)
      (h.continuous_deriv_u.sub s.continuous_deriv_u)
      (fun t ht => (h.hasDerivAt_u t ht).fun_sub (s.hasDerivAt_u t ht)) ?_ ?_ ?_ r hr
    · intro t ht
      exact ((h.ode t ht).fun_sub (s.ode t ht)).congr_deriv (mul_sub _ _ _).symm
    · exact sub_eq_zero.mpr (h.point_charge_bc.trans s.point_charge_bc.symm)
    · have hlim := h.decay_at_infinity.sub s.decay_at_infinity
      rw [sub_zero] at hlim
      exact hlim
  refine ⟨hu, fun r hr => mul_left_cancel₀ hr.ne' ?_⟩
  exact (h.u_eq r hr).symm.trans ((hu r hr.le).trans (s.u_eq r hr))

/-- A unit point charge in a medium with unit permittivity and screening length. -/
theorem isLinearizedSphericalPB_witness :
    ∃ eps k q psi u, IsLinearizedSphericalPB eps k q psi u :=
  ⟨1, 1, 1, _, _, screenedPotential_isLinearizedSphericalPB one_pos one_pos 1⟩

theorem atmospherePotential_tendsto (eps k q : ℝ) :
    Tendsto (fun r => screenedPotential eps k q r - coulombPotential eps q r)
      (𝓝[>] 0) (𝓝 (-(q * k) / (4 * Real.pi * eps))) := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-k * r)) (-k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-k)).exp)
  have h := hd.tendsto_slope_zero_right.const_mul (q / (4 * Real.pi * eps))
  convert h using 1
  · funext r
    simp [screenedPotential, coulombPotential, div_eq_mul_inv]
    ring
  · congr 1
    ring

/-- Reversible excess work, integrating the regular part of the potential. -/
def chargingEnergy (eps k q : ℝ) : ℝ :=
  ∫ u in 0..q, limUnder (𝓝[>] (0 : ℝ))
    (fun r => screenedPotential eps k u r - coulombPotential eps u r)

theorem chargingEnergy_eq (eps k q : ℝ) :
    chargingEnergy eps k q = -(q ^ 2 * k) / (8 * Real.pi * eps) := by
  unfold chargingEnergy
  calc
    _ = ∫ u in 0..q, u * (-k / (4 * Real.pi * eps)) := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      rw [(atmospherePotential_tendsto eps k u).limUnder_eq]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

/-- Positive-root screening parameter from the linearized charge susceptibility. -/
def inverseDebyeLength (eps thermal e : ℝ) (z c : ι → ℝ) : ℝ :=
  Real.sqrt ((e ^ 2 / (eps * thermal)) * ∑ i, c i * z i ^ 2)

/-- Coefficient of the square root of ionic strength in the inverse screening length. -/
def screeningScale (eps thermal e : ℝ) : ℝ := Real.sqrt (2 * e ^ 2 / (eps * thermal))

/-- Algebraic factorization for signed weights. Squaring valences does not guarantee
nonnegative strength when a density is negative. For negative strength both sides vanish
by the convention for `Real.sqrt`. Use `inverseDebyeLength_eq_of_nonneg` for densities. -/
theorem inverseDebyeLength_eq (eps thermal e : ℝ) (z c : ι → ℝ)
    (hε : 0 < eps) (ht : 0 < thermal) :
    inverseDebyeLength eps thermal e z c =
      screeningScale eps thermal e * Real.sqrt (ionicStrength z c) := by
  unfold inverseDebyeLength screeningScale ionicStrength
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * e ^ 2 / (eps * thermal))]
  congr 1
  ring

/-- Nonnegative number densities give a nonnegative susceptibility. The physical screening
parameter is its nonnegative square root, including zero in the absence of charged ions. -/
theorem inverseDebyeLength_eq_of_nonneg (eps thermal e : ℝ) (z c : ι → ℝ)
    (hε : 0 < eps) (ht : 0 < thermal) (hc : ∀ i, 0 ≤ c i) :
    inverseDebyeLength eps thermal e z c =
      screeningScale eps thermal e * Real.sqrt (ionicStrength z c) := by
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hc i) (sq_nonneg (z i))
  unfold inverseDebyeLength screeningScale
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (by positivity) hs) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (ionicStrength_nonneg z hc)]
  unfold ionicStrength
  ring

/-- With inverse thermal energy as `beta`, this is the coefficient of the potential
in the screened operator of `ImplicitSolvationContinuum.poissonBoltzmann_linearization`. -/
theorem inverseDebyeLength_sq_eq_pb_screening (eps thermal e : ℝ) (z c : ι → ℝ)
    (hε : 0 < eps) (ht : 0 < thermal) (hc : ∀ i, 0 ≤ c i) :
    (inverseDebyeLength eps thermal e z c) ^ 2 =
      2 * (1 / thermal) * ImplicitSolvationContinuum.ionicStrength c (fun i => e * z i) / eps := by
  rw [inverseDebyeLength_eq_of_nonneg eps thermal e z c hε ht hc, mul_pow,
    Real.sq_sqrt (ionicStrength_nonneg z hc), screeningScale, Real.sq_sqrt (by positivity),
    ← ionicStrength_mul_charge_sq_eq]
  ring

/-- Thermodynamic relation between excess chemical potential and activity. -/
def singleIonActivity (eps thermal k q : ℝ) : ℝ := Real.exp (chargingEnergy eps k q / thermal)

/-- Debye–Hückel limiting coefficient on the natural logarithm scale. -/
def limitingCoefficient (eps thermal e : ℝ) : ℝ :=
  e ^ 2 * screeningScale eps thermal e / (8 * Real.pi * eps * thermal)

/-- The single-ion limiting law at nonnegative ionic strength, including the dilute endpoint. -/
theorem log_singleIonActivity (eps thermal e z I : ℝ) (hI : 0 ≤ I) :
    Real.log (singleIonActivity eps thermal (screeningScale eps thermal e * Real.sqrt I) (e * z)) =
      -limitingCoefficient eps thermal e * z ^ 2 * Real.sqrt I := by
  rw [singleIonActivity, Real.log_exp, chargingEnergy_eq, limitingCoefficient]
  rcases hI.eq_or_lt with rfl | _
  · simp
  · ring

/-- Stoichiometric geometric mean with positive real multiplicities. -/
def meanActivity (np nm gp gm : ℝ) : ℝ := (gp ^ np * gm ^ nm) ^ (1 / (np + nm))

theorem log_meanActivity {np nm zp zm gp gm A I : ℝ}
    (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (hgp : 0 < gp) (hgm : 0 < gm)
    (hlp : Real.log gp = -A * zp ^ 2 * Real.sqrt I)
    (hlm : Real.log gm = -A * zm ^ 2 * Real.sqrt I) :
    Real.log (meanActivity np nm gp gm) = -A * |zp * zm| * Real.sqrt I := by
  have hcharge : np * zp ^ 2 + nm * zm ^ 2 = -(zp * zm) * (np + nm) := by
    linear_combination (zp + zm) * hn
  rw [meanActivity, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hgp, Real.log_rpow hgm, hlp, hlm, abs_of_neg (mul_neg_of_pos_of_neg hzp hzm)]
  field_simp [(add_pos hp hm).ne']
  linear_combination -A * Real.sqrt I * hcharge

theorem log10_meanActivity {np nm zp zm gp gm A I : ℝ}
    (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (hgp : 0 < gp) (hgm : 0 < gm)
    (hlp : Real.log gp = -A * zp ^ 2 * Real.sqrt I)
    (hlm : Real.log gm = -A * zm ^ 2 * Real.sqrt I) :
    Real.logb 10 (meanActivity np nm gp gm) = -(A / Real.log 10) * |zp * zm| * Real.sqrt I := by
  rw [Real.logb, log_meanActivity hp hm hzp hzm hn hgp hgm hlp hlm]
  ring

/-- Mean activity along a dilution curve, computed from the two charging integrals. -/
def meanActivityAt (eps thermal e np nm zp zm I : ℝ) : ℝ :=
  let k := screeningScale eps thermal e * Real.sqrt I
  meanActivity np nm (singleIonActivity eps thermal k (e * zp))
    (singleIonActivity eps thermal k (e * zm))

section Dilution

variable {np nm zp zm : ℝ} (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
  (hn : np * zp + nm * zm = 0)
include hp hm hzp hzm hn

/-- The mean activity of a neutral salt at nonnegative ionic strength. -/
theorem meanActivityAt_eq_exp (eps thermal e I : ℝ) (hI : 0 ≤ I) :
    meanActivityAt eps thermal e np nm zp zm I =
      Real.exp (-limitingCoefficient eps thermal e * |zp * zm| * Real.sqrt I) := by
  unfold meanActivityAt
  rw [← log_meanActivity hp hm hzp hzm hn (Real.exp_pos _) (Real.exp_pos _)
    (log_singleIonActivity eps thermal e zp I hI) (log_singleIonActivity eps thermal e zm I hI)]
  apply (Real.exp_log _).symm
  exact Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)) _

theorem meanActivityAt_tendsto_one (eps thermal e : ℝ) :
    Tendsto (meanActivityAt eps thermal e np nm zp zm) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul
    (-limitingCoefficient eps thermal e * |zp * zm|)
  have hlim := h.rexp.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Real.sqrt_zero, mul_zero, Real.exp_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with I (hI : 0 < I)
  exact (meanActivityAt_eq_exp hp hm hzp hzm hn eps thermal e I hI.le).symm

theorem meanActivityAt_strictAntiOn (eps thermal e : ℝ)
    (hA : 0 < limitingCoefficient eps thermal e) :
    StrictAntiOn (meanActivityAt eps thermal e np nm zp zm) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [meanActivityAt_eq_exp hp hm hzp hzm hn eps thermal e y hy,
    meanActivityAt_eq_exp hp hm hzp hzm hn eps thermal e x hx, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left (Real.sqrt_lt_sqrt hx hxy)
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) (abs_pos.mpr (mul_ne_zero hzp.ne' hzm.ne)))

end Dilution

open Chemlib.Foundations.Premises

/-- The limiting law gives unit mean activity coefficient at zero ionic strength. -/
@[chemlib_simp] theorem meanActivityAt_zero (k : BoltzmannConstant) (t : PositiveTemperature)
    {eps e np nm zp zm : ℝ} (_heps : 0 < eps) (_he : 0 < e) (hp : 0 < np) (hm : 0 < nm)
    (hzp : 0 < zp) (hzm : zm < 0) (hn : np * zp + nm * zm = 0) :
    meanActivityAt eps (k.kB * t.T) e np nm zp zm 0 = 1 := by
  rw [meanActivityAt_eq_exp hp hm hzp hzm hn _ _ _ _ le_rfl, Real.sqrt_zero, mul_zero,
    Real.exp_zero]

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

variable (q : Quantity Concentration)

/-- Ionic strength of a symmetric monovalent electrolyte at concentration q per species. -/
def monovalentStrength : Quantity Concentration :=
  ⟨ionicStrength ![1, -1] ![q.value, q.value]⟩

/-- The ionic strength equals the concentration of either species. -/
theorem monovalentStrength_eq (_hq : 0 < q.value) : monovalentStrength q = q :=
  Quantity.value_injective (ionicStrength_one_one q.value)

/-- The ionic strength times RT supplies a positive pressure scale. -/
theorem monovalentStrength_pressure_pos (t : ThermalState) (hq : 0 < q.value) :
    0 < (Quantity.cast (by dim_eq)
      (monovalentStrength q * molarThermalEnergyQuantity t) : Quantity Pressure).value := by
  rw [monovalentStrength_eq q hq]
  exact mul_pos hq (molarThermalEnergyQuantity_pos t)

end

open Chemlib.Foundations

/-- Ionic strength commutes with a common linear concentration response. -/
theorem ionicStrength_response {A : Type*} [LinearTransportLaw A] (a : A)
    {ι : Type*} [Fintype ι] (z c : ι → ℝ) :
    ionicStrength z (fun i => LinearTransportLaw.J a (c i)) =
      LinearTransportLaw.J a (ionicStrength z c) := by
  simp only [LinearTransportLaw.linear, ionicStrength, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

end Chemlib.Electrochemistry.DebyeHuckelActivity

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.Electrochemistry

variable {S : Type*} [Fintype S]

/-- Molal electrolyte on a one-kilogram solvent basis. -/
structure DebyeHuckelElectrolyteMixture (S : Type*) [Fintype S] extends IdealMixtureState S where
  /-- Ionic valences. -/
  z : S → ℝ
  /-- Dielectric permittivity. -/
  ε : ℝ
  /-- Thermal energy per particle. -/
  kT : ℝ
  /-- Elementary charge magnitude. -/
  e : ℝ
  permittivity_pos : 0 < ε
  energy_pos : 0 < kT
  charge_pos : 0 < e
  strength_pos : 0 < DebyeHuckelActivity.ionicStrength z amount
  coefficient_pos : 0 < DebyeHuckelActivity.limitingCoefficient ε kT e

namespace DebyeHuckelElectrolyteMixture

open DebyeHuckelActivity

/-- Molality times the limiting-law activity coefficient. -/
instance : ChemicalMixture (DebyeHuckelElectrolyteMixture S) S :=
  ChemicalMixture.comap fun m =>
    (⟨m.toMixtureSample, fun i => m.amount i *
      Real.exp (-limitingCoefficient m.ε m.kT m.e * m.z i ^ 2 *
        Real.sqrt (ionicStrength m.z m.amount)),
      fun i => mul_pos (m.pos i) (Real.exp_pos _)⟩ : ActivityMixtureState S)

/-- The exponential correction equals the screened charging model. -/
theorem single_ion (m : DebyeHuckelElectrolyteMixture S) (i : S) :
    activity m i = m.amount i * singleIonActivity m.ε m.kT
      (screeningScale m.ε m.kT m.e * Real.sqrt (ionicStrength m.z m.amount)) (m.e * m.z i) := by
  rw [← Real.exp_log (show 0 < singleIonActivity m.ε m.kT
    (screeningScale m.ε m.kT m.e * Real.sqrt (ionicStrength m.z m.amount)) (m.e * m.z i)
    from Real.exp_pos _), log_singleIonActivity _ _ _ _ _ m.strength_pos.le]
  rfl

end DebyeHuckelElectrolyteMixture

end Chemlib.Bridges

end
