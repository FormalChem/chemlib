/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.IdealGasAndEnsembles
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Three-dimensional Sommerfeld gas

## Physical scope

Two spin states per periodic-box momentum, a continuum of modes with cell volume
`(2π)³/V`, dispersion `E = ℏ² k²/(2m)`, independent occupations and a rigid box.
Energy is measured from the band bottom. The density of states includes the box
volume. Thermal energy is `θ = k_B T`. Low-temperature coefficients refer to
fixed particle number. We pair particle and hole energies about μ and compute the
tail moment by a geometric series and the Basel sum. Dominated convergence
is applied separately to the integral and its temperature derivative.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` extends `BoltzmannConstant` with
  positive box volume `volume`, particle mass `mass`, reduced Planck constant
  `hbar`, and number density `density`.
- **Physical idealizations**: Non-interacting spin-1/2 fermions with parabolic
  dispersion `E = ℏ² k²/(2m)` in a rigid three-dimensional periodic box.
- **Validity regime**: Degenerate low-temperature regime `0 < k_B T ≪ E_F` for
  Sommerfeld expansion asymptotics at fixed particle number.
- **Failure modes**: Electron–electron interactions, non-parabolic bands, and
  relativistic dispersion depart from the free quadratic density of states.
- **Regime-independent results**: Exact mode counting, Fermi–Dirac integral
  identities, and particle–hole pairing hold for any positive chemical potential.

Reference: Ashcroft and Mermin, *Solid State Physics* (1976), Ch. 2.
-/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

namespace Chemlib.MaterialsAndSolidState.SommerfeldGas

open Chemlib.Foundations.Premises

/-- Positive physical parameters of the free electron gas. -/
structure ModelAssumptions extends BoltzmannConstant where
  /-- Volume occupied by the gas. -/
  volume : ℝ
  /-- Particle mass. -/
  mass : ℝ
  /-- Reduced Planck constant. -/
  hbar : ℝ
  /-- Particle number per unit volume. -/
  density : ℝ
  volume_pos : 0 < volume
  mass_pos : 0 < mass
  hbar_pos : 0 < hbar
  density_pos : 0 < density

/-- The kinetic coefficient in the quadratic dispersion relation. -/
def kinetic (M : ModelAssumptions) := M.hbar ^ 2 / (2 * M.mass)

private theorem kinetic_pos (M : ModelAssumptions) : 0 < kinetic M :=
  div_pos (sq_pos_of_pos M.hbar_pos) (mul_pos (by norm_num) M.mass_pos)

/-- Count both spin states in a ball of wavevectors of radius `k`. -/
def modeCount (V k : ℝ) := 2 * V / (2 * π) ^ 3 * (4 * π / 3 * k ^ 3)

/-- Coefficient of the square root of energy in the density of states. -/
def prefactor (M : ModelAssumptions) :=
  M.volume / (2 * π ^ 2) * (kinetic M)⁻¹ ^ (3 / 2 : ℝ)

/-- Density of states at energy `E`. -/
def dos (M : ModelAssumptions) (E : ℝ) := prefactor M * √E

/-- Zero-temperature Fermi energy at the specified number density. -/
def fermiEnergy (M : ModelAssumptions) := kinetic M * (3 * π ^ 2 * M.density) ^ (2 / 3 : ℝ)

private theorem prefactor_pos (M : ModelAssumptions) : 0 < prefactor M :=
  mul_pos (div_pos M.volume_pos (by positivity)) (rpow_pos_of_pos (inv_pos.mpr (kinetic_pos M)) _)

private theorem fermi_pos (M : ModelAssumptions) : 0 < fermiEnergy M :=
  mul_pos (kinetic_pos M) (rpow_pos_of_pos (mul_pos (by positivity) M.density_pos) _)

private theorem modes (M : ModelAssumptions) {E : ℝ} (h : 0 ≤ E) :
    modeCount M.volume (√(E / kinetic M)) = 2 / 3 * prefactor M * E ^ (3 / 2 : ℝ) := by
  rw [modeCount, sqrt_eq_rpow, ← rpow_mul_natCast (div_nonneg h (kinetic_pos M).le)]
  push_cast
  rw [show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num, div_eq_mul_inv E,
    mul_rpow h (inv_nonneg.mpr (kinetic_pos M).le)]
  unfold prefactor
  field_simp
  ring

theorem densityOfStates_from_modes (M : ModelAssumptions) {E : ℝ} (h : 0 < E) :
    HasDerivAt (fun u => modeCount M.volume (√(u / kinetic M))) (dos M E) E := by
  apply HasDerivAt.congr_of_eventuallyEq _ (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h)
    (fun y hy => modes M (le_of_lt hy)))
  apply ((Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl h.ne')).const_mul
    (2 / 3 * prefactor M)).congr_deriv
  rw [dos, sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

/-- Fermi–Dirac occupation at thermal energy `θ` and chemical potential `μ`. -/
def occupation (θ μ E : ℝ) := (1 + exp ((E - μ) / θ))⁻¹

theorem occupation_zeroTemperature (μ E : ℝ) :
    Tendsto (fun θ => occupation θ μ E) (𝓝[>] 0)
      (𝓝 (if E < μ then 1 else if E = μ then 1 / 2 else 0)) := by
  rcases lt_trichotomy E μ with h | rfl | h
  · simp only [ite_eq_left h, occupation, div_eq_mul_inv]
    have ht := tendsto_id.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr h)
    simpa using ((tendsto_exp_atBot.comp ht).const_add 1).inv₀ (by norm_num)
  · norm_num [occupation, one_div]
  · simp only [ite_eq_right h.not_gt, ite_eq_right h.ne', occupation, div_eq_mul_inv]
    have ht := tendsto_id.inv_tendsto_nhdsGT_zero.const_mul_atTop (sub_pos.mpr h)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_exp_atTop.comp ht))

theorem particleCount_integral (M : ModelAssumptions) {E : ℝ} (_h : 0 ≤ E) :
    (∫ e in 0..E, dos M e) = 2 / 3 * prefactor M * E ^ (3 / 2 : ℝ) := by
  unfold dos
  simp_rw [sqrt_eq_rpow]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring_nf

theorem fermiEnergy_from_density (M : ModelAssumptions) {E : ℝ} (h : 0 ≤ E) :
    (∫ e in 0..E, dos M e) = M.volume * M.density ↔ E = fermiEnergy M := by
  have hF : (fermiEnergy M) ^ (3 / 2 : ℝ) =
      (kinetic M) ^ (3 / 2 : ℝ) * (3 * π ^ 2 * M.density) := by
    rw [fermiEnergy, mul_rpow (kinetic_pos M).le
      (rpow_nonneg (mul_nonneg (by positivity) M.density_pos.le) _),
      ← rpow_mul (mul_nonneg (by positivity) M.density_pos.le)]
    norm_num
  have normF : 2 / 3 * prefactor M * (fermiEnergy M) ^ (3 / 2 : ℝ) = M.volume * M.density := by
    rw [hF, prefactor, inv_rpow (kinetic_pos M).le]
    field_simp [(rpow_pos_of_pos (kinetic_pos M) (3 / 2 : ℝ)).ne']
  rw [particleCount_integral M h, ← normF,
    mul_right_inj' (mul_pos (by norm_num) (prefactor_pos M)).ne']
  exact (rpow_left_inj h (fermi_pos M).le (by norm_num))

theorem energy_integral (M : ModelAssumptions) {E : ℝ} (h : 0 ≤ E) :
    (∫ e in 0..E, e * dos M e) = 2 / 5 * prefactor M * E ^ (5 / 2 : ℝ) := by
  have he : ∀ e ∈ uIcc 0 E, e * dos M e = prefactor M * e ^ (3 / 2 : ℝ) := by
    intro e he
    have hn := (uIcc_of_le h ▸ he).1
    rw [dos, sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one' hn (by norm_num)]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring_nf

theorem meanEnergy_zero (M : ModelAssumptions) :
    (∫ e in 0..fermiEnergy M, e * dos M e) / (M.volume * M.density) =
      3 / 5 * fermiEnergy M := by
  rw [← (fermiEnergy_from_density M (fermi_pos M).le).mpr rfl,
    particleCount_integral M (fermi_pos M).le,
    energy_integral M (fermi_pos M).le, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
    rpow_add_one (fermi_pos M).ne']
  field_simp [(prefactor_pos M).ne', (rpow_pos_of_pos (fermi_pos M) (3 / 2 : ℝ)).ne']

/-- Vary the volume while holding particle number fixed. -/
def groundEnergyAtVolume (M : ModelAssumptions) (V : ℝ) :=
  3 / 5 * (M.volume * M.density) * kinetic M *
    (3 * π ^ 2 * (M.volume * M.density) / V) ^ (2 / 3 : ℝ)

theorem degeneracyPressure (M : ModelAssumptions) :
    -deriv (groundEnergyAtVolume M) M.volume =
      2 / 3 * (∫ e in 0..fermiEnergy M, e * dos M e) / M.volume := by
  have hN := (div_eq_iff (mul_pos M.volume_pos M.density_pos).ne').mp (meanEnergy_zero M)
  have h := (hasDerivAt_const M.volume (3 * π ^ 2 * (M.volume * M.density))).div
    (hasDerivAt_id M.volume) M.volume_pos.ne'
  have hp := (h.rpow_const (p := 2 / 3) (Or.inl (by
    dsimp; exact (div_pos (mul_pos (by positivity) (mul_pos M.volume_pos M.density_pos))
      M.volume_pos).ne'))).const_mul (3 / 5 * (M.volume * M.density) * kinetic M)
  rw [show deriv (groundEnergyAtVolume M) M.volume = _ from hp.deriv, hN]
  simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one]
  have he : 3 * π ^ 2 * (M.volume * M.density) / M.volume = 3 * π ^ 2 * M.density := by
    field_simp [M.volume_pos.ne']
  rw [he, rpow_sub_one (mul_pos (by positivity) M.density_pos).ne', fermiEnergy]
  field_simp [M.volume_pos.ne', M.density_pos.ne']

private def boseMoment (x : ℝ) := x / (exp x - 1)

private theorem bose_integral : (∫ x in Ioi 0, boseMoment x) = π ^ 2 / 6 := by
  let term (n : ℕ) (x : ℝ) := x * exp (-((n + 1 : ℝ) * x))
  have zeta : HasSum (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have value (n : ℕ) : (∫ x in Ioi 0, term n x) = 1 / (n + 1 : ℝ) ^ 2 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := n + 1) (by norm_num) (by positivity)
    have hg := Real.Gamma_nat_eq_factorial 1
    norm_num at hg
    norm_num [term, hg, div_pow] at h ⊢
    exact h
  have pos : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), 0 < x := ae_restrict_mem measurableSet_Ioi
  have hint (n : ℕ) : IntegrableOn (term n) (Ioi 0) :=
    .of_integral_ne_zero (by rw [value]; positivity)
  have hn (n : ℕ) : (∫ x in Ioi 0, ‖term n x‖) = 1 / (n + 1 : ℝ) ^ 2 := by
    rw [← value]
    apply integral_congr_ae
    filter_upwards [pos] with x hx using Real.norm_of_nonneg (mul_nonneg hx.le (exp_pos _).le)
  have hs := hasSum_integral_of_summable_integral_norm hint (by simpa only [hn] using zeta.summable)
  rw [show (∫ x in Ioi 0, boseMoment x) = ∫ x in Ioi 0, ∑' n, term n x by
    apply integral_congr_ae
    filter_upwards [pos] with x hx
    have e : ∀ n : ℕ, term n x = (x * exp (-x)) * exp (-x) ^ n := by
      intro n
      dsimp [term]
      rw [← Real.exp_nat_mul, mul_assoc x, ← exp_add]
      congr 2
      ring
    simp_rw [e, tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)), boseMoment, exp_neg]
    field_simp [(exp_pos x).ne', (one_lt_exp_iff.mpr hx).ne',
      sub_ne_zero.mpr (one_lt_exp_iff.mpr hx).ne']]
  exact (hs.congr_fun (fun n => (value n).symm)).unique zeta

/-- First moment of the particle tail of the Fermi–Dirac step. -/
theorem fermiDirac_tailMoment :
    (∫ x : ℝ in Ioi 0, x / (1 + exp x)) = π ^ 2 / 12 := by
  have hb : IntegrableOn boseMoment (Ioi 0) :=
    .of_integral_ne_zero (by rw [bose_integral]; positivity)
  have h2 : IntegrableOn (fun x => boseMoment (2 * x)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_comp_mul_left_iff boseMoment 0 (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa using hb)
  calc
    _ = ∫ x : ℝ in Ioi 0, boseMoment x - boseMoment (2 * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 1 < exp x := one_lt_exp_iff.mpr hx
      simp only [boseMoment, two_mul, exp_add]
      field_simp [show exp x - 1 ≠ 0 by linarith, show exp x ^ 2 - 1 ≠ 0 by nlinarith,
        show exp x * exp x - 1 ≠ 0 by nlinarith,
        show 1 + exp x ≠ 0 by linarith]
      ring
    _ = _ := by
      rw [integral_sub hb h2, integral_comp_mul_left_Ioi _ _ (by norm_num : (0 : ℝ) < 2)]
      norm_num [bose_integral]
      ring

theorem model_exists : ∃ M : ModelAssumptions, fermiEnergy M = 1 ∧
    (∫ e in 0..1, dos M e) = 1 := by
  let M : ModelAssumptions :=
    { volume := 3 * π ^ 2, mass := 1 / 2, hbar := 1, kB := 1, density := 1 / (3 * π ^ 2)
      volume_pos := by positivity
      mass_pos := by norm_num
      hbar_pos := one_pos, kB_pos := one_pos
      density_pos := by positivity }
  have hn : 3 * π ^ 2 * M.density = 1 := by dsimp [M]; field_simp
  have hf : fermiEnergy M = 1 := by rw [fermiEnergy, hn]; norm_num [kinetic, M]
  refine ⟨M, hf, ?_⟩
  exact ((fermiEnergy_from_density M zero_le_one).mpr hf.symm).trans hn

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Parabolic energy at wave number k for kinetic coefficient ℏ²/(2m). -/
def freeElectronEnergy (a : Quantity (Energy + Area)) (k : Quantity (-base .length)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    (a * k * k)

@[chemlib_simp] theorem freeElectronEnergy_value
    (a : Quantity (Energy + Area)) (k : Quantity (-base .length)) :
    (freeElectronEnergy a k).value =
      a.value * k.value ^ 2 := by
  unfold freeElectronEnergy
  chemlib_units

@[chemlib_simp] theorem freeElectronEnergy_toUnits
    (u : UnitScale) (a : Quantity (Energy + Area)) (k : Quantity (-base .length)) :
    toUnits u (freeElectronEnergy a k) =
      toUnits u a * toUnits u k * toUnits u k := by
  simp only [freeElectronEnergy, toUnits_cast, toUnits_mul]

end

end Chemlib.MaterialsAndSolidState.SommerfeldGas

namespace Chemlib.MaterialsAndSolidState.SommerfeldGas

open Chemlib.Thermodynamics.EquationOfStateClass

/-- Cold pressure from the derivative of the fixed-particle ground energy. -/
noncomputable instance coldGas : EquationOfState ModelAssumptions where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.volume * m.density * m.kB
  gasConstant_pos m := mul_pos (mul_pos m.volume_pos m.density_pos) m.kB_pos
  pressure m _ v := -deriv (groundEnergyAtVolume m) v

/-- The cold pressure is two fifths of the Fermi energy times number density. -/
theorem cold_pressure (m : ModelAssumptions) :
    EquationOfState.pressure m 0 m.volume = 2 / 5 * m.density * fermiEnergy m := by
  change -deriv (groundEnergyAtVolume m) m.volume = _
  rw [degeneracyPressure, (div_eq_iff (mul_pos m.volume_pos m.density_pos).ne').mp
    (meanEnergy_zero m)]
  field_simp [m.volume_pos.ne']

end Chemlib.MaterialsAndSolidState.SommerfeldGas
