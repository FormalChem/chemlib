/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.FluidPhases

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ideal gas entropy, adiabats and finite grand canonical ensembles

## ModelAssumptions

- **Premise structure**: `HeatEngineCycle` collects the two reservoir balances. The engine takes
  heat `QH` from the hot reservoir, rejects `QC` to the cold reservoir and delivers work `W`.
- **Physical idealizations**: The gas is classical, monatomic, nonrelativistic and noninteracting.
  Planck's and Boltzmann's constants are set to one. The adiabat is quasistatic with constant
  heat-capacity ratio above one. The finite grand ensemble has fixed real energies and one state
  per particle count from zero through the cutoff.
- **Validity regime**: Volume, temperature, mass and inverse temperature are positive. Physical
  particle counts start at one for the gas entropy, extended here to positive reals using
  Stirling's approximation `log(N!) ≈ N log N − N` in the thermodynamic limit. The Carnot
  bound uses positive heat input, ordered positive temperatures, cyclic energy conservation
  and nonnegative entropy production in the two reservoirs together.
- **Failure modes**: Small particle numbers can invalidate Stirling's approximation, and the
  finite ensemble omits states above its cutoff. Zero heat input leaves efficiency undefined.
- **Regime-independent results**: Extensivity is exact for the stated entropy formula.
  The Clausius argument for the Carnot bound is independent of the working substance.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace Chemlib.StatisticalMechanics.IdealGasAndEnsembles

/-- Thermal wavelength in the chosen units. -/
def thermalWavelength (m T : ℝ) : ℝ := 1 / Real.sqrt (2 * Real.pi * m * T)

/-- Monatomic ideal-gas entropy with the Stirling correction for indistinguishability. -/
def sackurTetrode (N V T m : ℝ) : ℝ :=
  N * (Real.log (V / (N * thermalWavelength m T ^ 3)) + 5 / 2)

/-- Entropy without the Gibbs factor for indistinguishable particles. -/
def sackurTetrodeUncorrected (N V T m : ℝ) : ℝ :=
  N * (Real.log (V / thermalWavelength m T ^ 3) + 3 / 2)

/-- Temperature along the ideal-gas adiabat through the reference state. -/
def adiabaticT (γ T0 V0 V : ℝ) : ℝ := T0 * (V0 / V) ^ (γ - 1)

private def boltzmannFactor (β μ : ℝ) {n : ℕ} (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) : ℝ :=
  Real.exp (β * μ * N.val) * Real.exp (-(β * E N))

/-- Partition function with particle counts from zero to `n` inclusive. -/
def grandZ (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : ℝ :=
  ∑ N, Real.exp (β * μ * N.val) * Real.exp (-(β * E N))

/-- Normalized probability of the state with particle count `N`. -/
def grandW (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) : ℝ :=
  Real.exp (β * μ * N.val) * Real.exp (-(β * E N)) / grandZ β μ n E

/-- Expected particle count. -/
def grandMeanN (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : ℝ := ∑ N, grandW β μ n E N * (N.val : ℝ)

/-- Variance of the particle count as a centered second moment. -/
def grandVarN (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : ℝ :=
  ∑ N, grandW β μ n E N * ((N.val : ℝ) - grandMeanN β μ n E) ^ 2

/-- Scaling volume and particle count together scales Sackur–Tetrode entropy. -/
theorem sackurTetrode_extensive (N V T m lam : ℝ) (_hN : 0 < N) (_hV : 0 < V) (_hT : 0 < T)
    (_hm : 0 < m) (hlam : 0 < lam) :
    sackurTetrode (lam * N) (lam * V) T m = lam * sackurTetrode N V T m := by
  unfold sackurTetrode
  rw [mul_assoc lam N (thermalWavelength m T ^ 3), mul_div_mul_left _ _ hlam.ne', mul_assoc]

/-- Omitting the Gibbs correction adds a mixing term when the system doubles. -/
theorem gibbs_gap (N V T m : ℝ) (_hN : 0 < N) (hV : 0 < V) (hT : 0 < T) (hm : 0 < m) :
    sackurTetrodeUncorrected (2 * N) (2 * V) T m =
      2 * sackurTetrodeUncorrected N V T m + 2 * N * Real.log 2 := by
  have hw : 0 < thermalWavelength m T := by unfold thermalWavelength; positivity
  unfold sackurTetrodeUncorrected
  rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hV (pow_pos hw 3)).ne']
  ring

/-- Doubling volume and particle count gives the equal-gas mixing corollary. -/
theorem mixing_entropy_corrected (N V T m : ℝ) (hN : 0 < N) (hV : 0 < V) (hT : 0 < T)
    (hm : 0 < m) :
    sackurTetrode (2 * N) (2 * V) T m = 2 * sackurTetrode N V T m :=
  sackurTetrode_extensive N V T m 2 hN hV hT hm (by norm_num)

/-- The ideal adiabat preserves pressure times volume to the adiabatic exponent. -/
theorem adiabat_pvGamma (γ T0 V0 V nR : ℝ) (_hγ : 1 < γ) (_hT0 : 0 < T0) (hV0 : 0 < V0)
    (hV : 0 < V) :
    (nR / V) * adiabaticT γ T0 V0 V * V ^ γ = (nR / V0) * T0 * V0 ^ γ := by
  rw [adiabaticT, Real.div_rpow hV0.le hV.le, Real.rpow_sub_one hV0.ne', Real.rpow_sub_one hV.ne']
  field_simp [hV.ne', hV0.ne', (Real.rpow_pos_of_pos hV γ).ne']

/-- Expansion along the adiabat strictly reduces temperature. -/
theorem adiabaticT_strictAnti (γ T0 V0 : ℝ) (hγ : 1 < γ) (hT0 : 0 < T0) (hV0 : 0 < V0) :
    StrictAntiOn (adiabaticT γ T0 V0) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_nonneg hV0.le (le_of_lt hy))
    (div_lt_div_of_pos_left hV0 hx hxy) (sub_pos.mpr hγ)) hT0

/-- A two-reservoir cycle with no net change of internal energy or working-fluid entropy.
Heat input and rejected heat are measured as positive transfers in their respective directions. -/
structure HeatEngineCycle (QH QC TC TH W : ℝ) : Prop where
  /-- The engine absorbs heat from the hot reservoir. -/
  heat_pos : 0 < QH
  /-- The cold reservoir has positive absolute temperature. -/
  cold_pos : 0 < TC
  /-- The hot reservoir is at least as warm as the cold reservoir. -/
  ordered : TC ≤ TH
  /-- Net absorbed heat becomes work over one cycle. -/
  first_law : W = QH - QC
  /-- The total reservoir entropy change is nonnegative. -/
  second_law : 0 ≤ QC / TC - QH / TH

/-- The efficiency lost to entropy production is exactly `TC ΔS / QH`. -/
theorem HeatEngineCycle.efficiency_gap {QH QC TC TH W : ℝ}
    (h : HeatEngineCycle QH QC TC TH W) :
    1 - TC / TH - W / QH = TC / QH * (QC / TC - QH / TH) := by
  rw [h.first_law]
  field_simp [h.heat_pos.ne', h.cold_pos.ne', (h.cold_pos.trans_le h.ordered).ne']
  ring

/-- The first and second laws imply the Carnot bound even for equal temperatures. -/
theorem HeatEngineCycle.carnot_bound {QH QC TC TH W : ℝ}
    (h : HeatEngineCycle QH QC TC TH W) : W / QH ≤ 1 - TC / TH := by
  rw [← sub_nonneg, h.efficiency_gap]
  exact mul_nonneg (div_pos h.cold_pos h.heat_pos).le h.second_law

/-- Attainment of the Carnot bound is equivalent to zero entropy production. -/
theorem HeatEngineCycle.carnot_eq_iff {QH QC TC TH W : ℝ}
    (h : HeatEngineCycle QH QC TC TH W) :
    W / QH = 1 - TC / TH ↔ QC / TC - QH / TH = 0 := by
  rw [eq_comm, ← sub_eq_zero, h.efficiency_gap, mul_eq_zero,
    or_iff_right (div_pos h.cold_pos h.heat_pos).ne']

/-- At the same heat input and temperatures, one cycle attains the bound and
a second cycle produces entropy while delivering strictly positive work. -/
theorem heatEngineCycle_witness :
    HeatEngineCycle 4 2 1 2 2 ∧ (2 : ℝ) / 4 = 1 - 1 / 2 ∧
    HeatEngineCycle 4 3 1 2 1 ∧ (1 : ℝ) / 4 < 1 - 1 / 2 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num

/-- Direct algebraic consequence of the entropy inequality already expressed in heat ratios. -/
theorem carnot_efficiency_le (QH QC TC TH : ℝ) (_hQH : 0 < QH) (_hTC : 0 < TC)
    (_hTC_lt_TH : TC < TH) (hclausius : TC / TH ≤ QC / QH) :
    1 - QC / QH ≤ 1 - TC / TH :=
  sub_le_sub_left hclausius 1

/-- Direct substitution of the reversible entropy balance in heat-ratio form. -/
theorem carnot_reversible_eq (QH QC TC TH : ℝ) (h : QC / QH = TC / TH) :
    1 - QC / QH = 1 - TC / TH := by rw [h]

/-- For a cyclic engine, nonnegative total reservoir entropy change and the first law
bound the work delivered per unit of heat absorbed. -/
theorem carnot_efficiency_le_of_clausius (QH QC TC TH W : ℝ) (hQH : 0 < QH) (hTC : 0 < TC)
    (hTC_lt_TH : TC < TH) (hclausius : 0 ≤ QC / TC - QH / TH) (hfirst : W = QH - QC) :
    W / QH ≤ 1 - TC / TH := by
  exact HeatEngineCycle.carnot_bound ⟨hQH, hTC, hTC_lt_TH.le, hfirst, hclausius⟩

private theorem factor_pos (β μ : ℝ) {n : ℕ} (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    0 < boltzmannFactor β μ E N :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem grandZ_pos (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) : 0 < grandZ β μ n E :=
  Finset.sum_pos (fun N _ => factor_pos β μ E N) Finset.univ_nonempty

private theorem grandW_pos (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    0 < grandW β μ n E N :=
  div_pos (factor_pos β μ E N) (grandZ_pos β μ n E)

private theorem grandW_sum (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) :
    ∑ N, grandW β μ n E N = 1 := by
  unfold grandW
  rw [← Finset.sum_div]
  exact div_self (grandZ_pos β μ n E).ne'

private theorem factor_hasDerivAt (β μ : ℝ) {n : ℕ} (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    HasDerivAt (fun u => boltzmannFactor β u E N) (β * boltzmannFactor β μ E N * N.val) μ := by
  apply (((((hasDerivAt_id μ).const_mul β).mul_const (N.val : ℝ)).exp).mul_const
    (Real.exp (-(β * E N)))).congr_deriv
  simp only [boltzmannFactor, id_eq]
  ring

private theorem grandW_hasDerivAt (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (N : Fin (n + 1)) :
    HasDerivAt (fun u => grandW β u n E N)
      (β * grandW β μ n E N * (N.val - grandMeanN β μ n E)) μ := by
  have hZ : HasDerivAt (fun u => grandZ β u n E)
      (β * (grandMeanN β μ n E * grandZ β μ n E)) μ := by
    apply (HasDerivAt.fun_sum (fun i _ => factor_hasDerivAt β μ E i)).congr_deriv
    unfold grandMeanN grandW boltzmannFactor
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(grandZ_pos β μ n E).ne']
  apply ((factor_hasDerivAt β μ E N).div hZ (grandZ_pos β μ n E).ne').congr_deriv
  unfold grandW boltzmannFactor
  field_simp [(grandZ_pos β μ n E).ne']

/-- Differentiate the mean particle count with respect to chemical potential. -/
theorem meanN_hasDerivAt (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (_hβ : 0 < β) :
    HasDerivAt (fun μ => grandMeanN β μ n E) (β * grandVarN β μ n E) μ := by
  have centered : (∑ i, grandW β μ n E i * (i.val - grandMeanN β μ n E)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, grandW_sum, one_mul]
    exact sub_self _
  apply (HasDerivAt.fun_sum (fun i _ => (grandW_hasDerivAt β μ n E i).mul_const
    (i.val : ℝ))).congr_deriv
  calc
    _ = β * grandVarN β μ n E +
        β * ((∑ i, grandW β μ n E i * (i.val - grandMeanN β μ n E)) * grandMeanN β μ n E) := by
      unfold grandVarN
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [centered]; ring

/-- The grand canonical particle-number variance is nonnegative. -/
theorem grandVarN_nonneg (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (_hβ : 0 < β) :
    0 ≤ grandVarN β μ n E :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (grandW_pos β μ n E i).le (sq_nonneg _))

/-- Only a zero particle cutoff gives vanishing number variance. -/
theorem grandVarN_eq_zero_iff (β μ : ℝ) (n : ℕ) (E : Fin (n + 1) → ℝ) (_hβ : 0 < β) :
    grandVarN β μ n E = 0 ↔ n = 0 := by
  constructor
  · intro hv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : Fin (n + 1)) _ => mul_nonneg (grandW_pos β μ n E i).le
        (sq_nonneg ((i.val : ℝ) - grandMeanN β μ n E)))).mp hv
    have hcount (i : Fin (n + 1)) : (i.val : ℝ) = grandMeanN β μ n E := by
      have hs := (mul_eq_zero.mp
          (hall i (Finset.mem_univ _))).resolve_left (grandW_pos β μ n E i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have heq := (hcount (Fin.last n)).trans (hcount 0).symm
    simpa using heq
  · rintro rfl
    simp [grandVarN, grandMeanN]

open Chemlib.Foundations.Premises

open CanonicalSystem CanonicalSystem.CanonicalEnsemble

/-- Classical monatomic gas with a fixed positive particle count and Planck constant one. -/
structure IdealGasCanonical where
  /-- Number of indistinguishable particles. -/
  particles : ℕ
  /-- The sample contains at least one particle. -/
  particles_pos : 0 < particles
  /-- Container volume. -/
  volume : ℝ
  /-- The system has positive volume. -/
  volume_pos : 0 < volume
  /-- Single-particle mass. -/
  mass : ℝ
  /-- The particle mass is positive. -/
  mass_pos : 0 < mass
  /-- Energy scale per unit temperature. -/
  k : BoltzmannConstant
  /-- Absolute temperature. -/
  temp : PositiveTemperature

/-- One particle in a unit volume gives an admissible gas. -/
theorem idealGasCanonical_nonempty : Nonempty IdealGasCanonical :=
  ⟨⟨1, Nat.zero_lt_one, 1, one_pos, 1, one_pos, ⟨1, one_pos⟩, ⟨1, one_pos⟩⟩⟩

/-- Thermal energy in the units used by the wavelength formula. -/
def IdealGasCanonical.thermalEnergy (g : IdealGasCanonical) : ℝ := g.k.kB * g.temp.T

/-- Positive thermal energy ensures a finite inverse temperature. -/
theorem IdealGasCanonical.thermalEnergy_pos (g : IdealGasCanonical) : 0 < g.thermalEnergy :=
  mul_pos g.k.kB_pos g.temp.T_pos

/-- Exact classical canonical sum including the Gibbs factorial. -/
def IdealGasCanonical.partition (g : IdealGasCanonical) : ℝ :=
  (g.volume / thermalWavelength g.mass g.thermalEnergy ^ 3) ^ g.particles /
    (g.particles.factorial : ℝ)

/-- The translational modes contribute three quadratic degrees per particle. -/
instance : CanonicalEnsemble IdealGasCanonical where
  invTemp g := 1 / g.thermalEnergy
  partitionZ g := g.partition
  meanEnergy g := 3 * g.particles / 2 * g.thermalEnergy
  energyVariance g := 3 * g.particles / 2 * g.thermalEnergy ^ 2
  freeEnergy g := -g.thermalEnergy * Real.log g.partition
  heatCapacity g := 3 * g.particles / 2
  partitionZ_pos g := by
    have hm := g.mass_pos
    have hv := g.volume_pos
    have ht := g.thermalEnergy_pos
    unfold IdealGasCanonical.partition thermalWavelength
    positivity
  energyVariance_nonneg g := by positivity
  heatCapacity_eq g := by
    have ht := g.thermalEnergy_pos
    field_simp
  freeEnergy_eq g := by simp

/-- The canonical API exposes the gas partition function. -/
@[chemlib_simp]
theorem idealGas_partitionZ (g : IdealGasCanonical) : partitionZ g = g.partition := rfl

/-- Restoring the Boltzmann scale yields the monatomic heat capacity. -/
@[chemlib_simp] theorem idealGas_heatCapacity (g : IdealGasCanonical) :
    heatCapacityPerParticle g g.k.kB = g.k.kB * (3 * g.particles / 2) := rfl

open Chemlib.Thermodynamics.EquationOfStateClass

/-- The pressure law for total volume uses the sample constant N kB. -/
def IdealGasCanonical.eos (g : IdealGasCanonical) : IdealGasEOS :=
  ⟨⟨g.particles * g.k.kB, mul_pos (Nat.cast_pos.mpr g.particles_pos) g.k.kB_pos⟩⟩

/-- The pressure-volume product equals the thermal energy scale times the particle count. -/
theorem IdealGasCanonical.work (g : IdealGasCanonical) :
    EquationOfState.pressure g.eos g.temp.T g.volume * g.volume =
      g.particles * g.thermalEnergy := by
  rw [pressure_mul_volume g.eos g.temp.T_pos g.volume_pos,
    idealGas_compressibility_eq_one g.eos g.temp.T_pos g.volume_pos, one_mul]
  exact mul_assoc (g.particles : ℝ) g.k.kB g.temp.T

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Translational heat capacity of an ideal gas. -/
@[chemlib_thermo_simp] theorem gasCapacityQuantity
    (g : IdealGasCanonical) :
    (⟨CanonicalSystem.heatCapacityPerParticle g g.k.kB⟩ : Quantity Entropy) =
      (3 * (g.particles : ℝ) / 2) • (boltzmannQuantity g.k) := by
  rw [idealGas_heatCapacity]
  unfold boltzmannQuantity
  chemlib_units

/-- Unit conversion for `gasCapacityQuantity`. -/
@[chemlib_simp] theorem toUnits_gasCapacityQuantity (u : UnitScale)
    (g : IdealGasCanonical) :
    toUnits u (⟨CanonicalSystem.heatCapacityPerParticle g g.k.kB⟩ : Quantity Entropy) =
      (3 * (g.particles : ℝ) / 2) * toUnits u (boltzmannQuantity g.k) := by
  rw [gasCapacityQuantity, toUnits_smul]

/-- Free energy relative to an ideal gas determines the normalized partition function. -/
theorem relativeGasPartition {A : Type*} [CanonicalEnsemble A] (m : A) (g : IdealGasCanonical)
    (ht : invTemp m = invTemp g) (hb : invTemp m ≠ 0) :
    partitionZ m / g.partition = Real.exp (-invTemp m * (freeEnergy m - freeEnergy g)) := by
  rw [← idealGas_partitionZ, partitionZ_div_eq_exp_neg_invTemp_mul_freeEnergy_sub m g ht hb]

end Chemlib.StatisticalMechanics.IdealGasAndEnsembles

namespace Chemlib.Bridges

open Chemlib.Foundations Premises Chemlib.Thermodynamics ThermodynamicPhase
open EquationOfStateClass Chemlib.StatisticalMechanics

private theorem molar_conversion {N k V NA R : ℝ} (hN : 0 < N) (hA : 0 < NA)
    (hV : 0 < V) (hR : R = NA * k) (T : ℝ) :
    N * k * T / V = R * T / (V / (N / NA)) := by
  rw [hR]
  field_simp

/-- Total volume and particle count in the canonical ensemble. -/
structure CanonicalIdealGasPhase extends PurePhasePoint where
  /-- Canonical sample supplying the particle count and Boltzmann constant. -/
  gas : IdealGasAndEnsembles.IdealGasCanonical
  /-- Avogadro constant. -/
  NA : ℝ
  /-- The Avogadro constant is positive. -/
  NA_pos : 0 < NA
  /-- The molar gas constant equals the Avogadro constant times the Boltzmann constant. -/
  gas_eq : thermal.R = NA * gas.k.kB
  /-- Total gas volume. -/
  V : ℝ
  /-- The sample volume is positive. -/
  V_pos : 0 < V
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  /-- The isochoric molar heat capacity is positive. -/
  cv_pos : 0 < cv

/-- One mole at unit activity. -/
instance : ChemicalMixture CanonicalIdealGasPhase Unit :=
  PurePhasePoint.mixture CanonicalIdealGasPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase CanonicalIdealGasPhase Unit :=
  PurePhasePoint.phase CanonicalIdealGasPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.gas.eos p.thermal.T p.V,
      div_pos (mul_pos (EquationOfState.gasConstant_pos p.gas.eos) p.thermal.T_pos) p.V_pos⟩
    ⟨P, p.V / ((p.gas.particles : ℝ) / p.NA),
      div_pos p.V_pos (div_pos (Nat.cast_pos.mpr p.gas.particles_pos) p.NA_pos), p.cv, p.cv_pos,
      1 / P.P,
      one_div_pos.mpr P.P_pos,
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem CanonicalIdealGasPhase.pressure_eq (p : CanonicalIdealGasPhase) :
    (pressure p).P = EquationOfState.pressure p.gas.eos p.thermal.T p.V := rfl

/-- Dividing the total volume by the particle count in moles gives the molar gas law. -/
theorem CanonicalIdealGasPhase.molar_conversion (p : CanonicalIdealGasPhase) :
    molarVolume p = p.V / ((p.gas.particles : ℝ) / p.NA) ∧
      (pressure p).P = p.thermal.R * p.thermal.T / molarVolume p :=
  ⟨rfl, Chemlib.Bridges.molar_conversion (Nat.cast_pos.mpr p.gas.particles_pos)
    p.NA_pos p.V_pos p.gas_eq p.thermal.T⟩

end Chemlib.Bridges

end
