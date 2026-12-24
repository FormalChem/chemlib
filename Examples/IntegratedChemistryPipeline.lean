/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.UnitSystems
public import Chemlib.Thermodynamics.DimensionalThermodynamics
public import Chemlib.Kinetics.DimensionalKinetics
public import Chemlib.Electrochemistry.DimensionalElectrochemistry
public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Thermodynamics.EquationOfStateClass

/-!
# Hydrogen oxidation at an isothermal gas-fed electrode

Hydrogen dissociates on equivalent sites. Under a reduced mean-field factorization assuming
equilibrium vibrational occupancy independent of site loading, direct substitution of the
equation-of-state pressure into the Langmuir isotherm (without fugacity corrections), and
consistent molar/per-particle thermal scales (`R = N_A * k_B`), only adsorbed atoms in the
vibrational ground state undergo one-electron oxidation. At fixed temperature compare a
symmetric Butler–Volmer branch with a Marcus model calibrated to the same exchange rate.
All input quantities use SI magnitudes. The output is forward turnover per site in s⁻¹.
-/

@[expose] public section

namespace Examples.IntegratedChemistryPipeline

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Foundations.UnitSystems
open Chemlib.Thermodynamics.EquationOfStateClass Chemlib.Kinetics.ActivatedRateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Electrochemistry

noncomputable section

/-- Gas parameters, electrode conditions and a single adsorbate vibrational mode. -/
structure Cell where
  /-- Bath temperature and molar gas constant. -/
  bath : ThermalState
  /-- Boltzmann constant for the vibrational mode. -/
  k : BoltzmannConstant
  /-- Measured molar volume of the feed. -/
  V : Quantity MolarVolume
  /-- Van der Waals attraction parameter. -/
  a : Quantity (Pressure + 2 • MolarVolume)
  /-- Excluded molar volume. -/
  b : Quantity MolarVolume
  a_pos : 0 < a.value
  b_pos : 0 < b.value
  volume_gt : b.value < V.value
  /-- Dissociative adsorption model for hydrogen. -/
  site : DissociativeLangmuir
  /-- Energy gap between adjacent vibrational levels. -/
  spacing : Quantity Energy
  spacing_pos : 0 < spacing.value
  /-- Attempt frequency for electron transfer. -/
  attempt : Quantity Frequency
  attempt_pos : 0 < attempt.value
  /-- Molar reorganization energy. -/
  reorg : Quantity MolarEnergy
  reorg_pos : 0 < reorg.value
  /-- Electrode overpotential. -/
  bias : Quantity ElectricPotential

namespace Cell

variable (c : Cell)

/-- Ideal gas at the bath gas constant. -/
def ideal : IdealGasEOS := IdealGasEOS.ofGasConstant c.bath.toGasConstant

/-- Noble–Abel gas with the measured excluded volume. -/
def covolume : NobleAbelEOS := ⟨c.bath.toGasConstant, c.b.value, c.b_pos⟩

/-- Van der Waals gas with both attraction and excluded volume. -/
def fluid : VanDerWaalsEOS :=
  ⟨c.a.value, c.b.value, c.bath.R, ⟨c.a_pos, c.b_pos, c.bath.R_pos⟩⟩

/-- Feed pressure predicted at the bath temperature and measured volume. -/
def feed {α : Type} [EquationOfState α] (gas : α) : Quantity Pressure :=
  ⟨EquationOfState.pressure gas c.bath.T c.V.value⟩

/-- Compare predicted site populations using the same measured molar volume. -/
def loading {α : Type} [EquationOfState α] (gas : α) : ℝ :=
  AdsorptionIsotherm.coverage c.site (c.feed gas).value

theorem ideal_loading_le_covolume : c.loading c.ideal ≤ c.loading c.covolume :=
  coverage_le_of_le c.site (div_pos (mul_pos c.bath.R_pos c.bath.T_pos)
    (c.b_pos.trans c.volume_gt)) (c.covolume.ideal_lt_pressure c.bath.T_pos c.volume_gt).le

/-- Canonical oscillator for adsorbed hydrogen. -/
def vibration : HarmonicCanonical :=
  HarmonicCanonical.ofTemperature c.k c.bath.toPositiveTemperature c.spacing.value c.spacing_pos

/-- Fraction of all sites carrying a ground-state H atom under the full gas model. -/
def reactiveFraction : ℝ :=
  let m := c.vibration
  c.loading c.fluid * (Real.exp (-(m.β * m.e) / 2) / CanonicalEnsemble.partitionZ m)

theorem reactiveFraction_nonneg (hp : 0 ≤ (c.feed c.fluid).value) :
    0 ≤ c.reactiveFraction :=
  mul_nonneg (AdsorptionIsotherm.coverage_nonneg c.site hp)
    (div_pos (Real.exp_pos _) (CanonicalEnsemble.partitionZ_pos c.vibration)).le

/-- At self-exchange the Marcus barrier is one quarter of the reorganization energy. -/
def exchange : ArrheniusProcess :=
  ⟨c.attempt.value, c.reorg.value / 4, c.attempt_pos⟩

/-- Anodic Butler–Volmer branch with symmetric charge transfer. -/
def anodic : ButlerVolmerAnodic :=
  ⟨molarRate c.exchange c.bath.toGasConstant c.bath.toPositiveTemperature,
    1 / 2, 1, faradayConstantOfUnits.F, c.bias.value, molarRate_pos _ _ _⟩

/-- Marcus step driven by the electrode overpotential. -/
def transfer : MarcusElectronTransfer :=
  ⟨c.attempt.value, c.reorg.value, -(1 * faradayConstantOfUnits.F * c.bias.value),
    c.attempt_pos, c.reorg_pos⟩

/-- Any molar rate law can be weighted by the same reactive population. -/
def turnover {α : Type} [ActivatedRateLaw α] (step : α) : Quantity Frequency :=
  ⟨c.reactiveFraction * ActivatedRateLaw.rate step (molarThermalEnergyQuantity c.bath).value⟩

theorem exchange_eq_marcus : c.anodic.k0 =
    Marcus.marcusRate c.attempt.value c.reorg.value (c.bath.R * c.bath.T) 0 := by
  have h : Marcus.marcusBarrier c.reorg.value 0 = c.reorg.value / 4 := by
    simpa using InterfaceKinetics.marcus_barrier_linearization_remainder c.reorg_pos 1
      faradayConstantOfUnits.F 0
  change molarRate c.exchange c.bath.toGasConstant c.bath.toPositiveTemperature = _
  rw [molarRate_eq_arrhenius, Marcus.marcusRate, h, neg_div]
  rfl

/-- The finite-bias correction survives both adsorption and vibrational averaging. -/
theorem turnover_eq_bv_mul_gaussian :
    (c.turnover c.transfer).value = (c.turnover c.anodic).value *
      Real.exp (-((1 * faradayConstantOfUnits.F * c.bias.value) ^ 2) /
        (4 * c.reorg.value * (c.bath.R * c.bath.T))) := by
  change c.reactiveFraction * Marcus.marcusRate c.attempt.value c.reorg.value
    (c.bath.R * c.bath.T) (-(1 * faradayConstantOfUnits.F * c.bias.value)) =
      c.reactiveFraction * bvForward c.anodic.k0 (1 / 2)
        (InterfaceKinetics.inverseThermalVoltage 1 faradayConstantOfUnits.F c.bath.R c.bath.T)
        c.bias.value * _
  rw [InterfaceKinetics.marcus_rate_eq_symmetric_bv_mul_gaussian c.reorg_pos,
    c.exchange_eq_marcus, mul_assoc c.reactiveFraction]

/-- At a physical feed pressure the symmetric branch bounds the Marcus prediction. -/
theorem turnover_le_bv (hp : 0 ≤ (c.feed c.fluid).value) :
    (c.turnover c.transfer).value ≤ (c.turnover c.anodic).value := by
  rw [c.turnover_eq_bv_mul_gaussian]
  have hrt := molarThermalEnergyQuantity_pos c.bath
  apply mul_le_of_le_one_right (mul_nonneg (c.reactiveFraction_nonneg hp)
    (rate_pos c.anodic hrt).le)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (mul_pos (mul_pos (by norm_num) c.reorg_pos) (mul_pos c.bath.R_pos c.bath.T_pos)).le)

end Cell

/-! ## Parallel channels on a molecular Langmuir surface

A one-mole ideal feed and a well-mixed solution share a bath. The dissolved reactant is
replenished so its concentration stays fixed over one half-life of a reference clock.
Only occupied sites in the vibrational ground state contribute to either channel.
-/

namespace ParallelChannels

open Chemlib.Thermodynamics.DimensionalThermodynamics Chemlib.Kinetics.DimensionalKinetics
open Chemlib.Electrochemistry.DimensionalElectrochemistry
open ActivatedRateLaw

/-- Conditions common to the two first-order channels, with SI gas constants. -/
structure Experiment where
  /-- Gas volume for one mole. -/
  gas : FluidState
  /-- Dissolved reactant reservoir. -/
  sol : SolutionState
  sameBath : gas.toThermalState = sol.toThermalState
  gasConstant_eq : sol.R = gasConstant.value
  /-- Molecular adsorption sites. -/
  site : LangmuirSite
  /-- Vibrational level spacing per molecule. -/
  gap : Quantity Energy
  gap_pos : 0 < gap.value
  /-- Rate constant of an independent first-order clock. -/
  clock : Quantity Frequency
  clock_pos : 0 < clock.value

variable (x : Experiment)

/-- Feed pressure evaluated by the ideal equation of state. -/
def pressure : ℝ :=
  EquationOfState.pressure (IdealGasEOS.ofGasConstant x.gas.toGasConstant) x.gas.T x.gas.V

/-- Thermal energy per mole recovered from the one-electron thermal voltage. -/
def thermalEnergy : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq)
    (faradayConstant * thermalVoltage (temperatureQuantity x.sol.toPositiveTemperature))

/-- Time-integrated reactant concentration weighted by reactive site availability. -/
def exposure : Quantity (Concentration + base .time) :=
  let m := HarmonicCanonical.ofTemperature boltzmannConstantOfUnits
    x.sol.toPositiveTemperature x.gap.value x.gap_pos
  let odds := occupancyOdds x.site (pressure x)
  let ground := Real.exp (-(m.β * m.e) / 2) / CanonicalEnsemble.partitionZ m
  (odds / (1 + odds) * ground) •
    ((⟨x.sol.c⟩ : Quantity Concentration) * firstOrderHalfLife x.clock)

/-- Product formed over the observation interval at a constant effective rate. -/
def product {α : Type} [ActivatedRateLaw α] (a : α) : Quantity Concentration :=
  Quantity.cast (by dim_eq)
    (exposure x * (⟨rate a (thermalEnergy x).value⟩ : Quantity Frequency))

/-- The positive common exposure cancels, leaving only the activated selectivity. -/
theorem productRatio_eq_exp {α β : Type} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (b : β) :
    (product x a).value / (product x b).value =
      prefactor a / prefactor b * Real.exp (-(barrier a - barrier b) / (x.sol.R * x.sol.T)) := by
  have hfeed : pressure x = (idealGasPressure ⟨1⟩ (temperatureQuantity
      x.sol.toPositiveTemperature) ⟨x.gas.V⟩).value := by
    simp only [pressure, chemlib_simp]
    change x.gas.toThermalState.R * x.gas.toThermalState.T / x.gas.V =
      1 * gasConstant.value * x.sol.T / x.gas.V
    rw [x.sameBath, one_mul, x.gasConstant_eq]
  have hp : 0 < pressure x := by
    rw [hfeed]
    exact idealGasPressure_pos _ _ _ one_pos x.sol.T_pos x.gas.V_pos
  have ho : 0 < occupancyOdds x.site (pressure x) := by
    rw [LangmuirSite.occupancyOdds_eq x.site hp.le]
    exact mul_pos x.site.K_pos hp
  have hx : 0 < (exposure x).value := by
    have ht := firstOrderHalfLife_pos x.clock x.clock_pos
    exact mul_pos (mul_pos (div_pos ho (by positivity))
      (div_pos (Real.exp_pos _) (CanonicalEnsemble.partitionZ_pos _))) (mul_pos x.sol.c_pos ht)
  have he : (thermalEnergy x).value = x.sol.R * x.sol.T := by
    change faradayConstant.value * (gasConstant.value * x.sol.T / faradayConstant.value) = _
    rw [x.gasConstant_eq, mul_div_cancel₀ _ faradayConstant_pos.ne']
  simp only [product, Quantity.cast_value, Quantity.mul_value, he]
  rw [mul_div_mul_left _ _ hx.ne']
  exact selectivityRatio_eq_exp a b (mul_pos x.sol.R_pos x.sol.T_pos)

end ParallelChannels

end
end Examples.IntegratedChemistryPipeline
