/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.AnalyticalChemistry.Units
public import Chemlib.Biochemistry.Units
public import Chemlib.ChemicalEngineering.DimensionalTransport
public import Chemlib.ChemicalEngineering.FickDiffusion
public import Chemlib.ChemicalEngineering.HenryLaw
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.Electrochemistry.DimensionalElectrochemistry
public import Chemlib.Electrochemistry.LimitingCurrent
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.Foundations.DimensionalChemistry
public import Chemlib.Foundations.Units
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.Kinetics.DimensionalKinetics
public import Chemlib.Kinetics.FirstOrderRateLaws
public import Chemlib.MaterialsAndSolidState.ClassicalNucleation
public import Chemlib.MaterialsAndSolidState.Units
public import Chemlib.NuclearAndRadiochemistry.Units
public import Chemlib.PolymerAndSoftMatter.Units
public import Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy
public import Chemlib.SurfaceAndCatalysis.Units
public import Chemlib.SurfaceAndCatalysis.EyringTST
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.Thermodynamics.ClapeyronEquation
public import Chemlib.Thermodynamics.Units
public import Chemlib.Thermodynamics.VanDerWaals
public import Chemlib.Thermodynamics.VanTHoffEquation
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Thermodynamics.GibbsHelmholtz
public import Chemlib.MaterialsAndSolidState.SommerfeldGas
public import Chemlib.StatisticalMechanics.MeanFieldMagnetization
/-!
# Dimensional forms of scalar chemical laws
## Physical Scope
Coherent SI quantities express ideal gas and van der Waals equations of state, Henry's
law, first-order decay, Arrhenius and Eyring rates, Langmuir adsorption, Nernst potential,
Butler–Volmer currents, slab diffusion and the local van 't Hoff slope. Electrode currents
are densities. Positive slab flux points from left to right.


- **Premise structure**: Dimension indices enforce compatible units. Individual laws
  specify sign, domain and equilibrium conditions on their scalar inputs.
- **Physical idealizations**: Henry's law uses the dilute limit. First-order decay has
  constant rate. Eyring kinetics use unit transmission and a molar Gibbs barrier.
  Butler–Volmer branches share an exchange density. Steady planar diffusion uses
  constant diffusivity and complete surface depletion at limiting current.
- **Validity regime**: The van der Waals fluid has positive attraction and excluded molar
  volume, with molar volume above the excluded volume. The Butler–Volmer projections
  require positive exchange density, positive inverse thermal voltage and `0 < α < 1`.
  Slab concentrations are nonnegative and thickness and diffusivity are positive.
  Activation ratios, Henry constants, Nernst potentials and kinetic rates require
  positive absolute temperature. Henry reference pressure, Arrhenius prefactor,
  electron count and reaction quotient are positive. Langmuir affinity and pressure
  are nonnegative. Sampling times and half-life delays are nonnegative.
  The van 't Hoff slope uses fixed-pressure Gibbs charts at positive temperature.
- **Failure modes**: `idealGas_iff_molar` needs nonzero amount. Lean's total division
  does not confer physical meaning on a zero denominator.
- **Regime-independent results**: SI projections recover the scalar laws on their stated domains.
  Consistent conversion between molar and particle barriers preserves the activation ratio.
-/

@[expose] public section

namespace Chemlib.Foundations.DimensionalLaws

open Chemlib.Foundations.Units
open Chemlib.SurfaceAndCatalysis Chemlib.ChemicalEngineering
open Chemlib.Kinetics Chemlib.Electrochemistry Chemlib.Thermodynamics
open Chemlib.Thermodynamics.PhaseCoexistence

noncomputable section

/-- Pressure-volume work and the ideal gas expression as quantities of energy. -/
def IdealGas (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity (base .amount))
    (T : Quantity (base .temperature)) : Prop :=
  Quantity.cast pressure_add_volume (P * V) =
    Quantity.cast amount_add_molarEntropy_add_temperature (n * gasConstant * T)

/-- The dimensioned ideal gas law is equivalent to the SI scalar equation. -/
theorem idealGas_iff (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity (base .amount))
    (T : Quantity (base .temperature)) :
    IdealGas P V n T ↔ P.value * V.value = n.value * gasConstant.value * T.value :=
  ⟨fun h => congrArg Quantity.value h, Quantity.ext⟩

/-- Scaling volume and amount together preserves the ideal gas law. -/
theorem idealGas_scale_amount {P : Quantity Pressure} {V : Quantity Volume}
    {n : Quantity (base .amount)} {T : Quantity (base .temperature)}
    (c : ℝ) (h : IdealGas P V n T) : IdealGas P (c • V) (c • n) T := by
  rw [idealGas_iff, Quantity.smul_value, Quantity.smul_value, mul_left_comm,
    (idealGas_iff _ _ _ _).mp h, mul_assoc c, mul_assoc c]

/-- Total volume corresponding to a given amount and molar volume. -/
def totalVolume (n : Quantity (base .amount)) (Vm : Quantity MolarVolume) : Quantity Volume :=
  Quantity.cast amount_add_molarVolume (n * Vm)

/-- For nonzero amount the extensive law is equivalent to the scalar molar equation
used by the `idealGas` field of `ClapeyronEquation.IdealVapourAt`. -/
theorem idealGas_iff_molar (P : Quantity Pressure) (Vm : Quantity MolarVolume)
    (n : Quantity (base .amount)) (T : Quantity (base .temperature)) (hn : n.value ≠ 0) :
    IdealGas P (totalVolume n Vm) n T ↔ P.value * Vm.value = gasConstant.value * T.value := by
  rw [idealGas_iff, totalVolume, Quantity.cast_value, Quantity.mul_value,
    mul_left_comm, mul_assoc, (mul_right_injective₀ hn).eq_iff]

/-- Specialize the vapour molar volume to the pressure derivative of its Gibbs potential. -/
theorem idealGas_of_idealVapourAt {ph : Phases} {p : ℝ → ℝ}
    (T : Quantity (base .temperature)) (n : Quantity (base .amount))
    (h : ClapeyronEquation.IdealVapourAt ph p gasConstant.value T.value) :
    IdealGas ⟨p T.value⟩
      (totalVolume n ⟨molarVolume ph.second (T.value, p T.value)⟩) n T := by
  rw [idealGas_iff, totalVolume, Quantity.cast_value, Quantity.mul_value, mul_left_comm, mul_assoc]
  exact congrArg (n.value * ·) h.idealGas

/-- Henry pressure for a pressure-valued Henry constant and solute mole fraction. -/
def henryPressure (H : Quantity Pressure) (x : Quantity Dimensionless) : Quantity Pressure :=
  Quantity.cast (add_zero Pressure) (H * x)

/-- Henry pressure is the product of the constant and the mole fraction. -/
@[simp, chemlib_simp]
theorem henryPressure_value (H : Quantity Pressure) (x : Quantity Dimensionless) :
    (henryPressure H x).value = H.value * x.value := rfl

/-- At positive Henry constant the pressure increases with mole fraction. -/
theorem henryPressure_strictMono_of_pos_H {H : Quantity Pressure} (hH : 0 < H) :
    StrictMono (henryPressure H) := by
  intro x y h
  exact mul_lt_mul_of_pos_left ((Quantity.lt_iff x y).mp h) ((Quantity.pos_iff H).mp hH)

/-- At positive mole fraction the pressure increases with the Henry constant. -/
theorem henryPressure_strictMono_of_pos_x {x : Quantity Dimensionless} (hx : 0 < x) :
    StrictMono (fun H => henryPressure H x) := by
  intro H K h
  exact mul_lt_mul_of_pos_right ((Quantity.lt_iff H K).mp h) ((Quantity.pos_iff x).mp hx)

/-- The logarithm of two is dimensionless, so division by a frequency gives a duration. -/
def halfLife (k : Quantity Frequency) : Quantity (base .time) :=
  Quantity.cast dimensionless_sub_frequency ((⟨Real.log 2⟩ : Quantity Dimensionless) / k)

/-- The half-life is exactly the duration that halves a positive first-order concentration. -/
theorem halfLife_iff {c : ℝ → ℝ} (k : Quantity Frequency)
    (hc : FirstOrderRateLaws.IsSolution k.value c) (hk : 0 < k.value) (hc₀ : 0 < c 0)
    (s d : Quantity (base .time)) (hs : 0 ≤ s.value) (hd : 0 ≤ d.value) :
    c (s + d).value = c s.value / 2 ↔ d = halfLife k :=
  (FirstOrderRateLaws.half_life_iff hc hk hc₀ s.value d.value hs hd).trans
    ⟨Quantity.ext, fun h => congrArg Quantity.value h⟩

/-- Molar thermal energy at absolute temperature `T`. -/
def molarThermalEnergy (T : Quantity (base .temperature)) : Quantity MolarEnergy :=
  Quantity.cast molarEntropy_add_temperature (gasConstant * T)

/-- Thermal energy per particle at absolute temperature `T`. -/
def thermalEnergy (T : Quantity (base .temperature)) : Quantity Energy :=
  Quantity.cast entropy_add_temperature (boltzmannConstant * T)

/-- The Avogadro constant converts particle thermal energy to molar thermal energy. -/
theorem molarThermalEnergy_eq_avogadro_mul_thermalEnergy (T : Quantity (base .temperature)) :
    molarThermalEnergy T =
      Quantity.cast reciprocalAmount_add_energy (avogadroConstant * thermalEnergy T) :=
  Quantity.ext (mul_assoc avogadroConstant.value boltzmannConstant.value T.value)

/-- Positive barrier convention for the magnitude in the Arrhenius exponent. -/
def molarActivationRatio (Ea : Quantity MolarEnergy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast molarEnergy_sub_molarEnergy (Ea / molarThermalEnergy T)

/-- Single-particle counterpart formed from an energy and the Boltzmann constant. -/
def particleActivationRatio (E : Quantity Energy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast (sub_self Energy) (E / thermalEnergy T)

/-- The activation ratio is invariant under conversion from molar to particle energies. -/
theorem molarActivationRatio_eq_particle (E : Quantity Energy) (T : Quantity (base .temperature))
    (_hT : 0 < T.value) :
    molarActivationRatio (Quantity.cast reciprocalAmount_add_energy (avogadroConstant * E)) T =
      particleActivationRatio E T := by
  apply Quantity.ext
  change avogadroConstant.value * E.value / (gasConstant.value * T.value) =
    E.value / (boltzmannConstant.value * T.value)
  rw [gasConstant_value_eq, mul_assoc, mul_div_mul_left _ _ avogadroConstant_pos.ne']

/-- Convert molar energy to energy per particle using the Avogadro constant. -/
def particleEnergy (Ea : Quantity MolarEnergy) : Quantity Energy :=
  Quantity.cast (by dim_eq) (Ea / avogadroConstant)

/-- Changing both energy scales from molar to particle units preserves the exponent. -/
theorem molarActivationRatio_eq_particleEnergy (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature))
    (hT : 0 < T.value) :
    molarActivationRatio Ea T = particleActivationRatio (particleEnergy Ea) T := by
  rw [← molarActivationRatio_eq_particle _ T hT]
  congr 1
  apply Quantity.ext
  exact (mul_div_cancel₀ Ea.value avogadroConstant_pos.ne').symm

/-- The gas constant converts positive absolute temperature into positive molar energy. -/
theorem molarThermalEnergy_pos {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < molarThermalEnergy T := by
  rw [Quantity.pos_iff] at hT
  exact mul_pos gasConstant_pos hT

/-- Langmuir affinity obtained from adsorption and desorption rate constants. -/
def langmuirKOfRates (ka : Quantity AdsorptionRateConst) (kd : Quantity Frequency) :
    Quantity InversePressure :=
  Quantity.cast (by dim_eq) (ka / kd)

/-- Fraction of occupied sites at pressure `p`. -/
def langmuirCoverage (K : Quantity InversePressure) (p : Quantity Pressure) :
    Quantity Dimensionless :=
  let loading : Quantity Dimensionless := Quantity.cast (by dim_eq) (K * p)
  Quantity.cast (by dim_eq) (loading / (Quantity.one + loading))

/-- The fractional occupancy agrees with the scalar isotherm. -/
@[simp, chemlib_simp]
theorem langmuirCoverage_value (K : Quantity InversePressure) (p : Quantity Pressure)
    (_hK : 0 ≤ K.value) (_hp : 0 ≤ p.value) :
    (langmuirCoverage K p).value = LangmuirIsotherm.coverage K.value p.value := rfl

/-- Positive affinity and pressure give positive occupancy. -/
theorem langmuirCoverage_pos {K : Quantity InversePressure} {p : Quantity Pressure}
    (hK : 0 < K) (hp : 0 < p) : 0 < langmuirCoverage K p := by
  rw [Quantity.pos_iff] at hK hp ⊢
  rw [langmuirCoverage_value K p hK.le hp.le]
  exact LangmuirIsotherm.coverage_pos hK hp

/-- Adsorbed amount for a monolayer capacity of `nMax`. -/
def langmuirAdsorbed (nMax : Quantity (base .amount)) (K : Quantity InversePressure)
    (p : Quantity Pressure) : Quantity (base .amount) :=
  Quantity.cast (add_zero _) (nMax * langmuirCoverage K p)

/-- The adsorbed amount agrees with the scalar capacity law. -/
@[simp, chemlib_simp]
theorem langmuirAdsorbed_value (nMax : Quantity (base .amount)) (K : Quantity InversePressure)
    (p : Quantity Pressure)
    (_hm : 0 < nMax.value) (_hK : 0 ≤ K.value) (_hp : 0 ≤ p.value) :
    (langmuirAdsorbed nMax K p).value =
      LangmuirIsotherm.adsorbedAmount nMax.value K.value p.value := rfl

/-- Henry constant in the pressure per unit mole fraction convention. -/
def henryConstantQ (T : Quantity (base .temperature)) (pRef : Quantity Pressure)
    (gas liq : Quantity MolarEnergy) : Quantity Pressure :=
  let exponent := Quantity.cast molarEnergy_sub_molarEnergy ((liq - gas) / molarThermalEnergy T)
  Quantity.cast (add_zero _) (pRef * Quantity.exp exponent)

/-- The pressure scale agrees with the scalar Henry constant. -/
@[simp, chemlib_simp]
theorem henryConstantQ_value (T : Quantity (base .temperature)) (pRef : Quantity Pressure)
    (gas liq : Quantity MolarEnergy)
    (_hT : 0 < T.value) (_hp : 0 < pRef.value) :
    (henryConstantQ T pRef gas liq).value =
      HenryLaw.henryConstant gasConstant.value T.value pRef.value gas.value liq.value := rfl

/-- Positive temperature and reference pressure give a positive Henry constant. -/
theorem henryConstantQ_pos (T : Quantity (base .temperature)) {pRef : Quantity Pressure}
    (hp : 0 < pRef) (gas liq : Quantity MolarEnergy) (hT : 0 < T) :
    0 < henryConstantQ T pRef gas liq := by
  rw [Quantity.pos_iff] at hp ⊢
  rw [henryConstantQ_value T pRef gas liq hT hp]
  exact HenryLaw.henryConstant_pos hp

/-- A first-order prefactor gives a first-order Arrhenius rate. -/
def arrheniusRate (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) : Quantity Frequency :=
  Quantity.cast (add_zero Frequency)
    (A * (⟨Real.exp (-(molarActivationRatio Ea T).value)⟩ : Quantity Dimensionless))

/-- The rate magnitude agrees with the scalar Arrhenius law. -/
@[simp, chemlib_simp]
theorem arrheniusRate_value (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature))
    (_hA : 0 < A.value) (_hT : 0 < T.value) :
    (arrheniusRate A Ea T).value =
      ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value := rfl

/-- The dimensioned Arrhenius rate has the scalar exponential form. -/
theorem arrheniusRate_eq_mul_exp (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature))
    (_hA : 0 < A.value) (_hT : 0 < T.value) :
    arrheniusRate A Ea T =
      Quantity.cast (add_zero Frequency) (A * Quantity.exp (-molarActivationRatio Ea T)) := rfl

/-- Positive prefactor gives positive Arrhenius rate. -/
theorem arrheniusRate_pos {A : Quantity Frequency} (hA : 0 < A) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) (_hT : 0 < T) : 0 < arrheniusRate A Ea T :=
  Quantity.mul_pos_value (x := A) (y := Quantity.exp (-molarActivationRatio Ea T))
    hA (Quantity.exp_pos _)

/-- The thermal voltage `RT/F`, before division by the electron count. -/
def thermalPotential (T : Quantity (base .temperature)) : Quantity ElectricPotential :=
  Quantity.cast molarEnergy_sub_molarCharge (molarThermalEnergy T / faradayConstant)

/-- Dividing the thermal potential by the charge number gives the Nernst slope. -/
theorem thermalPotential_div_eq_nernstSlope (T : Quantity (base .temperature))
    (n : Quantity Dimensionless)
    (_hT : 0 < T.value) (_hn : 0 < n.value) :
    (thermalPotential T).value / n.value =
      NernstEquation.nernstSlope gasConstant.value T.value n.value faradayConstant.value := by
  change gasConstant.value * T.value / faradayConstant.value / n.value =
    gasConstant.value * T.value / (n.value * faradayConstant.value)
  rw [div_div, mul_comm n.value]

/-- The full Nernst equation with dimensionless electron count and reaction quotient. -/
theorem nernst_eq (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless)
    (hT : 0 < T.value) (hn : 0 < n.value) (_hQ : 0 < Q.value) :
    NernstEquation.nernst E₀.value gasConstant.value T.value n.value
      faradayConstant.value Q.value =
      E₀.value - (thermalPotential T).value / n.value * Real.log Q.value := by
  rw [thermalPotential_div_eq_nernstSlope T n hT hn]
  rfl

/-- Electrode potential corrected for the dimensionless reaction quotient. -/
def nernstPotential (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) : Quantity ElectricPotential :=
  E₀ - (Real.log Q.value / n.value) • thermalPotential T

/-- The potential magnitude agrees with the scalar Nernst equation. -/
@[simp, chemlib_simp]
theorem nernstPotential_value (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless)
    (hT : 0 < T.value) (hn : 0 < n.value) (hQ : 0 < Q.value) :
    (nernstPotential E₀ T n Q).value =
      NernstEquation.nernst E₀.value gasConstant.value T.value n.value faradayConstant.value
        Q.value := by
  rw [nernst_eq E₀ T n Q hT hn hQ, nernstPotential, Quantity.sub_value, Quantity.smul_value]
  ring

/-- A unit reaction quotient leaves the standard potential unchanged. -/
theorem nernstPotential_at_one (E₀ : Quantity ElectricPotential)
    (T : Quantity (base .temperature))
    (n : Quantity Dimensionless)
    (_hT : 0 < T.value) (_hn : 0 < n.value) : nernstPotential E₀ T n Quantity.one = E₀ := by
  simp [nernstPotential]

section VanDerWaalsLaw

variable (a : Quantity (Pressure + 2 • MolarVolume)) (b : Quantity MolarVolume)
    (T : Quantity (base .temperature)) (V : Quantity MolarVolume)

/-- Van der Waals pressure at absolute temperature and molar volume. -/
def vdwPressureQ : Quantity Pressure :=
  Quantity.cast (by dim_eq) (molarThermalEnergy T / (V - b)) -
    Quantity.cast (by dim_eq) (a / V.pow 2)

/-- The pressure magnitude agrees with the scalar equation of state. -/
@[simp, chemlib_simp]
theorem vdwPressureQ_value
    (_ha : 0 < a.value) (_hb : 0 < b.value) (_hT : 0 < T.value) (_hV : b.value < V.value) :
    (vdwPressureQ a b T V).value =
      VanDerWaals.pressure a.value b.value gasConstant.value T.value V.value := rfl

/-- Critical temperature of the mean-field fluid. -/
def vdwCriticalTempQ : Quantity (base .temperature) :=
  Quantity.cast (by dim_eq) (((8 : ℝ) • a) / (((27 : ℝ) • gasConstant) * b))

/-- Magnitude of the critical temperature in kelvin. -/
@[simp, chemlib_simp]
theorem vdwCriticalTempQ_value
    (_ha : 0 < a.value) (_hb : 0 < b.value) :
    (vdwCriticalTempQ a b).value = 8 * a.value / (27 * gasConstant.value * b.value) := rfl

/-- Critical molar volume of the mean-field fluid. -/
def vdwCriticalVolumeQ : Quantity MolarVolume := (3 : ℝ) • b

/-- The critical molar volume is three times the excluded molar volume. -/
@[simp, chemlib_simp]
theorem vdwCriticalVolumeQ_value
    (_hb : 0 < b.value) : (vdwCriticalVolumeQ b).value = 3 * b.value := rfl

/-- Critical pressure of the mean-field fluid. -/
def vdwCriticalPressureQ : Quantity Pressure :=
  Quantity.cast (by dim_eq) (a / ((27 : ℝ) • b.pow 2))

/-- Magnitude of the critical pressure in pascals. -/
@[simp, chemlib_simp]
theorem vdwCriticalPressureQ_value
    (_ha : 0 < a.value) (_hb : 0 < b.value) :
    (vdwCriticalPressureQ a b).value = a.value / (27 * b.value ^ 2) := rfl

variable {a b}

/-- All three critical scales are positive for positive fluid parameters. -/
theorem vdwCritical_pos (ha : 0 < a) (hb : 0 < b) :
    0 < vdwCriticalTempQ a b ∧ 0 < vdwCriticalVolumeQ b ∧ 0 < vdwCriticalPressureQ a b := by
  rw [Quantity.pos_iff] at ha hb
  simp only [Quantity.pos_iff, vdwCriticalTempQ_value a b ha hb,
    vdwCriticalVolumeQ_value b hb, vdwCriticalPressureQ_value a b ha hb]
  exact ⟨div_pos (mul_pos (by norm_num) ha) (mul_pos (mul_pos (by norm_num) gasConstant_pos) hb),
    by positivity, by positivity⟩

/-- The critical scales give the universal van der Waals compressibility factor. -/
theorem vdwCriticalCompressibility_eq_three_eighths (ha : 0 < a) (hb : 0 < b) :
    (vdwCriticalPressureQ a b).value * (vdwCriticalVolumeQ b).value /
      (gasConstant.value * (vdwCriticalTempQ a b).value) = 3 / 8 := by
  have m : VanDerWaals.VanDerWaalsParameters a.value b.value gasConstant.value :=
    ⟨ha, hb, gasConstant_pos⟩
  have hc : VanDerWaals.IsCritical a.value b.value gasConstant.value
      (vdwCriticalTempQ a b).value (vdwCriticalVolumeQ b).value :=
    (VanDerWaals.isCritical_iff m).mpr ⟨rfl, rfl⟩
  rw [vdwCriticalPressureQ_value a b ha hb, ← VanDerWaals.critical_pressure m hc]
  exact VanDerWaals.critical_compressibility m hc

end VanDerWaalsLaw

section ButlerVolmer

variable (i₀ : Quantity (base .current - Area)) (α : Quantity Dimensionless)
    (f : Quantity (-ElectricPotential)) (η : Quantity ElectricPotential)

/-- Anodic partial current density at overpotential η. -/
def bvForwardQ : Quantity (base .current - Area) :=
  Quantity.cast (add_zero _) (i₀ * Quantity.exp (Quantity.cast (by dim_eq) (α * f * η)))

/-- Cathodic partial current density as a positive magnitude for positive exchange density. -/
def bvReverseQ : Quantity (base .current - Area) :=
  Quantity.cast (add_zero _)
    (i₀ * Quantity.exp (Quantity.cast (by dim_eq) (-(Quantity.one - α) * f * η)))

/-- Net anodic current density. -/
def bvCurrentQ : Quantity (base .current - Area) :=
  bvForwardQ i₀ α f η - bvReverseQ i₀ α f η

/-- Magnitude of the forward Butler–Volmer term. -/
@[simp, chemlib_simp]
theorem bvForwardQ_value
    (_hi : 0 < i₀.value) (_hα : 0 < α.value) (_hα1 : α.value < 1) (_hf : 0 < f.value) :
    (bvForwardQ i₀ α f η).value = bvForward i₀.value α.value f.value η.value := rfl

/-- Magnitude of the reverse Butler–Volmer term. -/
@[simp, chemlib_simp]
theorem bvReverseQ_value
    (_hi : 0 < i₀.value) (_hα : 0 < α.value) (_hα1 : α.value < 1) (_hf : 0 < f.value) :
    (bvReverseQ i₀ α f η).value = bvReverse i₀.value α.value f.value η.value := rfl

/-- The signed density agrees with the scalar Butler–Volmer current. -/
@[simp, chemlib_simp]
theorem bvCurrentQ_value
    (_hi : 0 < i₀.value) (_hα : 0 < α.value) (_hα1 : α.value < 1) (_hf : 0 < f.value) :
    (bvCurrentQ i₀ α f η).value = bvCurrent i₀.value α.value f.value η.value := rfl

/-- Positive exchange density makes the forward term positive. -/
theorem bvForwardQ_pos {i₀ : Quantity (base .current - Area)} (hi : 0 < i₀) :
    0 < bvForwardQ i₀ α f η :=
  bvForward_pos (k0 := i₀.value) hi α.value f.value η.value

/-- Positive exchange density makes the reverse term positive. -/
theorem bvReverseQ_pos {i₀ : Quantity (base .current - Area)} (hi : 0 < i₀) :
    0 < bvReverseQ i₀ α f η :=
  bvReverse_pos (k0 := i₀.value) hi α.value f.value η.value

/-- Net current density is the difference of the two partial densities. -/
theorem bvCurrentQ_eq_sub :
    bvCurrentQ i₀ α f η = bvForwardQ i₀ α f η - bvReverseQ i₀ α f η := rfl

/-- The partial currents cancel at zero overpotential. -/
theorem bvCurrentQ_zero_at_eq : bvCurrentQ i₀ α f 0 = 0 :=
  Quantity.ext (bvCurrent_zero i₀.value α.value f.value)

end ButlerVolmer

section Transport

variable (D : Quantity (Area - base .time)) (L : Quantity (base .length))
    (cLeft cRight : Quantity Concentration)

/-- Signed molar flux through a slab, oriented from left to right. -/
def slabFluxQ : Quantity (base .amount - Area - base .time) :=
  Quantity.cast (by dim_eq) (D * (cLeft - cRight) / L)

/-- The scalar slab law takes the signed concentration drop as its third argument. -/
@[simp, chemlib_simp]
theorem slabFluxQ_value
    (_hD : 0 < D.value) (_hL : 0 < L.value)
    (_hl : 0 ≤ cLeft.value) (_hr : 0 ≤ cRight.value) :
    (slabFluxQ D L cLeft cRight).value =
      FickDiffusion.slabFlux D.value L.value (cLeft.value - cRight.value) :=
  (FickDiffusion.slabFlux_eval _ _ _).symm

variable {D L cLeft cRight}

/-- A concentration drop drives positive flux across a slab of positive thickness. -/
theorem slabFluxQ_pos_of_drop (hD : 0 < D) (hL : 0 < L) (hc : cRight < cLeft)
    (hr : 0 ≤ cRight.value) :
    0 < slabFluxQ D L cLeft cRight := by
  rw [Quantity.pos_iff, slabFluxQ_value D L cLeft cRight hD hL (hr.trans hc.le) hr,
    FickDiffusion.slabFlux_eval]
  exact div_pos (mul_pos hD (sub_pos.mpr hc)) hL

/-- Equal face concentrations give zero flux. -/
theorem slabFluxQ_zero_of_eq (h : cLeft = cRight) (hD : 0 < D) (hL : 0 < L)
    (hr : 0 ≤ cRight.value) :
    slabFluxQ D L cLeft cRight = 0 := by
  apply Quantity.ext
  subst cLeft
  rw [slabFluxQ_value D L cRight cRight hD hL hr hr, FickDiffusion.slabFlux_eval]
  simp

/-- Diffusion-limited current density at complete surface depletion. -/
def limitingCurrentQ (n : Quantity Dimensionless) (D : Quantity (Area - base .time))
    (δ : Quantity (base .length)) (cb : Quantity Concentration) :
    Quantity (base .current - Area) :=
  Quantity.cast (by dim_eq) (n * faradayConstant * (D / δ) * cb)

/-- Magnitude of the limiting current density with the SI Faraday constant. -/
@[simp, chemlib_simp]
theorem limitingCurrentQ_value (n : Quantity Dimensionless) (D : Quantity (Area - base .time))
    (δ : Quantity (base .length)) (cb : Quantity Concentration)
    (_hn : 0 < n.value) (_hD : 0 < D.value) (_hδ : 0 < δ.value) (_hcb : 0 < cb.value) :
    (limitingCurrentQ n D δ cb).value =
      LimitingCurrent.limitingCurrent n.value faradayConstant.value D.value δ.value cb.value := rfl

/-- Positive charge number, diffusivity, thickness and bulk concentration give positive density. -/
theorem limitingCurrentQ_pos {n : Quantity Dimensionless} {δ : Quantity (base .length)}
    {cb : Quantity Concentration} (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) :
    0 < limitingCurrentQ n D δ cb := by
  rw [Quantity.pos_iff, limitingCurrentQ_value n D δ cb hn hD hδ hcb]
  exact LimitingCurrent.limitingCurrent_pos hn faradayConstant_pos hD hδ hcb

end Transport

/-- Eyring frequency with a molar Gibbs barrier and unit transmission. -/
def eyringGibbsRateQ (T : Quantity (base .temperature)) (G : Quantity MolarEnergy) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq)
    (boltzmannConstant * T / planckConstant * Quantity.exp (molarActivationRatio (-G) T))

/-- The frequency magnitude agrees with the scalar Gibbs rate in SI units. -/
@[simp, chemlib_simp]
theorem eyringGibbsRateQ_value (T : Quantity (base .temperature)) (G : Quantity MolarEnergy)
    (_hT : 0 < T.value) (_hh : 0 < planckConstant.value) (_hR : 0 < gasConstant.value) :
    (eyringGibbsRateQ T G).value = EyringTST.gibbsRate boltzmannConstant.value
      planckConstant.value gasConstant.value T.value G.value := rfl

/-- The Eyring frequency is positive at positive absolute temperature. -/
theorem eyringGibbsRateQ_pos {T : Quantity (base .temperature)} (hT : 0 < T)
    (G : Quantity MolarEnergy) : 0 < eyringGibbsRateQ T G := by
  rw [Quantity.pos_iff, eyringGibbsRateQ_value T G hT planckConstant_pos gasConstant_pos,
    EyringTST.gibbsRate]
  exact mul_pos (div_pos (mul_pos boltzmannConstant_pos hT) planckConstant_pos) (Real.exp_pos _)

/-- Slope of log equilibrium constant against reciprocal temperature. -/
def vantHoffSlopeQ (ΔH : Quantity MolarEnergy) : Quantity (base .temperature) :=
  Quantity.cast (by dim_eq) (-ΔH / gasConstant)

/-- The inverse-temperature slope has magnitude in kelvin with the sign of negative ΔH. -/
@[simp, chemlib_simp]
theorem vantHoffSlopeQ_value (ΔH : Quantity MolarEnergy)
    (_hR : 0 < gasConstant.value) :
    (vantHoffSlopeQ ΔH).value = -ΔH.value / gasConstant.value := rfl

open ChemicalEquilibrium GibbsHelmholtz MaxwellRelations in
/-- The local enthalpy difference determines the derivative in reciprocal temperature. -/
theorem vantHoffSlopeQ_hasDerivAt {Up Ur : Field} {qp qr : State → State}
    {P : ℝ} {D : Set ℝ} (hpos : ∀ t ∈ D, 0 < t)
    (hp : ∀ t ∈ D, GibbsAt Up qp (t, P)) (hr : ∀ t ∈ D, GibbsAt Ur qr (t, P))
    {T : Quantity (base .temperature)} (hT : T.value ∈ D) :
    HasDerivAt (fun b => Real.log (vanTHoffConstant Up Ur qp qr gasConstant.value P b⁻¹))
      (vantHoffSlopeQ ⟨enthalpyTP Up qp (T.value, P) - enthalpyTP Ur qr (T.value, P)⟩).value
      T.value⁻¹ :=
  (VanTHoffEquation.logK_derivatives gasConstant_pos hpos hp hr hT).2

end
end Chemlib.Foundations.DimensionalLaws

/-! ## Common dimensional laws across chemical disciplines -/

namespace Chemlib.Bridges.DimensionalCrossDomain

open Chemlib.Foundations.Units Chemlib.Foundations
open Chemlib.Kinetics Chemlib.NuclearAndRadiochemistry
open Chemlib.AnalyticalChemistry Chemlib.Electrochemistry
open Chemlib.Biochemistry Chemlib.PolymerAndSoftMatter Chemlib.Thermodynamics
open Chemlib.ChemicalEngineering Chemlib.MaterialsAndSolidState
open Chemlib.SurfaceAndCatalysis Chemlib.SpectroscopyAndPhotochemistry

/-- Decay and first-order reaction kinetics give the same time to half population. -/
theorem halfLife_eq (k : Quantity Frequency) :
    DimensionalKinetics.firstOrderHalfLife k =
      Chemlib.NuclearAndRadiochemistry.Units.halfLife k := rfl

/-- The indicator electrode uses the electrochemical voltage scale RT/F. -/
theorem thermalVoltage_eq (T : Quantity (base .temperature)) :
    Chemlib.AnalyticalChemistry.Units.indicatorThermalVoltage T =
      DimensionalElectrochemistry.thermalVoltage T := rfl

/-- The two dilute osmotic laws use the same solute amount concentration. -/
theorem osmoticPressure_eq (c : Quantity Concentration) (T : Quantity (base .temperature)) :
    Chemlib.Biochemistry.Units.osmoticPressure c T =
      Chemlib.PolymerAndSoftMatter.Units.osmoticPressure c T :=
  rfl

/-- At concentration n/V, the van 't Hoff pressure equals the ideal gas pressure. -/
theorem osmoticPressure_eq_idealGasPressure (n : Quantity (base .amount))
    (T : Quantity (base .temperature)) (V : Quantity Volume) :
    Chemlib.Biochemistry.Units.osmoticPressure (n / V) T =
      Chemlib.Thermodynamics.Units.idealGasPressure n T V := by
  refine (osmoticPressure_eq (n / V) T).trans ?_
  apply Quantity.ext
  change n.value / V.value * gasConstant.value * T.value =
    n.value * gasConstant.value * T.value / V.value
  ring

/-- The driving concentration is the left-to-right drop in the affine slab profile. -/
theorem fickFlux_eq_slabFlux (D : Quantity DimensionalTransport.Diffusivity)
    (c : Quantity Concentration) (L : Quantity (base .length)) :
    (DimensionalTransport.fickFlux D c L).value = FickDiffusion.slabFlux D.value L.value c.value :=
  (FickDiffusion.slabFlux_eval ..).symm

/-- The bulk driving force g is the positive magnitude of the free energy density gain. -/
theorem criticalRadius_eq (γ : Quantity (Energy - Area)) (g : Quantity (Energy - Volume)) :
    (Chemlib.MaterialsAndSolidState.Units.criticalRadius γ g).value =
      ClassicalNucleation.criticalRadius γ.value g.value := rfl

/-- Among nonnegative radii the dimensional radius uniquely maximizes the formation energy. -/
theorem criticalRadius_maximizes (γ : Quantity (Energy - Area)) (g : Quantity (Energy - Volume))
    (r : Quantity (base .length)) (hγ : 0 < γ.value) (hg : 0 < g.value) (hr : 0 ≤ r.value)
    (hne : r ≠ Chemlib.MaterialsAndSolidState.Units.criticalRadius γ g) :
    ClassicalNucleation.formationEnergy γ.value g.value r.value <
      ClassicalNucleation.formationEnergy γ.value g.value
        (Chemlib.MaterialsAndSolidState.Units.criticalRadius γ g).value := by
  rw [criticalRadius_eq]
  exact ClassicalNucleation.critical_strict_global_max hγ hg hr
    fun h => hne (Quantity.ext h)

/-- Langmuir coverage depends on pressure and affinity only through the exposure Kp. -/
theorem coverage_eq_of_exposure (K : Quantity InversePressure) (p : Quantity Pressure) :
    LangmuirIsotherm.coverage K.value p.value =
      (Chemlib.SurfaceAndCatalysis.Units.langmuirExposure K p).value /
        (1 + (Chemlib.SurfaceAndCatalysis.Units.langmuirExposure K p).value) := rfl

/-- Occupancy odds recover the exposure at positive pressure and affinity. -/
theorem exposure_eq_odds (K : Quantity InversePressure) (p : Quantity Pressure)
    (hK : 0 < K.value) (hp : 0 < p.value) :
    (Chemlib.SurfaceAndCatalysis.Units.langmuirExposure K p).value =
      LangmuirIsotherm.coverage K.value p.value /
        (1 - LangmuirIsotherm.coverage K.value p.value) :=
  (LangmuirIsotherm.coverage_over_vacancy hK hp).symm

/-- The photon energy in the denominator is hν, with ν in cycles per second. -/
theorem thermalPhotonRatio_eq (T : Quantity (base .temperature)) (ν : Quantity Frequency) :
    (DimensionalSpectroscopy.thermalPhotonRatio T ν).value =
      boltzmannConstant.value * T.value / (DimensionalChemistry.photonEnergy ν).value := rfl

end Chemlib.Bridges.DimensionalCrossDomain

namespace Chemlib.Bridges.DimensionalLawsV36
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Thermodynamics.ChemicalEquilibrium
/-- Typed chemical potential with a positive-activity logarithm. -/
noncomputable def chemicalPotentialQ (mu0 : Quantity MolarEnergy) (R : Quantity MolarEntropy)
    (T : Quantity (base .temperature)) (a : Quantity Dimensionless) : Quantity MolarEnergy :=
  mu0 + Quantity.cast (by dim_eq) (R * T * Quantity.log a)
theorem chemicalPotentialQ_bridge (mu0 : Quantity MolarEnergy) (R : Quantity MolarEntropy)
    (T : Quantity (base .temperature)) (a : Quantity Dimensionless) :
    (chemicalPotentialQ mu0 R T a).value =
      Chemlib.Thermodynamics.ChemicalPotential.chemicalPotential mu0.value R.value T.value
        a.value := by
  rfl
theorem chemicalPotentialQ_one (mu0 : Quantity MolarEnergy) (R : Quantity MolarEntropy)
    (T : Quantity (base .temperature)) : chemicalPotentialQ mu0 R T Quantity.one = mu0 := by
  apply Quantity.ext
  change mu0.value + R.value * T.value * Real.log 1 = mu0.value
  rw [Real.log_one, mul_zero, add_zero]
theorem chemicalPotentialQ_mono_activity (mu0 : Quantity MolarEnergy) (R : Quantity MolarEntropy)
    (T : Quantity (base .temperature)) (a₁ a₂ : Quantity Dimensionless)
    (hR : 0 < R.value) (hT : 0 < T.value) (ha₁ : 0 < a₁.value)
    (ha : a₁.value ≤ a₂.value) :
    (chemicalPotentialQ mu0 R T a₁).value ≤ (chemicalPotentialQ mu0 R T a₂).value := by
  rw [chemicalPotentialQ_bridge, chemicalPotentialQ_bridge]
  exact Chemlib.Thermodynamics.ChemicalPotential.chemicalPotential_mono_activity
    hR.le hT.le ha₁ ha
/-- Typed standard free energy `-R T log K` in molar-energy units. -/
noncomputable def equilibriumFreeEnergyQ (R : Quantity MolarEntropy)
    (T : Quantity (base .temperature)) (K : Quantity Dimensionless) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (-(R * T) * Quantity.log K)
theorem equilibriumFreeEnergyQ_self (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) :
    equilibriumFreeEnergyQ R T Quantity.one = 0 := by
  apply Quantity.ext
  change -(R.value * T.value) * Real.log (1 : ℝ) = 0
  rw [Real.log_one, mul_zero]
theorem equilibriumFreeEnergyQ_equilibriumConstant {ι : Type*} [Fintype ι]
    (ν μ0 : ι → ℝ) (R : Quantity MolarEntropy) (T : Quantity (base .temperature))
    (hRT : R.value * T.value ≠ 0) :
    (equilibriumFreeEnergyQ R T
      ⟨equilibriumConstant (standardReactionGibbs ν μ0) R.value T.value⟩).value =
      standardReactionGibbs ν μ0 := by
  change -(R.value * T.value) * Real.log
      (equilibriumConstant (standardReactionGibbs ν μ0) R.value T.value) = _
  exact (standardReactionGibbs_eq_neg_RT_mul_log_K ν μ0 R.value T.value hRT).symm
/-- A van 't Hoff slope using an explicitly supplied molar entropy scale. -/
noncomputable def vantHoffSlopeQuantity (ΔH : Quantity MolarEnergy) (R : Quantity MolarEntropy) :
    Quantity (base .temperature) := Quantity.cast (by dim_eq) (-ΔH / R)
theorem vantHoffSlopeQuantity_gasConstant (ΔH : Quantity MolarEnergy) :
    vantHoffSlopeQuantity ΔH gasConstant =
      Chemlib.Foundations.DimensionalLaws.vantHoffSlopeQ ΔH := by
  apply Quantity.ext
  rfl
theorem vantHoff_log_derivative {dx : Dimension}
    (K : Quantity dx → Quantity Dimensionless) (K' : Quantity (Dimensionless - dx))
    (T : Quantity dx) (hK : 0 < (K T).value) (hK' : HasQuantityDerivAt K K' T) :
    HasQuantityDerivAt (fun t => Quantity.log (K t))
      (Quantity.cast (by dim_eq) (K' / K T)) T :=
  hasQuantityDerivAt_log K K' T hK hK'
theorem gibbsHelmholtz_quantity_derivative
    (G H : Quantity (base .temperature) → Quantity MolarEnergy)
    (S : Quantity (base .temperature) → Quantity MolarEntropy)
    (T : Quantity (base .temperature)) (hT : 0 < T.value)
    (hGH : ∀ t, G t = H t - Quantity.cast (by dim_eq) (t * S t))
    (hG : HasQuantityDerivAt G (Quantity.cast (by dim_eq) (-S T)) T) :
    HasQuantityDerivAt (fun t =>
      (Quantity.cast (by dim_eq) (G t / t) : Quantity MolarEntropy))
      (Quantity.cast (by dim_eq) (-(H T / (T * T))) :
        Quantity (MolarEntropy - base .temperature)) T := by
  unfold HasQuantityDerivAt
  simp only [Quantity.cast_value, Quantity.div_value, Quantity.neg_value]
  change HasDerivAt (fun s : ℝ => (G ⟨s⟩).value / s)
    (-((H T).value / (T * T).value)) T.value
  have hT0 : T.value ≠ 0 := hT.ne'
  have hrel : (H T).value = (G T).value + T.value * (S T).value := by
    have h := congrArg Quantity.value (hGH T)
    change (G T).value = (H T).value - T.value * (S T).value at h
    linarith
  have h := (show HasDerivAt (fun s : ℝ => (G ⟨s⟩).value)
      (-S T).value T.value from hG).div (hasDerivAt_id T.value) hT0
  convert h using 1
  · rfl
  · rw [hrel]
    simp only [id_eq, Quantity.mul_value]
    field_simp [hT0]
    simp only [Quantity.neg_value]
    ring
/-- Sommerfeld pressure represented as a typed pressure quantity. -/
noncomputable def sommerfeldPressureQ
    (m : Chemlib.MaterialsAndSolidState.SommerfeldGas.SommerfeldGasData)
    (T : Quantity (base .temperature)) (V : Quantity Volume) : Quantity Pressure :=
  ⟨Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.pressure m T.value V.value⟩
theorem sommerfeldGas_quantity_closure
    (m : Chemlib.MaterialsAndSolidState.SommerfeldGas.SommerfeldGasData)
    (T : Quantity (base .temperature)) (V : Quantity Volume)
    (_hT : 0 < T.value) (hV : 0 < V.value) :
    0 < (sommerfeldPressureQ m T V).value := by
  exact Chemlib.MaterialsAndSolidState.SommerfeldGas.SommerfeldGasData.pressure_pos m T.value hV
theorem sommerfeldGas_coldPressure_quantity
    (m : Chemlib.MaterialsAndSolidState.SommerfeldGas.SommerfeldGasData)
    (T : Quantity (base .temperature)) (V : Quantity Volume) (hV : 0 < V.value) :
    sommerfeldPressureQ m T V =
      Quantity.cast (by dim_eq)
        ((2 / 3 : ℝ) • ((⟨Chemlib.MaterialsAndSolidState.SommerfeldGas.groundEnergyAtVolume
          m V.value⟩ : Quantity Energy) / V)) := by
  apply Quantity.ext
  change Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.pressure m T.value V.value = _
  rw [Chemlib.MaterialsAndSolidState.SommerfeldGas.cold_pressure_eq m T.value hV]
  simp only [Quantity.cast_value, Quantity.smul_value, Quantity.div_value]
  ring
theorem meanField_quantity_closure
    (T Tc : Quantity (base .temperature)) (m : Quantity Dimensionless)
    (_hT : 0 < T.value) (_hTc : 0 < Tc.value) :
    m.value = Real.tanh ((Tc / T).value * m.value) ↔
      Chemlib.StatisticalMechanics.MeanFieldMagnetization.SelfConsistent
        T.value⁻¹ Tc.value 0 m.value := by
  simp [Chemlib.StatisticalMechanics.MeanFieldMagnetization.SelfConsistent,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
theorem meanField_quantity_paramagnetic
    (T Tc : Quantity (base .temperature)) (m : Quantity Dimensionless)
    (hT : 0 < T.value) (_hTc : 0 < Tc.value) (hTcT : Tc.value ≤ T.value)
    (hsc : m.value = Real.tanh ((Tc / T).value * m.value)) : m = 0 := by
  apply Quantity.ext
  have hα : T.value⁻¹ * Tc.value ≤ 1 := by
    calc
      T.value⁻¹ * Tc.value = Tc.value / T.value := by rw [inv_mul_eq_div]
      _ ≤ 1 := (div_le_one hT).mpr hTcT
  apply Chemlib.StatisticalMechanics.MeanFieldMagnetization.subcritical_unique
    T.value⁻¹ Tc.value m.value (inv_pos.mpr hT) (by positivity) hα
  simpa [Chemlib.StatisticalMechanics.MeanFieldMagnetization.SelfConsistent,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsc
end Chemlib.Bridges.DimensionalLawsV36
