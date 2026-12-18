/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Electrochemistry.NernstEquation
import Chemlib.Foundations.Units
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.Kinetics.FirstOrderRateLaws
import Chemlib.Thermodynamics.ClapeyronEquation
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.ChemicalEngineering.HenryLaw
import Chemlib.Meta.Positivity

/-!
# Dimensional forms of scalar chemical laws

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` supplies positive absolute temperature, rate
  constant and molar activation energy. Strict monotonicity of Henry pressure requires
  a positive fixed factor.
- **Physical idealizations**: The gas uses the ideal vapour equation. The kinetic model uses
  first-order decay at fixed temperature. Henry pressure is proportional to mole fraction
  in the dilute limit.
- **Validity regime**: Magnitudes are in coherent SI units. The molar gas equation requires
  nonzero amount for cancellation. Physical Nernst data have positive electron count
  and positive dimensionless reaction quotient.
- **Failure modes**: A zero denominator makes the physical ratio undefined. Molar barriers
  require the gas constant and single-particle barriers require the Boltzmann constant.
- **Regime-independent results**: Scaling amount and volume together preserves the ideal gas
  identity for any real factor. Converting both energy and thermal scale by the Avogadro
  constant preserves their ratio.
-/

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

theorem idealGas_iff (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity (base .amount))
    (T : Quantity (base .temperature)) :
    IdealGas P V n T ↔ P.value * V.value = n.value * gasConstant.value * T.value :=
  ⟨fun h => congrArg Quantity.value h, Quantity.ext⟩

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

theorem henryPressure_strictMono_of_pos_H {H : Quantity Pressure} (hH : 0 < H) :
    StrictMono (henryPressure H) := by
  intro x y h
  exact mul_lt_mul_of_pos_left ((Quantity.lt_iff x y).mp h) ((Quantity.pos_iff H).mp hH)

theorem henryPressure_strictMono_of_pos_x {x : Quantity Dimensionless} (hx : 0 < x) :
    StrictMono (fun H => henryPressure H x) := by
  intro H K h
  exact mul_lt_mul_of_pos_right ((Quantity.lt_iff H K).mp h) ((Quantity.pos_iff x).mp hx)

/-- The logarithm of two is dimensionless, so division by a frequency gives a duration. -/
def halfLife (k : Quantity Frequency) : Quantity (base .time) :=
  Quantity.cast dimensionless_sub_frequency ((⟨Real.log 2⟩ : Quantity Dimensionless) / k)

theorem halfLife_iff {c : ℝ → ℝ} (k : Quantity Frequency)
    (hc : FirstOrderRateLaws.IsSolution k.value c) (hk : 0 < k.value) (hc₀ : 0 < c 0)
    (s d : Quantity (base .time)) :
    c (s + d).value = c s.value / 2 ↔ d = halfLife k :=
  (FirstOrderRateLaws.half_life_iff hc hk hc₀ s.value d.value).trans
    ⟨Quantity.ext, fun h => congrArg Quantity.value h⟩

/-- Molar thermal energy at absolute temperature `T`. -/
def molarThermalEnergy (T : Quantity (base .temperature)) : Quantity MolarEnergy :=
  Quantity.cast molarEntropy_add_temperature (gasConstant * T)

/-- Thermal energy per particle at absolute temperature `T`. -/
def thermalEnergy (T : Quantity (base .temperature)) : Quantity Energy :=
  Quantity.cast entropy_add_temperature (boltzmannConstant * T)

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

theorem molarActivationRatio_eq_particle (E : Quantity Energy) (T : Quantity (base .temperature)) :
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
    (T : Quantity (base .temperature)) :
    molarActivationRatio Ea T = particleActivationRatio (particleEnergy Ea) T := by
  rw [← molarActivationRatio_eq_particle]
  congr 1
  apply Quantity.ext
  exact (mul_div_cancel₀ Ea.value avogadroConstant_pos.ne').symm

/-- The gas constant converts positive absolute temperature into positive molar energy. -/
theorem molarThermalEnergy_pos {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < molarThermalEnergy T := by
  rw [Quantity.pos_iff] at hT
  change 0 < gasConstant.value * T.value
  positivity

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
theorem langmuirCoverage_value (K : Quantity InversePressure) (p : Quantity Pressure) :
    (langmuirCoverage K p).value = LangmuirIsotherm.coverage K.value p.value := rfl

/-- Positive affinity and pressure give positive occupancy. -/
theorem langmuirCoverage_pos {K : Quantity InversePressure} {p : Quantity Pressure}
    (hK : 0 < K) (hp : 0 < p) : 0 < langmuirCoverage K p := by
  rw [Quantity.pos_iff] at hK hp ⊢
  rw [langmuirCoverage_value]
  positivity

/-- Adsorbed amount for a monolayer capacity of `nMax`. -/
def langmuirAdsorbed (nMax : Quantity (base .amount)) (K : Quantity InversePressure)
    (p : Quantity Pressure) : Quantity (base .amount) :=
  Quantity.cast (add_zero _) (nMax * langmuirCoverage K p)

/-- The adsorbed amount agrees with the scalar capacity law. -/
@[simp, chemlib_simp]
theorem langmuirAdsorbed_value (nMax : Quantity (base .amount)) (K : Quantity InversePressure)
    (p : Quantity Pressure) :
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
    (gas liq : Quantity MolarEnergy) :
    (henryConstantQ T pRef gas liq).value =
      HenryLaw.henryConstant gasConstant.value T.value pRef.value gas.value liq.value := rfl

/-- Positive reference pressure gives a positive Henry constant. -/
theorem henryConstantQ_pos (T : Quantity (base .temperature)) {pRef : Quantity Pressure}
    (hp : 0 < pRef) (gas liq : Quantity MolarEnergy) : 0 < henryConstantQ T pRef gas liq := by
  rw [Quantity.pos_iff] at hp ⊢
  rw [henryConstantQ_value]
  positivity

/-- A first-order prefactor gives a first-order Arrhenius rate. -/
def arrheniusRate (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) : Quantity Frequency :=
  Quantity.cast (add_zero Frequency)
    (A * (⟨Real.exp (-(molarActivationRatio Ea T).value)⟩ : Quantity Dimensionless))

/-- The rate magnitude agrees with the scalar Arrhenius law. -/
@[simp, chemlib_simp]
theorem arrheniusRate_value (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) :
    (arrheniusRate A Ea T).value =
      ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value := rfl

theorem arrheniusRate_eq_mul_exp (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) :
    arrheniusRate A Ea T =
      Quantity.cast (add_zero Frequency) (A * Quantity.exp (-molarActivationRatio Ea T)) := rfl

theorem arrheniusRate_pos {A : Quantity Frequency} (hA : 0 < A) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) : 0 < arrheniusRate A Ea T :=
  Quantity.mul_pos_value (x := A) (y := Quantity.exp (-molarActivationRatio Ea T))
    hA (Quantity.exp_pos _)

/-- The thermal voltage `RT/F`, before division by the electron count. -/
def thermalPotential (T : Quantity (base .temperature)) : Quantity ElectricPotential :=
  Quantity.cast molarEnergy_sub_molarCharge (molarThermalEnergy T / faradayConstant)

theorem thermalPotential_div_eq_nernstSlope (T : Quantity (base .temperature))
    (n : Quantity Dimensionless) :
    (thermalPotential T).value / n.value =
      NernstEquation.nernstSlope gasConstant.value T.value n.value faradayConstant.value := by
  change gasConstant.value * T.value / faradayConstant.value / n.value =
    gasConstant.value * T.value / (n.value * faradayConstant.value)
  rw [div_div, mul_comm n.value]

/-- The full Nernst equation with dimensionless electron count and reaction quotient. -/
theorem nernst_eq (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) :
    NernstEquation.nernst E₀.value gasConstant.value T.value n.value faradayConstant.value Q.value =
      E₀.value - (thermalPotential T).value / n.value * Real.log Q.value := by
  rw [thermalPotential_div_eq_nernstSlope]
  rfl

/-- Electrode potential corrected for the dimensionless reaction quotient. -/
def nernstPotential (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) : Quantity ElectricPotential :=
  E₀ - (Real.log Q.value / n.value) • thermalPotential T

/-- The potential magnitude agrees with the scalar Nernst equation. -/
@[simp, chemlib_simp]
theorem nernstPotential_value (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n Q : Quantity Dimensionless) :
    (nernstPotential E₀ T n Q).value =
      NernstEquation.nernst E₀.value gasConstant.value T.value n.value faradayConstant.value
        Q.value := by
  rw [nernst_eq, nernstPotential, Quantity.sub_value, Quantity.smul_value]
  ring

theorem nernstPotential_at_one (E₀ : Quantity ElectricPotential) (T : Quantity (base .temperature))
    (n : Quantity Dimensionless) : nernstPotential E₀ T n Quantity.one = E₀ := by
  simp [nernstPotential]

/-- Positive physical inputs for the temperature-dependent scales and first-order lifetime. -/
structure ModelAssumptions where
  /-- Absolute temperature. -/
  T : Quantity (base .temperature)
  /-- First-order decay constant. -/
  k : Quantity Frequency
  /-- Molar activation energy. -/
  Ea : Quantity MolarEnergy
  T_pos : 0 < T.value
  k_pos : 0 < k.value
  Ea_pos : 0 < Ea.value

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨⟨300⟩, ⟨2⟩, ⟨1000⟩, by norm_num, by norm_num, by norm_num⟩⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < (halfLife M.k).value ∧ 0 < (molarActivationRatio M.Ea M.T).value ∧
      0 < (thermalPotential M.T).value :=
  ⟨div_pos (Real.log_pos (by norm_num)) M.k_pos,
    div_pos M.Ea_pos (mul_pos gasConstant_pos M.T_pos),
    div_pos (mul_pos gasConstant_pos M.T_pos) faradayConstant_pos⟩

end
end Chemlib.Foundations.DimensionalLaws
