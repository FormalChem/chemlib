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

/-!
# Dimensional forms of scalar chemical laws

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` supplies positive absolute temperature, rate
  constant and molar activation energy. Each gas or kinetic law states its own hypotheses.
- **Physical idealizations**: The gas uses the ideal vapour equation. The kinetic model uses
  first-order decay at fixed temperature. The Nernst correction uses a dimensionless quotient.
- **Validity regime**: Magnitudes are in coherent SI units. The molar gas equation requires
  nonzero amount for cancellation. Physical Nernst data have positive electron count and quotient.
- **Failure modes**: A zero denominator makes the physical ratio undefined. Molar barriers
  require the gas constant and single-particle barriers require the Boltzmann constant.
- **Regime-independent results**: The dimension casts preserve magnitude. Converting both
  energy and thermal scale by the Avogadro constant preserves their ratio.
-/

namespace Chemlib.Foundations.DimensionalLaws

open Chemlib.Foundations.Units
open Chemlib.Kinetics Chemlib.Electrochemistry Chemlib.Thermodynamics
open Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron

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

/-- Positive barrier convention for the magnitude in the Arrhenius exponent. -/
def molarActivationRatio (Ea : Quantity MolarEnergy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast molarEnergy_sub_molarEnergy (Ea / molarThermalEnergy T)

/-- Single-particle counterpart formed from an energy and the Boltzmann constant. -/
def particleActivationRatio (E : Quantity Energy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast (sub_self Energy)
    (E / Quantity.cast entropy_add_temperature (boltzmannConstant * T))

theorem molarActivationRatio_eq_particle (E : Quantity Energy) (T : Quantity (base .temperature)) :
    molarActivationRatio (Quantity.cast reciprocalAmount_add_energy (avogadroConstant * E)) T =
      particleActivationRatio E T := by
  apply Quantity.ext
  change avogadroConstant.value * E.value / (gasConstant.value * T.value) =
    E.value / (boltzmannConstant.value * T.value)
  rw [gasConstant_value_eq, mul_assoc, mul_div_mul_left _ _ avogadroConstant_pos.ne']

/-- A first-order prefactor gives a first-order Arrhenius rate. -/
def arrheniusRate (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) : Quantity Frequency :=
  Quantity.cast (add_zero Frequency)
    (A * (⟨Real.exp (-(molarActivationRatio Ea T).value)⟩ : Quantity Dimensionless))

theorem arrheniusRate_value (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) :
    (arrheniusRate A Ea T).value =
      ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value := rfl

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
