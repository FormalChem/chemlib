module

public import Chemlib.MaterialsAndSolidState.SommerfeldGas

/-!
# Fermi energy from the free-electron density in SI coordinates.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

namespace Chemlib.MaterialsAndSolidState.SommerfeldGas

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Filter Set
open scoped Topology

/-- Fermi energy from the free-electron density in SI coordinates. -/
def fermiLevel (m : SommerfeldGasData) : Quantity Energy := ⟨fermiEnergy m⟩

/-- Fermi temperature from the Fermi level and Boltzmann constant. -/
def fermiTemperature (E : Quantity Energy) (k : Quantity Entropy) :
    Quantity (base .temperature) :=
  Quantity.cast (by dim_eq)
    (E / k)

/-- The Fermi temperature is the Fermi energy divided by the Boltzmann constant. -/
@[chemlib_simp] theorem fermiTemperature_value
    (E : Quantity Energy) (k : Quantity Entropy) :
    (fermiTemperature E k).value =
      E.value / k.value := by
  unfold fermiTemperature
  chemlib_units

/-- The Fermi temperature transforms coherently under a change of units. -/
@[chemlib_simp] theorem fermiTemperature_toUnits
    (u : UnitScale) (E : Quantity Energy) (k : Quantity Entropy) :
    toUnits u (fermiTemperature E k) =
      toUnits u E / toUnits u k := by
  simp only [fermiTemperature, toUnits_cast, toUnits_div]

/-- Electronic heat capacity on the fixed-number branch, in joules per kelvin. -/
def electronicCapacity (m : SommerfeldGasData) (t : ℝ) : Quantity Entropy :=
  ⟨heatCapacity m t⟩

/-- The proportionality coefficient in the low-temperature electronic heat capacity. -/
def linearCoefficient (m : SommerfeldGasData) : Quantity (Entropy - base .temperature) :=
  ⟨Real.pi ^ 2 / 3 * m.kB ^ 2 * dos m (fermiLevel m).value⟩

/-- A change of units preserves the ratio of electronic heat capacities. -/
@[chemlib_simp] theorem electronicCapacity_ratio (m : SommerfeldGasData) (t : ℝ)
    (ref : Quantity Entropy) (u : UnitScale) :
    toUnits u (electronicCapacity m t) / toUnits u ref = heatCapacity m t / ref.value :=
  dimensionless_ratio_unit_invariant u _ ref

/-- The low-temperature heat capacity per kelvin tends to the linear coefficient. -/
theorem electronicCapacity_linear (m : SommerfeldGasData) :
    Tendsto (fun t => (electronicCapacity m t).value / temperature m t) (𝓝[>] 0)
      (𝓝 (linearCoefficient m).value) :=
  heatCapacity_linear m

end

open Chemlib.Thermodynamics.EquationOfStateClass Chemlib.Foundations.Units

/-- Pressure times volume in the cold gas, expressed using the dimensional Fermi level. -/
theorem cold_pressure_volume (m : SommerfeldGasData) :
    EquationOfState.pressure m 0 m.volume * m.volume =
      2 / 5 * (m.volume * m.density) * (fermiLevel m).value := by
  rw [cold_pressure]
  change _ = 2 / 5 * (m.volume * m.density) * fermiEnergy m
  ring

/-- At positive reference temperature the degeneracy pressure has positive Z. -/
theorem degeneracy_factor_pos (m : SommerfeldGasData) {T : ℝ} (ht : 0 < T) :
    0 < compressibilityFactor m T m.volume :=
  m.factor_pos ht m.volume_pos

end Chemlib.MaterialsAndSolidState.SommerfeldGas
