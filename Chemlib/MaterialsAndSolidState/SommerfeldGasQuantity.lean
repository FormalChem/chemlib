module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.MaterialsAndSolidState.SommerfeldGas

/-!
# Fermi energy from the free-electron density in SI coordinates.
-/

@[expose] public section

namespace Chemlib.MaterialsAndSolidState.SommerfeldGas

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Filter Set
open scoped Topology

/-- Fermi energy from the free-electron density in SI coordinates. -/
def fermiLevel (m : ModelAssumptions) : Quantity Energy := ⟨fermiEnergy m⟩

/-- Fermi temperature from the Fermi level and Boltzmann constant. -/
def fermiTemperature (E : Quantity Energy) (k : Quantity Entropy) :
    Quantity (base .temperature) :=
  Quantity.cast (by dim_eq)
    (E / k)

@[chemlib_simp] theorem fermiTemperature_value
    (E : Quantity Energy) (k : Quantity Entropy) :
    (fermiTemperature E k).value =
      E.value / k.value := by
  unfold fermiTemperature
  chemlib_units

@[chemlib_simp] theorem fermiTemperature_toUnits
    (u : UnitScale) (E : Quantity Energy) (k : Quantity Entropy) :
    toUnits u (fermiTemperature E k) =
      toUnits u E / toUnits u k := by
  simp only [fermiTemperature, toUnits_cast, toUnits_div]

/-- Electronic heat capacity on the fixed-number branch, in joules per kelvin. -/
def electronicCapacity (m : ModelAssumptions) (t : ℝ) : Quantity Entropy :=
  ⟨heatCapacity m t⟩

/-- The proportionality coefficient in the low-temperature electronic heat capacity. -/
def linearCoefficient (m : ModelAssumptions) : Quantity (Entropy - base .temperature) :=
  ⟨Real.pi ^ 2 / 3 * m.kB ^ 2 * dos m (fermiLevel m).value⟩

@[chemlib_simp] theorem electronicCapacity_ratio (m : ModelAssumptions) (t : ℝ)
    (ref : Quantity Entropy) (u : UnitScale) :
    toUnits u (electronicCapacity m t) / toUnits u ref = heatCapacity m t / ref.value :=
  dimensionless_ratio_unit_invariant u _ ref

theorem electronicCapacity_linear (m : ModelAssumptions) :
    Tendsto (fun t => (electronicCapacity m t).value / temperature m t) (𝓝[>] 0)
      (𝓝 (linearCoefficient m).value) :=
  heatCapacity_linear m

end

end Chemlib.MaterialsAndSolidState.SommerfeldGas
