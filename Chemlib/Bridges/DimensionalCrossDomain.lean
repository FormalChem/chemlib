/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.AnalyticalChemistry.DimensionalAnalytical
public import Chemlib.Biochemistry.DimensionalBiochemistry
public import Chemlib.ChemicalEngineering.DimensionalTransport
public import Chemlib.ChemicalEngineering.FickDiffusion
public import Chemlib.Electrochemistry.DimensionalElectrochemistry
public import Chemlib.Foundations.DimensionalChemistry
public import Chemlib.Kinetics.DimensionalKinetics
public import Chemlib.MaterialsAndSolidState.ClassicalNucleation
public import Chemlib.MaterialsAndSolidState.DimensionalMaterials
public import Chemlib.NuclearAndRadiochemistry.DimensionalNuclear
public import Chemlib.PolymerAndSoftMatter.DimensionalPolymer
public import Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy
public import Chemlib.SurfaceAndCatalysis.DimensionalCatalysis
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.Thermodynamics.DimensionalThermodynamics

/-!
# Common dimensional laws across chemical disciplines

The quantity equalities preserve dimensions. Scalar models use the SI values of their inputs.
The algebraic identities extend to Lean's total division. Physical interpretations require
positive rates, temperatures, frequencies and denominators.
-/

@[expose] public section

namespace Chemlib.Bridges.DimensionalCrossDomain

open Chemlib.Foundations.Units Chemlib.Foundations
open Chemlib.Kinetics Chemlib.NuclearAndRadiochemistry
open Chemlib.AnalyticalChemistry Chemlib.Electrochemistry
open Chemlib.Biochemistry Chemlib.PolymerAndSoftMatter Chemlib.Thermodynamics
open Chemlib.ChemicalEngineering Chemlib.MaterialsAndSolidState
open Chemlib.SurfaceAndCatalysis Chemlib.SpectroscopyAndPhotochemistry

/-- Decay and first-order reaction kinetics give the same time to half population. -/
theorem halfLife_eq (k : Quantity Frequency) :
    DimensionalKinetics.firstOrderHalfLife k = DimensionalNuclear.halfLife k := rfl

/-- The indicator electrode uses the electrochemical voltage scale RT/F. -/
theorem thermalVoltage_eq (T : Quantity (base .temperature)) :
    DimensionalAnalytical.indicatorThermalVoltage T =
      DimensionalElectrochemistry.thermalVoltage T := rfl

/-- The two dilute osmotic laws use the same solute amount concentration. -/
theorem osmoticPressure_eq (c : Quantity Concentration) (T : Quantity (base .temperature)) :
    DimensionalBiochemistry.osmoticPressure c T = DimensionalPolymer.osmoticPressure c T :=
  rfl

/-- At concentration n/V, the van 't Hoff pressure equals the ideal gas pressure. -/
theorem osmoticPressure_eq_idealGasPressure (n : Quantity (base .amount))
    (T : Quantity (base .temperature)) (V : Quantity Volume) :
    DimensionalBiochemistry.osmoticPressure (n / V) T =
      DimensionalThermodynamics.idealGasPressure n T V := by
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
    (DimensionalMaterials.criticalRadius γ g).value =
      ClassicalNucleation.criticalRadius γ.value g.value := rfl

/-- Among nonnegative radii the dimensional radius uniquely maximizes the formation energy. -/
theorem criticalRadius_maximizes (γ : Quantity (Energy - Area)) (g : Quantity (Energy - Volume))
    (r : Quantity (base .length)) (hγ : 0 < γ.value) (hg : 0 < g.value) (hr : 0 ≤ r.value)
    (hne : r ≠ DimensionalMaterials.criticalRadius γ g) :
    ClassicalNucleation.formationEnergy γ.value g.value r.value <
      ClassicalNucleation.formationEnergy γ.value g.value
        (DimensionalMaterials.criticalRadius γ g).value := by
  rw [criticalRadius_eq]
  exact ClassicalNucleation.critical_strict_global_max hγ hg hr
    fun h => hne (Quantity.ext h)

/-- Langmuir coverage depends on pressure and affinity only through the exposure Kp. -/
theorem coverage_eq_of_exposure (K : Quantity InversePressure) (p : Quantity Pressure) :
    LangmuirIsotherm.coverage K.value p.value =
      (DimensionalCatalysis.langmuirExposure K p).value /
        (1 + (DimensionalCatalysis.langmuirExposure K p).value) := rfl

/-- Occupancy odds recover the exposure at positive pressure and affinity. -/
theorem exposure_eq_odds (K : Quantity InversePressure) (p : Quantity Pressure)
    (hK : 0 < K.value) (hp : 0 < p.value) :
    (DimensionalCatalysis.langmuirExposure K p).value =
      LangmuirIsotherm.coverage K.value p.value /
        (1 - LangmuirIsotherm.coverage K.value p.value) :=
  (LangmuirIsotherm.coverage_over_vacancy hK hp).symm

/-- The photon energy in the denominator is hν, with ν in cycles per second. -/
theorem thermalPhotonRatio_eq (T : Quantity (base .temperature)) (ν : Quantity Frequency) :
    (DimensionalSpectroscopy.thermalPhotonRatio T ν).value =
      boltzmannConstant.value * T.value / (DimensionalChemistry.photonEnergy ν).value := rfl

end Chemlib.Bridges.DimensionalCrossDomain
