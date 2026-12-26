/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Thermodynamics.EOSPhaseInstances
public import Chemlib.StatisticalMechanics.IdealGasAndEnsembles
public import Chemlib.StatisticalMechanics.GrandCanonical
public import Chemlib.PolymerAndSoftMatter.FloryHuggins
public import Chemlib.PolymerAndSoftMatter.OsmoticVirial
public import Chemlib.MaterialsAndSolidState.SommerfeldGas

/-!
# Ensemble, osmotic and cold-curve phase models

The solution phases use one effective component on a per-mole-of-chains basis.
The solvent bath contributes constant pressure. The cold curve neglects thermal
pressure while retaining the leading electronic heat capacity.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises Chemlib.Thermodynamics ThermodynamicPhase
open EquationOfStateClass Chemlib.StatisticalMechanics Chemlib.PolymerAndSoftMatter
open Chemlib.MaterialsAndSolidState.SommerfeldGas

private theorem molar_conversion {N k V NA R : ℝ} (hN : 0 < N) (hA : 0 < NA)
    (hV : 0 < V) (hR : R = NA * k) (T : ℝ) :
    N * k * T / V = R * T / (V / (N / NA)) := by
  rw [hR]
  field_simp

/-- Total volume and particle count in the canonical ensemble. -/
structure CanonicalIdealGasPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : IdealGasAndEnsembles.CanonicalIdealGasEOS
  /-- Avogadro constant. -/
  NA : ℝ
  NA_pos : 0 < NA
  gas_eq : thermal.R = NA * eos.k.kB
  /-- Total gas volume. -/
  V : ℝ
  V_pos : 0 < V
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv

/-- One mole at unit activity. -/
instance : ChemicalMixture CanonicalIdealGasPhase Unit :=
  PurePhasePoint.mixture CanonicalIdealGasPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase CanonicalIdealGasPhase Unit :=
  PurePhasePoint.phase CanonicalIdealGasPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.V,
      div_pos (mul_pos (EquationOfState.gasConstant_pos p.eos) p.thermal.T_pos) p.V_pos⟩
    ⟨P, p.V / ((p.eos.particles : ℝ) / p.NA),
      div_pos p.V_pos (div_pos (Nat.cast_pos.mpr p.eos.particles_pos) p.NA_pos), p.cv, p.cv_pos,
      1 / P.P,
      one_div_pos.mpr P.P_pos,
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem CanonicalIdealGasPhase.pressure_eq (p : CanonicalIdealGasPhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.V := rfl

/-- Dividing the total volume by the particle count in moles gives the molar gas law. -/
theorem CanonicalIdealGasPhase.molar_conversion (p : CanonicalIdealGasPhase) :
    molarVolume p = p.V / ((p.eos.particles : ℝ) / p.NA) ∧
      (pressure p).P = p.thermal.R * p.thermal.T / molarVolume p :=
  ⟨rfl, Chemlib.Bridges.molar_conversion (Nat.cast_pos.mpr p.eos.particles_pos)
    p.NA_pos p.V_pos p.gas_eq p.thermal.T⟩

/-- Total volume and particle count in the grand canonical ensemble. -/
structure GrandCanonicalIdealGasPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : GrandCanonical.GrandCanonicalIdealGasEOS
  /-- Avogadro constant. -/
  NA : ℝ
  NA_pos : 0 < NA
  gas_eq : thermal.R = NA * eos.kB
  /-- Total gas volume. -/
  V : ℝ
  V_pos : 0 < V
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv

/-- One mole at unit activity. -/
instance : ChemicalMixture GrandCanonicalIdealGasPhase Unit :=
  PurePhasePoint.mixture GrandCanonicalIdealGasPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase GrandCanonicalIdealGasPhase Unit :=
  PurePhasePoint.phase GrandCanonicalIdealGasPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.V,
      div_pos (mul_pos (EquationOfState.gasConstant_pos p.eos) p.thermal.T_pos) p.V_pos⟩
    ⟨P, p.V / (p.eos.meanN / p.NA),
      div_pos p.V_pos (div_pos p.eos.meanN_pos p.NA_pos), p.cv, p.cv_pos,
      1 / P.P,
      one_div_pos.mpr P.P_pos,
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem GrandCanonicalIdealGasPhase.pressure_eq (p : GrandCanonicalIdealGasPhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.V := rfl

/-- Dividing the total volume by the particle count in moles gives the molar gas law. -/
theorem GrandCanonicalIdealGasPhase.molar_conversion (p : GrandCanonicalIdealGasPhase) :
    molarVolume p = p.V / (p.eos.meanN / p.NA) ∧
      (pressure p).P = p.thermal.R * p.thermal.T / molarVolume p :=
  ⟨rfl, Chemlib.Bridges.molar_conversion p.eos.meanN_pos
    p.NA_pos p.V_pos p.gas_eq p.thermal.T⟩

/-- Solution in mechanical contact with a solvent bath. -/
structure FloryHugginsSolutionPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : FloryHuggins.FloryHugginsOsmoticEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  /-- Solvent bath pressure. -/
  bath : PositivePressure
  total_pos : 0 < bath.P + EquationOfState.pressure eos thermal.T v
  below_packing : eos.N * eos.v / v < 1
  stable : 0 < FloryHuggins.mixingFreeEnergyDeriv2 eos.N eos.χ (eos.N * eos.v / v)

/-- One mole at unit activity. -/
instance : ChemicalMixture FloryHugginsSolutionPhase Unit :=
  PurePhasePoint.mixture FloryHugginsSolutionPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase FloryHugginsSolutionPhase Unit :=
  PurePhasePoint.phase FloryHugginsSolutionPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v,
      p.total_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      p.eos.v / (p.eos.R * p.thermal.T * (p.eos.N * p.eos.v / p.v) ^ 2 *
        FloryHuggins.mixingFreeEnergyDeriv2 p.eos.N p.eos.χ (p.eos.N * p.eos.v / p.v)),
      div_pos p.eos.v_pos (mul_pos (mul_pos (mul_pos p.eos.R_pos p.thermal.T_pos)
        (pow_pos (div_pos (mul_pos p.eos.N_pos p.eos.v_pos) p.v_pos) _)) p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem FloryHugginsSolutionPhase.pressure_eq (p : FloryHugginsSolutionPhase) :
    (pressure p).P = p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The polymer volume fraction lies in the open composition interval. -/
theorem FloryHugginsSolutionPhase.fraction (p : FloryHugginsSolutionPhase) :
    p.eos.N * p.eos.v / p.v ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (mul_pos p.eos.N_pos p.eos.v_pos) p.v_pos, p.below_packing⟩

/-- Solution in mechanical contact with a solvent bath. -/
structure OsmoticVirialSolutionPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : OsmoticVirial.OsmoticVirialEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  /-- Solvent bath pressure. -/
  bath : PositivePressure
  total_pos : 0 < bath.P + EquationOfState.pressure eos thermal.T v
  stable : 0 < 1 + 2 * eos.B₂ / v

/-- One mole at unit activity. -/
instance : ChemicalMixture OsmoticVirialSolutionPhase Unit :=
  PurePhasePoint.mixture OsmoticVirialSolutionPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase OsmoticVirialSolutionPhase Unit :=
  PurePhasePoint.phase OsmoticVirialSolutionPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v,
      p.total_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      p.v / (p.eos.R * p.thermal.T * (1 + 2 * p.eos.B₂ / p.v)),
      div_pos p.v_pos (mul_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem OsmoticVirialSolutionPhase.pressure_eq (p : OsmoticVirialSolutionPhase) :
    (pressure p).P = p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The excess over the bath pressure is the virial law in chain concentration. -/
theorem OsmoticVirialSolutionPhase.virial (p : OsmoticVirialSolutionPhase) :
    (pressure p).P - p.bath.P =
      p.eos.R * p.thermal.T * (1 / p.v) * (1 + p.eos.B₂ * (1 / p.v)) := by
  rw [pressure_eq, add_sub_cancel_left, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one]
  rfl

/-- Leading Sommerfeld coefficient at the reference electron density. -/
def electronicGamma (m : FermiDegeneracyEOS) : ℝ :=
  Real.pi ^ 2 / 3 * m.kB ^ 2 * dos m.toModelAssumptions (fermiEnergy m.toModelAssumptions)

/-- The Fermi surface contributes positive heat capacity. -/
theorem electronicGamma_pos (m : FermiDegeneracyEOS) : 0 < electronicGamma m := by
  have hv := m.volume_pos
  have hm := m.mass_pos
  have hh := m.hbar_pos
  have hd := m.density_pos
  have hk := m.kB_pos
  unfold electronicGamma dos prefactor fermiEnergy kinetic
  positivity

/-- Cold pressure and leading positive-temperature electronic heat capacity. -/
structure SommerfeldColdFermiPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : FermiDegeneracyEOS
  gas_eq : thermal.R = eos.volume * eos.density * eos.kB
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  reference_volume : v = eos.volume

/-- One mole at unit activity. -/
instance : ChemicalMixture SommerfeldColdFermiPhase Unit :=
  PurePhasePoint.mixture SommerfeldColdFermiPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase SommerfeldColdFermiPhase Unit :=
  PurePhasePoint.phase SommerfeldColdFermiPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.v,
      p.eos.pressure_pos p.thermal.T p.v_pos⟩
    ⟨P, p.v, p.v_pos, electronicGamma p.eos * p.thermal.T,
      mul_pos (electronicGamma_pos p.eos) p.thermal.T_pos,
      3 / (5 * P.P),
      div_pos (by norm_num) (mul_pos (by norm_num) P.P_pos),
      0,
      le_rfl⟩

/-- Pressure agrees with the physical EOS. -/
theorem SommerfeldColdFermiPhase.pressure_eq (p : SommerfeldColdFermiPhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The cold pressure does not depend on the thermal argument. -/
theorem SommerfeldColdFermiPhase.cold (p : SommerfeldColdFermiPhase) :
    (pressure p).P = 2 / 3 * groundEnergyAtVolume p.eos.toModelAssumptions p.v / p.v := rfl

/-- Linear heat capacity in the low-temperature approximation. -/
theorem SommerfeldColdFermiPhase.linear (p : SommerfeldColdFermiPhase) :
    heatCapacityV p = electronicGamma p.eos * p.thermal.T ∧ 0 < heatCapacityV p :=
  ⟨rfl, mul_pos (electronicGamma_pos p.eos) p.thermal.T_pos⟩

variable {P S : Type*} [Fintype S] [ChemicalMixture P S]

/-- Positive excess pressure corresponds to a bath below the phase pressure. -/
theorem excess_pressure_pos [ThermodynamicPhase P S] (p : P) (bath : ℝ) :
    0 < (pressure p).P - bath ↔ bath < (pressure p).P := sub_pos

/-- Bath subtraction removes exactly the solvent work from the Gibbs transform. -/
theorem excess_work [ThermodynamicPhase P S] (p : P) (bath : ℝ) :
    ((pressure p).P - bath) * molarVolume p =
      molarGibbs p - molarHelmholtz p - bath * molarVolume p := by
  rw [gibbs_eq_helmholtz_add_pv, add_sub_cancel_left, sub_mul]

/-- Coexisting phases have identical bath-relative pressures. -/
theorem coexistence_excess [ThermodynamicPhase P S] (p q : P) (h : InPhaseCoexistence p q)
    (bath : ℝ) : (pressure p).P - bath = (pressure q).P - bath := by rw [h.2.1]

/-- At coexistence, the work gap measures the jump in molar volume. -/
theorem coexistence_work_gap [ThermodynamicPhase P S] (p q : P) (h : InPhaseCoexistence p q) :
    (molarGibbs p - molarHelmholtz p) - (molarGibbs q - molarHelmholtz q) =
      (pressure p).P * (molarVolume p - molarVolume q) := by
  rw [gibbs_eq_helmholtz_add_pv, gibbs_eq_helmholtz_add_pv q, h.2.1,
    add_sub_cancel_left, add_sub_cancel_left, mul_sub]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Bath-relative pressure work per mole. -/
def excessWorkQuantity [ThermodynamicPhase P S] (p : P) (bath : Quantity Pressure) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((pressureQuantity p - bath) * molarVolumeQuantity p)

/-- The bath correction to Gibbs minus Helmholtz energy in coherent units. -/
@[chemlib_simp] theorem excessWork_units [ThermodynamicPhase P S] (u : UnitScale) (p : P)
    (bath : Quantity Pressure) :
    toUnits u (excessWorkQuantity p bath) =
      (toUnits u (pressureQuantity p) - toUnits u bath) * toUnits u (molarVolumeQuantity p) := by
  rw [excessWorkQuantity, toUnits_cast, toUnits_mul]
  chemlib_units

/-- The excess work as a fraction of the thermal scale is independent of units. -/
theorem reduced_excessWork [ThermodynamicPhase P S] (u : UnitScale) (p : P)
    (bath : Quantity Pressure) (s : ThermalState) :
    toUnits u (excessWorkQuantity p bath) / toUnits u (molarThermalEnergyQuantity s) =
      (molarGibbs p - molarHelmholtz p - bath.value * molarVolume p) / (s.R * s.T) := by
  rw [dimensionless_ratio_unit_invariant, ← excess_work]
  unfold excessWorkQuantity pressureQuantity molarVolumeQuantity
  chemlib_units

end Chemlib.Bridges
