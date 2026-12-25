/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ChemicalSystemInstances
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateQuantity
public import Chemlib.Thermodynamics.NonidealSolution
public import Chemlib.Thermodynamics.PhaseCoexistence
public import Chemlib.Thermodynamics.ThermodynamicManifold
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Chemlib.Thermodynamics.GibbsHelmholtz
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics

/-!
# Stable homogeneous phases over chemical samples

The sample fixes the molar Gibbs energy. Entropy and pressure work then determine
the remaining potentials. The response coefficients describe local stability only.
Agreement with an equation of state or a differentiable energy chart is explicit.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Thermodynamics

open Chemlib.Foundations Chemlib.Foundations.Units Premises UnitSystems
open EquationOfStateClass

/-- A mixture with local mechanical and caloric data at a single state. -/
structure StablePhase (M S : Type*) [Fintype S] [ChemicalMixture M S] where
  /-- Chemical sample, including its temperature. -/
  sample : M
  /-- Absolute pressure. -/
  pressure : PositivePressure
  /-- Volume per mole. -/
  volume : Quantity MolarVolume
  /-- The phase occupies positive volume. -/
  volume_pos : 0 < volume.value
  /-- Entropy per mole. -/
  entropy : Quantity MolarEntropy
  /-- Isothermal compressibility. -/
  kappa : Quantity InversePressure
  /-- Mechanical stability. -/
  kappa_nonneg : 0 ≤ kappa.value
  /-- Isochoric heat capacity per mole. -/
  cv : Quantity MolarEntropy
  /-- Isobaric heat capacity per mole. -/
  cp : Quantity MolarEntropy
  /-- Thermal stability. -/
  cv_nonneg : 0 ≤ cv.value
  /-- Relaxation of volume cannot lower the heat capacity. -/
  cp_ge_cv : cv.value ≤ cp.value

variable {M S : Type*} [Fintype S] [ChemicalMixture M S]

/-- Adding mechanical observables preserves all species data. -/
instance : ChemicalMixture (StablePhase M S) S :=
  ChemicalMixture.comap StablePhase.sample

namespace StablePhase

/-- The molar enthalpy reconstructed from the mixture. -/
def enthalpy (p : StablePhase M S) : ℝ :=
  ChemicalMixture.molarGibbs p.sample + (ChemicalMixture.thermalState p.sample).T * p.entropy.value

/-- Both Legendre transforms use the same pressure work and entropy term. -/
instance : ThermodynamicPhase (StablePhase M S) S where
  temperature p := (ChemicalMixture.thermalState p.sample).toPositiveTemperature
  temperature_eq _ := rfl
  pressure p := p.pressure
  molarVolume p := p.volume.value
  volume_pos p := p.volume_pos
  molarInternalEnergy p := p.enthalpy - p.pressure.P * p.volume.value
  molarEntropy p := p.entropy.value
  molarHelmholtz p := ChemicalMixture.molarGibbs p.sample - p.pressure.P * p.volume.value
  molarEnthalpy p := p.enthalpy
  molarGibbs p := ChemicalMixture.molarGibbs p.sample
  mixture_eq _ := rfl
  isothermalCompressibility p := p.kappa.value
  heatCapacityP p := p.cp.value
  heatCapacityV p := p.cv.value
  helmholtz_eq p := by unfold enthalpy; ring
  enthalpy_eq p := by ring
  gibbs_eq p := by unfold enthalpy; ring
  kappa_nonneg p := p.kappa_nonneg
  cv_nonneg p := p.cv_nonneg
  cp_ge_cv p := p.cp_ge_cv

/-- The ideal instance specializes to the finite ideal solution law. -/
@[chemlib_thermo_simp] theorem ideal_potential {n : ℕ}
    (p : StablePhase (IdealMixtureState (Fin n)) (Fin n)) (i : Fin n) :
    ChemicalMixture.chemPot p i = IdealSolutionMixing.idealChemicalPotential
      p.sample.thermal.R p.sample.thermal.T p.sample.standard p.sample.amount i := rfl

/-- Ideal composition can be read from the finite solution model. -/
theorem ideal_fraction {n : ℕ} (p : StablePhase (IdealMixtureState (Fin n)) (Fin n))
    (i : Fin n) : ChemicalMixture.moleFraction p i =
      IdealSolutionMixing.moleFraction p.sample.amount i := rfl

/-- The nonideal law computes the same dimensioned potential as the class. -/
theorem activity_potential (p : StablePhase (ActivityMixtureState S) S) (i : S) :
    ChemicalMixture.chemPotQuantity p i =
      NonidealSolution.activityPotential p.sample.thermal
        (⟨p.sample.standard i⟩ : Quantity MolarEnergy) ⟨p.sample.a i, p.sample.pos i⟩ := rfl

/-- Fugacity data determine the activity correction at a positive mole fraction. -/
theorem fugacity_potential (p : StablePhase (ActivityMixtureState S) S) (i : S)
    (f ref : Quantity Pressure)
    (hf : p.sample.a i = ActivityCoefficients.activity f.value ref.value)
    (hx : 0 < ChemicalMixture.moleFraction p i) :
    let x := ChemicalMixture.moleFraction p i
    ChemicalMixture.chemPot p i = ChemicalPotential.chemicalPotential (p.sample.standard i)
      p.sample.thermal.R p.sample.thermal.T
      (ActivityCoefficients.activityCoefficient f.value ref.value x * x) := by
  dsimp only
  rw [← ActivityCoefficients.activity_factorization hx, ← hf]
  rfl

/-- The open-system column potential uses the same signed reaction energy. -/
theorem column_potential {J : Type*} (p : StablePhase M S) (ν : S → J → ℤ) (j : J) :
    stoichPotential ν (ChemicalMixture.chemPot p) j =
      ChemicalMixture.reactionGibbs p.sample (fun i => ν i j) :=
  ThermoUnits.column_energy p.sample ν j

end StablePhase

/-- The activity law identifies the class energy with the scalar equilibrium model. -/
theorem reaction_from_activity {A I : Type*} [Fintype I] [ChemicalMixture A I]
    (m : A) (ν : I → ℝ) (h : ∀ i, ChemicalMixture.chemPot m i =
      ChemicalPotential.chemicalPotential (ChemicalMixture.stdChemPot m i)
        (ChemicalMixture.thermalState m).R (ChemicalMixture.thermalState m).T
        (ChemicalMixture.activity m i)) :
    ChemicalMixture.reactionGibbs m ν = ChemicalEquilibrium.reactionGibbs ν
      (ChemicalMixture.stdChemPot m) (ChemicalMixture.activity m)
      (ChemicalMixture.thermalState m).R (ChemicalMixture.thermalState m).T := by
  unfold ChemicalMixture.reactionGibbs
  rw [funext h]
  rfl

namespace ThermodynamicPhase

/-- Read phase Gibbs energy directly from species measurements. -/
theorem gibbs_reading [ThermodynamicPhase M S]
    (p : M) (u : UnitScale) :
    toUnits u (gibbsQuantity p) =
      ∑ i, ChemicalMixture.moleFraction p i * toUnits u (ChemicalMixture.chemPotQuantity p i) := by
  unfold gibbsQuantity
  rw [mixture_eq]
  exact ChemicalMixture.toUnits_molarGibbs p u

/-- Enthalpy differs from internal energy by the EOS pressure work. -/
theorem enthalpy_work [ThermodynamicPhase M S]
    (p : M) :
    (⟨molarEnthalpy p⟩ : Quantity MolarEnergy) =
      (⟨molarInternalEnergy p⟩ : Quantity MolarEnergy) +
        EquationOfStateQuantity.ThermoUnits.molarWork (pressureQuantity p)
          (molarVolumeQuantity p) :=
  Quantity.ext (enthalpy_eq p)

/-- Pressure work in a phase consistent with the specified molar equation of state. -/
theorem eos_work [ThermodynamicPhase M S]
    {A : Type*} [EquationOfState A] (a : A) (p : M)
    (hv : EquationOfState.minVolume a < molarVolume p)
    (hp : (pressure p).P = EquationOfState.pressure a (temperature p).T (molarVolume p)) :
    molarEnthalpy p - molarInternalEnergy p =
      compressibilityFactor a (temperature p).T (molarVolume p) *
        (EquationOfState.gasConstant a * (temperature p).T) := by
  rw [enthalpy_eq, add_sub_cancel_left, hp, pressure_mul_volume a (temperature p).T_pos hv]

/-- The enthalpy in the temperature-pressure chart agrees with the phase at a matching point. -/
theorem chart_enthalpy [ThermodynamicPhase M S]
    (p : M) (U : MaxwellRelations.Field)
    (q : MaxwellRelations.State → MaxwellRelations.State) (z : MaxwellRelations.State)
    (hu : U (q z) = molarInternalEnergy p) (hp : z.2 = (pressure p).P)
    (hv : (q z).2 = molarVolume p) :
    GibbsHelmholtz.enthalpyTP U q z = molarEnthalpy p := by
  rw [GibbsHelmholtz.enthalpyTP, hu, hp, hv, enthalpy_eq]

/-- Match a molar phase to the normalized ideal gas manifold at one point. -/
theorem ideal_chart_helmholtz [ThermodynamicPhase M S]
    (p : M) (x : ThermodynamicManifold.Plane)
    (hu : molarInternalEnergy p = ThermodynamicManifold.idealGas.U x)
    (ht : (temperature p).T = ThermodynamicManifold.idealGas.T x)
    (hs : molarEntropy p = ThermodynamicManifold.idealGas.S x) :
    molarHelmholtz p = ThermodynamicManifold.idealGas.helmholtz x := by
  rw [helmholtz_eq, hu, ht, hs]
  rfl

/-- Equal molar Gibbs energies at common temperature imply the latent heat formula. -/
theorem latent_heat [ThermodynamicPhase M S]
    {p q : M} (ht : temperature p = temperature q)
    (hg : molarGibbs p = molarGibbs q) :
    molarEnthalpy q - molarEnthalpy p =
      (PhaseCoexistence.ThermoUnits.latentHeat (temperatureQuantity (temperature p))
        ⟨molarEntropy q - molarEntropy p⟩).value := by
  rw [gibbs_eq, gibbs_eq, ← ht] at hg
  change _ = (temperature p).T * (molarEntropy q - molarEntropy p)
  linarith

/-- Coexistence and unchanged composition suffice for equality of molar Gibbs energy. -/
theorem InPhaseCoexistence.gibbs_eq_of_fraction [ThermodynamicPhase M S]
    {p q : M} (h : InPhaseCoexistence p q)
    (hx : ChemicalMixture.moleFraction p = ChemicalMixture.moleFraction q) :
    molarGibbs p = molarGibbs q := by
  rw [gibbs_eq_sum, gibbs_eq_sum, hx, funext h.2.2]

/-- The corresponding enthalpy discontinuity in any coherent units. -/
theorem InPhaseCoexistence.latent_reading [ThermodynamicPhase M S]
    {p q : M} (h : InPhaseCoexistence p q)
    (hx : ChemicalMixture.moleFraction p = ChemicalMixture.moleFraction q) (u : UnitScale) :
    toUnits u (⟨molarEnthalpy q - molarEnthalpy p⟩ : Quantity MolarEnergy) =
      toUnits u (temperatureQuantity (temperature p)) *
        toUnits u (⟨molarEntropy q - molarEntropy p⟩ : Quantity MolarEntropy) := by
  rw [latent_heat h.1 (h.gibbs_eq_of_fraction hx)]
  exact PhaseCoexistence.ThermoUnits.toUnits_latentHeat _ _ _

end ThermodynamicPhase

end Chemlib.Thermodynamics
