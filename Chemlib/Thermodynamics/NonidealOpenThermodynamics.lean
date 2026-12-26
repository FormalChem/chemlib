/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.ChemicalSystemInstances
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateQuantity
public import Chemlib.Thermodynamics.PhaseCoexistence
public import Chemlib.Thermodynamics.ThermodynamicManifold
public import Chemlib.Thermodynamics.GibbsHelmholtz
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics

public import Chemlib.Thermodynamics.DeDonderAffinity
public import Chemlib.Thermodynamics.NonidealSolution
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units

/-!
# Free energy of an open nonideal solution

## Physical scope

Amounts remain in the positive orthant at fixed temperature and pressure. The reservoir
potentials and log rate ratios use dimensionless units. Local detailed balance is an explicit
kinetic assumption. Activity coefficients alone cannot imply it. The electrochemical balance
tracks chemical energy separately from the work associated with internal charge transfer.
The external affinity already includes the electron reservoir.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.NonidealOpenThermodynamics

open Set Filter IdealSolutionMixing ActivityCoefficients
open scoped Topology

noncomputable section

variable {k : ℕ} {R T : ℝ} {μ₀ : Amounts k} {G : Amounts k → ℝ}

/-- Pure standard-state contributions plus the ideal Gibbs energy of mixing. -/
def idealEnergy (R T : ℝ) (μ₀ : Amounts k) (x : Amounts k) : ℝ :=
  gibbsPure μ₀ x + gibbsMixing R T x

/-- Chemical energy in units of RT. -/
def reducedEnergy (R T : ℝ) (μ₀ : Amounts k) (G : Amounts k → ℝ) : Amounts k → ℝ :=
  (R * T)⁻¹ • (idealEnergy R T μ₀ + G)

/-- Dimensionless chemical potentials, including the partial molar excess. -/
def reducedPotential (R T : ℝ) (μ₀ : Amounts k) (G : Amounts k → ℝ)
    (x : Amounts k) (i : Fin k) : ℝ :=
  (idealChemicalPotential R T μ₀ x i + partialExcess G x i) / (R * T)

/-- Fitted activities provide the same dimensionless potentials used in the rate ratios. -/
theorem reducedPotential_eq_activity {γ : Amounts k → Fin k → ℝ} {x : Amounts k}
    (hfit : FitsExcess G (R * T) γ x) (i : Fin k) :
    reducedPotential R T μ₀ G x i =
      ChemicalPotential.chemicalPotential (μ₀ i) R T (γ x i * moleFraction x i) / (R * T) := by
  rw [NonidealSolution.chemicalPotential_eq_ideal_add_excess μ₀ hfit]
  rfl

variable (hk : 0 < k) (M : ActivityCoefficients.ModelAssumptions G (posOrthant k) (R * T))

include hk in
private theorem idealEnergy_spec (R T : ℝ) (μ₀ : Amounts k) :
    GibbsDuhem.ExtensiveOn (idealEnergy R T μ₀) (posOrthant k) ∧
    ∀ x ∈ posOrthant k, HasFDerivAt (idealEnergy R T μ₀)
      (potentialDifferential (idealChemicalPotential R T μ₀ x)) x := by
  obtain ⟨F, he, hd, hg, hp⟩ := exists_extensive_idealGibbs hk R T μ₀
  have heq (x : Amounts k) (hx : x ∈ posOrthant k) : idealEnergy R T μ₀ x = F x := by
    unfold idealEnergy
    rw [← gibbsMixing_of_extensive_chemicalPotentials he hd hx (hp x hx), add_sub_cancel]
  refine ⟨⟨he.isOpen, he.smul_mem, ?_⟩, ?_⟩
  · intro x hx a ha
    rw [heq _ (he.smul_mem x hx a ha), heq x hx, he.map_smul x hx a ha]
  · intro x hx
    exact (hg x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (he.isOpen.mem_nhds hx) heq)

include hk M in
/-- Positive rescaling of every amount rescales the chemical energy by the same factor. -/
theorem reducedEnergy_extensive :
    GibbsDuhem.ExtensiveOn (reducedEnergy R T μ₀ G) (posOrthant k) := by
  have he := (idealEnergy_spec hk R T μ₀).1
  refine ⟨he.isOpen, he.smul_mem, ?_⟩
  intro x hx a ha
  simp only [reducedEnergy, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    he.map_smul x hx a ha, M.homogeneous x hx a ha]
  ring

include hk M in
/-- The gradient of the explicit chemical energy on the full interior. -/
theorem reducedEnergy_hasFDerivAt {x : Amounts k} (hx : x ∈ posOrthant k) :
    HasFDerivAt (reducedEnergy R T μ₀ G)
      (potentialDifferential (reducedPotential R T μ₀ G x)) x := by
  have hi := (idealEnergy_spec hk R T μ₀).2 x hx
  have hg := (M.differentiable x hx).differentiableAt (M.open_domain.mem_nhds hx)
  apply ((hi.add hg.hasFDerivAt).const_smul (R * T)⁻¹).congr_fderiv
  ext v
  have hv : fderiv ℝ G x v = ∑ i, partialExcess G x i * v i := by
    have hv' : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv']
    simp [partialExcess, mul_comm]
  simp only [smul_apply, add_apply, smul_eq_mul,
    potentialDifferential_apply, hv, reducedPotential, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {Y J : Type*} [Fintype Y] [Fintype J] {N : OpenStoichiometry (Fin k) Y J}
  {K : PositiveKinetics (Fin k) J} (L : LocalDetailedBalance N K)
  (hdom : K.domain ⊆ posOrthant k)
  (hμ : ∀ x ∈ K.domain, ∀ i, L.muX x i =
    (idealChemicalPotential R T μ₀ x i + partialExcess G x i) / (R * T))

/-- Equip the given kinetic balance with the explicit extensive chemical energy. -/
def nonidealPotential : FreeEnergyPotential L where
  energy := reducedEnergy R T μ₀ G
  gradient x hx := by
    have heq : L.muX x = reducedPotential R T μ₀ G x := funext (hμ x hx)
    rw [heq]
    exact (reducedEnergy_hasFDerivAt hk M (hdom hx)).hasFDerivWithinAt

/-- The construction fixes the energy itself, including its additive constant. -/
theorem nonidealPotential_energy :
    (nonidealPotential hk M L hdom hμ).energy =
      (R * T)⁻¹ • (idealEnergy R T μ₀ + G) := rfl

variable {s : Set ℝ} {u : ℝ → Amounts k} {t : ℝ}

include hk M hdom hμ in
/-- Along a solution the reservoir power supplies chemical storage and dissipation. -/
theorem freeEnergy_balance (ht : t ∈ s) (hu : MapsTo u s K.domain)
    (hode : HasDerivWithinAt u (N.vectorField K (u t)) s t) :
    HasDerivWithinAt (reducedEnergy R T μ₀ G ∘ u)
      (externalPower L (u t) - K.entropyProduction (u t)) s t :=
  free_energy_balance L (nonidealPotential hk M L hdom hμ) ht hu hode

/-- Electrical work supplied to the chemical subsystem in units of RT per unit time.
Increasing the stored electrical energy at fixed potential consumes chemical power. -/
def electricalPower (R T : ℝ) (z : Amounts k) (F φ : ℝ) (v : Amounts k) : ℝ :=
  -(∑ i, z i * F * φ * v i) / (R * T)

include hk M hdom in
/-- With electrochemical log rate ratios, the chemical part of the energy gains both
reservoir and electrical work and loses the nonnegative entropy production. -/
theorem electrochemical_balance (z : Amounts k) (F φ : ℝ)
    (hel : ∀ x ∈ K.domain, ∀ i, L.muX x i =
      (idealChemicalPotential R T μ₀ x i + partialExcess G x i + z i * F * φ) / (R * T))
    (ht : t ∈ s) (hu : MapsTo u s K.domain)
    (hode : HasDerivWithinAt u (N.vectorField K (u t)) s t) :
    HasDerivWithinAt (reducedEnergy R T μ₀ G ∘ u)
      (externalPower L (u t) + electricalPower R T z F φ (N.vectorField K (u t)) -
        K.entropyProduction (u t)) s t := by
  have hx := hu ht
  have hd := reducedEnergy_hasFDerivAt (μ₀ := μ₀) hk M (hdom hx)
  have hsplit (v : Amounts k) :
      potentialDifferential (L.muX (u t)) v =
        potentialDifferential (reducedPotential R T μ₀ G (u t)) v -
          electricalPower R T z F φ v := by
    simp only [potentialDifferential_apply, hel _ hx, reducedPotential, electricalPower,
      neg_div, sub_neg_eq_add, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  convert (hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hode hu) using 1
  rw [entropyProduction_balance L hx, hsplit]
  ring

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Reduced electrical power for molar flow rates, expressed as amount per time. -/
def reducedElectricalPower (θ : ThermalState) (f : FaradayConstant) (z : Amounts k)
    (φ : Quantity ElectricPotential) (v : Fin k → Quantity (base .amount - base .time)) :
    Quantity (base .amount - base .time) :=
  let rt := (⟨θ.R⟩ : Quantity MolarEntropy) * (⟨θ.T⟩ : Quantity (base .temperature))
  let work := (⟨f.F⟩ : Quantity MolarCharge) * φ
  Quantity.cast (by dim_eq) (-(∑ i, z i • work * v i) / rt)

/-- The sign is positive for electrical work delivered to the chemical subsystem. -/
@[chemlib_simp] theorem reducedElectricalPower_value (θ : ThermalState) (f : FaradayConstant)
    (z : Amounts k) (φ : Quantity ElectricPotential)
    (v : Fin k → Quantity (base .amount - base .time)) :
    (reducedElectricalPower θ f z φ v).value =
      electricalPower θ.R θ.T z f.F φ.value (fun i => (v i).value) := by
  have hsum {d : Dimension} (x : Fin k → Quantity d) :
      (∑ i, x i).value = ∑ i, (x i).value :=
    map_sum (Quantity.valueAddEquiv d) x Finset.univ
  simp only [reducedElectricalPower, Quantity.cast_value, Quantity.div_value, Quantity.neg_value,
    hsum, Quantity.mul_value, Quantity.smul_value, electricalPower, mul_assoc]

/-- A changing potential adds the charge times its time derivative to the storage rate. -/
theorem electricalStorage_hasDerivAt (θ : ThermalState) (f : FaradayConstant) (z : Amounts k)
    {φ : ℝ → ℝ} {dφ : ℝ} {v : Amounts k} (hu : HasDerivAt u v t) (hφ : HasDerivAt φ dφ t) :
    HasDerivAt (fun r => (∑ i, z i * f.F * φ r * u r i) / (θ.R * θ.T))
      (-electricalPower θ.R θ.T z f.F (φ t) v +
        (∑ i, z i * f.F * dφ * u t i) / (θ.R * θ.T)) t := by
  rw [electricalPower, neg_div, neg_neg, ← add_div, ← Finset.sum_add_distrib]
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  rw [add_comm]
  exact (hφ.const_mul (z i * f.F)).mul ((hasDerivAt_pi.mp hu) i)

end

end Chemlib.Thermodynamics.NonidealOpenThermodynamics

noncomputable section

namespace Chemlib.Thermodynamics.NonidealOpenThermodynamics

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open ChemicalMixture DeDonderAffinity

/-- When measured activities fit the chemical potentials, the open-system equilibrium
criterion agrees with the De Donder criterion for a finite mixture. -/
theorem mixture_equilibrium {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M) (ν : S → ℝ)
    (hμ : chemPot m = activityPotential (stdChemPot m) (activity m)
      (thermalState m).R (thermalState m).T) :
    reactionGibbs m ν = 0 ↔ reactionQuotient m ν =
      ChemicalEquilibrium.equilibriumConstant (standardReactionGibbs m ν)
        (thermalState m).R (thermalState m).T := by
  rw [← reactionAffinity_eq_zero_iff]
  change affinity ν (chemPot m) = 0 ↔ _
  rw [hμ]
  exact affinity_zero_iff_quotient_of_thermalState _ _ _ _ (activity_pos m)

/-- Reservoir exchange energy in units of RT. -/
def reducedExchangeEnergy {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M) (ν : S → ℝ) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((⟨reactionGibbs m ν⟩ : Quantity MolarEnergy) /
    molarThermalEnergyQuantity (thermalState m))

/-- The sign of the reduced Gibbs energy detects a positive driving affinity. -/
theorem exchange_downhill {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M) (ν : S → ℝ) :
    (reducedExchangeEnergy m ν).value < 0 ↔ 0 < reactionAffinity m ν := by
  have hr := (thermalState m).R_pos
  have ht := (thermalState m).T_pos
  have hp : 0 < (thermalState m).R * (thermalState m).T := by chemlib_pos
  change reactionGibbs m ν / ((thermalState m).R * (thermalState m).T) < 0 ↔ _
  rw [div_lt_iff₀ hp, zero_mul, reactionAffinity_pos_iff]

/-- Reading a reservoir exchange in different energy units leaves its reduced value unchanged. -/
@[chemlib_simp] theorem reducedExchangeEnergy_reading {M S : Type*} [Fintype S]
    [ChemicalMixture M S] (m : M) (ν : S → ℝ) (u : UnitScale) :
    toUnits u (reducedExchangeEnergy m ν) =
      reactionGibbs m ν / ((thermalState m).R * (thermalState m).T) := by
  rw [reducedExchangeEnergy, toUnits_cast, toUnits_div, dimensionless_ratio_unit_invariant]
  rfl

end Chemlib.Thermodynamics.NonidealOpenThermodynamics

end

/-!
# Stable homogeneous phases over chemical samples

The sample fixes the molar Gibbs energy. Entropy and pressure work then determine
the remaining potentials. The response coefficients describe local stability only.
Agreement with an equation of state or a differentiable energy chart is explicit.
-/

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
