/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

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
