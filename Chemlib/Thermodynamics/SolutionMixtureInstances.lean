/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ChemicalSystemInstances
public import Chemlib.Thermodynamics.ActivityCoefficients
public import Chemlib.Thermodynamics.OpenThermodynamics

/-!
# Mixtures in solution, reservoirs and gases

Margules coefficients use reduced excess energy. Reservoir activities invert
the potential law relative to the equilibrium reference. Gas pressures are
evaluated in the same volume at the common temperature.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Thermodynamics

open Chemlib.Foundations Premises ChemicalMixture

variable {S : Type*} [Fintype S]

/-- Build a sample from positive amounts on a nonempty species set. -/
def solutionSample [Nonempty S] (t : ThermalState) (standard n : S → ℝ)
    (hn : ∀ i, 0 < n i) : MixtureSample S :=
  ⟨n, fun i => (hn i).le, Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty, standard, t⟩

/-- Binary solution with dimensionless symmetric interaction energy. -/
structure MargulesBinaryMixture extends IdealMixtureState (Fin 2) where
  /-- Reduced Margules parameter. -/
  A : ℝ

namespace MargulesBinaryMixture

/-- First component mole fraction. -/
def x (m : MargulesBinaryMixture) := m.amount 0 / ∑ i, m.amount i

/-- Coefficients obtained from partial derivatives of the extensive excess energy. -/
def gamma (m : MargulesBinaryMixture) (i : Fin 2) :=
  if i = 0 then ActivityCoefficients.margulesGammaOne m.A m.x
  else ActivityCoefficients.margulesGammaTwo m.A m.x

/-- Activities are the corrected mole fractions. -/
instance : ChemicalMixture MargulesBinaryMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    (⟨m.toMixtureSample, fun i => m.gamma i * (m.amount i / ∑ j, m.amount j),
      fun i => mul_pos (by unfold gamma; split <;> exact Real.exp_pos _)
        (div_pos (m.pos i) m.total_pos)⟩ : ActivityMixtureState (Fin 2))

/-- Activity factorization at either composition. -/
theorem activity_eq (m : MargulesBinaryMixture) (i : Fin 2) :
    activity m i = m.gamma i * moleFraction m i := rfl

/-- Weighted log coefficients recover exactly the reduced excess energy per mole. -/
theorem excess_eq (m : MargulesBinaryMixture) :
    m.x * Real.log (m.gamma 0) + (1 - m.x) * Real.log (m.gamma 1) =
      ActivityCoefficients.margulesEnergy m.A m.x (1 - m.x) := by
  obtain ⟨he, h₁, h₂⟩ := ActivityCoefficients.margules_logCoefficients m.A m.x
  simp only [gamma, ite_true, one_ne_zero, ite_false, h₁, h₂, he]
  ring

end MargulesBinaryMixture

variable {Y J : Type*} [Fintype Y] [Fintype J]
  {N : OpenStoichiometry S Y J} {K : PositiveKinetics S J}

/-- Open sample in the domain of a local detailed balance model. -/
structure OpenReservoirMixture (L : LocalDetailedBalance N K) where
  /-- Equilibrium reference potentials. -/
  reservoir : EquilibriumReservoirs L
  /-- Common thermal scale. -/
  thermal : ThermalState
  /-- Species concentrations. -/
  c : S → ℝ
  pos : ∀ i, 0 < c i
  physical : c ∈ K.domain
  /-- System volume. -/
  V : ℝ
  V_pos : 0 < V

variable {L : LocalDetailedBalance N K}

/-- The reference potentials set the activity scale in an open system. -/
instance [Nonempty S] : ChemicalMixture (OpenReservoirMixture L) S :=
  ChemicalMixture.comap fun m =>
    (⟨solutionSample m.thermal m.reservoir.referencePotential (fun i => m.c i * m.V)
        (fun i => mul_pos (m.pos i) m.V_pos),
      fun i => Real.exp ((L.muX m.c i - m.reservoir.referencePotential i) /
        (m.thermal.R * m.thermal.T)), fun _ => Real.exp_pos _⟩ : ActivityMixtureState S)

/-- Reconstruct the internal potential from reservoir-relative activities. -/
theorem OpenReservoirMixture.chemPot_eq [Nonempty S] (m : OpenReservoirMixture L) (i : S) :
    chemPot m i = L.muX m.c i := by
  change m.reservoir.referencePotential i + m.thermal.R * m.thermal.T *
    Real.log (Real.exp ((L.muX m.c i - m.reservoir.referencePotential i) /
      (m.thermal.R * m.thermal.T))) = _
  rw [Real.log_exp, mul_div_cancel₀ _ (mul_pos m.thermal.R_pos m.thermal.T_pos).ne',
    add_sub_cancel]

/-- Positive fugacities relative to species-specific standard states. -/
structure FugacityActivityMixture (S : Type*) [Fintype S] extends IdealMixtureState S where
  /-- Fugacity. -/
  f : S → ℝ
  /-- Reference fugacity. -/
  ref : S → ℝ
  f_pos : ∀ i, 0 < f i
  ref_pos : ∀ i, 0 < ref i

/-- Fugacity ratios enter the logarithmic potential law. -/
instance : ChemicalMixture (FugacityActivityMixture S) S :=
  ChemicalMixture.comap fun m =>
    (⟨m.toMixtureSample, fun i => m.f i / m.ref i,
      fun i => div_pos (m.f_pos i) (m.ref_pos i)⟩ : ActivityMixtureState S)

/-- Fugacity activity separates into coefficient and composition. -/
theorem FugacityActivityMixture.factorization (m : FugacityActivityMixture S) (i : S) :
    activity m i =
      ActivityCoefficients.activityCoefficient (m.f i) (m.ref i) (moleFraction m i) *
        moleFraction m i :=
  ActivityCoefficients.activity_factorization (div_pos (m.pos i) m.total_pos)

/-- Ideal gas mixture at a common volume and standard pressure. -/
structure IdealGasMixState (S : Type*) [Fintype S] extends IdealMixtureState S where
  /-- Total volume. -/
  V : ℝ
  V_pos : 0 < V
  /-- Standard pressure. -/
  ref : PositivePressure

namespace IdealGasMixState

/-- Ideal pressure of the isolated component at the mixture volume. -/
def partialP (m : IdealGasMixState S) (i : S) :=
  m.amount i * m.thermal.R * m.thermal.T / m.V

/-- Partial pressures are strictly positive. -/
theorem partial_pos (m : IdealGasMixState S) (i : S) : 0 < m.partialP i :=
  div_pos (mul_pos (mul_pos (m.pos i) m.thermal.R_pos) m.thermal.T_pos) m.V_pos

/-- Activities relative to the common standard pressure. -/
instance : ChemicalMixture (IdealGasMixState S) S :=
  ChemicalMixture.comap fun m =>
    (⟨m.toMixtureSample, fun i => m.partialP i / m.ref.P,
      fun i => div_pos (m.partial_pos i) m.ref.P_pos⟩ : ActivityMixtureState S)

/-- Pressure activity in the ideal gas mixture. -/
theorem activity_eq (m : IdealGasMixState S) (i : S) :
    activity m i = m.partialP i / m.ref.P := rfl

/-- Dalton additivity follows from extensivity of the ideal gas equation. -/
theorem dalton (m : IdealGasMixState S) :
    ∑ i, m.partialP i = totalMoles m * m.thermal.R * m.thermal.T / m.V := by
  unfold partialP
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

end IdealGasMixState

variable {M : Type*}

/-- Positive species amounts give positive mole fractions. -/
theorem fraction_pos [ChemicalMixture M S] (m : M) (i : S) (h : 0 < moles m i) :
    0 < moleFraction m i := div_pos h (totalMoles_pos m)

/-- Solving the activity law recovers the activity from the potential shift. -/
theorem activity_from_shift [ChemicalMixture M S] (m : M) (i : S)
    (h : chemPot m i = stdChemPot m i +
      (thermalState m).R * (thermalState m).T * Real.log (activity m i)) :
    Real.exp ((chemPot m i - stdChemPot m i) / ((thermalState m).R * (thermalState m).T)) =
      activity m i := by
  rw [h, add_sub_cancel_left, mul_div_cancel_left₀ _
    (mul_pos (thermalState m).R_pos (thermalState m).T_pos).ne', Real.exp_log (activity_pos m i)]

/-- A unit reaction quotient removes the activity correction. -/
theorem standard_at_unit_quotient [ChemicalMixture M S] (m : M) (ν : S → ℝ)
    (h : ∀ i, chemPot m i = stdChemPot m i +
      (thermalState m).R * (thermalState m).T * Real.log (activity m i))
    (hq : reactionQuotient m ν = 1) : reactionGibbs m ν = standardReactionGibbs m ν := by
  rw [reactionGibbs_eq_standard_add_log m ν h, hq, Real.log_one, mul_zero, add_zero]

/-- Reversal negates the reaction Gibbs energy. -/
theorem reverse_reaction_energy [ChemicalMixture M S] (m : M) (ν : S → ℝ) :
    reactionGibbs m (-ν) = -reactionGibbs m ν := by
  simp only [reactionGibbs, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

end Chemlib.Thermodynamics

noncomputable section

namespace Chemlib.Thermodynamics.IdealGasMixState

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open ChemicalMixture

variable {S : Type*} [Fintype S]

/-- Molar work inferred from the sum of the partial pressures. -/
def daltonWork (m : IdealGasMixState S) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((⟨∑ i, m.partialP i⟩ : Quantity Pressure) *
    (⟨m.V / totalMoles m⟩ : Quantity MolarVolume))

/-- Each mole supplies RT of pressure work, independently of composition. -/
@[chemlib_simp] theorem daltonWork_eq (m : IdealGasMixState S) :
    m.daltonWork = (⟨m.thermal.R * m.thermal.T⟩ : Quantity MolarEnergy) := by
  have hv := m.V_pos.ne'
  have hn : totalMoles m ≠ 0 := (totalMoles_pos m).ne'
  unfold daltonWork
  rw [dalton]
  change (⟨totalMoles m * m.thermal.R * m.thermal.T / m.V * (m.V / totalMoles m)⟩ :
    Quantity MolarEnergy) = ⟨m.thermal.R * m.thermal.T⟩
  chemlib_units

/-- Dalton work in units of the thermal energy is one. -/
@[chemlib_simp] theorem reduced_daltonWork (u : UnitScale) (m : IdealGasMixState S) :
    toUnits u m.daltonWork / toUnits u (molarThermalEnergyQuantity m.thermal) = 1 := by
  rw [dimensionless_ratio_unit_invariant, daltonWork_eq]
  exact div_self (mul_pos m.thermal.R_pos m.thermal.T_pos).ne'

end Chemlib.Thermodynamics.IdealGasMixState

end
