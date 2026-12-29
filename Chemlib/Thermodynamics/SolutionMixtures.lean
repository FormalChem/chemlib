/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.Basic

public import Chemlib.Foundations.ChemicalSystemModels
public import Chemlib.Thermodynamics.ActivityCoefficients
public import Chemlib.Thermodynamics.OpenThermodynamics

/-!
# Mixtures in solution, reservoirs and gases

Margules coefficients use reduced excess energy. Reservoir activities invert
the potential law relative to the equilibrium reference. Gas pressures are
evaluated in the same volume at the common temperature.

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

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics

/-- Assemble a binary solution from positive component amounts and activities. -/
def binarySample (t : ThermalState) (standard : Fin 2 → ℝ) (n₀ n₁ a₀ a₁ : ℝ)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ActivityMixtureState (Fin 2) :=
  ⟨solutionSample t standard (fun i => if i = 0 then n₀ else n₁)
    (fun _ => by split <;> assumption), fun i => if i = 0 then a₀ else a₁,
    fun _ => by split <;> assumption⟩

variable {S : Type*} [Fintype S]
variable {M : Type*}

/-- Relative activity has a well-defined logarithm. -/
theorem log_activity_ratio [ChemicalMixture M S] (m : M) (i j : S) :
    Real.log (activity m i / activity m j) =
      Real.log (activity m i) - Real.log (activity m j) :=
  Real.log_div (activity_pos m i).ne' (activity_pos m j).ne'

/-- A relative activity above unity identifies the more active species. -/
theorem ratio_above_one [ChemicalMixture M S] (m : M) (i j : S) :
    1 < activity m i / activity m j ↔ activity m j < activity m i :=
  one_lt_div (activity_pos m j)

/-- A potential difference splits into a standard term and an activity ratio. -/
theorem potential_difference [ChemicalMixture M S] (m : M) (i j : S)
    (h : ∀ k, chemPot m k = stdChemPot m k +
      (thermalState m).R * (thermalState m).T * Real.log (activity m k)) :
    chemPot m i - chemPot m j = stdChemPot m i - stdChemPot m j +
      (thermalState m).R * (thermalState m).T * Real.log (activity m i / activity m j) := by
  rw [h, h, log_activity_ratio]
  ring

/-- The Gibbs energy of simultaneous reactions is additive. -/
theorem coupled_energy [ChemicalMixture M S] (m : M) (ν ξ : S → ℝ) :
    reactionGibbs m (ν + ξ) = reactionGibbs m ν + reactionGibbs m ξ := by
  simp only [reactionGibbs, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Coupled reactions multiply their activity quotients. -/
theorem coupled_quotient [ChemicalMixture M S] (m : M) (ν ξ : S → ℝ) :
    reactionQuotient m (ν + ξ) = reactionQuotient m ν * reactionQuotient m ξ := by
  simp only [reactionQuotient, Pi.add_apply, Real.rpow_add (activity_pos m _),
    Finset.prod_mul_distrib]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Gibbs change for a coupled reaction at fixed potentials, for a given extent. -/
def coupledWork [ChemicalMixture M S] (m : M) (ν ξ : S → ℝ) (dn : Quantity (base .amount)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨reactionGibbs m (ν + ξ)⟩ : Quantity MolarEnergy) * dn)

/-- Converting coupled work preserves the sum of the two contributions. -/
@[chemlib_simp] theorem coupledWork_units [ChemicalMixture M S] (m : M) (ν ξ : S → ℝ)
    (dn : Quantity (base .amount)) (u : UnitScale) :
    toUnits u (coupledWork m ν ξ dn) =
      (toUnits u (⟨reactionGibbs m ν⟩ : Quantity MolarEnergy) +
        toUnits u (⟨reactionGibbs m ξ⟩ : Quantity MolarEnergy)) * toUnits u dn := by
  rw [coupledWork, coupled_energy, toUnits_cast, toUnits_mul]
  exact congrArg (· * toUnits u dn) (add_div _ _ _)

/-- Opposite stoichiometries cancel even for nonzero extent. -/
@[chemlib_simp] theorem coupledWork_reverse [ChemicalMixture M S] (m : M) (ν : S → ℝ)
    (dn : Quantity (base .amount)) : coupledWork m ν (-ν) dn = 0 := by
  unfold coupledWork
  simp only [add_neg_cancel, reactionGibbs, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  chemlib_units

end Chemlib.Bridges

end
