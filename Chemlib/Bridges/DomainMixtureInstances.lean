/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Thermodynamics.SolutionMixtureInstances
public import Chemlib.Electrochemistry.NernstQuantityBridge
public import Chemlib.Electrochemistry.DebyeHuckelActivity
public import Chemlib.ChemicalEngineering.HenryLaw
public import Chemlib.ChemicalEngineering.BubbleDewPoint
public import Chemlib.AnalyticalChemistry.AcidBase
public import Chemlib.PolymerAndSoftMatter.FloryHuggins
public import Chemlib.PolymerAndSoftMatter.OsmoticVirial

/-!
# Activities across electrochemistry, separations, buffers and polymer solutions

Binary indices follow the order oxidant/reductant, acid/base or solvent/solute.
Concentrations and molalities in activity expressions are relative to unit standards.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.Electrochemistry Chemlib.ChemicalEngineering Chemlib.AnalyticalChemistry
open Chemlib.PolymerAndSoftMatter

variable {S : Type*} [Fintype S]

/-- Assemble a binary solution from positive component amounts and activities. -/
def binarySample (t : ThermalState) (standard : Fin 2 → ℝ) (n₀ n₁ a₀ a₁ : ℝ)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ActivityMixtureState (Fin 2) :=
  ⟨solutionSample t standard (fun i => if i = 0 then n₀ else n₁)
    (fun _ => by split <;> assumption), fun i => if i = 0 then a₀ else a₁,
    fun _ => by split <;> assumption⟩

/-- A redox pair with the quotient measured by a Nernst cell. -/
structure RedoxNernstMixture extends ActivityMixtureState (Fin 2) where
  amount_pos : ∀ i, 0 < amount i
  /-- Quantity-valued cell state. -/
  cell : NernstQuantityBridge.NernstState
  temperature_eq : thermal.T = cell.T.value
  gas_eq : thermal.R = cell.R.value
  quotient_eq : cell.Q.value = a 1 / a 0

/-- Oxidized and reduced species retain their measured activities. -/
instance : ChemicalMixture RedoxNernstMixture (Fin 2) :=
  ChemicalMixture.comap RedoxNernstMixture.toActivityMixtureState

/-- Reduction consumes one oxidant and produces one reductant. -/
theorem RedoxNernstMixture.quotient (m : RedoxNernstMixture) :
    reactionQuotient m ![-1, 1] = m.cell.Q.value := by
  rw [m.quotient_eq, reactionQuotient, Fin.prod_univ_two]
  change m.a 0 ^ (-1 : ℝ) * m.a 1 ^ (1 : ℝ) = _
  rw [Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, mul_comm]

/-- Molal electrolyte on a one-kilogram solvent basis. -/
structure DebyeHuckelElectrolyteMixture (S : Type*) [Fintype S] extends IdealMixtureState S where
  /-- Ionic valences. -/
  z : S → ℝ
  /-- Dielectric permittivity. -/
  ε : ℝ
  /-- Thermal energy per particle. -/
  kT : ℝ
  /-- Elementary charge magnitude. -/
  e : ℝ
  permittivity_pos : 0 < ε
  energy_pos : 0 < kT
  charge_pos : 0 < e
  strength_pos : 0 < DebyeHuckelActivity.ionicStrength z amount
  coefficient_pos : 0 < DebyeHuckelActivity.limitingCoefficient ε kT e

namespace DebyeHuckelElectrolyteMixture

open DebyeHuckelActivity

/-- Molality times the limiting-law activity coefficient. -/
instance : ChemicalMixture (DebyeHuckelElectrolyteMixture S) S :=
  ChemicalMixture.comap fun m =>
    (⟨m.toMixtureSample, fun i => m.amount i *
      Real.exp (-limitingCoefficient m.ε m.kT m.e * m.z i ^ 2 *
        Real.sqrt (ionicStrength m.z m.amount)),
      fun i => mul_pos (m.pos i) (Real.exp_pos _)⟩ : ActivityMixtureState S)

/-- The exponential correction equals the screened charging model. -/
theorem single_ion (m : DebyeHuckelElectrolyteMixture S) (i : S) :
    activity m i = m.amount i * singleIonActivity m.ε m.kT
      (screeningScale m.ε m.kT m.e * Real.sqrt (ionicStrength m.z m.amount)) (m.e * m.z i) := by
  rw [← Real.exp_log (show 0 < singleIonActivity m.ε m.kT
    (screeningScale m.ε m.kT m.e * Real.sqrt (ionicStrength m.z m.amount)) (m.e * m.z i)
    from Real.exp_pos _), log_singleIonActivity _ _ _ _ _ m.strength_pos.le]
  rfl

end DebyeHuckelElectrolyteMixture

/-- Ideal dilute liquid in equilibrium with a Henry-law gas. -/
structure HenryDiluteSolutionMixture extends HenryLaw.ModelAssumptions where
  dilute : x < 1
  /-- Total liquid moles. -/
  n : ℝ
  n_pos : 0 < n
  /-- Solvent standard potential. -/
  solvent : ℝ

/-- Both activities are mole fractions on their respective standard states. -/
instance : ChemicalMixture HenryDiluteSolutionMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    binarySample m.toThermalState ![m.solvent, m.liq] (m.n * (1 - m.x)) (m.n * m.x)
      (1 - m.x) m.x (mul_pos m.n_pos (sub_pos.mpr m.dilute)) (mul_pos m.n_pos m.x_pos)
      (sub_pos.mpr m.dilute) m.x_pos

/-- Gas pressure equals the Henry constant times the liquid solute activity. -/
theorem HenryDiluteSolutionMixture.henry (m : HenryDiluteSolutionMixture) :
    m.p = HenryLaw.henryConstant m.R m.T m.pRef m.gas m.liq * activity m 1 :=
  HenryLaw.modelAssumptions_bridge m.toModelAssumptions

/-- An ideal liquid whose composition matches a measured vapor equilibrium. -/
structure RaoultVLEMixture (S : Type*) [Fintype S] extends IdealMixtureState S where
  /-- Component saturation pressures and equilibrium compositions. -/
  vle : BubbleDewPoint.ModelAssumptions S
  composition : ∀ i, vle.x i = amount i / ∑ j, amount j

/-- Ideal liquid activities. -/
instance : ChemicalMixture (RaoultVLEMixture S) S :=
  ChemicalMixture.comap RaoultVLEMixture.toIdealMixtureState

/-- The same partial pressure satisfies Raoult and Dalton laws. -/
theorem RaoultVLEMixture.raoult (m : RaoultVLEMixture S) (i : S) :
    activity m i * m.vle.sat i = m.vle.y i * m.vle.P := by
  rw [← m.vle.dalton, m.vle.raoult, m.composition]
  rfl

/-- Conjugate acid and base in a common volume at mass-action equilibrium. -/
structure AcidBaseBufferMixture where
  /-- Common thermal data. -/
  thermal : ThermalState
  /-- Reference potentials. -/
  standard : Fin 2 → ℝ
  /-- Analytical concentrations. -/
  c : Fin 2 → ℝ
  pos : ∀ i, 0 < c i
  /-- Sample volume. -/
  V : ℝ
  V_pos : 0 < V
  /-- Acid dissociation constant. -/
  Ka : ℝ
  Ka_pos : 0 < Ka
  /-- Hydrogen ion concentration. -/
  h : ℝ
  h_pos : 0 < h
  equilibrium : h * c 1 = Ka * c 0

/-- Ideal concentration activities. -/
instance : ChemicalMixture AcidBaseBufferMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    (⟨solutionSample m.thermal m.standard (fun i => m.c i * m.V)
      (fun i => mul_pos (m.pos i) m.V_pos), m.c, m.pos⟩ : ActivityMixtureState (Fin 2))

/-- Henderson–Hasselbalch in terms of class activities. -/
theorem AcidBaseBufferMixture.buffer (m : AcidBaseBufferMixture) :
    AcidBase.pH m.h = AcidBase.pKa m.Ka + Real.logb 10 (activity m 1 / activity m 0) :=
  AcidBase.hendersonHasselbalch_of_species_equilibrium m.Ka_pos m.h_pos
    (m.pos 0) (m.pos 1) m.equilibrium

/-- A lattice sample normalized to one mole of sites. -/
structure FloryHugginsPolymerMixture where
  /-- Temperature and gas constant. -/
  thermal : ThermalState
  /-- Pure component references. -/
  standard : Fin 2 → ℝ
  /-- Sites per chain. -/
  N : ℝ
  chain : 1 ≤ N
  /-- Interaction parameter. -/
  χ : ℝ
  /-- Fraction of sites occupied by polymer. -/
  φ : ℝ
  interior : φ ∈ Set.Ioo (0 : ℝ) 1

namespace FloryHugginsPolymerMixture

open FloryHuggins

/-- Partial molar mixing energies from the two lattice directions. -/
instance : ChemicalMixture FloryHugginsPolymerMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    let g := mixingFreeEnergy m.N m.χ m.φ
    let d := mixingFreeEnergyDeriv1 m.N m.χ m.φ
    binarySample m.thermal m.standard (1 - m.φ) (m.φ / m.N)
      (Real.exp (g - m.φ * d)) (Real.exp (m.N * (g + (1 - m.φ) * d)))
      (sub_pos.mpr m.interior.2) (div_pos m.interior.1 (one_pos.trans_le m.chain))
      (Real.exp_pos _) (Real.exp_pos _)

/-- The activity sum per lattice site reconstructs the Flory–Huggins free energy. -/
theorem mixing (m : FloryHugginsPolymerMixture) :
    moles m 0 * Real.log (activity m 0) + moles m 1 * Real.log (activity m 1) =
      mixingFreeEnergy m.N m.χ m.φ := by
  let g := mixingFreeEnergy m.N m.χ m.φ
  let d := mixingFreeEnergyDeriv1 m.N m.χ m.φ
  change (1 - m.φ) * Real.log (Real.exp (g - m.φ * d)) +
    m.φ / m.N * Real.log (Real.exp (m.N * (g + (1 - m.φ) * d))) = g
  rw [Real.log_exp, Real.log_exp, ← mul_assoc, div_mul_cancel₀ _ (one_pos.trans_le m.chain).ne']
  ring

end FloryHugginsPolymerMixture

/-- Dilute polymer sample on a unit-volume basis. -/
structure OsmoticDiluteMixture extends OsmoticVirial.ModelAssumptions where
  /-- Pure solvent and dilute solute standard potentials. -/
  standard : Fin 2 → ℝ
  /-- Polymer mass concentration. -/
  c : ℝ
  c_pos : 0 < c
  dilute : vBar * c < 1

namespace OsmoticDiluteMixture

open OsmoticVirial

/-- Solvent mixing activity and ideal dilute chain activity. -/
instance : ChemicalMixture OsmoticDiluteMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    binarySample m.toThermalState m.standard ((1 - m.vBar * m.c) / m.V1) (m.c / m.Mn)
      (Real.exp (solventPotential (chainSites m.toModelAssumptions) m.χ (m.vBar * m.c)))
      (m.c / m.Mn) (div_pos (sub_pos.mpr m.dilute) m.V1_pos) (div_pos m.c_pos m.Mn_pos)
      (Real.exp_pos _) (div_pos m.c_pos m.Mn_pos)

/-- Solvent activity balances the osmotic pressure work. -/
theorem balance (m : OsmoticDiluteMixture) :
    m.V1 * osmoticPressure m.toModelAssumptions m.c +
      m.R * m.T * Real.log (activity m 0) = 0 := by
  change _ + m.R * m.T * Real.log (Real.exp
    (solventPotential (chainSites m.toModelAssumptions) m.χ (m.vBar * m.c))) = 0
  rw [Real.log_exp]
  exact (osmoticPressure_eq_iff_equilibrium m.toModelAssumptions m.c _).mp rfl

end OsmoticDiluteMixture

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
