/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.ChemicalEquilibrium
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Chemical potentials, phase equilibrium and reaction quotients

Equality of chemical potentials fixes the activity ratio between two phases.
A pure saturated state calibrates this ratio for an ideal solution. For reactions,
integer stoichiometry and separate product and reactant counts give the same
quotient as the real exponents in `ChemicalEquilibrium`.

## ModelAssumptions

- **Premise structure**: Each theorem states its hypotheses explicitly. The molar gas
  constant `R` (J mol⁻¹ K⁻¹) and absolute temperature `T` (K) give the energy scale
  `R * T` (J mol⁻¹) for the standard chemical potentials. Activities are dimensionless.
- **Physical idealizations**: The phases share a temperature and the exchanging species
  has equal chemical potentials at equilibrium. The ideal gas has activity `p / pRef`.
  Raoult's law takes the liquid activity to be the mole fraction and uses the same
  standard potentials for the pure and mixed states.
- **Validity regime**: Recovering activities requires positive activities, `R` and `T`.
  All pressures use the same unit and are positive. Reaction products range over a
  finite species set with positive activities and signed product-minus-reactant counts.
- **Failure modes**: A zero thermal scale prevents recovery of the activity ratio.
  Zero activity can invalidate cancellation of a species common to both reaction sides.
  For a nonideal liquid, replacing activity by mole fraction can give an incorrect pressure.
- **Regime-independent results**: The reaction quotient and logarithm identities for
  positive activities require neither phase equilibrium nor an ideal mixture.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.ChemicalPotential

noncomputable section

/-- Molar chemical potential relative to the standard state of unit activity. -/
def chemicalPotential (mu0 R T a : ℝ) : ℝ := mu0 + R * T * Real.log a

/-- A species in equilibrium has the same chemical potential in both phases. -/
def PhaseEquilibrium (R T muA0 muB0 aA aB : ℝ) : Prop :=
  chemicalPotential muA0 R T aA = chemicalPotential muB0 R T aB

/-- Equilibrium activity of phase A relative to phase B for positive `R` and `T`.
At `R * T = 0`, totalized division yields one regardless of the potential gap. -/
def partitionConstant (R T muA0 muB0 : ℝ) : ℝ := Real.exp ((muB0 - muA0) / (R * T))

variable {R T muA0 muB0 aA aB : ℝ}

/-- The equilibrium ratio is positive at positive temperature and gas constant. -/
theorem partitionConstant_pos (_hR : 0 < R) (_hT : 0 < T) :
    0 < partitionConstant R T muA0 muB0 :=
  Real.exp_pos _

/-- On the physical domain the log ratio equals the reduced potential gap. -/
theorem log_partitionConstant (_hR : 0 < R) (_hT : 0 < T) :
    Real.log (partitionConstant R T muA0 muB0) = (muB0 - muA0) / (R * T) :=
  Real.log_exp _

/-- The difference of log activities is the reduced standard potential gap. -/
theorem log_activity_ratio_of_phaseEquilibrium (hR : 0 < R) (hT : 0 < T)
    (heq : PhaseEquilibrium R T muA0 muB0 aA aB) :
    Real.log aA - Real.log aB = (muB0 - muA0) / (R * T) := by
  apply (eq_div_iff (mul_pos hR hT).ne').2
  unfold PhaseEquilibrium chemicalPotential at heq
  linear_combination heq

theorem activity_ratio_of_phaseEquilibrium (hR : 0 < R) (hT : 0 < T)
    (haA : 0 < aA) (haB : 0 < aB) (heq : PhaseEquilibrium R T muA0 muB0 aA aB) :
    aA / aB = partitionConstant R T muA0 muB0 := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos haA haB))
    (Set.mem_Ioi.mpr (partitionConstant_pos hR hT))
  rw [Real.log_div haA.ne' haB.ne', log_partitionConstant hR hT]
  exact log_activity_ratio_of_phaseEquilibrium hR hT heq

variable {gas liq pRef p pSat x : ℝ}

/-- Gas partial pressure is proportional to liquid activity. -/
theorem idealGasLiquid_law (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (heq : PhaseEquilibrium R T gas liq (p / pRef) x) :
    p = pRef * partitionConstant R T gas liq * x := by
  have h := activity_ratio_of_phaseEquilibrium hR hT (div_pos hp hpRef) hx heq
  rw [div_eq_iff hx.ne', div_eq_iff hpRef.ne'] at h
  rw [h, mul_comm _ pRef, mul_assoc]

/-- The pure saturated state fixes the pressure scale even for distinct standard potentials. -/
theorem raoult_of_phaseEquilibrium (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hpSat : 0 < pSat) (hp : 0 < p) (hx : 0 < x)
    (hpure : PhaseEquilibrium R T gas liq (pSat / pRef) 1)
    (hmix : PhaseEquilibrium R T gas liq (p / pRef) x) : p = x * pSat := by
  rw [idealGasLiquid_law hR hT hpRef hp hx hmix,
    idealGasLiquid_law hR hT hpRef hpSat one_pos hpure, mul_one, mul_comm]

variable {ι : Type*} [Fintype ι]

/-- Activity product with signed integer stoichiometry. -/
def reactionQuotientInt (a : ι → ℝ) (z : ι → ℤ) : ℝ := ∏ i, a i ^ z i

/-- Product and reactant monomials with separate nonnegative counts. -/
def reactionQuotientNatRatio (a : ι → ℝ) (prod react : ι → ℕ) : ℝ :=
  (∏ i, a i ^ prod i) / (∏ i, a i ^ react i)

theorem reactionQuotientInt_eq_real (a : ι → ℝ) (z : ι → ℤ) (ha : ∀ i, 0 < a i) :
    reactionQuotientInt a z = ChemicalEquilibrium.reactionQuotient a (fun i => (z i : ℝ)) := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (Finset.prod_pos fun i _ => zpow_pos (ha i) (z i)))
    (Set.mem_Ioi.mpr (ChemicalEquilibrium.reactionQuotient_pos a _ ha))
  rw [ChemicalEquilibrium.log_reactionQuotient _ _ ha,
    Real.log_prod (fun i _ => (zpow_pos (ha i) (z i)).ne')]
  simp only [Real.log_zpow]

theorem reactionQuotientNatRatio_eq_int (a : ι → ℝ) (prod react : ι → ℕ) (ha : ∀ i, 0 < a i) :
    reactionQuotientNatRatio a prod react =
      reactionQuotientInt a (fun i => (prod i : ℤ) - react i) := by
  rw [reactionQuotientNatRatio, ← Finset.prod_div_distrib, reactionQuotientInt]
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (ha i).ne', zpow_natCast, zpow_natCast]

theorem reactionQuotientNatRatio_eq_real (a : ι → ℝ) (prod react : ι → ℕ) (ha : ∀ i, 0 < a i) :
    reactionQuotientNatRatio a prod react =
      ChemicalEquilibrium.reactionQuotient a (fun i => (prod i : ℝ) - react i) := by
  rw [reactionQuotientNatRatio_eq_int _ _ _ ha, reactionQuotientInt_eq_real _ _ ha]
  simp only [Int.cast_sub, Int.cast_natCast]

theorem log_reactionQuotientInt (a : ι → ℝ) (z : ι → ℤ) (ha : ∀ i, 0 < a i) :
    Real.log (reactionQuotientInt a z) = ∑ i, (z i : ℝ) * Real.log (a i) := by
  rw [reactionQuotientInt_eq_real _ _ ha, ChemicalEquilibrium.log_reactionQuotient _ _ ha]

theorem log_reactionQuotientNatRatio (a : ι → ℝ) (prod react : ι → ℕ) (ha : ∀ i, 0 < a i) :
    Real.log (reactionQuotientNatRatio a prod react) =
      ∑ i, ((prod i : ℝ) - react i) * Real.log (a i) := by
  rw [reactionQuotientNatRatio_eq_real _ _ _ ha, ChemicalEquilibrium.log_reactionQuotient _ _ ha]

/-- At half liquid activity the pressure drops from two reference units to one. -/
theorem phaseEquilibrium_witness :
    ∃ gas liq pSat p x : ℝ, gas ≠ liq ∧ 0 < pSat ∧ 0 < p ∧ 0 < x ∧ x < 1 ∧
      PhaseEquilibrium 1 1 gas liq (pSat / 1) 1 ∧
      PhaseEquilibrium 1 1 gas liq (p / 1) x ∧ p = x * pSat := by
  refine ⟨0, Real.log 2, 2, 1, 1 / 2, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne, ?_⟩
  norm_num [PhaseEquilibrium, chemicalPotential]
  rw [one_div, Real.log_inv, add_neg_cancel]

/-- For A → 2 B with activities 2 and 3, all three quotients give 9/2 and the
same logarithmic correction to the reaction Gibbs energy. -/
theorem reactionQuotient_equivalence_witness :
    let prod : Fin 2 → ℕ := ![0, 2]
    let react : Fin 2 → ℕ := ![1, 0]
    let z := fun i => (prod i : ℤ) - react i
    let ν := fun i => (prod i : ℝ) - react i
    ∃ a : Fin 2 → ℝ, (∀ i, 0 < a i) ∧ reactionQuotientNatRatio a prod react = 9 / 2 ∧
      reactionQuotientNatRatio a prod react = reactionQuotientInt a z ∧
      reactionQuotientNatRatio a prod react = ChemicalEquilibrium.reactionQuotient a ν ∧
      ∀ (mu0 : Fin 2 → ℝ) (R T : ℝ), ChemicalEquilibrium.reactionGibbs ν mu0 a R T =
        ChemicalEquilibrium.standardReactionGibbs ν mu0 +
          R * T * Real.log (reactionQuotientNatRatio a prod react) := by
  intro prod react z ν
  let a : Fin 2 → ℝ := ![2, 3]
  have ha : ∀ i, 0 < a i := by intro i; fin_cases i <;> norm_num [a]
  have hreal := reactionQuotientNatRatio_eq_real a prod react ha
  refine ⟨a, ha, ?_, reactionQuotientNatRatio_eq_int a prod react ha, hreal, ?_⟩
  · norm_num [reactionQuotientNatRatio, Fin.prod_univ_two, prod, react, a]
  · intro mu0 R T
    rw [hreal]
    exact ChemicalEquilibrium.reactionGibbs_eq ν mu0 a R T ha

/-- Unit activity gives the standard chemical potential. -/
@[simp, chemlib_simp]
theorem chemicalPotential_one (mu0 R T : ℝ) : chemicalPotential mu0 R T 1 = mu0 := by
  simp [chemicalPotential]

/-- Equal standard potentials give unit partition constant. -/
@[simp, chemlib_simp]
theorem partitionConstant_self (R T mu0 : ℝ) : partitionConstant R T mu0 mu0 = 1 := by
  simp [partitionConstant]

/-- Zero stoichiometry gives unit reaction quotient. -/
@[simp, chemlib_simp]
theorem reactionQuotientInt_zero (a : ι → ℝ) : reactionQuotientInt a 0 = 1 := by
  simp [reactionQuotientInt]

/-- Identical products and reactants cancel for positive activities. -/
@[simp, chemlib_simp]
theorem reactionQuotientNatRatio_same (a : ι → ℝ) (ν : ι → ℕ) (ha : ∀ i, 0 < a i) :
    reactionQuotientNatRatio a ν ν = 1 := by
  unfold reactionQuotientNatRatio
  exact div_self (Finset.prod_pos fun i _ => pow_pos (ha i) (ν i)).ne'

/-- Chemical potential increases with positive activity. -/
@[gcongr]
theorem chemicalPotential_mono_activity {mu0 : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (ha : 0 < aA) (hab : aA ≤ aB) :
    chemicalPotential mu0 R T aA ≤ chemicalPotential mu0 R T aB :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) (mul_nonneg hR hT))

/-- Raising the standard potential of phase B increases the partition constant. -/
@[gcongr]
theorem partitionConstant_mono_muB0 {b : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hb : muB0 ≤ b) :
    partitionConstant R T muA0 muB0 ≤ partitionConstant R T muA0 b :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub hb le_rfl) (mul_nonneg hR hT))

/-- Raising the standard potential of phase A decreases the partition constant. -/
@[gcongr]
theorem partitionConstant_anti_muA0 {a : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (ha : muA0 ≤ a) :
    partitionConstant R T a muB0 ≤ partitionConstant R T muA0 muB0 :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub le_rfl ha) (mul_nonneg hR hT))

end

open Chemlib.Foundations.Premises Chemlib.Thermodynamics.EquationOfStateClass

/-- Ideal gas with activity given by the pressure ratio to a reference state. -/
structure IdealGasPotentialEOS extends GasConstant

/-- Unit scales give an admissible carrier. -/
theorem IdealGasPotentialEOS.nonempty : Nonempty IdealGasPotentialEOS :=
  ⟨⟨⟨1, one_pos⟩⟩⟩

noncomputable instance : EquationOfState IdealGasPotentialEOS where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / V

/-- The ideal pressure law has unit compressibility factor. -/
theorem IdealGasPotentialEOS.factor (m : IdealGasPotentialEOS) {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) : compressibilityFactor m T V = 1 :=
  (compressibilityFactor_eq_one_iff m hT hV).mpr (div_mul_cancel₀ _ hV.ne')

/-- Pressure work sets the logarithmic activity scale of the ideal chemical potential. -/
theorem IdealGasPotentialEOS.potential (t : ThermalState) (μ₀ a : ℝ) {V : ℝ}
    (hv : 0 < V) :
    chemicalPotential μ₀ t.R t.T a =
      μ₀ + EquationOfState.pressure (IdealGasPotentialEOS.mk t.toGasConstant) t.T V * V *
        Real.log a := by
  let m : IdealGasPotentialEOS := ⟨t.toGasConstant⟩
  have hw := (compressibilityFactor_eq_one_iff m t.T_pos hv).mp (m.factor t.T_pos hv)
  exact congrArg (fun x => μ₀ + x * Real.log a) hw.symm

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Chemical potential shift for a specified logarithmic activity. -/
noncomputable def activityShift
    (rt : Quantity MolarEnergy) (logA : Quantity Dimensionless) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (rt * logA)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem activityShift_value
    (rt : Quantity MolarEnergy) (logA : Quantity Dimensionless) :
    (activityShift rt logA).value = rt.value * logA.value := by
  unfold activityShift
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_activityShift (u : UnitScale)
    (rt : Quantity MolarEnergy) (logA : Quantity Dimensionless) :
    toUnits u (activityShift rt logA) = toUnits u rt * toUnits u logA := by
  unfold activityShift
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem activityShift_recover
    (rt : Quantity MolarEnergy) (logA : Quantity Dimensionless)
    (h : 0 < logA.value) :
    (activityShift rt logA).value / logA.value = rt.value := by
  rw [activityShift_value]
  have hn : logA.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- An activity correction at the mixture temperature recovers the potential shift. -/
theorem shift_eq {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M) (i : S) :
    let s := ChemicalMixture.thermalState m
    let a := ChemicalMixture.activity m i
    let μ := ChemicalMixture.stdChemPot m i
    (activityShift (molarThermalEnergyQuantity s) ⟨Real.log a⟩).value =
      chemicalPotential μ s.R s.T a - μ := by
  intros s a μ
  exact (add_sub_cancel_left μ (s.R * s.T * Real.log a)).symm
end ThermoUnits

end Chemlib.Thermodynamics.ChemicalPotential
