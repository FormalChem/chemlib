/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets

/-!
# Finite chemical mixtures

## Physical scope

The total amount is positive. Absent species contribute zero to ideal mixing entropy.
The activity law and the fixed-temperature, fixed-pressure differential are explicit
hypotheses, so neither is inferred from positivity.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Foundations

open Premises Chemlib.Foundations.Units UnitSystems

/-- A finite mixture with chemical potentials in a common reference convention. -/
class ChemicalMixture (M : Type*) (S : outParam Type*) [Fintype S] where
  /-- Species amounts in moles. -/
  moles : M → S → ℝ
  /-- No species has a negative amount. -/
  moles_nonneg : ∀ m i, 0 ≤ moles m i
  /-- The mixture contains matter. -/
  totalMoles_pos : ∀ m, 0 < ∑ i, moles m i
  /-- Partial molar Gibbs energies. -/
  chemPot : M → S → ℝ
  /-- Standard chemical potentials. -/
  stdChemPot : M → S → ℝ
  /-- Dimensionless activities. -/
  activity : M → S → ℝ
  /-- Each activity admits a logarithm. -/
  activity_pos : ∀ m i, 0 < activity m i
  /-- Absolute temperature and gas constant. -/
  thermalState : M → ThermalState

namespace ChemicalMixture

variable {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M)

/-- Total molar amount. -/
def totalMoles := ∑ i, moles m i

/-- Fraction of the total amount supplied by one species. -/
def moleFraction (i : S) := moles m i / totalMoles m

/-- Mole fractions are nonnegative. -/
theorem moleFraction_nonneg (i : S) : 0 ≤ moleFraction m i :=
  div_nonneg (moles_nonneg m i) (totalMoles_pos m).le

/-- The composition is normalized. -/
theorem sum_moleFraction_eq_one : ∑ i, moleFraction m i = 1 := by
  unfold moleFraction
  rw [← Finset.sum_div]
  exact div_self (totalMoles_pos m).ne'

/-- Each species supplies at most the whole amount. -/
theorem moleFraction_le_one (i : S) : moleFraction m i ≤ 1 := by
  rw [← sum_moleFraction_eq_one m]
  exact Finset.single_le_sum (fun j _ => moleFraction_nonneg m j) (Finset.mem_univ i)

/-- Extensive Gibbs energy from Euler's relation. -/
def totalGibbs := ∑ i, moles m i * chemPot m i

/-- Gibbs energy per mole of mixture. -/
def molarGibbs := totalGibbs m / totalMoles m

/-- Recover the extensive energy from its molar value. -/
theorem totalMoles_mul_molarGibbs : totalMoles m * molarGibbs m = totalGibbs m :=
  mul_div_cancel₀ _ (totalMoles_pos m).ne'

/-- Molar Gibbs energy is the composition average of chemical potentials. -/
theorem molarGibbs_eq_sum : molarGibbs m = ∑ i, moleFraction m i * chemPot m i := by
  simp only [molarGibbs, totalGibbs, moleFraction, div_mul_eq_mul_div, Finset.sum_div]

/-- A common rescaling of amounts at unchanged potentials scales the energy. -/
theorem totalGibbs_scale (m' : M) (a : ℝ) (hn : ∀ i, moles m' i = a * moles m i)
    (hμ : chemPot m' = chemPot m) : totalGibbs m' = a * totalGibbs m := by
  simp only [totalGibbs, hn, hμ, Finset.mul_sum, mul_assoc]

/-- A positive change of sample size preserves molar energy at unchanged potentials. -/
theorem molarGibbs_scale (m' : M) {a : ℝ} (ha : 0 < a)
    (hn : ∀ i, moles m' i = a * moles m i) (hμ : chemPot m' = chemPot m) :
    molarGibbs m' = molarGibbs m := by
  have ht : totalMoles m' = a * totalMoles m := by
    simp only [totalMoles, hn, Finset.mul_sum]
  rw [molarGibbs, molarGibbs, totalGibbs_scale m m' a hn hμ, ht, mul_div_mul_left _ _ ha.ne']

/-- Reaction Gibbs energy for signed stoichiometric coefficients. -/
def reactionGibbs (ν : S → ℝ) := ∑ i, ν i * chemPot m i

/-- Standard reaction Gibbs energy. -/
def standardReactionGibbs (ν : S → ℝ) := ∑ i, ν i * stdChemPot m i

/-- Driving force in the forward direction. -/
def reactionAffinity (ν : S → ℝ) := -reactionGibbs m ν

/-- A downhill forward reaction has positive affinity. -/
theorem reactionAffinity_pos_iff (ν : S → ℝ) :
    0 < reactionAffinity m ν ↔ reactionGibbs m ν < 0 := neg_pos

/-- An uphill forward reaction has negative affinity. -/
theorem reactionAffinity_neg_iff (ν : S → ℝ) :
    reactionAffinity m ν < 0 ↔ 0 < reactionGibbs m ν := neg_neg_iff_pos

/-- Equivalent vanishing conditions for chemical equilibrium. -/
theorem reactionAffinity_eq_zero_iff (ν : S → ℝ) :
    reactionAffinity m ν = 0 ↔ reactionGibbs m ν = 0 := neg_eq_zero

/-- Activity product with signed real exponents. -/
def reactionQuotient (ν : S → ℝ) := ∏ i, activity m i ^ ν i

/-- Reaction quotients are positive. -/
theorem reactionQuotient_pos (ν : S → ℝ) : 0 < reactionQuotient m ν :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (activity_pos m i) _

/-- The logarithm linearizes the activity product. -/
theorem log_reactionQuotient (ν : S → ℝ) :
    Real.log (reactionQuotient m ν) = ∑ i, ν i * Real.log (activity m i) := by
  unfold reactionQuotient
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (activity_pos m i) _).ne')]
  simp only [Real.log_rpow (activity_pos m _)]

/-- The activity law for each species implies the reaction quotient law. -/
theorem reactionGibbs_eq_standard_add_log (ν : S → ℝ)
    (h : ∀ i, chemPot m i = stdChemPot m i +
      (thermalState m).R * (thermalState m).T * Real.log (activity m i)) :
    reactionGibbs m ν = standardReactionGibbs m ν +
      (thermalState m).R * (thermalState m).T * Real.log (reactionQuotient m ν) := by
  rw [log_reactionQuotient, reactionGibbs, standardReactionGibbs, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

/-- The Gibbs–Duhem relation follows by the product rule. At fixed `(T, p)`, `hg`
explicitly assumes the Gibbs differential `dG = ∑ᵢ μᵢ dnᵢ`. This theorem does not derive
that identity from first-degree extensivity. -/
theorem gibbs_duhem (x : ℝ → M) (t : ℝ) (dn dμ : S → ℝ)
    (hn : ∀ i, HasDerivAt (fun s => moles (x s) i) (dn i) t)
    (hμ : ∀ i, HasDerivAt (fun s => chemPot (x s) i) (dμ i) t)
    (hg : HasDerivAt (fun s => totalGibbs (x s)) (∑ i, dn i * chemPot (x t) i) t) :
    ∑ i, moles (x t) i * dμ i = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hn i).mul (hμ i)
  have e := h.unique hg
  rw [Finset.sum_add_distrib] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

/-- Ideal entropy of mixing per mole, with the continuous endpoint value at zero. -/
def mixingEntropy := -(thermalState m).R * ∑ i, moleFraction m i * Real.log (moleFraction m i)

/-- Ideal mixing cannot decrease entropy. -/
theorem mixingEntropy_nonneg : 0 ≤ mixingEntropy m :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (thermalState m).R_pos.le)
    (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (moleFraction_nonneg m i)
      (Real.log_nonpos (moleFraction_nonneg m i) (moleFraction_le_one m i)))

/-- Chemical potential in coherent energy per amount units. -/
def chemPotQuantity (i : S) : Quantity MolarEnergy := ⟨chemPot m i⟩

/-- Molar Gibbs energy in coherent units. -/
def molarGibbsQuantity : Quantity MolarEnergy := ⟨molarGibbs m⟩

/-- A chemical potential reading determines its physical value. -/
theorem chemPot_roundtrip (u : UnitScale) (i : S) :
    ofUnits u MolarEnergy (toUnits u (chemPotQuantity m i)) = chemPotQuantity m i :=
  ofUnits_toUnits _ _

/-- Composition averaging commutes with conversion to any coherent units. -/
theorem toUnits_molarGibbs (u : UnitScale) :
    toUnits u (molarGibbsQuantity m) =
      ∑ i, moleFraction m i * toUnits u (chemPotQuantity m i) := by
  unfold UnitSystems.toUnits molarGibbsQuantity chemPotQuantity
  simp only [molarGibbs_eq_sum, Finset.sum_div, mul_div_assoc]

end ChemicalMixture

end Chemlib.Foundations
