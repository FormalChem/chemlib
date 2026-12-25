/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Chemlib.Thermodynamics.GibbsDuhem
public import Chemlib.Thermodynamics.ChemicalPotential

/-!
# Ideal solution mixing

At fixed temperature and pressure, the ideal solution model expresses the Gibbs energy and
entropy of mixing in terms of mole fractions. Two distinct components with positive amounts
give strictly positive entropy of mixing. Raoult's law makes the total vapour pressure a
weighted mean of the pure-component pressures. Excess quantities and non-ideal interactions
lie outside the model.

## Physical scope

- **Dimensions**: Temperature `T` (K), gas constant `R` (J·mol⁻¹·K⁻¹), pure-component vapor
  pressures `pStar` (Pa) and amounts `N` (mol) determine dimensionless `moleFraction`,
  `gibbsMixing` (J), `entropyMixing` (J·K⁻¹), `raoultPressure` and `totalPressure` (Pa).
- **Physical idealizations**: Models a single-phase multicomponent ideal solution at fixed `T` and
  `p` with chemical potentials `μᵢ = μᵢ° + R * T * log xᵢ` (`idealChemicalPotential`), zero mixing
  enthalpy (`enthalpyMixing_eq_zero_of_gibbsHelmholtz`), zero mixing volume
  (`volumeMixing_eq_zero_of_extensive`), purely combinatorial entropy (`entropyMixing`), and
  Raoult's-law vapor pressures (`raoultPressure`, `raoultPressure_of_phaseEquilibrium`) against an
  ideal vapor phase, excluding excess Gibbs energy, non-unit activity coefficients, demixing, and
  real-gas fugacity corrections.
- **Validity regime**: Applies on the open positive orthant `posOrthant n = {N | ∀ i, 0 < N i}`
  with `0 < n`, `0 < R`, `0 < T`, and `0 < pStar i`, covering the relative interior of the
  composition simplex (`0 < moleFraction N i ≤ 1`, `∑ xᵢ = 1`, excluding zero-component boundary
  faces; `moleFraction_le_one` separately allows zero components under `∀ i, 0 ≤ N i` and
  `∃ i, 0 < N i`); strict mixing spontaneity (`gibbsMixing < 0`, `entropyMixing > 0`) and strict
  vapor-pressure lowering (`raoultPressure < pStar i`) require at least two distinct components
  (`∃ i j, i ≠ j`, characterized by `gibbsMixing_eq_zero_iff`).
- **Failure modes**: Taking `n = 0` breaks `sum_moleFraction_eq_one` (`0 ≠ 1`) and
  gives `totalAmount N = 0`. Taking `N i ≤ 0` removes the hypotheses of
  `moleFraction_pos`, `gibbsMixing_eq_RT_mul_sum_log`, `gibbsMixing_nonpos`, `entropyMixing_pos`,
  `raoultPressure_pos`, and `idealSolution_gibbsDuhem_isothermal_isobaric` (and `∑ j, N j = 0`
  collapses `moleFraction` to `0` via division-by-zero totalization); taking `R ≤ 0` or `T ≤ 0`
  invalidates `gibbsMixing_nonpos`, `gibbsMixing_neg_of_two_components`, `gibbsMixing_eq_zero_iff`,
  and `raoultPressure_of_phaseEquilibrium` (with `T = 0` also breaking
  `entropyMixing_eq_neg_gibbs_div_T` via `-0 / 0 = 0`); taking `pStar i ≤ 0` breaks
  `raoultPressure_pos`, `raoultPressure_lt_pure`, and `totalPressure_between_extremes`; and `n = 1`
  (`Subsingleton (Fin n)`) makes `gibbsMixing = 0`, removing strict mixing inequalities.
- **Regime-independent results**: `totalPressure_eq_sum_mul_div`,
  `entropyMixing_eq_neg_deriv_gibbsMixing_T`, and `enthalpyMixing_eq_zero_of_gibbsHelmholtz` hold
  unconditionally for all `n`, `R`, `T`, `pStar`, and `N`; `entropyMixing_eq_neg_gibbs_div_T`
  requires only `T ≠ 0`; `entropyMixing_extensive` requires only `∀ i, 0 < N i` and `0 < c`;
  `moleFraction_le_one` allows zero-amount components (`∀ i, 0 ≤ N i` with `∃ i, 0 < N i`);
  `gibbs_eq_sum_chemicalPotentials_of_extensive`, `gibbsMixing_of_extensive_chemicalPotentials`,
  `idealGibbs_unique_of_extensive`, `exists_extensive_idealGibbs`,
  `idealSolution_gibbsDuhem_isothermal_isobaric`, and `volumeMixing_eq_zero_of_extensive` hold for
  arbitrary real `R`, `T`, and `mu0`; and `firstPrinciples_idealSolution_witness` is an
  unconditional binary witness.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.IdealSolutionMixing

noncomputable section

/-- Component amount divided by the total amount. -/
noncomputable def moleFraction {n : ℕ} (N : Fin n → ℝ) (i : Fin n) : ℝ :=
  N i / ∑ j, N j

/-- Ideal Gibbs energy of mixing. -/
noncomputable def gibbsMixing {n : ℕ} (R T : ℝ) (N : Fin n → ℝ) : ℝ :=
  R * T * ∑ i, N i * Real.log (moleFraction N i)

/-- Ideal entropy of mixing. -/
noncomputable def entropyMixing {n : ℕ} (R : ℝ) (N : Fin n → ℝ) : ℝ :=
  -R * ∑ i, N i * Real.log (moleFraction N i)

/-- Partial pressure given by Raoult’s law. -/
noncomputable def raoultPressure {n : ℕ} (pStar N : Fin n → ℝ) (i : Fin n) : ℝ :=
  moleFraction N i * pStar i

/-- Sum of the ideal partial pressures. -/
noncomputable def totalPressure {n : ℕ} (pStar N : Fin n → ℝ) : ℝ :=
  ∑ i, raoultPressure pStar N i

/-- Total amount of substance. -/
noncomputable def totalAmount {n : ℕ} (N : Fin n → ℝ) : ℝ := ∑ i, N i

private theorem amount_sum_pos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) (i : Fin n) :
    0 < ∑ j, N j :=
  Finset.sum_pos (fun j _ => hN j) ⟨i, Finset.mem_univ i⟩

theorem moleFraction_pos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) (i : Fin n) :
    0 < moleFraction N i :=
  div_pos (hN i) (amount_sum_pos hN i)

theorem sum_moleFraction_eq_one {n : ℕ} (hn : 0 < n) {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) :
    ∑ i, moleFraction N i = 1 := by
  simp only [moleFraction, ← Finset.sum_div]
  exact div_self (amount_sum_pos hN ⟨0, hn⟩).ne'

theorem moleFraction_le_one {n : ℕ} {N : Fin n → ℝ} (hN0 : ∀ i, 0 ≤ N i)
    (hN : ∃ i, 0 < N i) (i : Fin n) : moleFraction N i ≤ 1 := by
  obtain ⟨j, hj⟩ := hN
  have hle (k : Fin n) : N k ≤ ∑ l, N l :=
    Finset.single_le_sum (fun l _ => hN0 l) (Finset.mem_univ k)
  exact (div_le_one (hj.trans_le (hle j))).2 (hle i)

private theorem other_amount_pos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    {i j : Fin n} (hji : j ≠ i) : 0 < ∑ k ∈ Finset.univ.erase i, N k :=
  Finset.sum_pos (fun k _ => hN k) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩

private theorem moleFraction_lt_one {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    {i j : Fin n} (hji : j ≠ i) : moleFraction N i < 1 := by
  apply (div_lt_one (amount_sum_pos hN i)).2
  rw [← Finset.univ.sum_erase_add N (Finset.mem_univ i)]
  exact lt_add_of_pos_left _ (other_amount_pos hN hji)

theorem gibbsMixing_eq_RT_mul_sum_log {n : ℕ} (hn : 0 < n) {R T : ℝ} {N : Fin n → ℝ}
    (hN : ∀ i, 0 < N i) :
    gibbsMixing R T N =
      R * T * (∑ i, N i * Real.log (N i) - (∑ i, N i) * Real.log (∑ i, N i)) := by
  have hs := (amount_sum_pos hN ⟨0, hn⟩).ne'
  simp only [gibbsMixing, moleFraction, Real.log_div (hN _).ne' hs, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]

private theorem log_term_nonpos {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    (hne : ∃ j, 0 < N j) (i : Fin n) : N i * Real.log (moleFraction N i) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (hN i).le <| Real.log_nonpos (moleFraction_pos hN i).le
    (moleFraction_le_one (fun j => (hN j).le) hne i)

theorem gibbsMixing_nonpos {n : ℕ} (hn : 0 < n) {R T : ℝ} {N : Fin n → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hN : ∀ i, 0 < N i) : gibbsMixing R T N ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_pos hR hT).le <|
    Finset.sum_nonpos fun i _ => log_term_nonpos hN ⟨⟨0, hn⟩, hN _⟩ i

theorem gibbsMixing_neg_of_two_components {n : ℕ} {R T : ℝ} {N : Fin n → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hN : ∀ i, 0 < N i) (h : ∃ i j : Fin n, i ≠ j) :
    gibbsMixing R T N < 0 := by
  obtain ⟨i, j, hij⟩ := h
  apply mul_neg_of_pos_of_neg (mul_pos hR hT)
  apply Finset.sum_neg' (fun k _ => log_term_nonpos hN ⟨i, hN i⟩ k)
  exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg (hN i)
    (Real.log_neg (moleFraction_pos hN i) (moleFraction_lt_one hN hij.symm))⟩

theorem gibbsMixing_eq_zero_iff {n : ℕ} (hn : 0 < n) {R T : ℝ} {N : Fin n → ℝ}
    (hR : 0 < R) (hT : 0 < T) (hN : ∀ i, 0 < N i) :
    gibbsMixing R T N = 0 ↔ Subsingleton (Fin n) := by
  constructor
  · intro hz
    refine ⟨fun i j => ?_⟩
    by_contra hij
    exact (gibbsMixing_neg_of_two_components hR hT hN ⟨i, j, hij⟩).ne hz
  · intro hsub
    have hx (i : Fin n) : moleFraction N i = 1 := by
      rw [← sum_moleFraction_eq_one hn hN]
      exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji => (hji (hsub.elim j i)).elim)).symm
    simp [gibbsMixing, hx]

theorem entropyMixing_eq_neg_gibbs_div_T {n : ℕ} {R T : ℝ} {N : Fin n → ℝ} (hT : T ≠ 0) :
    entropyMixing R N = -(gibbsMixing R T N) / T := by
  apply (eq_div_iff hT).2
  unfold entropyMixing gibbsMixing
  ring

theorem entropyMixing_pos {n : ℕ} {R : ℝ} {N : Fin n → ℝ} (hR : 0 < R)
    (hN : ∀ i, 0 < N i) (h : ∃ i j : Fin n, i ≠ j) : 0 < entropyMixing R N := by
  rw [entropyMixing_eq_neg_gibbs_div_T (T := 1) one_ne_zero, div_one]
  exact neg_pos.mpr (gibbsMixing_neg_of_two_components hR zero_lt_one hN h)

theorem entropyMixing_extensive {n : ℕ} {R : ℝ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    {c : ℝ} (hc : 0 < c) : entropyMixing R (fun i => c * N i) = c * entropyMixing R N := by
  have hx (i : Fin n) : moleFraction (fun j => c * N j) i = moleFraction N i := by
    unfold moleFraction
    rw [← Finset.mul_sum]
    apply (div_eq_div_iff (mul_pos hc (amount_sum_pos hN i)).ne' (amount_sum_pos hN i).ne').2
    ring
  simp only [entropyMixing, hx, mul_assoc, ← Finset.mul_sum]
  ring

theorem raoultPressure_pos {n : ℕ} {pStar N : Fin n → ℝ} (hp : ∀ i, 0 < pStar i)
    (hN : ∀ i, 0 < N i) (i : Fin n) : 0 < raoultPressure pStar N i :=
  mul_pos (moleFraction_pos hN i) (hp i)

theorem raoultPressure_lt_pure {n : ℕ} {pStar N : Fin n → ℝ} (hp : ∀ i, 0 < pStar i)
    (hN : ∀ i, 0 < N i) (i : Fin n) (h : ∃ j : Fin n, j ≠ i) :
    raoultPressure pStar N i < pStar i := by
  obtain ⟨j, hji⟩ := h
  exact mul_lt_of_lt_one_left (hp i) (moleFraction_lt_one hN hji)

theorem totalPressure_eq_sum_mul_div {n : ℕ} {pStar N : Fin n → ℝ} :
    totalPressure pStar N = (∑ i, N i * pStar i) / (∑ i, N i) := by
  simp only [totalPressure, raoultPressure, moleFraction, Finset.sum_div, div_mul_eq_mul_div]

theorem totalPressure_between_extremes {n : ℕ} (hn : 0 < n) {pStar N : Fin n → ℝ}
    (hp : ∀ i, 0 < pStar i) (hN : ∀ i, 0 < N i) {m M : ℝ} (hm : ∀ i, m ≤ pStar i)
    (hM : ∀ i, pStar i ≤ M) :
    m ≤ totalPressure pStar N ∧ totalPressure pStar N ≤ M := by
  have havg (v : ℝ) : ∑ i, moleFraction N i * v = v := by
    rw [← Finset.sum_mul, sum_moleFraction_eq_one hn hN, one_mul]
  constructor
  · calc
      m = ∑ i, moleFraction N i * m := (havg m).symm
      _ ≤ totalPressure pStar N := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm i) (moleFraction_pos hN i).le
  · calc
      totalPressure pStar N ≤ ∑ i, moleFraction N i * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul le_rfl (hM i) (hp i).le (moleFraction_pos hN i).le
      _ = M := havg M

theorem moleFraction_strictMono_in_component {n : ℕ} {N : Fin n → ℝ} (hN : ∀ i, 0 < N i)
    (i : Fin n) (h : ∃ j : Fin n, j ≠ i) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    moleFraction (Function.update N i a) i < moleFraction (Function.update N i b) i := by
  obtain ⟨j, hji⟩ := h
  have hs := other_amount_pos hN hji
  simp only [moleFraction, Function.update_self, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  apply (div_lt_div_iff₀ (add_pos ha hs) (add_pos (ha.trans hab) hs)).2
  nlinarith only [mul_lt_mul_of_pos_right hab hs]

open scoped Topology
open Chemlib.Thermodynamics.ChemicalPotential

/-- Liquid chemical potential with the pure liquid as standard state. -/
def idealChemicalPotential {n : ℕ} (R T : ℝ) (mu0 N : Fin n → ℝ) (i : Fin n) : ℝ :=
  ChemicalPotential.chemicalPotential (mu0 i) R T (moleFraction N i)

/-- Gibbs energy of the same amounts in separate pure phases. -/
def gibbsPure {n : ℕ} (mu0 N : Fin n → ℝ) : ℝ := ∑ i, N i * mu0 i

/-- Amount vectors with all components strictly positive. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {N | ∀ i, 0 < N i}

private theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have h : posOrthant n = ⋂ i : Fin n, {N : Fin n → ℝ | 0 < N i} := by
    ext N
    simp [posOrthant]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

variable {n : ℕ} {R T : ℝ} {mu0 N : Fin n → ℝ} {G : (Fin n → ℝ) → ℝ}

/-- Euler's identity recovers the value of an extensive Gibbs potential from its
composition partials at one point. -/
theorem gibbs_eq_sum_chemicalPotentials_of_extensive
    (hext : GibbsDuhem.ExtensiveOn G (posOrthant n)) (hdiff : DifferentiableOn ℝ G (posOrthant n))
    (hN : N ∈ posOrthant n)
    (hpart : ∀ i, fderiv ℝ G N (Pi.single i 1) = idealChemicalPotential R T mu0 N i) :
    G N = ∑ i, N i * idealChemicalPotential R T mu0 N i := by
  have h : N = ∑ i, N i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    G N = fderiv ℝ G N N := GibbsDuhem.euler_homogeneous_one hext hdiff hN
    _ = fderiv ℝ G N (∑ i, N i • Pi.single i (1 : ℝ)) := congrArg _ h
    _ = _ := by simp [map_sum, hpart]

/-- Subtracting the unmixed pure phases eliminates their standard chemical potentials. -/
theorem gibbsMixing_of_extensive_chemicalPotentials
    (hext : GibbsDuhem.ExtensiveOn G (posOrthant n)) (hdiff : DifferentiableOn ℝ G (posOrthant n))
    (hN : N ∈ posOrthant n)
    (hpart : ∀ i, fderiv ℝ G N (Pi.single i 1) = idealChemicalPotential R T mu0 N i) :
    G N - gibbsPure mu0 N = gibbsMixing R T N := by
  rw [gibbs_eq_sum_chemicalPotentials_of_extensive hext hdiff hN hpart]
  simp only [idealChemicalPotential, chemicalPotential, gibbsPure, gibbsMixing, mul_add,
    Finset.sum_add_distrib, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem idealGibbs_unique_of_extensive {G₁ G₂ : (Fin n → ℝ) → ℝ}
    (hext₁ : GibbsDuhem.ExtensiveOn G₁ (posOrthant n))
    (hdiff₁ : DifferentiableOn ℝ G₁ (posOrthant n))
    (hpart₁ : ∀ x ∈ posOrthant n, ∀ i,
        fderiv ℝ G₁ x (Pi.single i 1) = idealChemicalPotential R T mu0 x i)
    (hext₂ : GibbsDuhem.ExtensiveOn G₂ (posOrthant n))
    (hdiff₂ : DifferentiableOn ℝ G₂ (posOrthant n))
    (hpart₂ : ∀ x ∈ posOrthant n, ∀ i,
        fderiv ℝ G₂ x (Pi.single i 1) = idealChemicalPotential R T mu0 x i)
    (hN : N ∈ posOrthant n) : G₁ N = G₂ N :=
  (gibbs_eq_sum_chemicalPotentials_of_extensive hext₁ hdiff₁ hN (hpart₁ N hN)).trans
    (gibbs_eq_sum_chemicalPotentials_of_extensive hext₂ hdiff₂ hN (hpart₂ N hN)).symm

/-- Differentiate the amount-log-amount expression locally on the open orthant.
The two contributions from the linear part of the derivative of x log x cancel. -/
private theorem idealGibbs_hasFDerivAt (hn : 0 < n) (hN : N ∈ posOrthant n) :
    HasFDerivAt (fun x => gibbsPure mu0 x + gibbsMixing R T x)
      (potentialDifferential (idealChemicalPotential R T mu0 N)) N := by
  let proj (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hi (i : Fin n) : HasFDerivAt (fun x : Fin n → ℝ => x i) (proj i) N := (proj i).hasFDerivAt
  have htotal := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i
  have hs := (amount_sum_pos hN ⟨0, hn⟩).ne'
  have hterms := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (Real.hasDerivAt_mul_log (hN i).ne').comp_hasFDerivAt N (hi i)
  have hmix := (hterms.sub ((Real.hasDerivAt_mul_log
      hs).comp_hasFDerivAt N htotal)).const_smul (R * T)
  have hpure := (potentialDifferential mu0).hasFDerivAt (x := N)
  apply ((hpure.add hmix).congr_of_eventuallyEq _).congr_fderiv
  · ext v
    simp only [potentialDifferential_apply, add_apply,
      smul_apply, sub_apply, sum_apply,
      proj, ContinuousLinearMap.proj_apply, smul_eq_mul, idealChemicalPotential,
      chemicalPotential, moleFraction, Real.log_div (hN _).ne' hs, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · filter_upwards [(isOpen_posOrthant n).mem_nhds hN] with x hx
    simp only [gibbsMixing_eq_RT_mul_sum_log hn hx, gibbsPure, potentialDifferential_apply,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul,
      mul_comm (mu0 _) (x _)]

/-- The pure energy plus the mixing term realizes the specified gradient on every
positive composition, for arbitrary standard chemical potentials. -/
theorem exists_extensive_idealGibbs (hn : 0 < n) (R T : ℝ) (mu0 : Fin n → ℝ) :
    ∃ G : (Fin n → ℝ) → ℝ, GibbsDuhem.ExtensiveOn G (posOrthant n) ∧
      DifferentiableOn ℝ G (posOrthant n) ∧
      (∀ N ∈ posOrthant n,
          HasFDerivAt G (potentialDifferential (idealChemicalPotential R T mu0 N)) N) ∧
      (∀ N ∈ posOrthant n, ∀ i,
          fderiv ℝ G N (Pi.single i 1) = idealChemicalPotential R T mu0 N i) := by
  let G (x : Fin n → ℝ) := gibbsPure mu0 x + gibbsMixing R T x
  have hd (x : Fin n → ℝ) (hx : x ∈ posOrthant n) :
      HasFDerivAt G (potentialDifferential (idealChemicalPotential R T mu0 x)) x :=
    idealGibbs_hasFDerivAt hn hx
  refine ⟨G, ⟨isOpen_posOrthant n, fun x hx a ha i => mul_pos ha (hx i), ?_⟩,
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, hd, ?_⟩
  · intro x _ a ha
    have hfrac (i : Fin n) : moleFraction (a • x) i = moleFraction x i := by
      simp [moleFraction, ← Finset.mul_sum, mul_div_mul_left _ _ ha.ne']
    simp only [G, gibbsPure, gibbsMixing, hfrac, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_add]
    ring
  · intro x hx i
    simp [(hd x hx).fderiv, potentialDifferential_apply, Pi.single_apply]

/-- The isothermal, isobaric Gibbs–Duhem relation along a differentiable composition path. -/
theorem idealSolution_gibbsDuhem_isothermal_isobaric (hn : 0 < n) (R T : ℝ) (mu0 : Fin n → ℝ)
    {N : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hN : N t ∈ posOrthant n) (hd : HasDerivAt N v t) :
    ∑ i, N t i * deriv (fun s => idealChemicalPotential R T mu0 (N s) i) t = 0 := by
  have hi (i : Fin n) : HasDerivAt (fun s => N s i) (v i) t :=
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i
  have hs := (amount_sum_pos hN ⟨0, hn⟩).ne'
  have hmu (i : Fin n) : HasDerivAt (fun s => idealChemicalPotential R T mu0 (N s) i)
      (R * T * (v i / N t i - (∑ j, v j) / ∑ j, N t j)) t := by
    apply (((((hi i).log (hN i).ne').sub (hsum.log hs)).const_mul (R * T)).const_add
      (mu0 i)).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt ((isOpen_posOrthant n).mem_nhds hN)] with s hx
    simp [idealChemicalPotential, chemicalPotential, moleFraction,
      Real.log_div (hx i).ne' (amount_sum_pos hx i).ne']
  calc
    _ = ∑ i, R * T * (v i - N t i * ((∑ j, v j) / ∑ j, N t j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(hmu i).deriv]
      field_simp [(hN i).ne', hs]
    _ = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_cancel₀ _ hs,
        sub_self, mul_zero]

/-- Temperature derivative at fixed pressure and amounts. -/
theorem entropyMixing_eq_neg_deriv_gibbsMixing_T (R T : ℝ) (N : Fin n → ℝ) :
    HasDerivAt (fun t => gibbsMixing R t N) (-entropyMixing R N) T := by
  simpa [gibbsMixing, entropyMixing] using
    (((hasDerivAt_id T).const_mul R).mul_const (∑ i, N i * Real.log (moleFraction N i)))

theorem enthalpyMixing_eq_zero_of_gibbsHelmholtz (R T : ℝ) (N : Fin n → ℝ) :
    gibbsMixing R T N - T * deriv (fun t => gibbsMixing R t N) T = 0 := by
  rw [(entropyMixing_eq_neg_deriv_gibbsMixing_T R T N).deriv]
  unfold entropyMixing gibbsMixing
  ring

/-- Even when the pure standard potentials depend on pressure, the pressure derivative
of the mixing energy vanishes at fixed temperature and amounts. -/
theorem volumeMixing_eq_zero_of_extensive {p : ℝ} {G : ℝ → (Fin n → ℝ) → ℝ}
    {mu0 : ℝ → Fin n → ℝ} (hN : N ∈ posOrthant n)
    (h : ∀ᶠ q in 𝓝 p, GibbsDuhem.ExtensiveOn (G q) (posOrthant n) ∧
      DifferentiableOn ℝ (G q) (posOrthant n) ∧
      ∀ i, fderiv ℝ (G q) N (Pi.single i 1) = idealChemicalPotential R T (mu0 q) N i) :
    deriv (fun q => G q N - gibbsPure (mu0 q) N) p = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const p (gibbsMixing R T N)).congr_of_eventuallyEq
  exact h.mono fun q hq => gibbsMixing_of_extensive_chemicalPotentials hq.1 hq.2.1 hN hq.2.2

/-- With the pure saturation pressure as reference, the two phase standard
potentials coincide. Gas–liquid equilibrium then gives Raoult's law. -/
theorem raoultPressure_of_phaseEquilibrium {pStar p : Fin n → ℝ} (hR : 0 < R) (hT : 0 < T)
    (hpStar : ∀ i, 0 < pStar i) (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i)
    (hphase : ∀ i, idealChemicalPotential R T mu0 N i =
      mu0 i + R * T * Real.log (p i / pStar i)) (i : Fin n) :
    p i = raoultPressure pStar N i := by
  have heq : ChemicalPotential.PhaseEquilibrium R T (mu0 i) (mu0 i)
      (p i / pStar i) (moleFraction N i) := (hphase i).symm
  simpa [ChemicalPotential.partitionConstant, raoultPressure, mul_comm] using
    ChemicalPotential.idealGasLiquid_law hR hT (hpStar i) (hp i) (moleFraction_pos hN i) heq

/-- An equimolar binary solution with pure vapour pressures 2 and 4. -/
theorem firstPrinciples_idealSolution_witness :
    let N : Fin 2 → ℝ := ![1, 1]
    let mu0 : Fin 2 → ℝ := ![0, 0]
    let pStar : Fin 2 → ℝ := ![2, 4]
    let p : Fin 2 → ℝ := ![1, 2]
    ∃ G : (Fin 2 → ℝ) → ℝ, GibbsDuhem.ExtensiveOn G (posOrthant 2) ∧
      DifferentiableOn ℝ G (posOrthant 2) ∧ N ∈ posOrthant 2 ∧
      (∀ x ∈ posOrthant 2, ∀ i, fderiv ℝ G x (Pi.single i 1) = idealChemicalPotential 1 1 mu0 x i) ∧
      (∀ i, ChemicalPotential.PhaseEquilibrium 1 1 (mu0 i) (mu0 i)
        (p i / pStar i) (moleFraction N i)) ∧
      (∀ i, p i = raoultPressure pStar N i) ∧
      G N - gibbsPure mu0 N = gibbsMixing 1 1 N ∧ gibbsMixing 1 1 N = -2 * Real.log 2 ∧
      gibbsMixing 1 1 N < 0 ∧ totalPressure pStar N = 3 := by
  intro N mu0 pStar p
  obtain ⟨G, hext, hdiff, _, hpart⟩ := exists_extensive_idealGibbs (by decide : 0 < 2) 1 1 mu0
  have hN : N ∈ posOrthant 2 := by intro i; fin_cases i <;> norm_num [N]
  have hx (i : Fin 2) : moleFraction N i = 1 / 2 := by
    fin_cases i <;> norm_num [moleFraction, N, Fin.sum_univ_two]
  have hp (i : Fin 2) : ChemicalPotential.PhaseEquilibrium 1 1 (mu0 i) (mu0 i)
      (p i / pStar i) (moleFraction N i) := by
    fin_cases i <;> norm_num [PhaseEquilibrium, chemicalPotential, hx, pStar, p]
  refine ⟨G, hext, hdiff, hN, hpart, hp, ?_,
    gibbsMixing_of_extensive_chemicalPotentials hext hdiff hN (hpart N hN), ?_,
    gibbsMixing_neg_of_two_components zero_lt_one zero_lt_one hN ⟨0, 1, by decide⟩, ?_⟩
  · exact raoultPressure_of_phaseEquilibrium zero_lt_one zero_lt_one
      (by intro i; fin_cases i <;> norm_num [pStar]) hN (by intro i; fin_cases i <;> norm_num [p])
      (fun i => (hp i).symm)
  · simp [gibbsMixing, hx, N, Fin.sum_univ_two]
    ring
  · norm_num [totalPressure, raoultPressure, hx, pStar, Fin.sum_univ_two]

/-- A single component contributes no entropy of mixing. -/
@[simp, chemlib_simp]
theorem entropyMixing_single (R : ℝ) (N : Fin 1 → ℝ) : entropyMixing R N = 0 := by
  by_cases h : N 0 = 0
  · simp [entropyMixing, h]
  · simp [entropyMixing, moleFraction, div_self h]

/-- A single component contributes no Gibbs energy of mixing. -/
@[simp, chemlib_simp]
theorem gibbsMixing_single (R T : ℝ) (N : Fin 1 → ℝ) : gibbsMixing R T N = 0 := by
  by_cases h : N 0 = 0
  · simp [gibbsMixing, h]
  · simp [gibbsMixing, moleFraction, div_self h]

/-- At fixed composition Gibbs energy of mixing decreases with temperature. -/
@[gcongr]
theorem gibbsMixing_anti_temp {T₁ T₂ : ℝ} (hR : 0 ≤ R) (hN : ∀ i, 0 < N i)
    (h : T₁ ≤ T₂) : gibbsMixing R T₂ N ≤ gibbsMixing R T₁ N :=
  mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left h hR)
    (Finset.sum_nonpos fun i _ => log_term_nonpos hN ⟨i, hN i⟩ i)

/-- At fixed composition total pressure increases with the pure vapor pressures. -/
@[gcongr]
theorem totalPressure_mono_pStar {p q : Fin n → ℝ} (hN : ∀ i, 0 ≤ N i) (h : p ≤ q) :
    totalPressure p N ≤ totalPressure q N :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i)
    (div_nonneg (hN i) (Finset.sum_nonneg fun j _ => hN j))

open Chemlib.Foundations.Premises

/-- Ideal mixing cannot increase Gibbs energy at a positive thermal state. -/
theorem gibbsMixing_nonpos_at (s : ThermalState) (hn : 0 < n) (hN : ∀ i, 0 < N i) :
    gibbsMixing s.R s.T N ≤ 0 :=
  gibbsMixing_nonpos hn s.R_pos s.T_pos hN

/-- A mixture with two distinct components has positive entropy of mixing. -/
theorem entropyMixing_pos_ofGasConstant (r : GasConstant) (hN : ∀ i, 0 < N i)
    (h : ∃ i j : Fin n, i ≠ j) : 0 < entropyMixing r.R N :=
  entropyMixing_pos r.R_pos hN h

/-- A pure component occupies the whole mole fraction. -/
@[chemlib_simp]
theorem moleFraction_single (a : Fin 1 → ℝ) (ha : 0 < a 0) (i : Fin 1) :
    moleFraction a i = 1 := by
  rw [Subsingleton.elim i 0]
  simp [moleFraction, div_self ha.ne']

open Chemlib.Thermodynamics.EquationOfStateClass

/-- For an ideal vapour, Raoult's partial pressure is the mole fraction times RT/V. -/
theorem raoultPressure_ideal_volume (t : ThermalState) {pStar W : Fin n → ℝ}
    (hp : ∀ i, pStar i =
      EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T (W i))
    (i : Fin n) : raoultPressure pStar N i = moleFraction N i * (t.R * t.T / W i) := by
  rw [raoultPressure, hp, idealGas_pressure_ofGasConstant]

/-- In an ideal vapour the bubble pressure scales with the mean reciprocal saturation volume. -/
theorem totalPressure_ideal_volume (t : ThermalState) {pStar W : Fin n → ℝ}
    (hp : ∀ i, pStar i =
      EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T (W i)) :
    totalPressure pStar N = t.R * t.T * ∑ i, moleFraction N i / W i := by
  rw [totalPressure, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [raoultPressure_ideal_volume t hp]; ring

/-- The mixture saturation volume is the weighted harmonic mean of pure vapour volumes. -/
theorem bubble_reciprocal_volume (t : ThermalState) {pStar W : Fin n → ℝ} {V : ℝ}
    (hp : ∀ i, pStar i =
      EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T (W i))
    (hb : totalPressure pStar N =
      EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V) :
    1 / V = ∑ i, moleFraction N i / W i := by
  rw [totalPressure_ideal_volume t hp, idealGas_pressure_ofGasConstant] at hb
  apply mul_left_cancel₀ (mul_pos t.R_pos t.T_pos).ne'
  rw [← mul_div_assoc, mul_one]
  exact hb.symm

end
namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Extensive mixing entropy contribution from one partial molar entropy. -/
noncomputable def entropyContribution
    (n : Quantity (base .amount)) (partialS : Quantity MolarEntropy) :
    Quantity Entropy :=
  Quantity.cast (by dim_eq) (n * partialS)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem entropyContribution_value
    (n : Quantity (base .amount)) (partialS : Quantity MolarEntropy) :
    (entropyContribution n partialS).value = n.value * partialS.value := by
  unfold entropyContribution
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_entropyContribution (u : UnitScale)
    (n : Quantity (base .amount)) (partialS : Quantity MolarEntropy) :
    toUnits u (entropyContribution n partialS) = toUnits u n * toUnits u partialS := by
  unfold entropyContribution
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem entropyContribution_recover
    (n : Quantity (base .amount)) (partialS : Quantity MolarEntropy)
    (h : 0 < partialS.value) :
    (entropyContribution n partialS).value / partialS.value = n.value := by
  rw [entropyContribution_value]
  have hn : partialS.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- The ideal entropy contribution of a sample is nonnegative. -/
theorem mixing_nonneg {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M) :
    0 ≤ (entropyContribution ⟨ChemicalMixture.totalMoles m⟩
      ⟨ChemicalMixture.mixingEntropy m⟩).value :=
  mul_nonneg (ChemicalMixture.totalMoles_pos m).le (ChemicalMixture.mixingEntropy_nonneg m)
end ThermoUnits

end Chemlib.Thermodynamics.IdealSolutionMixing
