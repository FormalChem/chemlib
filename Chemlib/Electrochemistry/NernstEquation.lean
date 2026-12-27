/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Electrochemistry.ElectrochemicalPotential
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Chemlib.Foundations.Units
/-!
# The Nernst equation and reversible cell thermodynamics

## Physical scope

For an ideal solution with a unit activity reference, the reaction quotient determines
the correction to the standard cell potential. At zero current, the equilibrium condition
relates the standard potential to the equilibrium constant. The Gibbs energy derivatives
give the temperature and pressure coefficients. The model excludes kinetic overpotentials,
junction potentials, and non-ideal activity coefficients.

For positive `R`, `T`, `n`, `F` and `Q`, `physicalLaws` and `modelLaws` package the cancellation
identities, equilibrium condition, derivatives and monotonicity in `PhysicalLaws`.
`standardCell` illustrates a two-electron cell at 298.15 K with rounded SI constants.

## Physical Scope

- **Dimensions and positivity**: Inherited from `ThermalState` and `FaradayConstant`: molar gas
  constant `R` (`J·mol⁻¹·K⁻¹`, `R_pos : 0 < R`), temperature `T` (`K`, `T_pos : 0 < T`), and
  Faraday constant `F` (`C·mol⁻¹`, `F_pos : 0 < F`); local fields: standard cell potential `E0`
  (`V`), stoichiometric electron number `n` (dimensionless, `n_pos : 0 < n`), and reaction quotient
  `Q` (dimensionless, `Q_pos : 0 < Q`).
- **Model choices**: Models an isothermal reversible electrochemical cell at zero net current
  (`nernst`, `nernst_of_openThermodynamics_zeroCurrent`) using ideal-solution chemical potentials
  (`ChemicalPotential.chemicalPotential`) referenced to unit activity
  (`ChemicalPotential.reactionQuotientInt`) and reversible
  electron electrochemical balance (`cellEMF_of_electrochem_balance`), excluding kinetic
  overpotentials, liquid-junction potentials, ohmic drop, and non-ideal activity coefficients.
- **Validity window**: Controlled by the dimensionless reaction quotient `Q > 0` (with equilibrium
  at `Q = equilibriumConstantFromE0 E0 R T n F` via `PhysicalLaws.reversible`,
  equivalently `Real.log Q = n * F * E0 / (R * T)` in
  `nernst_eq_zero_iff`) and the zero-current reversible limit (`K.entropyProduction x = 0` in
  `nernst_of_openThermodynamics_zeroCurrent`); no numerical ionic-strength or current-density
  threshold is formalized.
- **Failure modes**: Nonpositive activities invalidate the logarithmic model. Zero charge
  prevents recovery of the cell voltage from electrical work. The concentration-cell identity
  also applies to signed ionic valences with nonzero charge. Gibbs derivative identities use
  a nonzero charge denominator. Nonzero current can shift the potential away from equilibrium.
- **Prerequisite structure**: `NernstEquationData` (5 local fields;
  `extends ThermalState, FaradayConstant`).
-/
@[expose] public section
namespace Chemlib.Electrochemistry.NernstEquation

open Chemlib.Foundations.Premises
open Chemlib.Thermodynamics

noncomputable section

/-- Standard potential and positive parameters of a reversible cell. -/
structure NernstEquationData extends ThermalState, FaradayConstant where
  /-- Standard electrode potential. -/
  E0 : ℝ
  /-- Number of electrons transferred. -/
  n : ℝ
  n_pos : 0 < n
  /-- Dimensionless reaction quotient. -/
  Q : ℝ
  Q_pos : 0 < Q

/-- The Nernst potential of a cell reaction with reaction quotient `Q`. -/
noncomputable def nernst (E0 R T n F Q : ℝ) : ℝ := E0 - (R * T / (n * F)) * Real.log Q

/-- The Nernst slope `R T / (n F)`. -/
noncomputable def nernstSlope (R T n F : ℝ) : ℝ := R * T / (n * F)

/-- The equilibrium constant implied by the standard potential. -/
noncomputable def equilibriumConstantFromE0 (E0 R T n F : ℝ) : ℝ :=
  Real.exp (n * F * E0 / (R * T))

/-- The cell potential obtained from the Gibbs energy of reaction, `E = -dG / (n F)`. -/
noncomputable def cellPotentialOfGibbs (dG n F : ℝ) : ℝ := -dG / (n * F)

theorem nernst_eq_standard_add_log_inv {E0 R T n F Q : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) (hQ : 0 < Q) :
    nernst E0 R T n F Q = E0 + (R * T / (n * F)) * Real.log (1 / Q) := by
  rw [nernst, Real.log_div one_ne_zero hQ.ne', Real.log_one]
  ring

@[simp, chemlib_simp]
theorem nernst_at_unit_quotient {E0 R T n F : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) : nernst E0 R T n F 1 = E0 := by
  simp [nernst]

theorem nernst_strictAntiOn {E0 R T n F : ℝ} (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) :
    StrictAntiOn (nernst E0 R T n F) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy)
    (div_pos (mul_pos hR hT) (mul_pos hn hF))) E0

@[gcongr]
theorem nernst_le_nernst_of_E0 {E₁ E₂ R T n F Q : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) (_hQ : 0 < Q) (h : E₁ ≤ E₂) :
    nernst E₁ R T n F Q ≤ nernst E₂ R T n F Q :=
  sub_le_sub_right h _

@[gcongr]
theorem nernst_lt_nernst_of_E0 {E₁ E₂ R T n F Q : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) (_hQ : 0 < Q) (h : E₁ < E₂) :
    nernst E₁ R T n F Q < nernst E₂ R T n F Q :=
  sub_lt_sub_right h _

@[gcongr]
theorem nernst_le_nernst_of_Q {E0 R T n F Q₁ Q₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ₁ : 0 < Q₁) (h : Q₁ ≤ Q₂) :
    nernst E0 R T n F Q₂ ≤ nernst E0 R T n F Q₁ :=
  (nernst_strictAntiOn hR hT hn hF).antitoneOn hQ₁ (hQ₁.trans_le h) h

@[gcongr]
theorem nernst_lt_nernst_of_Q {E0 R T n F Q₁ Q₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ₁ : 0 < Q₁) (h : Q₁ < Q₂) :
    nernst E0 R T n F Q₂ < nernst E0 R T n F Q₁ :=
  nernst_strictAntiOn hR hT hn hF hQ₁ (hQ₁.trans h) h

theorem nernst_hasDerivAt_log {E0 R T n F Q : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) (hQ : 0 < Q) :
    HasDerivAt (nernst E0 R T n F) (-(R * T / (n * F)) / Q) Q := by
  unfold nernst
  simpa [div_eq_mul_inv] using
    (((Real.hasDerivAt_log hQ.ne').const_mul (R * T / (n * F))).const_sub E0)

theorem nernst_slope_pos {R T n F : ℝ} (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) :
    0 < nernstSlope R T n F := by
  exact div_pos (mul_pos hR hT) (mul_pos hn hF)

@[simp, chemlib_simp]
theorem equilibriumConstantFromE0_zero (R T n F : ℝ)
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) :
    equilibriumConstantFromE0 0 R T n F = 1 := by
  simp [equilibriumConstantFromE0]

@[simp, chemlib_simp]
theorem cellPotentialOfGibbs_zero (n F : ℝ) (_hn : 0 < n) (_hF : 0 < F) :
    cellPotentialOfGibbs 0 n F = 0 := by
  simp [cellPotentialOfGibbs]

@[gcongr]
theorem equilibriumConstantFromE0_le_of_E0 {E₁ E₂ R T n F : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (h : E₁ ≤ E₂) :
    equilibriumConstantFromE0 E₁ R T n F ≤ equilibriumConstantFromE0 E₂ R T n F := by
  unfold equilibriumConstantFromE0
  gcongr

@[simp, chemlib_simp]
theorem equilibrium_constant_from_E0 {E0 R T n F : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) :
    Real.log (equilibriumConstantFromE0 E0 R T n F) = n * F * E0 / (R * T) := by
  exact Real.log_exp _

theorem nernst_eq_zero_iff {E0 R T n F Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ : 0 < Q) :
    nernst E0 R T n F Q = 0 ↔ Real.log Q = n * F * E0 / (R * T) := by
  rw [nernst_eq_standard_add_log_inv hR hT hn hF hQ, one_div, Real.log_inv, mul_neg,
    ← sub_eq_add_neg, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff (mul_pos hn hF).ne',
    eq_div_iff (mul_pos hR hT).ne']
  constructor <;> intro h <;> linarith only [h]

/-- Concentration cells allow signed, nonzero ionic valence. -/
theorem nernst_conc_cell {R T n F Q : ℝ} (_hQ : 0 < Q)
    (_hnF : n * F ≠ 0 := by exact mul_ne_zero (by assumption) (by positivity)) :
    nernst 0 R T n F Q = -(R * T / (n * F)) * Real.log Q := by
  simp [nernst]

theorem nernst_temperature_slope {E0 R n F Q : ℝ} (_hQ : 0 < Q) (T : ℝ)
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) :
    HasDerivAt (fun T => nernst E0 R T n F Q) (-(R / (n * F)) * Real.log Q) T := by
  unfold nernst
  simpa [neg_mul] using
    (((((hasDerivAt_id T).const_mul R).div_const (n * F)).mul_const
        (Real.log Q)).const_sub E0)

theorem nernst_eq_gibbs {dG0 R T n F Q : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) (_hQ : 0 < Q) :
    nernst (-(dG0 / (n * F))) R T n F Q = cellPotentialOfGibbs (dG0 + R * T * Real.log Q) n F := by
  unfold nernst cellPotentialOfGibbs
  simp only [div_eq_mul_inv]
  ring

theorem nernst_temperatureCoefficient_of_gibbs {E dG : ℝ → ℝ → ℝ} {n F dS : ℝ} (hnF : n * F ≠ 0)
    (hE : ∀ T p : ℝ, E T p = -dG T p / (n * F)) {T p : ℝ}
    (hgibbs : HasDerivAt (fun T => dG T p) (-dS) T) :
    HasDerivAt (fun T => E T p) (dS / (n * F)) T := by
  simp_rw [hE]
  apply (hgibbs.neg.div (hasDerivAt_const T (n * F)) hnF).congr_deriv
  simp [sq, mul_div_mul_right _ _ hnF]

theorem nernst_pressureCoefficient_of_gibbs {E dG : ℝ → ℝ → ℝ} {n F dV : ℝ} (hnF : n * F ≠ 0)
    (hE : ∀ T p : ℝ, E T p = -dG T p / (n * F)) {T p : ℝ}
    (hgibbs : HasDerivAt (fun p => dG T p) dV p) :
    HasDerivAt (fun p => E T p) (-(dV / (n * F))) p := by
  simp_rw [hE]
  apply (hgibbs.neg.div (hasDerivAt_const p (n * F)) hnF).congr_deriv
  simp [sq, mul_div_mul_right _ _ hnF, neg_div]

theorem nernst_strictMono_in_E0 {R T n F : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) {Q : ℝ}
    (hQ : 0 < Q) {E₁ E₂ : ℝ} (h : E₁ < E₂) : nernst E₁ R T n F Q < nernst E₂ R T n F Q := by
  exact nernst_lt_nernst_of_E0 hR hT hn hF hQ h

theorem nernst_additive_in_log {E0 R T n F Q₁ Q₂ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hn : 0 < n) (_hF : 0 < F) (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) :
    nernst E0 R T n F (Q₁ * Q₂) = nernst E0 R T n F Q₁ + nernst E0 R T n F Q₂ - E0 := by
  rw [nernst, Real.log_mul h₁.ne' h₂.ne']
  unfold nernst
  ring

theorem nernst_le_standard_of_quotient_ge_one {E0 R T n F Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ : 0 < Q) (hQ1 : 1 ≤ Q) :
    nernst E0 R T n F Q ≤ E0 := by
  exact sub_le_self _ (mul_nonneg (div_pos (mul_pos hR hT) (mul_pos hn hF)).le
    ((Real.log_nonneg_iff hQ).2 hQ1))

/-- The Nernst correction has the logarithmic form and the equilibrium constant is positive. -/
theorem nernstEquationData_bridge (M : NernstEquationData) :
    0 < nernstSlope M.R M.T M.n M.F ∧
      nernst M.E0 M.R M.T M.n M.F M.Q - M.E0 =
        -(M.R * M.T / (M.n * M.F)) * Real.log M.Q ∧
      0 < equilibriumConstantFromE0 M.E0 M.R M.T M.n M.F := by
  refine ⟨nernst_slope_pos M.R_pos M.T_pos M.n_pos M.F_pos, ?_, Real.exp_pos _⟩
  rw [nernst_eq_standard_add_log_inv M.R_pos M.T_pos M.n_pos M.F_pos M.Q_pos, one_div, Real.log_inv]
  ring

/-- Standard reaction Gibbs energy `Δ_r G^0 = ∑_i ν_i μ_i^0`. -/
noncomputable def standardReactionGibbs {ι : Type*} [Fintype ι] (ν : ι → ℤ) (mu0 : ι → ℝ) : ℝ :=
  Thermodynamics.stoichPotential (fun i (_ : Unit) => ν i) mu0 ()

/-- Reaction Gibbs energy `Δ_r G = ∑_i ν_i μ_i`. -/
noncomputable def reactionGibbs {ι : Type*} [Fintype ι] (ν : ι → ℤ) (mu : ι → ℝ) : ℝ :=
  Thermodynamics.stoichPotential (fun i (_ : Unit) => ν i) mu ()

private theorem idealCellPotential {ι : Type*} [Fintype ι] {ν : ι → ℤ} {mu0 a : ι → ℝ}
    {R T n F : ℝ} (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F)
    (ha : ∀ i, 0 < a i) :
    cellPotentialOfGibbs
        (reactionGibbs ν (fun i => ChemicalPotential.chemicalPotential (mu0 i) R T (a i))) n F =
      nernst (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F
        (ChemicalPotential.reactionQuotientInt a ν) := by
  have hG : reactionGibbs ν (fun i => ChemicalPotential.chemicalPotential (mu0 i) R T (a i)) =
      standardReactionGibbs ν mu0 +
        R * T * Real.log (ChemicalPotential.reactionQuotientInt a ν) := by
    rw [ChemicalPotential.reactionQuotientInt_eq_real a ν ha]
    exact ChemicalEquilibrium.reactionGibbs_eq (fun i => (ν i : ℝ)) mu0 a R T ha
  have hQ : 0 < ChemicalPotential.reactionQuotientInt a ν :=
    Finset.prod_pos (fun i _ => zpow_pos (ha i) _)
  rw [hG, ← nernst_eq_gibbs hR hT hn hF hQ]
  simp only [cellPotentialOfGibbs, neg_div]

/-- Electron electrochemical balance fixes the cathode potential relative to the anode. -/
theorem cellEMF_of_electrochem_balance {dG n F muE phiAlpha phiBeta : ℝ}
    (hn : 0 < n) (hF : 0 < F)
    (hbal : dG + n * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
      ElectrochemicalPotential.electrochem muE (-1) F phiBeta) = 0) :
    phiBeta - phiAlpha = cellPotentialOfGibbs dG n F := by
  unfold ElectrochemicalPotential.electrochem at hbal
  apply (eq_div_iff (mul_pos hn hF).ne').2
  linear_combination hbal

/-- Ideal chemical potentials and reversible electron balance give the Nernst equation. -/
theorem nernst_of_ideal_electrochem_balance {ι : Type*} [Fintype ι]
    {ν : ι → ℤ} {mu0 a : ι → ℝ} {R T n F muE phiAlpha phiBeta : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (ha : ∀ i, 0 < a i)
    (hbal : reactionGibbs ν (fun i => ChemicalPotential.chemicalPotential (mu0 i) R T (a i)) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F phiAlpha -
        ElectrochemicalPotential.electrochem muE (-1) F phiBeta) = 0) :
    phiBeta - phiAlpha =
      nernst (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F
        (ChemicalPotential.reactionQuotientInt a ν) := by
  exact (cellEMF_of_electrochem_balance hn hF hbal).trans
    (idealCellPotential hR hT hn hF ha)

/-- A common shift of both electrode potentials preserves the equilibrium EMF. -/
theorem nernst_gauge_invariant {ι : Type*} [Fintype ι]
    {ν : ι → ℤ} {mu0 a : ι → ℝ} {R T n F muE phiAlpha phiBeta c : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (ha : ∀ i, 0 < a i)
    (hbal : reactionGibbs ν (fun i => ChemicalPotential.chemicalPotential (mu0 i) R T (a i)) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F (phiAlpha + c) -
        ElectrochemicalPotential.electrochem muE (-1) F (phiBeta + c)) = 0) :
    phiBeta - phiAlpha =
      nernst (cellPotentialOfGibbs (standardReactionGibbs ν mu0) n F) R T n F
        (ChemicalPotential.reactionQuotientInt a ν) := by
  rw [ElectrochemicalPotential.electrochem_difference_shift_invariant] at hbal
  exact nernst_of_ideal_electrochem_balance hR hT hn hF ha hbal

/-- For positive electron stoichiometry, the Nernst potential characterizes zero entropy
production and separates forward from reverse net flux. -/
theorem nernst_of_openThermodynamics_zeroCurrent {X : Type*} [Fintype X]
    {N : Thermodynamics.OpenStoichiometry X Empty Unit}
    {K : Thermodynamics.PositiveKinetics X Unit}
    (L : Thermodynamics.LocalDetailedBalance N K)
    {x : X → ℝ} (hx : x ∈ K.domain)
    {mu0 a : X → ℝ} {R T F E : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) (hne : 0 < N.nuElectron ())
    (ha : ∀ i, 0 < a i)
    (hmuX : ∀ i, L.muX x i = ChemicalPotential.chemicalPotential (mu0 i) R T (a i) / (R * T))
    (hmuE : L.muElectron = F * E / (R * T)) :
    let Eeq := nernst
      (cellPotentialOfGibbs (standardReactionGibbs (fun i => N.nuX i ()) mu0)
        (N.nuElectron () : ℝ) F)
      R T (N.nuElectron () : ℝ) F (ChemicalPotential.reactionQuotientInt a (fun i => N.nuX i ()))
    (K.entropyProduction x = 0 ↔ E = Eeq) ∧
    (K.reverse () x < K.forward () x ↔ E < Eeq) := by
  intro Eeq
  have hn : 0 < (N.nuElectron () : ℝ) := by exact_mod_cast hne
  have hscale := div_pos (mul_pos hn hF) (mul_pos hR hT)
  have hlog : Real.log (K.forward () x / K.reverse () x) =
      ((N.nuElectron () : ℝ) * F / (R * T)) * (Eeq - E) := by
    rw [L.balance x hx (), Thermodynamics.OpenStoichiometry.externalAffinity]
    dsimp only [Eeq]
    rw [← idealCellPotential hR hT hn hF ha, cellPotentialOfGibbs, hmuE]
    simp [Thermodynamics.stoichPotential, reactionGibbs, hmuX, mul_div_assoc',
      ← Finset.sum_div]
    field_simp
    ring
  have hf := K.forward_pos x hx ()
  have hr := K.reverse_pos x hx ()
  rw [Real.log_div hf.ne' hr.ne'] at hlog
  constructor
  · rw [Thermodynamics.entropyProduction_eq_zero_iff K hx]
    refine Iff.trans ⟨(· ()), (fun h () => h)⟩ ?_
    calc
      K.forward () x = K.reverse () x ↔ Real.log (K.forward () x) = Real.log (K.reverse () x) :=
        (Real.log_injOn_pos.eq_iff hf hr).symm
      _ ↔ E = Eeq := by
        rw [← sub_eq_zero, hlog, mul_eq_zero, or_iff_right hscale.ne', sub_eq_zero, eq_comm]
  · calc
      K.reverse () x < K.forward () x ↔ Real.log (K.reverse () x) < Real.log (K.forward () x) :=
        (Real.log_lt_log_iff hr hf).symm
      _ ↔ E < Eeq := by rw [← sub_pos, hlog, mul_pos_iff_of_pos_left hscale, sub_pos]

/-- At zero cell potential, the positive reaction quotient equals the equilibrium constant. -/
theorem equilibriumConstant_of_zeroPotential {ι : Type*} [Fintype ι]
    {ν : ι → ℤ} {mu0 a : ι → ℝ} {R T n F muE phi : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (ha : ∀ i, 0 < a i)
    (hbal : reactionGibbs ν (fun i => ChemicalPotential.chemicalPotential (mu0 i) R T (a i)) +
      n * (ElectrochemicalPotential.electrochem muE (-1) F phi -
        ElectrochemicalPotential.electrochem muE (-1) F phi) = 0) :
    ChemicalPotential.reactionQuotientInt a ν =
      equilibriumConstantFromE0 (cellPotentialOfGibbs
          (standardReactionGibbs ν mu0) n F) R T n F := by
  have hQ : 0 < ChemicalPotential.reactionQuotientInt a ν :=
    Finset.prod_pos (fun i _ => zpow_pos (ha i) _)
  have hE := nernst_of_ideal_electrochem_balance hR hT hn hF ha hbal
  rw [sub_self] at hE
  have hlog := (nernst_eq_zero_iff hR hT hn hF hQ).mp hE.symm
  exact (Real.exp_log hQ).symm.trans (congrArg Real.exp hlog)

/-- The Gibbs energy temperature derivative gives the reversible cell enthalpy formula. -/
theorem gibbsHelmholtz_enthalpy_of_cellPotential {E dG : ℝ → ℝ} {n F T dS dE : ℝ}
    (hnF : n * F ≠ 0)
    (hE : ∀ t, E t = cellPotentialOfGibbs (dG t) n F)
    (hdG : HasDerivAt dG (-dS) T)
    (hdE : HasDerivAt E dE T) :
    dG T + T * dS = -n * F * (E T - T * dE) := by
  have hder : HasDerivAt E (dS / (n * F)) T := by
    rw [show E = (fun t => -dG t / (n * F)) from funext hE]
    simpa using hdG.neg.div_const (n * F)
  rw [hdE.unique hder, hE, cellPotentialOfGibbs]
  obtain ⟨hn, hF⟩ := mul_ne_zero_iff.mp hnF
  field_simp
  ring

/-- A two-species, two-electron reversible cell with unit rates, nonunit quotient
and equilibrium potential 1/2 realizes both balance laws at a state in the kinetic domain. -/
theorem firstPrinciples_nernst_witness :
    let ν : Bool → ℤ := fun i => if i then 1 else -1
    let mu0 : Bool → ℝ := fun i => if i then 0 else 2
    let a : Bool → ℝ := fun i => if i then Real.exp 1 else 1
    let mu := fun i => ChemicalPotential.chemicalPotential (mu0 i) 1 1 (a i)
    (∀ i, 0 < a i) ∧ standardReactionGibbs ν mu0 = -2 ∧
      ChemicalPotential.reactionQuotientInt a ν = Real.exp 1 ∧
      reactionGibbs ν mu = -1 ∧
      reactionGibbs ν mu + 2 * (ElectrochemicalPotential.electrochem 0 (-1) 1 0 -
        ElectrochemicalPotential.electrochem 0 (-1) 1 (1 / 2)) = 0 ∧
      (1 / 2 : ℝ) - 0 = cellPotentialOfGibbs (reactionGibbs ν mu) 2 1 ∧
      nernst 1 1 1 2 1 (ChemicalPotential.reactionQuotientInt a ν) = 1 / 2 ∧
      ∃ (N : Thermodynamics.OpenStoichiometry Bool Empty Unit)
        (K : Thermodynamics.PositiveKinetics Bool Unit)
        (L : Thermodynamics.LocalDetailedBalance N K),
        (∀ i, N.nuX i () = ν i) ∧ N.nuElectron () = 2 ∧ a ∈ K.domain ∧
        L.muX a = mu ∧ L.muElectron = 1 / 2 ∧ K.forward () a = 1 ∧ K.reverse () a = 1 ∧
        K.entropyProduction a = 0 := by
  intro ν mu0 a mu
  have ha : ∀ i, 0 < a i := by
    intro i
    cases i
    · exact zero_lt_one
    · exact Real.exp_pos _
  have hG : reactionGibbs ν mu = -1 := by
    norm_num [reactionGibbs, Thermodynamics.stoichPotential, Fintype.sum_bool,
      ν, mu, ChemicalPotential.chemicalPotential, mu0, a]
  have hbal : reactionGibbs ν mu + 2 * (ElectrochemicalPotential.electrochem 0 (-1) 1 0 -
      ElectrochemicalPotential.electrochem 0 (-1) 1 (1 / 2)) = 0 := by
    norm_num [hG, ElectrochemicalPotential.electrochem]
  have hQ : ChemicalPotential.reactionQuotientInt a ν = Real.exp 1 := by
    simp [ChemicalPotential.reactionQuotientInt, ν, a]
  refine ⟨ha, ?_, hQ, hG, hbal,
    cellEMF_of_electrochem_balance (by norm_num) one_pos hbal, ?_, ?_⟩
  · norm_num [standardReactionGibbs, Thermodynamics.stoichPotential, Fintype.sum_bool, ν, mu0]
  · norm_num [hQ, nernst]
  · let N : Thermodynamics.OpenStoichiometry Bool Empty Unit :=
      ⟨fun i _ => ν i, Empty.elim, fun _ => 2⟩
    let K : Thermodynamics.PositiveKinetics Bool Unit :=
      ⟨Set.univ, fun _ _ => 1, fun _ _ => 1, fun _ _ _ => zero_lt_one, fun _ _ _ => zero_lt_one⟩
    let L : Thermodynamics.LocalDetailedBalance N K := {
      muX := fun _ => mu
      muY := Empty.elim
      muElectron := 1 / 2
      balance := by
        intro x _ r
        change Real.log (1 / 1) = -reactionGibbs ν mu + N.externalAffinity _ (1 / 2) r
        norm_num [hG, Thermodynamics.OpenStoichiometry.externalAffinity,
            Thermodynamics.stoichPotential, N] }
    exact ⟨N, K, L, fun _ => rfl, rfl, Set.mem_univ _, rfl, rfl, rfl, rfl,
      (Thermodynamics.entropyProduction_eq_zero_iff K (Set.mem_univ _)).2 (fun _ => rfl)⟩

theorem nernstEquationData_nonempty : Nonempty NernstEquationData := by
  exact ⟨{
    E0 := 1
    R := 1
    T := 1
    n := 1
    F := 1
    Q := 2
    R_pos := one_pos
    T_pos := one_pos
    n_pos := one_pos
    F_pos := one_pos
    Q_pos := by norm_num }⟩

/-! ## Laws on the positive domain -/

/-- All expressions use the original functions. The cancellation identities also
characterize the potential and slope without division. -/
structure PhysicalLaws (E R T n F Q : ℝ) : Prop where
  denominators : R * T ≠ 0 ∧ n * F ≠ 0 ∧ Q ≠ 0
  slope : 0 < nernstSlope R T n F
  cancelSlope : nernstSlope R T n F * (n * F) = R * T
  balance : (E - nernst E R T n F Q) * (n * F) = R * T * Real.log Q
  inverse : nernst E R T n F Q = E + R * T / (n * F) * Real.log (1 / Q)
  unit : nernst E R T n F 1 = E
  concentration : nernst 0 R T n F Q = -(R * T / (n * F)) * Real.log Q
  product : ∀ q > 0, nernst E R T n F (Q * q) =
    nernst E R T n F Q + nernst E R T n F q - E
  gibbs : ∀ g, nernst (-(g / (n * F))) R T n F Q =
    cellPotentialOfGibbs (g + R * T * Real.log Q) n F
  zeroGibbs : cellPotentialOfGibbs 0 n F = 0
  zeroStandard : equilibriumConstantFromE0 0 R T n F = 1
  equilibrium : Real.log (equilibriumConstantFromE0 E R T n F) = n * F * E / (R * T)
  reversible : nernst E R T n F Q = 0 ↔ Q = equilibriumConstantFromE0 E R T n F
  quotientDerivative : HasDerivAt (nernst E R T n F) (-(R * T / (n * F)) / Q) Q
  negativeDerivative : deriv (nernst E R T n F) Q < 0
  thermalDerivative : HasDerivAt (fun t => nernst E R t n F Q) (-(R / (n * F)) * Real.log Q) T
  standardOrder : StrictMono fun e => nernst e R T n F Q
  quotientOrder : StrictAntiOn (nernst E R T n F) (Set.Ioi 0)

theorem physicalLaws (E : ℝ) {R T n F Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ : 0 < Q) :
    PhysicalLaws E R T n F Q := by
  have ht := mul_pos hR hT
  have hd := mul_pos hn hF
  refine ⟨⟨ht.ne', hd.ne', hQ.ne'⟩, div_pos ht hd, div_mul_cancel₀ _ hd.ne', ?_,
    nernst_eq_standard_add_log_inv hR hT hn hF hQ, nernst_at_unit_quotient hR hT hn hF,
    nernst_conc_cell hQ hd.ne',
    fun _ h => nernst_additive_in_log hR hT hn hF hQ h,
    fun _ => nernst_eq_gibbs hR hT hn hF hQ,
    cellPotentialOfGibbs_zero n F hn hF, equilibriumConstantFromE0_zero R T n F hR hT hn hF,
    equilibrium_constant_from_E0 hR hT hn hF, ?_, nernst_hasDerivAt_log hR hT hn hF hQ, ?_,
    nernst_temperature_slope hQ T hR hT hn hF,
    fun _ _ h => nernst_lt_nernst_of_E0 hR hT hn hF hQ h,
    nernst_strictAntiOn hR hT hn hF⟩
  · rw [nernst, sub_sub_cancel, mul_right_comm, div_mul_cancel₀ _ hd.ne']
  · rw [nernst_eq_zero_iff hR hT hn hF hQ,
      ← equilibrium_constant_from_E0 hR hT hn hF]
    exact Real.log_injOn_pos.eq_iff hQ
      (show 0 < equilibriumConstantFromE0 E R T n F from Real.exp_pos _)
  · rw [(nernst_hasDerivAt_log hR hT hn hF hQ).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos ht hd)) hQ

theorem modelLaws (M : NernstEquationData) : PhysicalLaws M.E0 M.R M.T M.n M.F M.Q :=
  physicalLaws M.E0 M.R_pos M.T_pos M.n_pos M.F_pos M.Q_pos

/-- The Gibbs derivative laws need only the charge denominator. -/
theorem PhysicalLaws.gibbsDerivatives {E R T n F Q : ℝ} (h : PhysicalLaws E R T n F Q)
    {V G : ℝ → ℝ → ℝ} {p S vol : ℝ} (hv : ∀ t x, V t x = -G t x / (n * F))
    (ht : HasDerivAt (fun t => G t p) (-S) T) (hp : HasDerivAt (G T) vol p) :
    HasDerivAt (fun t => V t p) (S / (n * F)) T ∧
      HasDerivAt (V T) (-(vol / (n * F))) p :=
  ⟨nernst_temperatureCoefficient_of_gibbs h.denominators.2.1 hv ht,
    nernst_pressureCoefficient_of_gibbs h.denominators.2.1 hv hp⟩

theorem PhysicalLaws.enthalpy {E R T n F Q : ℝ} (h : PhysicalLaws E R T n F Q)
    {V G : ℝ → ℝ} {S dV : ℝ}
    (hv : ∀ t, V t = cellPotentialOfGibbs (G t) n F)
    (hg : HasDerivAt G (-S) T) (hd : HasDerivAt V dV T) :
    G T + T * S = -n * F * (V T - T * dV) :=
  gibbsHelmholtz_enthalpy_of_cellPotential h.denominators.2.1 hv hg hd

/-- Illustrative two-electron cell with rounded SI constants and a 1.10 V standard EMF. -/
theorem standardCell :
    PhysicalLaws 1.10 8.314 298.15 2 96485 1 ∧
      0.012 < nernstSlope 8.314 298.15 2 96485 ∧
      nernstSlope 8.314 298.15 2 96485 < 0.013 ∧
      nernst 1.10 8.314 298.15 2 96485 1 = 1.10 := by
  refine ⟨physicalLaws _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos,
    ?_, ?_, nernst_at_unit_quotient (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    <;> norm_num [nernstSlope]

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Voltage correction for a positive multiplicative factor in the reaction quotient. -/
def quotientShift (θ : ThermalState) (f : FaradayConstant) (n : ℝ) (γ : PositiveActivity) :
    Quantity ElectricPotential :=
  let rt := (⟨θ.R⟩ : Quantity MolarEntropy) * (⟨θ.T⟩ : Quantity (base .temperature))
  Quantity.cast (by dim_eq)
    (-(rt / (n • (⟨f.F⟩ : Quantity MolarCharge))) * Quantity.log ⟨γ.a⟩)

/-- A factor above unity lowers the voltage for a positive electron number. -/
@[chemlib_simp] theorem quotientShift_value (θ : ThermalState) (f : FaradayConstant)
    (n : ℝ) (γ : PositiveActivity) :
    (quotientShift θ f n γ).value = -nernstSlope θ.R θ.T n f.F * Real.log γ.a := rfl

/-- Species activity coefficients contribute a signed stoichiometric log correction.
No prescription for the composition dependence of those coefficients is required. -/
theorem nernst_activity_correction {ι : Type*} [Fintype ι] (θ : ThermalState)
    (f : FaradayConstant) (E : Quantity ElectricPotential) (n : ℝ) (ν : ι → ℤ)
    (x γ : ι → PositiveActivity) :
    nernst E.value θ.R θ.T n f.F
        (ChemicalPotential.reactionQuotientInt (fun i => (γ i).a * (x i).a) ν) =
      nernst E.value θ.R θ.T n f.F
        (ChemicalPotential.reactionQuotientInt (fun i => (x i).a) ν) +
      ∑ i, (ν i : ℝ) * (quotientShift θ f n (γ i)).value := by
  unfold nernst
  rw [ChemicalPotential.log_reactionQuotientInt _ _ (fun i => mul_pos (γ i).a_pos (x i).a_pos),
    ChemicalPotential.log_reactionQuotientInt _ _ (fun i => (x i).a_pos)]
  have hlog (i : ι) := Real.log_mul (γ i).a_pos.ne' (x i).a_pos.ne'
  simp only [hlog, mul_add, Finset.sum_add_distrib, quotientShift_value, nernstSlope,
    Finset.mul_sum]
  have h (i : ι) : (ν i : ℝ) * (-(θ.R * θ.T / (n * f.F)) * Real.log (γ i).a) =
      -(θ.R * θ.T / (n * f.F) * ((ν i : ℝ) * Real.log (γ i).a)) := by ring
  simp_rw [h, Finset.sum_neg_distrib]
  ring

/-- The two-electron unit-quotient witness using the exact SI defining constants. -/
theorem twoElectronCellSI (E : Quantity ElectricPotential) (t : PositiveTemperature) :
    PhysicalLaws E.value gasConstant.value t.T 2 faradayConstant.value 1 ∧
      nernst E.value gasConstant.value t.T 2 faradayConstant.value 1 = E.value :=
  ⟨physicalLaws _ gasConstant_pos t.T_pos two_pos faradayConstant_pos one_pos,
    nernst_at_unit_quotient gasConstant_pos t.T_pos two_pos faradayConstant_pos⟩

end
open Chemlib.Foundations

/-- Voltage drop per unit log quotient. -/
noncomputable instance : LinearTransportLaw NernstEquationData where
  L s := nernstSlope s.R s.T s.n s.F
  J s x := nernstSlope s.R s.T s.n s.F * x
  nonneg s := (div_pos (mul_pos s.R_pos s.T_pos) (mul_pos s.n_pos s.F_pos)).le
  linear _ _ := rfl


/-- The potential shift opposes a positive log quotient. -/
theorem quotient_passivity (s : NernstEquationData) :
    0 ≤ Real.log s.Q * (s.E0 - nernst s.E0 s.R s.T s.n s.F s.Q) := by
  rw [nernst, sub_sub_cancel]
  exact LinearTransportLaw.dissipation_nonneg s _

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Molar energy of a one-volt electron transfer in kJ/mol. -/
theorem molar_electron_volt :
    toUnits kJPerMolScale (avogadroConstant * electronVolt) =
      96.4853321233100184 := by
  chemlib_convert

/-- Strict bounds for molar energy of a one-volt electron transfer in kJ/mol. -/
theorem molar_electron_volt_bounds :
    toUnits kJPerMolScale (avogadroConstant * electronVolt) ∈
      Set.Ioo 96.485 96.486 := by
  chemlib_interval

/-- Energy per particle in eV for one kJ/mol. -/
theorem particle_energy :
    toUnits evScale (kilojoulePerMole / avogadroConstant) =
      1 / 96.4853321233100184 := by
  chemlib_convert

/-- Strict bounds for energy per particle in eV for one kJ/mol. -/
theorem particle_energy_bounds :
    toUnits evScale (kilojoulePerMole / avogadroConstant) ∈
      Set.Ioo 0.01036 0.01037 := by
  chemlib_interval

end Chemlib.Electrochemistry.NernstEquation
