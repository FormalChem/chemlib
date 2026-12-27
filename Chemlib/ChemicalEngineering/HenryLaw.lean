/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Thermodynamics.GibbsDuhem
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Henry's law for a dilute solute

The two amount coordinates count one nonreacting solute in the gas and liquid.
An ideal gas has activity p/pRef. The liquid activity is gamma*x on the
infinite-dilution standard state, where gamma tends to one. Standard potentials
and the reference pressure are independent of composition. No reaction or
salt-dependent standard state is included.

For H in pressure per mole fraction, the positive sign in the temperature law
uses the heat released on dissolution (gas enthalpy minus liquid enthalpy).
The signed enthalpy change for transfer from gas to liquid has the opposite sign.
Reference: Seader, Henley and Roper, Separation Process Principles, 3rd ed., Ch. 2.

## ModelAssumptions

- **Dimensions and positivity**: Inherited from `ThermalState`: molar gas constant `R`
  (`J·mol⁻¹·K⁻¹`, `R_pos : 0 < R`) and absolute temperature `T` (`K`, `T_pos : 0 < T`); local
  fields: internal energy `U` (`J`) at two-phase state `z`, pressures `pRef, p` (`Pa`,
  `pRef_pos : 0 < pRef`, `p_pos : 0 < p`), liquid mole fraction `x` (dimensionless,
  `x_pos : 0 < x`), and standard chemical potentials `gas, liq` (`J·mol⁻¹`). Separately,
  `pressure_eq_henry_mul_activity` accepts direct positivity hypotheses `hR, hT, hpRef, hp, ha`
  (for dimensionless liquid activity `a`) together with an explicit `Equilibrium` predicate rather
  than `HenryEquilibriumModel`.
- **Model choices**: Assumes a single nonreacting solute at a differentiable local minimum of `U`
  along `transferDirection` (`differentiable`, `minimum`) equilibrating between an ideal gas
  (`gas_model`, activity `p / pRef`) and an ideal-dilute liquid (`liquid_model`, unit activity
  coefficient so `a = x`) with composition-independent standard potentials and reference pressure;
  `modelAssumptions_bridge` derives `Equilibrium` via `stationary_iff_equal_potentials` and then
  applies `pressure_eq_henry_mul_activity` at `a = x`. For `0 < x ≤ 1`,
  `NonIdealModelAssumptions` instead evaluates the liquid potential at `gamma * x` for any
  positive activity coefficient. The same minimum then gives `p / x = H * gamma`.
- **Validity window**: Controlled by the dimensionless liquid mole fraction `x` in the
  infinite-dilution limit `x → 0⁺` where the liquid activity coefficient `gamma(x) → 1`
  (`infinite_dilution_limit`), together with ideal-gas vapour behaviour. The nonideal bridge
  bounds mole fraction by one and imposes no empirical dilution or pressure cutoff.
- **Failure modes**: When finite-concentration liquid nonideality (`gamma ≠ 1`) violates
  `liquid_model`, the linear ideal-dilute laws `modelAssumptions_bridge` and `dilute_pressure`
  fail, and dropping `minimum` removes the link from `U` to phase equilibrium. However,
  `pressure_eq_henry_mul_activity` still holds for any positive liquid activity `a`,
  `infinite_dilution_limit` still recovers `henryConstant` as `x → 0⁺` whenever `gamma → 1`, and
  `stationary_iff_equal_potentials` and `log_henryConstant_hasDerivAt` remain valid independently
  of the ideal-dilute liquid assumption.
- **Prerequisite structure**: `HenryEquilibriumModel` extends `ThermalState`.
  `NonIdealModelAssumptions` records the corresponding conditions at a given composition.
  Along a path with fixed standard states, `nonIdeal_infinite_dilution_limit` uses
  `gamma → 1` to recover the Henry slope.
- **Algebraic identities**: The sign, reference-pressure and logarithm rules for
  `henryConstant` also simplify the totalized expression at `R * T = 0`. Only positive
  `R` and `T` give the equilibrium interpretation.
-/
@[expose] public section
namespace Chemlib.ChemicalEngineering.HenryLaw

open Chemlib.Foundations.Premises

open Chemlib.Thermodynamics
open Chemlib.Thermodynamics.GibbsDuhem Filter Topology
noncomputable section

/-- At fixed entropy and volume, move one mole from liquid (false) to gas (true). -/
def transferDirection : State Bool := (0, 0, fun gas => if gas then 1 else -1)

/-- Stationarity for this exchange is equivalent to equality of the two chemical potentials. -/
theorem stationary_iff_equal_potentials (U : State Bool → ℝ) (z : State Bool) :
    fderiv ℝ U z transferDirection = 0 ↔
      (intensiveVariables U z).2.2 true = (intensiveVariables U z).2.2 false := by
  rw [internalEnergy_fderiv_apply, intensiveResidual_apply]
  simp [transferDirection, ← sub_eq_add_neg, sub_eq_zero]

/-- Equilibrium between an ideal gas and a liquid of activity a. -/
def Equilibrium (R T pRef gas liq p a : ℝ) : Prop :=
  ChemicalPotential.PhaseEquilibrium R T gas liq (p / pRef) a

/-- Standard-state pressure scale obtained by exponentiating the reduced potential gap. -/
def henryConstant (R T pRef gas liq : ℝ) : ℝ :=
  pRef * ChemicalPotential.partitionConstant R T gas liq

variable {R T pRef gas liq p a x : ℝ}

/-- A positive reference pressure gives a positive Henry constant. -/
theorem henryConstant_pos (hpRef : 0 < pRef) : 0 < henryConstant R T pRef gas liq :=
  mul_pos hpRef (Real.exp_pos _)

/-- The formula vanishes at zero reference pressure. -/
@[simp, chemlib_simp]
theorem henryConstant_zero_pRef : henryConstant R T 0 gas liq = 0 := by
  simp [henryConstant]

/-- Equal standard potentials reduce the Henry constant to the reference pressure. -/
@[simp, chemlib_simp]
theorem henryConstant_self_potential : henryConstant R T pRef gas gas = pRef := by
  simp [henryConstant, ChemicalPotential.partitionConstant]

/-- Increasing the reference pressure cannot decrease the Henry constant. -/
@[gcongr]
theorem henryConstant_le_henryConstant_of_pRef {pRef₁ pRef₂ : ℝ} (h : pRef₁ ≤ pRef₂) :
    henryConstant R T pRef₁ gas liq ≤ henryConstant R T pRef₂ gas liq :=
  mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The Henry constant increases strictly with reference pressure. -/
@[gcongr]
theorem henryConstant_lt_henryConstant_of_pRef {pRef₁ pRef₂ : ℝ} (h : pRef₁ < pRef₂) :
    henryConstant R T pRef₁ gas liq < henryConstant R T pRef₂ gas liq :=
  mul_lt_mul_of_pos_right h (Real.exp_pos _)

/-- The Henry constant is nondecreasing in the liquid standard potential. -/
@[gcongr]
theorem henryConstant_le_henryConstant_of_liq {liq₁ liq₂ : ℝ}
    (hpRef : 0 ≤ pRef) (hRT : 0 < R * T) (h : liq₁ ≤ liq₂) :
    henryConstant R T pRef gas liq₁ ≤ henryConstant R T pRef gas liq₂ := by
  unfold henryConstant ChemicalPotential.partitionConstant
  gcongr

/-- The Henry constant is nonincreasing in the gas standard potential. -/
@[gcongr]
theorem henryConstant_le_henryConstant_of_gas {gas₁ gas₂ : ℝ}
    (hpRef : 0 ≤ pRef) (hRT : 0 < R * T) (h : gas₂ ≤ gas₁) :
    henryConstant R T pRef gas₁ liq ≤ henryConstant R T pRef gas₂ liq := by
  unfold henryConstant ChemicalPotential.partitionConstant
  gcongr

/-- The log Henry constant separates reference pressure and transfer energy. -/
@[chemlib_simp]
theorem log_henryConstant (hpRef : 0 < pRef) :
    Real.log (henryConstant R T pRef gas liq) = Real.log pRef + (liq - gas) / (R * T) := by
  rw [henryConstant, ChemicalPotential.partitionConstant,
    Real.log_mul hpRef.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Equilibrium fixes the log activity difference by the standard potential gap. -/
theorem equilibrium_log_activity_gap (hR : 0 < R) (hT : 0 < T)
    (heq : Equilibrium R T pRef gas liq p a) :
    Real.log (p / pRef) - Real.log a = (liq - gas) / (R * T) :=
  ChemicalPotential.log_activity_ratio_of_phaseEquilibrium hR hT heq

/-- Equilibrium pressure equals the Henry constant times liquid activity. -/
theorem pressure_eq_henry_mul_activity (hR : 0 < R) (hT : 0 < T)
    (hpRef : 0 < pRef) (hp : 0 < p) (ha : 0 < a) (heq : Equilibrium R T pRef gas liq p a) :
    p = henryConstant R T pRef gas liq * a :=
  ChemicalPotential.idealGasLiquid_law hR hT hpRef hp ha heq

/-- The exact ideal-dilute law uses mole fraction as the liquid activity. -/
theorem dilute_pressure (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (heq : Equilibrium R T pRef gas liq p x) :
    p / x = henryConstant R T pRef gas liq :=
  (div_eq_iff hx.ne').2 (pressure_eq_henry_mul_activity hR hT hpRef hp hx heq)

/-- The pressure-to-activity ratio agrees across equilibrium states. -/
theorem henry_ratio_independent {q y : ℝ} (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (hq : 0 < q) (hy : 0 < y)
    (h₁ : Equilibrium R T pRef gas liq p x) (h₂ : Equilibrium R T pRef gas liq q y) :
    p / x = q / y :=
  (dilute_pressure hR hT hpRef hp hx h₁).trans (dilute_pressure hR hT hpRef hq hy h₂).symm

/-- Increasing dilute activity raises the equilibrium pressure. -/
theorem dilute_pressure_increasing {q y : ℝ} (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (hx : 0 < x) (hq : 0 < q) (hxy : x < y)
    (h₁ : Equilibrium R T pRef gas liq p x) (h₂ : Equilibrium R T pRef gas liq q y) :
    p < q := by
  rw [pressure_eq_henry_mul_activity hR hT hpRef hp hx h₁,
    pressure_eq_henry_mul_activity hR hT hpRef hq (hx.trans hxy) h₂]
  exact mul_lt_mul_of_pos_left hxy (henryConstant_pos hpRef)

/-- Nonideal liquid activities recover the same pressure slope at infinite dilution. -/
theorem infinite_dilution_limit (P gamma : ℝ → ℝ) (hR : 0 < R) (hT : 0 < T)
    (hpRef : 0 < pRef) (hgamma : Tendsto gamma (𝓝[>] 0) (𝓝 1))
    (heq : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < P y ∧ 0 < gamma y ∧
      Equilibrium R T pRef gas liq (P y) (gamma y * y)) :
    Tendsto (fun y => P y / y) (𝓝[>] 0) (𝓝 (henryConstant R T pRef gas liq)) := by
  have hlim := (tendsto_const_nhds (x := henryConstant R T pRef gas liq)).mul hgamma
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [heq, self_mem_nhdsWithin] with y h hy
  have hy' : 0 < y := hy
  rw [pressure_eq_henry_mul_activity hR hT hpRef h.1 (mul_pos h.2.1 hy') h.2.2, ← mul_assoc,
    mul_div_cancel_right₀ _ hy'.ne']

/-- A standard partial molar enthalpy from potential and its isobaric temperature derivative. -/
def standardEnthalpy (mu slope T : ℝ) : ℝ := mu - T * slope

variable {G L : ℝ → ℝ} {g' l' : ℝ}

/-- Temperature derivative from the two standard potentials at fixed reference pressure. -/
theorem log_henryConstant_hasDerivAt (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hg : HasDerivAt G g' T) (hl : HasDerivAt L l' T) :
    HasDerivAt (fun t => Real.log (henryConstant R t pRef (G t) (L t)))
      ((standardEnthalpy (G T) g' T - standardEnthalpy (L T) l' T) / (R * T ^ 2)) T := by
  simp only [log_henryConstant hpRef]
  apply (((hl.sub hg).div ((hasDerivAt_id T).const_mul R) (mul_pos hR hT).ne').const_add
    (Real.log pRef)).congr_deriv
  dsimp [standardEnthalpy]
  field_simp
  ring

/-- The pressure-form constant has negative log slope for endothermic gas-to-liquid transfer. -/
theorem log_henryConstant_deriv_of_solution_enthalpy {deltaH : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef) (hg : HasDerivAt G g' T)
    (hl : HasDerivAt L l' T)
    (hsol : deltaH = standardEnthalpy (L T) l' T - standardEnthalpy (G T) g' T) :
    deriv (fun t => Real.log (henryConstant R t pRef (G t) (L t))) T =
      -deltaH / (R * T ^ 2) := by
  rw [(log_henryConstant_hasDerivAt hR hT hpRef hg hl).deriv, hsol, neg_sub]

variable {liqA liqB xA xB : ℝ}

/-- Both phases equilibrate with the same gas. The coefficient is xB/xA. -/
theorem distribution_eq_henry_ratio (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (ha : 0 < xA) (hb : 0 < xB)
    (hA : Equilibrium R T pRef gas liqA p xA) (hB : Equilibrium R T pRef gas liqB p xB) :
    xB / xA = henryConstant R T pRef gas liqA / henryConstant R T pRef gas liqB := by
  apply (div_eq_div_iff ha.ne' (henryConstant_pos hpRef).ne').2
  rw [mul_comm xB, ← pressure_eq_henry_mul_activity hR hT hpRef hp hb hB,
    pressure_eq_henry_mul_activity hR hT hpRef hp ha hA]

/-- The distribution ratio between two liquids is independent of gas pressure. -/
theorem distribution_independent {q yA yB : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hpRef : 0 < pRef) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < xA) (hb : 0 < xB) (hc : 0 < yA) (hd : 0 < yB)
    (hA : Equilibrium R T pRef gas liqA p xA) (hB : Equilibrium R T pRef gas liqB p xB)
    (hC : Equilibrium R T pRef gas liqA q yA) (hD : Equilibrium R T pRef gas liqB q yB) :
    xB / xA = yB / yA :=
  (distribution_eq_henry_ratio hR hT hpRef hp ha hb hA hB).trans
    (distribution_eq_henry_ratio hR hT hpRef hq hc hd hC hD).symm

/-- The distribution ratio is the exponential of the scaled transfer potential. -/
theorem distribution_eq_exp_transfer (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hp : 0 < p) (ha : 0 < xA) (hb : 0 < xB)
    (hA : Equilibrium R T pRef gas liqA p xA) (hB : Equilibrium R T pRef gas liqB p xB) :
    xB / xA = Real.exp ((liqA - liqB) / (R * T)) := by
  rw [distribution_eq_henry_ratio hR hT hpRef hp ha hb hA hB]
  simp only [henryConstant, ChemicalPotential.partitionConstant,
    mul_div_mul_left _ _ hpRef.ne', ← Real.exp_sub, ← sub_div]
  ring_nf

/-- The heat released on dissolution gives the positive-sign temperature law. -/
theorem log_henryConstant_deriv_of_heat_released {heat : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef) (hg : HasDerivAt G g' T)
    (hl : HasDerivAt L l' T)
    (hheat : heat = standardEnthalpy (G T) g' T - standardEnthalpy (L T) l' T) :
    deriv (fun t => Real.log (henryConstant R t pRef (G t) (L t))) T = heat / (R * T ^ 2) := by
  rw [hheat, (log_henryConstant_hasDerivAt hR hT hpRef hg hl).deriv]

/-- An ideal-dilute pair at a differentiable local energy minimum for solute exchange. -/
structure HenryEquilibriumModel extends ThermalState where
  /-- Internal energy as a function of thermodynamic state. -/
  U : State Bool → ℝ
  /-- Reference state for the transfer variation. -/
  z : State Bool
  /-- Internal energy is differentiable at the reference state. -/
  differentiable : DifferentiableAt ℝ U z
  /-- Infinitesimal solute exchange has a local energy minimum at zero transfer. -/
  minimum : IsLocalMin (fun e : ℝ => U (z + e • transferDirection)) 0
  /-- Gas standard pressure. -/
  pRef : ℝ
  /-- Gas partial pressure. -/
  p : ℝ
  /-- Liquid solute mole fraction. -/
  x : ℝ
  /-- Standard gas chemical potential. -/
  gas : ℝ
  /-- Standard liquid chemical potential. -/
  liq : ℝ
  /-- The standard pressure is positive. -/
  pRef_pos : 0 < pRef
  /-- The solute has positive partial pressure. -/
  p_pos : 0 < p
  /-- Solute is present in the liquid. -/
  x_pos : 0 < x
  /-- Gas chemical potential uses pressure relative to the standard state. -/
  gas_model : (intensiveVariables U z).2.2 true =
    ChemicalPotential.chemicalPotential gas R T (p / pRef)
  /-- Liquid chemical potential uses mole fraction as activity. -/
  liquid_model : (intensiveVariables U z).2.2 false =
    ChemicalPotential.chemicalPotential liq R T x

private theorem equilibrium_of_minimum {U : State Bool → ℝ} {z : State Bool}
    (hd : DifferentiableAt ℝ U z) (hm : IsLocalMin (fun e : ℝ => U (z + e • transferDirection)) 0)
    (hg : (intensiveVariables U z).2.2 true =
      ChemicalPotential.chemicalPotential gas R T (p / pRef))
    (hl : (intensiveVariables U z).2.2 false = ChemicalPotential.chemicalPotential liq R T a) :
    Equilibrium R T pRef gas liq p a := by
  have hpath : HasDerivAt (fun e : ℝ => z + e • transferDirection) transferDirection 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const transferDirection).const_add z)
  have hs := hm.hasDerivAt_eq_zero (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp))
  exact hg.symm.trans (((stationary_iff_equal_potentials U z).mp hs).trans hl)

/-- A local transfer minimum implies the ideal-dilute pressure law. -/
theorem modelAssumptions_bridge (m : HenryEquilibriumModel) :
    m.p = henryConstant m.R m.T m.pRef m.gas m.liq * m.x :=
  pressure_eq_henry_mul_activity m.R_pos m.T_pos m.pRef_pos m.p_pos m.x_pos
    (equilibrium_of_minimum m.differentiable m.minimum m.gas_model m.liquid_model)

/-- A local energy minimum with liquid activity `gamma * x` on the Henry standard state.
The energy and reference state may vary with composition along a dilution path. -/
structure NonIdealModelAssumptions (R T pRef gas liq p x gamma : ℝ) : Prop where
  /-- The gas constant is positive. -/
  R_pos : 0 < R
  /-- The absolute temperature is positive. -/
  T_pos : 0 < T
  /-- The standard pressure is positive. -/
  pRef_pos : 0 < pRef
  /-- Solute partial pressure is positive. -/
  p_pos : 0 < p
  /-- The liquid contains solute. -/
  x_pos : 0 < x
  /-- The mole fraction is at most one. -/
  x_le_one : x ≤ 1
  /-- The activity coefficient is positive. -/
  gamma_pos : 0 < gamma
  /-- An energy minimum realizes the two chemical potentials at this composition. -/
  realization : ∃ (U : State Bool → ℝ) (z : State Bool), DifferentiableAt ℝ U z ∧
    IsLocalMin (fun e : ℝ => U (z + e • transferDirection)) 0 ∧
    (intensiveVariables U z).2.2 true = ChemicalPotential.chemicalPotential gas R T (p / pRef) ∧
    (intensiveVariables U z).2.2 false = ChemicalPotential.chemicalPotential liq R T (gamma * x)

/-- The local minimum gives phase equilibrium and the finite-composition pressure ratio. -/
theorem nonIdeal_bridge {gamma : ℝ} (m : NonIdealModelAssumptions R T pRef gas liq p x gamma) :
    Equilibrium R T pRef gas liq p (gamma * x) ∧
      p / x = henryConstant R T pRef gas liq * gamma := by
  obtain ⟨U, z, hd, hm, hg, hl⟩ := m.realization
  have he := equilibrium_of_minimum hd hm hg hl
  refine ⟨he, (div_eq_iff m.x_pos.ne').mpr ?_⟩
  rw [mul_assoc]
  exact pressure_eq_henry_mul_activity m.R_pos m.T_pos m.pRef_pos m.p_pos
    (mul_pos m.gamma_pos m.x_pos) he

/-- At fixed standard states a family of local minima recovers Henry's slope as `gamma → 1`. -/
theorem nonIdeal_infinite_dilution_limit (P gamma : ℝ → ℝ)
    (hgamma : Tendsto gamma (𝓝[>] 0) (𝓝 1))
    (hm : ∀ᶠ y in 𝓝[>] (0 : ℝ), NonIdealModelAssumptions R T pRef gas liq (P y) y (gamma y)) :
    Tendsto (fun y => P y / y) (𝓝[>] 0) (𝓝 (henryConstant R T pRef gas liq)) := by
  obtain ⟨_, m⟩ := hm.exists
  exact infinite_dilution_limit P gamma m.R_pos m.T_pos m.pRef_pos hgamma
    (hm.mono fun _ h => ⟨h.p_pos, h.gamma_pos, (nonIdeal_bridge h).1⟩)

private def idealWitness : HenryEquilibriumModel := by
  let z : State Bool := (1, 1, fun _ => 1)
  let rest := ContinuousLinearMap.snd ℝ ℝ (ℝ × (Bool → ℝ))
  let base := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Bool → ℝ)) -
    (ContinuousLinearMap.fst ℝ ℝ (Bool → ℝ)).comp rest
  let gasAmount := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Bool → ℝ)).comp rest)
  let energy := fun q => base q + (gasAmount q - 1) ^ 2
  have hd : HasFDerivAt energy base z := by
    have hg := gasAmount.hasFDerivAt (x := z) |>.sub_const 1
    simpa [energy, pow_two, gasAmount, rest, z] using base.hasFDerivAt.fun_add (hg.fun_mul hg)
  refine { U := energy, z := z
           differentiable := hd.differentiableAt
           minimum := ?_
           R := 1, T := 1, pRef := 1, p := 1, x := 1 / 2
           gas := 0, liq := -Real.log (1 / 2)
           R_pos := zero_lt_one, T_pos := zero_lt_one, pRef_pos := zero_lt_one
           p_pos := zero_lt_one, x_pos := by norm_num
           gas_model := ?_, liquid_model := ?_ }
  · apply Filter.Eventually.of_forall
    intro e
    simpa [energy, base, gasAmount, rest, z, transferDirection] using sq_nonneg e
  · simp [intensiveVariables, hd.fderiv, base, rest, ChemicalPotential.chemicalPotential]
  · simp [intensiveVariables, hd.fderiv, base, rest, ChemicalPotential.chemicalPotential]

/-- An explicit ideal solution realizes the equilibrium assumptions. -/
theorem henryEquilibriumModel_nonempty : Nonempty HenryEquilibriumModel := ⟨idealWitness⟩

/-- At mole fraction one quarter and coefficient two the activity is one half,
and the pressure exceeds the prediction obtained by setting the coefficient to one. -/
theorem nonIdeal_witness :
    NonIdealModelAssumptions 1 1 1 0 (-Real.log (1 / 2)) 1 (1 / 4) 2 ∧
      henryConstant 1 1 1 0 (-Real.log (1 / 2)) * (1 / 4) < 1 := by
  have m : NonIdealModelAssumptions 1 1 1 0 (-Real.log (1 / 2)) 1 (1 / 4) 2 := by
    refine ⟨one_pos, one_pos, one_pos, one_pos, by norm_num, by norm_num, zero_lt_two,
      idealWitness.U, idealWitness.z, idealWitness.differentiable, idealWitness.minimum,
      idealWitness.gas_model, ?_⟩
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    exact idealWitness.liquid_model
  exact ⟨m, by linarith [(nonIdeal_bridge m).2]⟩

/-- Predicted pressure at a specified liquid activity. -/
def henryPressure (r : GasConstant) (t : PositiveTemperature) (pRef gas liq a : ℝ) : ℝ :=
  henryConstant r.R t.T pRef gas liq * a

/-- Normalizing the predicted pressure by activity recovers the Henry constant. -/
@[chemlib_simp]
theorem henryPressure_div_activity (r : GasConstant) (t : PositiveTemperature)
    (_hpRef : 0 < pRef) (ha : 0 < a) :
    henryPressure r t pRef gas liq a / a = henryConstant r.R t.T pRef gas liq :=
  mul_div_cancel_right₀ _ ha.ne'

/-- The pressure per unit activity at equilibrium is the Henry constant. -/
theorem pressure_div_activity_thermal (s : ThermalState) (hpRef : 0 < pRef)
    (hp : 0 < p) (ha : 0 < a) (heq : Equilibrium s.R s.T pRef gas liq p a) :
    p / a = henryConstant s.R s.T pRef gas liq :=
  (div_eq_iff ha.ne').mpr (pressure_eq_henry_mul_activity s.R_pos s.T_pos hpRef hp ha heq)

open Chemlib.Foundations.Premises Chemlib.SurfaceAndCatalysis.IsothermClass

/-- Unit-affinity sites in contact with a Henry-law liquid at fixed temperature. -/
structure HenrySite extends ThermalState where
  /-- Standard gas pressure. -/
  reference : ℝ
  /-- Gas standard chemical potential. -/
  gasPotential : ℝ
  /-- Liquid standard chemical potential. -/
  liquidPotential : ℝ
  /-- The reference pressure is positive. -/
  reference_pos : 0 < reference

/-- Matching standard potentials at unit reference pressure give unit Henry constant. -/
theorem henrySite_nonempty : Nonempty HenrySite :=
  ⟨⟨⟨⟨1, one_pos⟩, ⟨1, one_pos⟩⟩, 1, 0, 0, one_pos⟩⟩

/-- Henry pressure scale for unit liquid activity. -/
def HenrySite.H (m : HenrySite) : ℝ :=
  henryConstant m.R m.T m.reference m.gasPotential m.liquidPotential

/-- A Henry site uses the reciprocal Henry constant as its Langmuir affinity. -/
instance : AdsorptionIsotherm HenrySite :=
  AdsorptionIsotherm.comap fun m =>
    LangmuirSite.mk m.H⁻¹ (inv_pos.mpr (henryConstant_pos m.reference_pos))

/-- At equilibrium the occupied-to-vacant ratio equals dissolved activity. -/
theorem HenrySite.odds_eq_activity (m : HenrySite) (hp : 0 < p) (ha : 0 < a)
    (heq : Equilibrium m.R m.T m.reference m.gasPotential m.liquidPotential p a) :
    occupancyOdds m p = a := by
  have h : 0 < m.H := henryConstant_pos m.reference_pos
  have e : m.H * a = p :=
    (pressure_eq_henry_mul_activity m.R_pos m.T_pos m.reference_pos hp ha heq).symm
  exact (LangmuirSite.occupancyOdds_eq ⟨_, inv_pos.mpr h⟩ hp.le).trans
    (by rw [← e, inv_mul_cancel_left₀ h.ne'])

/-- Unit liquid activity gives half saturation at the Henry pressure. -/
theorem HenrySite.half_at_H (m : HenrySite) : IsHalfCoverage m m.H := by
  have h : 0 < m.H := henryConstant_pos m.reference_pos
  change IsHalfCoverage (LangmuirSite.mk _ (inv_pos.mpr h)) m.H
  simpa only [one_div, inv_inv] using
    (LangmuirSite.mk _ (inv_pos.mpr h)).halfCoverage_at_inv_K

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Partial pressure at a given dissolved activity. -/
noncomputable def henryPressureQuantity
    (constant : Quantity Pressure) (activity : Quantity Dimensionless) :
    Quantity Pressure :=
  Quantity.cast (by dim_eq) (constant * activity)

/-- SI reading of partial pressure at a given dissolved activity. -/
@[chemlib_simp] theorem henryPressureQuantity_value
    (constant : Quantity Pressure) (activity : Quantity Dimensionless) :
    (henryPressureQuantity constant activity).value =
      constant.value * activity.value := by
  unfold henryPressureQuantity
  chemlib_units

/-- Coherent unit conversion for partial pressure at a given dissolved activity. -/
@[chemlib_simp] theorem henryPressureQuantity_toUnits (u : UnitScale)
    (constant : Quantity Pressure) (activity : Quantity Dimensionless) :
    toUnits u (henryPressureQuantity constant activity) =
      toUnits u constant * toUnits u activity := by
  simp only [henryPressureQuantity, toUnits_cast, toUnits_mul]

/-- At ideal equilibrium the activity-normalized pressure recovers Henry's constant. -/
theorem henryConstant_of_equilibrium {R T ref gas liq : ℝ} (p : Quantity Pressure)
    (a : Quantity Dimensionless) (hR : 0 < R) (hT : 0 < T) (hr : 0 < ref)
    (hp : 0 < p.value) (ha : 0 < a.value)
    (he : Equilibrium R T ref gas liq p.value a.value) :
    Quantity.cast (by dim_eq) (p / a) =
      (⟨henryConstant R T ref gas liq⟩ : Quantity Pressure) := by
  apply Quantity.ext
  exact (div_eq_iff ha.ne').mpr (pressure_eq_henry_mul_activity hR hT hr hp ha he)

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- One thermochemical kcal/mol in kJ/mol. -/
theorem transfer_kcal :
    toUnits kJPerMolScale kilocaloriePerMole =
      4.184 := by
  chemlib_convert

/-- Strict bounds for one thermochemical kcal/mol in kJ/mol. -/
theorem transfer_kcal_bounds :
    toUnits kJPerMolScale kilocaloriePerMole ∈
      Set.Ioo 4.18 4.19 := by
  chemlib_interval

/-- One kJ/mol in thermochemical kcal/mol. -/
theorem transfer_kJ :
    toUnits kcalPerMolScale kilojoulePerMole =
      1 / 4.184 := by
  chemlib_convert

/-- Strict bounds for one kJ/mol in thermochemical kcal/mol. -/
theorem transfer_kJ_bounds :
    toUnits kcalPerMolScale kilojoulePerMole ∈
      Set.Ioo 0.239 0.240 := by
  chemlib_interval

end Chemlib.ChemicalEngineering.HenryLaw

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.ChemicalEngineering

/-- Ideal dilute liquid in equilibrium with a Henry-law gas. -/
structure HenryDiluteSolutionMixture extends HenryLaw.HenryEquilibriumModel where
  /-- The mixture contains solvent. -/
  dilute : x < 1
  /-- Total liquid moles. -/
  n : ℝ
  /-- The total amount is positive. -/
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
  HenryLaw.modelAssumptions_bridge m.toHenryEquilibriumModel

end Chemlib.Bridges

end
