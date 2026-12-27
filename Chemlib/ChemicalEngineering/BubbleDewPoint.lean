/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.ChemicalPotential
/-! # Bubble and dew points of ideal mixtures
At a given temperature each pure liquid fixes its saturation pressure. The
liquid uses the pure-component (Raoult) activity convention. Partial pressures
obey Dalton's law. Temperature comparisons concern existing roots at the same
total pressure, with the same overall composition for the bubble/dew comparison.
Reference: Seader, Henley and Roper, Separation Process Principles, Ch. 4.

## ModelAssumptions

- **Premise structure**: `IsIdealVLEFromChemicalPotential` (13 fields) gives a
  `ModelAssumptions` record (5 data fields and 8 laws) with the same pressures and fractions.
- **Physical idealizations**: Each ideal liquid activity coefficient is one, so the liquid
  activity is `x i`. Ideal gas partial pressures sum to `P`, with vapor fraction
  `partialP i / P`. Calibration at pure saturation neglects the Poynting pressure correction
  to the liquid chemical potential.
- **Validity regime**: Temperature, gas constant, total pressure, reference pressures and
  saturation pressures are positive. Only components present in the liquid enter the
  logarithmic equilibrium law. An absent component has zero partial pressure by assumption.
- **Failure modes**: At zero total pressure Dalton’s equation cannot determine the vapor
  fractions. Nonunit liquid activity coefficients change the Raoult pressure relation.
- **Regime-independent results**: Summing component pressures is linear in the liquid fractions
  whenever the component pressures obey Raoult's law.
-/
@[expose] public section
namespace Chemlib.ChemicalEngineering.BubbleDewPoint

open Chemlib.Thermodynamics
open scoped BigOperators
open Chemlib.Foundations.Premises (GasConstant ThermalState)

noncomputable section

/-- Normalized liquid and vapor compositions satisfying Raoult’s and Dalton’s laws. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] where
  /-- Total pressure. -/
  P : ℝ
  /-- Liquid mole fractions. -/
  x : ι → ℝ
  /-- Vapor mole fractions. -/
  y : ι → ℝ
  /-- Pure-component saturation pressures. -/
  sat : ι → ℝ
  /-- Component partial pressures. -/
  partialP : ι → ℝ
  /-- Total pressure is positive. -/
  pressure_pos : 0 < P
  /-- Every saturation pressure is positive. -/
  sat_pos : ∀ i, 0 < sat i
  /-- Liquid mole fractions are nonnegative. -/
  liquid_nonneg : ∀ i, 0 ≤ x i
  /-- Vapor mole fractions are nonnegative. -/
  vapor_nonneg : ∀ i, 0 ≤ y i
  /-- Liquid mole fractions sum to one. -/
  liquid_sum : ∑ i, x i = 1
  /-- Vapor mole fractions sum to one. -/
  vapor_sum : ∑ i, y i = 1
  /-- Raoult's law relates partial pressure to liquid composition. -/
  raoult : ∀ i, partialP i = x i * sat i
  /-- Dalton's law relates partial pressure to vapor composition. -/
  dalton : ∀ i, partialP i = y i * P

/-- A binary mixture realizes the bubble and dew assumptions. -/
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) := by
  refine ⟨⟨3, fun _ => 1/2, fun i => if i then 2/3 else 1/3,
    fun i => if i then 4 else 2, fun i => if i then 2 else 1,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | (intro i; cases i <;> norm_num) | norm_num [Fintype.sum_bool]

variable {ι : Type*} [Fintype ι] (m : ModelAssumptions ι)

/-- Raoult and Dalton pressures agree for each component. -/
theorem component_balance (i : ι) : m.x i * m.sat i = m.y i * m.P :=
  (m.raoult i).symm.trans (m.dalton i)

/-- Total pressure is the liquid-weighted sum of saturation pressures. -/
theorem bubble_equation : ∑ i, m.x i * m.sat i = m.P := by
  simp only [component_balance m, ← Finset.sum_mul, m.vapor_sum, one_mul]

/-- Dividing partial pressure by saturation pressure recovers the liquid fraction. -/
theorem liquid_fraction (i : ι) : m.y i * m.P / m.sat i = m.x i := by
  rw [← component_balance m, mul_div_cancel_right₀ _ (m.sat_pos i).ne']

/-- The partial pressure ratios in the dew equation sum to one. -/
theorem dew_equation : ∑ i, m.y i * m.P / m.sat i = 1 := by
  simpa only [liquid_fraction m] using m.liquid_sum

/-- Pure and mixed phase equilibria with Dalton's pressure balance for an ideal vapor. -/
structure IsIdealVLEFromChemicalPotential {ι : Type*} [Fintype ι]
    (R T P : ℝ) (ref gas liq sat partialP x y : ι → ℝ) : Prop where
  /-- The gas constant is positive. -/
  R_pos : 0 < R
  /-- The absolute temperature is positive. -/
  T_pos : 0 < T
  /-- Total pressure is positive. -/
  pressure_pos : 0 < P
  /-- Every standard pressure is positive. -/
  ref_pos : ∀ i, 0 < ref i
  /-- Every saturation pressure is positive. -/
  sat_pos : ∀ i, 0 < sat i
  /-- Liquid mole fractions are nonnegative. -/
  liquid_nonneg : ∀ i, 0 ≤ x i
  /-- Liquid mole fractions sum to one. -/
  liquid_sum : ∑ i, x i = 1
  /-- No component contributes negative partial pressure. -/
  partialP_nonneg : ∀ i, 0 ≤ partialP i
  /-- Partial pressures sum to total pressure. -/
  partialP_sum : ∑ i, partialP i = P
  /-- Each vapor fraction is its share of the total pressure. -/
  vapor_def : ∀ i, y i = partialP i / P
  /-- Each pure component equilibrates at its saturation pressure. -/
  pure_equilibrium : ∀ i, ChemicalPotential.PhaseEquilibrium R T (gas i) (liq i) (sat i / ref i) 1
  /-- Present components equilibrate at positive partial pressure. -/
  mixture_equilibrium : ∀ i, 0 < x i → 0 < partialP i ∧
    ChemicalPotential.PhaseEquilibrium R T (gas i) (liq i) (partialP i / ref i) (x i)
  /-- An absent liquid component contributes no partial pressure. -/
  zero_component_partialP : ∀ i, x i = 0 → partialP i = 0

section PhaseEquilibrium

variable {R T P : ℝ} {ref gas liq sat partialP x y : ι → ℝ}

/-- The positive molar gas constant of the model. -/
def IsIdealVLEFromChemicalPotential.toGasConstant
    (h : IsIdealVLEFromChemicalPotential R T P ref gas liq sat partialP x y) : GasConstant :=
  ⟨R, h.R_pos⟩

/-- The absolute temperature and gas constant of the model. -/
def IsIdealVLEFromChemicalPotential.toThermalState
    (h : IsIdealVLEFromChemicalPotential R T P ref gas liq sat partialP x y) : ThermalState :=
  ⟨⟨T, h.T_pos⟩, h.toGasConstant⟩

/-- Construct a normalized model preserving every supplied pressure and composition. -/
theorem modelAssumptions_of_chemicalPotential
    (h : IsIdealVLEFromChemicalPotential R T P ref gas liq sat partialP x y) :
    ∃ m : ModelAssumptions ι,
      m.P = P ∧ m.x = x ∧ m.y = y ∧ m.sat = sat ∧ m.partialP = partialP := by
  refine ⟨⟨P, x, y, sat, partialP, h.pressure_pos, h.sat_pos, h.liquid_nonneg, ?_,
    h.liquid_sum, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    rw [h.vapor_def]
    exact div_nonneg (h.partialP_nonneg i) h.pressure_pos.le
  · simp_rw [h.vapor_def, ← Finset.sum_div, h.partialP_sum, div_self h.pressure_pos.ne']
  · intro i
    rcases (h.liquid_nonneg i).eq_or_lt with hx | hx
    · rw [h.zero_component_partialP i hx.symm, ← hx, zero_mul]
    · obtain ⟨hp, heq⟩ := h.mixture_equilibrium i hx
      exact ChemicalPotential.raoult_of_phaseEquilibrium h.R_pos h.T_pos (h.ref_pos i)
        (h.sat_pos i) hp hx (h.pure_equilibrium i) heq
  · intro i
    rw [h.vapor_def, div_mul_cancel₀ _ h.pressure_pos.ne']

/-- Pure saturation and mixture equilibrium imply both pressure equations. -/
theorem bubble_dew_of_chemicalPotential
    (h : IsIdealVLEFromChemicalPotential R T P ref gas liq sat partialP x y) :
    (∑ i, x i * sat i = P) ∧ (∑ i, y i * P / sat i = 1) := by
  obtain ⟨m, rfl, rfl, rfl, rfl, rfl⟩ := modelAssumptions_of_chemicalPotential h
  exact ⟨bubble_equation m, dew_equation m⟩

end PhaseEquilibrium

/-- Equal liquid fractions and unequal saturation pressures give vapor fractions 2/3 and 1/3. -/
theorem isIdealVLEFromChemicalPotential_witness :
    ∃ R T P ref gas liq sat partialP x y,
      IsIdealVLEFromChemicalPotential (ι := Bool) R T P ref gas liq sat partialP x y := by
  let sat : Bool → ℝ := fun i => if i then 4 else 2
  let p : Bool → ℝ := fun i => if i then 2 else 1
  refine ⟨1, 1, 3, sat, fun _ => 0, fun _ => 0, sat, p, fun _ => 1 / 2, fun i => p i / 3,
    one_pos, one_pos, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩ <;>
    first | (intro i; cases i <;> norm_num [sat, p, ChemicalPotential.PhaseEquilibrium,
      ChemicalPotential.chemicalPotential]) | norm_num [Fintype.sum_bool, p]

/-- The vapor-to-liquid fraction ratio equals saturation pressure over total pressure. -/
theorem distribution_ratio (i : ι) (hx : 0 < m.x i) : m.y i / m.x i = m.sat i / m.P := by
  apply (div_eq_div_iff hx.ne' m.pressure_pos.ne').2
  simpa only [mul_comm (m.sat i)] using (component_balance m i).symm

/-- Relative volatility is the ratio of the two saturation pressures. -/
theorem relative_volatility (i j : ι) (hi : 0 < m.x i) (hj : 0 < m.x j) :
    (m.y i / m.x i) / (m.y j / m.x j) = m.sat i / m.sat j := by
  rw [distribution_ratio m i hi, distribution_ratio m j hj]
  field_simp [m.pressure_pos.ne', (m.sat_pos j).ne']

/-- Binary bubble pressure at light-component liquid fraction x. -/
def bubblePressure (a b x : ℝ) : ℝ := x*a + (1-x)*b

/-- A binary mixture obeys the affine bubble-pressure formula. -/
theorem binary_bubble_pressure (n : ModelAssumptions Bool) :
    n.P = bubblePressure (n.sat true) (n.sat false) (n.x true) := by
  have h := n.liquid_sum
  rw [Fintype.sum_bool] at h
  rw [← bubble_equation n, Fintype.sum_bool, bubblePressure]
  rw [show 1 - n.x true = n.x false by linarith]

/-- Bubble pressure rises with the fraction of the more volatile component. -/
theorem bubble_pressure_strictMono {a b : ℝ} (h : b < a) :
    StrictMono (bubblePressure a b) := by
  intro x z hx
  unfold bubblePressure
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr h)]

/-- The vapor is enriched in the more volatile component of a binary mixture. -/
theorem light_enrichment (n : ModelAssumptions Bool) (h : n.sat false < n.sat true)
    (hx : 0 < n.x true) (hz : n.x true < 1) : n.x true < n.y true := by
  have hp := bubble_pressure_strictMono h hz
  simp only [bubblePressure, one_mul, sub_self, zero_mul, add_zero] at hp
  change bubblePressure _ _ (n.x true) < n.sat true at hp
  rw [← binary_bubble_pressure n] at hp
  apply (mul_lt_mul_iff_left₀ n.pressure_pos).mp
  rw [← component_balance n]
  exact mul_lt_mul_of_pos_left hp hx

variable {A B t : ℝ → ℝ} {P x : ℝ}

/-- Increasing both saturation pressures raises bubble pressure at fixed composition. -/
theorem bubble_pressure_temperature_strictMono (ha : StrictMono A) (hb : StrictMono B)
    (hx : x ∈ Set.Icc 0 1) : StrictMono (fun u => bubblePressure (A u) (B u) x) := by
  intro u v huv
  change x * A u + (1-x)*B u < x*A v + (1-x)*B v
  rcases eq_or_lt_of_le hx.1 with h | h
  · simp [← h, hb huv]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ha huv) h)
      (mul_le_mul_of_nonneg_left (hb huv).le (sub_nonneg.mpr hx.2))

/-- Strictly increasing saturation pressures give a unique bubble temperature. -/
theorem bubble_temperature_unique (ha : StrictMono A) (hb : StrictMono B)
    (hx : x ∈ Set.Icc 0 1) {u v : ℝ} (hu : bubblePressure (A u) (B u) x = P)
    (hv : bubblePressure (A v) (B v) x = P) : u = v :=
  (bubble_pressure_temperature_strictMono ha hb hx).injective (hu.trans hv.symm)

/-- Increasing the light fraction lowers bubble temperature at fixed pressure. -/
theorem bubble_temperature_strictAntiOn (ha : StrictMono A) (hb : StrictMono B)
    (hab : ∀ u, B u < A u)
    (root : ∀ z ∈ Set.Icc (0 : ℝ) 1, bubblePressure (A (t z)) (B (t z)) z = P) :
    StrictAntiOn t (Set.Icc 0 1) := by
  intro z hz w hw hzw
  by_contra! h
  have hc := bubble_pressure_strictMono (hab (t z)) hzw
  have ht := (bubble_pressure_temperature_strictMono ha hb hw).monotone h
  change bubblePressure _ _ w ≤ bubblePressure _ _ w at ht
  rw [root z hz] at hc
  rw [root w hw] at ht
  exact (not_lt_of_ge ht) hc

/-- Increasing the heavy fraction raises bubble temperature at fixed pressure. -/
theorem bubble_temperature_heavy_strictMonoOn (ha : StrictMono A) (hb : StrictMono B)
    (hab : ∀ u, B u < A u)
    (root : ∀ z ∈ Set.Icc (0 : ℝ) 1, bubblePressure (A (t z)) (B (t z)) z = P) :
    StrictMonoOn (fun w => t (1-w)) (Set.Icc 0 1) := by
  intro z hz w hw h
  apply bubble_temperature_strictAntiOn ha hb hab root
  · exact ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
  · exact ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  · linarith

/-- At the dew root the arithmetic bubble pressure is at least the harmonic
dew pressure. The difference after clearing denominators is a weighted square. -/
theorem dew_pressure_le_bubble_pressure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc 0 1) (dew : x * P / a + (1 - x) * P / b = 1) :
    P ≤ bubblePressure a b x := by
  field_simp [ha.ne', hb.ne'] at dew
  have hd : 0 < x*b + (1-x)*a := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · simpa [← h] using ha
    · exact add_pos_of_pos_of_nonneg (mul_pos h hb) (mul_nonneg (sub_nonneg.mpr hx.2) ha.le)
  apply (mul_le_mul_iff_left₀ hd).mp
  unfold bubblePressure
  nlinarith only [dew, mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg (a-b))]

/-- At equal composition and pressure the bubble temperature is at most the dew temperature. -/
theorem bubble_temperature_le_dew_temperature {u v : ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (hAv : 0 < A v) (hBv : 0 < B v) (hx : x ∈ Set.Icc 0 1)
    (bubble : bubblePressure (A u) (B u) x = P)
    (dew : x * P / A v + (1 - x) * P / B v = 1) : u ≤ v := by
  apply (bubble_pressure_temperature_strictMono ha hb hx).le_iff_le.mp
  change bubblePressure _ _ x ≤ bubblePressure _ _ x
  rw [bubble]
  exact dew_pressure_le_bubble_pressure hAv hBv hx dew

open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations.Premises

/-- The bubble sum fixes the ideal vapour molar volume through the thermal scale. -/
theorem bubble_sum_mul_volume (t : ThermalState) {V : ℝ} (hv : 0 < V)
    (hp : EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V = m.P) :
    (∑ i, m.x i * m.sat i) * V = t.R * t.T := by
  rw [bubble_equation, ← hp, idealGas_pressure_ofGasConstant]
  exact div_mul_cancel₀ _ hv.ne'

/-- The dew composition determines the ideal vapour volume by reciprocal saturation pressures. -/
theorem dew_volume (t : ThermalState) {V : ℝ} (hv : 0 < V)
    (hp : EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V = m.P) :
    V = (∑ i, m.y i / m.sat i) * (t.R * t.T) := by
  have h : (∑ i, m.y i / m.sat i) * m.P = 1 := by
    rw [Finset.sum_mul, ← dew_equation m]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← bubble_sum_mul_volume m t hv hp, bubble_equation, ← mul_assoc, h, one_mul]

/-- Distribution ratios grow linearly with ideal vapour volume at fixed saturation pressure. -/
theorem distribution_ratio_ideal_volume (t : ThermalState) {V : ℝ} (hv : 0 < V)
    (hp : EquationOfState.pressure (IdealGasEOS.ofGasConstant t.toGasConstant) t.T V = m.P)
    (i : ι) (hx : 0 < m.x i) :
    m.y i / m.x i = m.sat i * V / (t.R * t.T) := by
  rw [distribution_ratio m i hx, ← bubble_sum_mul_volume m t hv hp, bubble_equation]
  field_simp [m.pressure_pos.ne']

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Vapour mole fraction from partial and total pressures. -/
noncomputable def vapourFraction
    (partialP : Quantity Pressure) (totalP : Quantity Pressure) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (partialP / totalP)

/-- SI reading of vapour mole fraction from partial and total pressures. -/
@[chemlib_simp] theorem vapourFraction_value
    (partialP : Quantity Pressure) (totalP : Quantity Pressure) :
    (vapourFraction partialP totalP).value =
      partialP.value / totalP.value := by
  unfold vapourFraction
  chemlib_units

/-- Coherent unit conversion for vapour mole fraction from partial and total pressures. -/
@[chemlib_simp] theorem vapourFraction_toUnits (u : UnitScale)
    (partialP : Quantity Pressure) (totalP : Quantity Pressure) :
    toUnits u (vapourFraction partialP totalP) =
      toUnits u partialP / toUnits u totalP := by
  simp only [vapourFraction, toUnits_cast, toUnits_div]

open Chemlib.Foundations Chemlib.Thermodynamics

/-- A phase pressure supplies the denominator of Dalton's law in any coherent units. -/
theorem vapourFraction_phase {M S : Type*} [Fintype S] [ChemicalMixture M S]
    [ThermodynamicPhase M S] (phase : M) (p : Quantity Pressure) (u : UnitScale) :
    toUnits u p / toUnits u (ThermodynamicPhase.pressureQuantity phase) =
      (vapourFraction p (ThermodynamicPhase.pressureQuantity phase)).value := by
  chemlib_simp_all

/-- At fixed composition, the binary bubble pressure scales with the saturation pressures. -/
theorem bubblePressure_in_units (u : UnitScale) (a b : Quantity Pressure) (x : ℝ) :
    toUnits u (x • a + (1 - x) • b) = bubblePressure (toUnits u a) (toUnits u b) x := by
  rw [toUnits_add, toUnits_smul, toUnits_smul]
  rfl

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Standard atmosphere expressed in bar. -/
theorem atmosphere_in_bar :
    toUnits barScale standardAtmosphere =
      1.01325 := by
  chemlib_convert

/-- Strict bounds for standard atmosphere expressed in bar. -/
theorem atmosphere_in_bar_bounds :
    toUnits barScale standardAtmosphere ∈
      Set.Ioo 1.013 1.014 := by
  chemlib_interval

/-- Reference bar expressed in atmospheres. -/
theorem bar_in_atmospheres :
    toUnits atmScale barPressure =
      1 / 1.01325 := by
  chemlib_convert

/-- Strict bounds for reference bar expressed in atmospheres. -/
theorem bar_in_atmospheres_bounds :
    toUnits atmScale barPressure ∈
      Set.Ioo 0.9869 0.987 := by
  chemlib_interval

end Chemlib.ChemicalEngineering.BubbleDewPoint

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.ChemicalEngineering

variable {S : Type*} [Fintype S]

/-- An ideal liquid whose composition matches a measured vapor equilibrium. -/
structure RaoultVLEMixture (S : Type*) [Fintype S] extends IdealMixtureState S where
  /-- Component saturation pressures and equilibrium compositions. -/
  vle : BubbleDewPoint.ModelAssumptions S
  /-- The liquid composition agrees with the normalized species amounts. -/
  composition : ∀ i, vle.x i = amount i / ∑ j, amount j

/-- Ideal liquid activities. -/
instance : ChemicalMixture (RaoultVLEMixture S) S :=
  ChemicalMixture.comap RaoultVLEMixture.toIdealMixtureState

/-- The same partial pressure satisfies Raoult and Dalton laws. -/
theorem RaoultVLEMixture.raoult (m : RaoultVLEMixture S) (i : S) :
    activity m i * m.vle.sat i = m.vle.y i * m.vle.P := by
  rw [← m.vle.dalton, m.vle.raoult, m.composition]
  rfl

end Chemlib.Bridges

end
