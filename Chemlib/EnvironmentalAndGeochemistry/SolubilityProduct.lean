/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation
public import Chemlib.Kinetics.MassAction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
/-!
# Equilibrium of a sparingly soluble salt

## Physical scope

One mole of pure solid releases m moles of A and n moles of B. Activities
are free concentrations in standard concentration units in an ideal dilute
solution. A single added salt supplies an initial concentration c of B.
There is no hydrolysis, complexation, ion pairing or solid solution.
The solid has unit activity. Energies below are in units of RT at fixed
positive temperature. A negative precipitation Gibbs energy concerns the
thermodynamic direction, independently of nucleation kinetics.

Reference: Stumm and Morgan, Aquatic Chemistry, 3rd ed. (1996), Ch. 6.

## ModelAssumptions

- **Premise structure**: Positive stoichiometric counts and a positive solubility product.
- **Physical idealizations**: Free ion concentrations represent activities in standard units.
- **Validity regime**: The initial common-ion concentration is nonnegative in a dilute solution.
- **Failure modes**: Complex formation changes the free ion concentrations.
- **Regime-independent results**: The pure-water product identity holds for arbitrary real
  solubility inputs.
-/
@[expose] public section
namespace Chemlib.EnvironmentalAndGeochemistry.SolubilityProduct

noncomputable section

open scoped NNReal
open Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation (molarSolubility)

/-- The aqueous product complex of the mass-action reaction. -/
def ionProduct (m n : ℕ) (a b : ℝ) : ℝ :=
  Chemlib.Kinetics.monomial (fun i : Bool => if i then m else n)
    (fun i : Bool => if i then a else b)

/-- The mass-action monomial equals the product of the two concentration powers. -/
theorem ionProduct_eq (m n : ℕ) (a b : ℝ) :
    ionProduct m n a b = a ^ m * b ^ n := by
  simp [ionProduct, Chemlib.Kinetics.monomial]

/-- The pure solid contributes a factor of one to the dissolution flux. -/
theorem detailedBalance_iff {m n : ℕ} {a b kD kP : ℝ} (hp : 0 < kP) :
    kD = kP * ionProduct m n a b ↔ a ^ m * b ^ n = kD / kP := by
  rw [ionProduct_eq, eq_div_iff hp.ne', mul_comm kP, eq_comm]

/-- Ion product after dissolving s moles per unit volume into background c. -/
def dissolutionProduct (m n : ℕ) (c s : ℝ) : ℝ :=
  ionProduct m n (m * s) (n * s + c)

/-- In pure water the product is proportional to the total stoichiometric power of extent. -/
theorem pureWater_product (m n : ℕ) (s : ℝ) :
    dissolutionProduct m n 0 s = ((m : ℝ) ^ m * (n : ℝ) ^ n) * s ^ (m + n) := by
  simp only [dissolutionProduct, ionProduct_eq, add_zero, mul_pow, pow_add]
  ring

variable {m n : ℕ} {Ksp : ℝ}

/-- The ion product rises strictly with nonnegative dissolution extent. -/
theorem dissolutionProduct_strictMonoOn (hm : 0 < m) (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (dissolutionProduct m n c) (Set.Ici 0) := by
  intro s hs t _ hst
  change 0 ≤ s at hs
  have ht := hs.trans_lt hst
  simp only [dissolutionProduct, ionProduct_eq]
  apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hst.le (Nat.cast_nonneg m)) _
  · apply pow_lt_pow_left₀ _ (by positivity) hn.ne'
    exact add_lt_add_left (mul_lt_mul_of_pos_left hst (Nat.cast_pos.mpr hn)) _
  · positivity
  · positivity

variable (hm : 0 < m) (hn : 0 < n) (hK : 0 < Ksp)

include hm hn hK in
/-- Each nonnegative background concentration gives a unique positive saturation extent. -/
theorem existsUnique_solubility {c : ℝ} (hc : 0 ≤ c) :
    ∃! s : ℝ, 0 < s ∧ dissolutionProduct m n c s = Ksp := by
  let u := molarSolubility Ksp m n
  have hu : 0 < u := Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_pos
    hK hm hn
  have hwater :=
    Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation.ionProduct_eq hm hn
    (Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_rpow
        hK hm hn)
  have upper : Ksp ≤ dissolutionProduct m n c u := by
    rw [← hwater, dissolutionProduct, ionProduct_eq]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg (Nat.cast_nonneg m) hu.le) _)
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hu.le) (le_add_of_nonneg_right hc) n
  have atZero : dissolutionProduct m n c 0 = 0 := by
    simp [dissolutionProduct, ionProduct_eq, zero_pow hm.ne']
  have hcont : Continuous (dissolutionProduct m n c) := by
    unfold dissolutionProduct
    simp_rw [ionProduct_eq]
    fun_prop
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hu.le hcont.continuousOn
    (show Ksp ∈ Set.Icc (dissolutionProduct m n c 0) _ from ⟨atZero.le.trans hK.le, upper⟩)
  have hspos : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    exact hK.ne' (heq.symm.trans atZero))
  refine ⟨s, ⟨hspos, heq⟩, ?_⟩
  rintro t ⟨ht, hteq⟩
  exact (dissolutionProduct_strictMonoOn hm hn hc).injOn ht.le hspos.le
    (hteq.trans heq.symm)

/-- Equilibrium extent chosen from the unique positive root. -/
def solubility (c : ℝ≥0) : ℝ :=
  (existsUnique_solubility hm hn hK c.property).exists.choose

/-- The selected solubility is positive and attains the equilibrium ion product. -/
theorem solubility_spec (c : ℝ≥0) :
    0 < solubility hm hn hK c ∧ dissolutionProduct m n c (solubility hm hn hK c) = Ksp :=
  (existsUnique_solubility hm hn hK c.property).exists.choose_spec

/-- In pure water the solubility is the stoichiometric root of the scaled product. -/
theorem pureWater_solubility :
    solubility hm hn hK 0 = (Ksp / ((m : ℝ) ^ m * (n : ℝ) ^ n)) ^ (1 / ((m : ℝ) + n)) := by
  obtain ⟨hpos, heq⟩ := solubility_spec hm hn hK 0
  change dissolutionProduct m n 0 _ = Ksp at heq
  rw [pureWater_product, mul_comm] at heq
  apply Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_unique
    hK hm hn hpos
  exact (eq_div_iff (mul_pos (pow_pos (Nat.cast_pos.mpr hm) m)
    (pow_pos (Nat.cast_pos.mpr hn) n)).ne').2 heq

/-- Increasing the common-ion concentration strictly decreases solubility. -/
theorem solubility_strictAnti : StrictAnti (solubility hm hn hK) := by
  intro c d hcd
  obtain ⟨hs, heq⟩ := solubility_spec hm hn hK c
  obtain ⟨ht, hteq⟩ := solubility_spec hm hn hK d
  exact Chemlib.AnalyticalChemistry.SolubilityProductPrecipitation.commonIon_strictAnti_general
    (Ksp := Ksp) (c₀₁ := (c : ℝ)) (c₀₂ := (d : ℝ)) hm hn c.property hcd hs ht
    (by simpa only [dissolutionProduct, ionProduct_eq] using heq)
    (by simpa only [dissolutionProduct, ionProduct_eq] using hteq)

/-- A positive common-ion background lowers solubility below its pure-water value. -/
theorem commonIon_lt_pureWater {c : ℝ≥0} (hc : 0 < c) :
    solubility hm hn hK c < solubility hm hn hK 0 := solubility_strictAnti hm hn hK hc

/-- Standard Gibbs energy g refers to dissolution. For precipitation the
solid is formed and the two ideal ion chemical potentials are subtracted. -/
def precipitationGibbs (m n : ℕ) (g a b : ℝ) : ℝ :=
  -g - m * Real.log a - n * Real.log b

/-- Equilibrium constant from the standard dissolution Gibbs energy in units of RT. -/
def equilibriumConstant (g : ℝ) : ℝ := Real.exp (-g)

/-- Precipitation Gibbs energy is minus the logarithm of the saturation ratio. -/
theorem precipitationGibbs_eq_neg_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) :
    precipitationGibbs m n g a b = -Real.log (ionProduct m n a b / equilibriumConstant g) := by
  rw [ionProduct_eq, equilibriumConstant, Real.log_div (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (pow_pos ha m).ne' (pow_pos hb n).ne', Real.log_pow, Real.log_pow, Real.log_exp]
  unfold precipitationGibbs
  ring

/-- Precipitation lowers Gibbs energy exactly in a supersaturated solution. -/
theorem precipitation_favorable_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) :
    precipitationGibbs m n g a b < 0 ↔ equilibriumConstant g < ionProduct m n a b := by
  rw [precipitationGibbs_eq_neg_log_ratio ha hb, neg_lt_zero, equilibriumConstant, Real.log_pos_iff,
    one_lt_div (Real.exp_pos _)]
  rw [ionProduct_eq]
  positivity

/-- Zero precipitation Gibbs energy characterizes saturation. -/
theorem chemicalEquilibrium_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ) :
    precipitationGibbs m n g a b = 0 ↔ equilibriumConstant g = a ^ m * b ^ n := by
  rw [precipitationGibbs_eq_neg_log_ratio ha hb, ionProduct_eq, neg_eq_zero,
    ← Real.log_one, Real.log_injOn_pos.eq_iff, equilibriumConstant,
      div_eq_one_iff_eq (Real.exp_pos _).ne', eq_comm]
  · change 0 < _ / equilibriumConstant g
    exact div_pos (mul_pos (pow_pos ha _) (pow_pos hb _)) (Real.exp_pos _)
  · exact (zero_lt_one : (0 : ℝ) < 1)

/-- The conventional base-ten saturation index, on positive activities. -/
def saturationIndex (Q Ksp : ℝ) : ℝ := Real.logb 10 (Q / Ksp)

/-- A positive saturation index characterizes supersaturation. -/
theorem saturationIndex_pos_iff {Q : ℝ} (hQ : 0 < Q) (hK : 0 < Ksp) :
    0 < saturationIndex Q Ksp ↔ Ksp < Q := by
  rw [saturationIndex, Real.logb_pos_iff (by norm_num) (div_pos hQ hK), one_lt_div hK]

/-- A negative saturation index characterizes undersaturation. -/
theorem saturationIndex_neg_iff {Q : ℝ} (hQ : 0 < Q) (hK : 0 < Ksp) :
    saturationIndex Q Ksp < 0 ↔ Q < Ksp := by
  rw [saturationIndex, Real.logb_neg_iff (by norm_num) (div_pos hQ hK), div_lt_one hK]

/-- A zero saturation index characterizes saturation. -/
theorem saturationIndex_zero_iff {Q : ℝ} (hQ : 0 < Q) (hK : 0 < Ksp) :
    saturationIndex Q Ksp = 0 ↔ Q = Ksp := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt, saturationIndex_pos_iff hQ hK,
    saturationIndex_neg_iff hQ hK]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.1) (le_of_not_gt h.2),
    fun h => ⟨h ▸ lt_irrefl _, h ▸ lt_irrefl _⟩⟩

/-- At the solubility selected by the material balance, the solid and ions
also have equal chemical potentials per formula unit. -/
theorem modelAssumptions_bridge (c : ℝ≥0) :
    precipitationGibbs m n (-Real.log Ksp) (m * solubility hm hn hK c)
      (n * solubility hm hn hK c + c) = 0 := by
  obtain ⟨hs, hsat⟩ := solubility_spec hm hn hK c
  have ha := mul_pos (Nat.cast_pos.mpr hm) hs
  have hb := add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hn) hs) c.coe_nonneg
  apply (chemicalEquilibrium_iff ha hb _).2
  rw [equilibriumConstant, neg_neg, Real.exp_log hK]
  simpa only [dissolutionProduct, ionProduct_eq] using hsat.symm

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Saturated anion concentration for a 1:1 salt. -/
noncomputable def saturatedAnion
    (ksp : Quantity (2 • Concentration)) (cation : Quantity Concentration) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq) (ksp / cation)

/-- SI reading of saturated anion concentration for a 1:1 salt. -/
@[chemlib_simp] theorem saturatedAnion_value
    (ksp : Quantity (2 • Concentration)) (cation : Quantity Concentration) :
    (saturatedAnion ksp cation).value =
      ksp.value / cation.value := by
  unfold saturatedAnion
  chemlib_units

/-- Coherent unit conversion for saturated anion concentration for a 1:1 salt. -/
@[chemlib_simp] theorem saturatedAnion_toUnits (u : UnitScale)
    (ksp : Quantity (2 • Concentration)) (cation : Quantity Concentration) :
    toUnits u (saturatedAnion ksp cation) =
      toUnits u ksp / toUnits u cation := by
  simp only [saturatedAnion, toUnits_cast, toUnits_div]

/-- The predicted concentrations attain the 1:1 solubility product. -/
theorem saturatedAnion_eq (ksp : Quantity (2 • Concentration)) (c : Quantity Concentration)
    (hc : 0 < c.value) :
    ionProduct 1 1 c.value (saturatedAnion ksp c).value = ksp.value := by
  rw [ionProduct_eq, pow_one, pow_one, saturatedAnion_value, mul_div_cancel₀ _ hc.ne']

open Chemlib.Kinetics

/-- A salt with positive stoichiometric coefficients and solubility product. -/
structure Salt where
  /-- Cation multiplicity. -/
  m : ℕ
  /-- Anion multiplicity. -/
  n : ℕ
  /-- Equilibrium ion product. -/
  K : ℝ
  /-- Each formula unit releases at least one cation. -/
  m_pos : 0 < m
  /-- Each formula unit releases at least one anion. -/
  n_pos : 0 < n
  /-- The equilibrium ion product is positive. -/
  ksp_pos : 0 < K

/-- Precipitation versus dissolution with unit forward kinetic prefactor. -/
noncomputable instance : ReversibleInterface Salt (ℝ × ℝ) where
  domain _ := {x | 0 < x.1 ∧ 0 < x.2}
  fwd s x := ionProduct s.m s.n x.1 x.2
  rev s _ := s.K
  affinity s x := Real.log (ionProduct s.m s.n x.1 x.2 / s.K)
  fwd_pos _ _ h := by
    rw [ionProduct_eq]
    exact mul_pos (pow_pos h.1 _) (pow_pos h.2 _)
  rev_pos s _ _ := s.ksp_pos
  ratio s _ h := by
    rw [ionProduct_eq, Real.exp_log (div_pos (mul_pos (pow_pos h.1 _) (pow_pos h.2 _))
      s.ksp_pos)]

/-- Positive precipitation affinity is equivalent to supersaturation. -/
theorem precipitation_affinity_pos (s : Salt) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ReversibleInterface.affinity s (a, b) ↔ s.K < ionProduct s.m s.n a b :=
  (ReversibleInterface.netFlux_pos_iff s (a, b) (And.intro ha hb)).symm.trans sub_pos

end Chemlib.EnvironmentalAndGeochemistry.SolubilityProduct
