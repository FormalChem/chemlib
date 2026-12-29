module

public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.AnalyticalChemistry.Chromatography
public import Chemlib.AnalyticalChemistry.ComplexometricAndRedoxTitration
public import Chemlib.AnalyticalChemistry.DetectionLimitsFiguresOfMerit
public import Chemlib.AnalyticalChemistry.FourierTransformInstrumentation
public import Chemlib.AnalyticalChemistry.KineticMethodsOfAnalysis
public import Chemlib.AnalyticalChemistry.MethodValidationStatistics
public import Chemlib.AnalyticalChemistry.QualityControlCharts
public import Chemlib.AnalyticalChemistry.SolventExtractionDistribution
public import Chemlib.AnalyticalChemistry.WeightedCalibrationRegression
public import Chemlib.ChemicalEngineering.ConsecutiveReactions
public import Chemlib.ChemicalEngineering.EffectivenessNTU
public import Chemlib.ChemicalEngineering.EquilibriumConversion
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Foundations.QuantityBridge

/-! # Process measurements and analytical response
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

set_option linter.style.longFileDefValue 800

@[expose] public section

namespace Chemlib.AnalyticalChemistry.AnalyticalProcessSynthesis

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Chromatography ComplexometricAndRedoxTitration DetectionLimitsFiguresOfMerit
open FourierTransformInstrumentation KineticMethodsOfAnalysis MethodValidationStatistics
open QualityControlCharts SolventExtractionDistribution WeightedCalibrationRegression
open Chemlib.ChemicalEngineering.ConsecutiveReactions
open Chemlib.ChemicalEngineering.EffectivenessNTU Chemlib.ChemicalEngineering.EquilibriumConversion

/-- The recovered amount after equilibrium conversion and extraction cannot exceed the feed. -/
theorem recovered_le_feed {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M)
    (i : S) {K D a b : ℝ} (hk : 0 < K)
    (h : SolventExtractionDistribution.SolventExtractionDomain D a b) :
    ChemicalMixture.moles m i * equilibriumConversion K * extractedFraction D a b ≤
      ChemicalMixture.moles m i := by
  have hc := equilibriumConversion_mem_Ioo hk
  have he := extracted_fraction_bounds h
  have hn := ChemicalMixture.moles_nonneg m i
  exact (mul_le_of_le_one_right (mul_nonneg hn hc.1.le) he.2.le).trans
    (mul_le_of_le_one_right hn hc.2.le)

/-- The EDTA demand criterion can target the equilibrium conversion of a mixture species. -/
theorem titration_target {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M)
    (i : S) (e : EDTAEquilibrium) (he : e.metalTotal = e.ligandTotal)
    {K : ℝ} (hk : 0 < K) :
    let x := ChemicalMixture.moleFraction m i * equilibriumConversion K
    x ≤ e.bound / e.metalTotal ↔ x / (1 - x) ^ 2 ≤ conditionalK e * e.metalTotal := by
  have hc := equilibriumConversion_mem_Ioo hk
  exact conversion_target_iff e he
    ⟨mul_nonneg (ChemicalMixture.moleFraction_nonneg m i) hc.1.le,
      (mul_le_of_le_one_left hc.1.le (ChemicalMixture.moleFraction_le_one m i)).trans_lt hc.2⟩

/-- A constant spike produces a cumulative recovery shift proportional to sample count. -/
theorem spike_cusum (a b c d target : ℝ) (hd : 0 < d) (n : ℕ) :
    cusum target (fun _ => 100 * ((a + b * (c + d)) - (a + b * c)) / d) n =
      n * (100 * b - target) := by
  apply cusum_sustained_shift
  intro i _
  rw [spikeRecovery_affine _ _ _ _ hd]
  ring

/-- The blank response to a three-sigma perturbation gives the detection limit. -/
theorem blank_derivative (a b : ℝ) (hb : 0 < b) (s : Quantity Dimensionless)
    (hs : 0 < s.value) :
    HasDerivAt (fun t : ℝ => ((a + t * (3 * s.value)) - (a + t * 0)) / (b + t * 0))
      (limitAt (fun c => a + b * c) s.value 3) 0 := by
  rw [detectionLimit_eq (b := a) (fun _ => rfl) hb hs]
  simpa using inverseCalibration_derivative a a b (3 * s.value) 0 0 hb.ne'

/-- For a spatial box window one plate high, the optimal flow gives the largest
first-null spatial frequency. -/
theorem plate_window_null {A B C u : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hc : 0 < C) (hu : 0 < u) :
    ∃ w, boxLine (vanDeemter A B C u) w = 0 ∧ w ≤ Real.pi / hMin A B C := by
  exact ⟨_, (boxLine_first_null (vanDeemter_pos ha hb hc hu)).1,
    div_le_div_of_nonneg_left Real.pi_pos.le (hMin_pos ha hb hc) (hMin_le_vanDeemter hb hc hu)⟩

/-- The first stage of a consecutive reaction gives the fixed-time analytical conversion. -/
theorem feed_conversion {k l t : ℝ} {x : ℝ → State} (c : Quantity Concentration)
    (h : IsSolution c.value k l x) (ht : 0 ≤ t) :
    c.value - x t 0 = c.value * conversion k t := by
  rw [reactant_concentration h ht, conversion, neg_mul]
  ring

/-- A conversion used as the capacity ratio keeps counterflow effectiveness below unity. -/
theorem counter_bound {k t n : ℝ} (hk : 0 < k) (ht : 0 < t) (hn : 0 < n) :
    counter n (conversion k t) < 1 := by
  have h := fixedTime_slope_bounds hk ht
  exact (effectiveness_bounds hn h.1.le h.2.le).2.2

/-- Express the detection threshold as a fraction of a positive reference concentration. -/
theorem threshold_ratio (u : UnitScale) (ref : Quantity Concentration)
    (s : Quantity Dimensionless) (hs : 0 < s.value) (a b : ℝ) (hb : 0 < b) :
    toUnits u (⟨limitAt (fun c => a + b * c) s.value 3⟩ : Quantity Concentration) /
      toUnits u ref = 3 * s.value / b / ref.value := by
  rw [← sameDimRatio_in_units, sameDimRatio_value]
  change limitAt _ _ _ / ref.value = _
  rw [detectionLimit_eq (b := a) (fun _ => rfl) hb hs]

/-- Positive noise and slope give a positive detection threshold. -/
theorem threshold_pos (s : Quantity Dimensionless) (hs : 0 < s.value)
    (a b : ℝ) (hb : 0 < b) : 0 < limitAt (fun c => a + b * c) s.value 3 := by
  rw [detectionLimit_eq (b := a) (fun _ => rfl) hb hs]
  chemlib_pos

section

open Chemlib.Foundations ChemicalMixture Chemlib.Bridges Chemlib.Thermodynamics
variable {M S : Type*} [Fintype S] [ChemicalMixture M S]

/-- Logarithmic activity contrasts add across a reference species. -/
theorem referenceContrast (m : M) (i j k : S) :
    Real.log (activity m i / activity m j) + Real.log (activity m j / activity m k) =
      Real.log (activity m i / activity m k) := by
  simp only [log_activity_ratio]
  ring

/-- The sign of a logarithmic contrast detects enrichment. -/
theorem logEnrichment (m : M) (i j : S) :
    0 < Real.log (activity m i / activity m j) ↔ activity m j < activity m i := by
  rw [log_activity_ratio, sub_pos, Real.log_lt_log_iff (activity_pos m j) (activity_pos m i)]

end

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.AnalyticalChemistry.AnalyticalProcessSynthesis
