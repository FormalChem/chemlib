/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two-state protein folding and the linear free-energy model

## Physical scope

When only the folded and unfolded states are populated, the folded fraction is obtained from the
normalisation of the two populations together with their Boltzmann ratio, so it equals the folding
equilibrium constant divided by one plus that constant. Here `dG = G_F - G_U` is the folding free
energy and `RT` is positive. The gas constant `R` is positive. Denaturant raises the free energy
linearly, `dG = dG0 + m C` with positive slope `m`, so the folded fraction decreases strictly with
denaturant concentration, the transition midpoint is where the folding free energy vanishes, and
the slope of the folded fraction at the midpoint is minus the slope parameter divided by four times
the thermal energy. Both enthalpy statements are taken in the folding direction. The calorimetric
enthalpy is the folded-state energy minus the unfolded-state energy, so the mean energy of the
mixture is the unfolded baseline plus the folded population times that enthalpy. The van 't Hoff
enthalpy is read off the temperature dependence of the same folded-over-unfolded population ratio
that Boltzmann populations produce, and that ratio has logarithmic slope minus the folding enthalpy
over the gas constant, so the van 't Hoff enthalpy equals the calorimetric enthalpy of the same
two-state model without assuming the identification in advance. Intermediates, aggregation and
curved baselines are excluded, and the module tests consistency with two-state behaviour rather
than certifying it.
-/

@[expose] public section

namespace Chemlib.Biochemistry.TwoStateProteinFolding

noncomputable section
open Filter Topology

/-- Folded fraction implied by a folding equilibrium constant. -/
def foldedFractionFromConstant (K : ℝ) : ℝ := K / (1 + K)

/-- Folding equilibrium constant, the ratio of folded to unfolded population. -/
noncomputable def equilibriumConstant (dG RT : ℝ) : ℝ := Real.exp (-(dG / RT))

/-- Folded fraction of a two-state equilibrium. -/
noncomputable def foldedFraction (dG RT : ℝ) : ℝ :=
  foldedFractionFromConstant (equilibriumConstant dG RT)

/-- Unfolded fraction, the complement of the folded fraction. -/
noncomputable def unfoldedFraction (dG RT : ℝ) : ℝ := 1 / (1 + equilibriumConstant dG RT)

/-- Linear free-energy extrapolation: denaturant raises the folding free energy with slope `m`. -/
def foldingFreeEnergy (dG0 m C : ℝ) : ℝ := dG0 + m * C

/-- Denaturant concentration at which the folding free energy vanishes. -/
noncomputable def midpoint (dG0 m : ℝ) : ℝ := -dG0 / m

/-- Slope of the folded fraction with respect to denaturant at the midpoint. -/
noncomputable def midpointSlope (m RT : ℝ) : ℝ := -(m / (4 * RT))

/-- Mean energy of a two-state mixture: populations weighted state energies. -/
def meanEnergy (pF pU EF EU : ℝ) : ℝ := pF * EF + pU * EU

/-- Calorimetric enthalpy of folding: the folded-state energy minus the unfolded-state energy. -/
def calorimetricEnthalpy (EF EU : ℝ) : ℝ := EF - EU

/-- Boltzmann population ratio of the folded and unfolded states, written with an inverse
temperature `b`: the numerator is the folded weight and the denominator the unfolded weight. -/
noncomputable def boltzmannRatio (EF EU R : ℝ) (b : ℝ) : ℝ :=
  Real.exp (-(EF * b / R)) / Real.exp (-(EU * b / R))

/-- van 't Hoff enthalpy obtained from the temperature slope of the logarithm of the equilibrium
constant, the slope being taken with respect to the inverse temperature. -/
def vanTHoffEnthalpy (slope R : ℝ) : ℝ := -R * slope

/-- The folded fraction follows from the two-state normalisation and the Boltzmann population
ratio instead of being postulated. -/
theorem foldedFractionFromConstant_eq_population {pF pU K : ℝ} (hsum : pF + pU = 1)
    (hpu : pU ≠ 0) (hratio : pF / pU = K) :
    pF = foldedFractionFromConstant K := by
  have hpop := (div_eq_iff hpu).mp hratio
  have hnorm : (1 + K) * pU = 1 := by linear_combination hsum - hpop
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one hnorm)).2
  linear_combination (1 + K) * hpop + K * hnorm

private theorem foldedFraction_eq_sigmoid (dG : ℝ) {RT : ℝ} (_hRT : 0 < RT) :
    foldedFraction dG RT = Real.sigmoid (-(dG / RT)) := by
  rw [← Real.sigmoid_mul_rexp_neg, Real.sigmoid_def]
  simp only [foldedFraction, foldedFractionFromConstant, equilibriumConstant, div_eq_mul_inv,
    mul_comm]

/-- The folded population fraction is positive at positive thermal energy. -/
theorem foldedFraction_pos (dG RT : ℝ) (hRT : 0 < RT) : 0 < foldedFraction dG RT := by
  rw [foldedFraction_eq_sigmoid _ hRT]
  exact Real.sigmoid_pos _

/-- A positive unfolded weight keeps the folded fraction below one. -/
theorem foldedFraction_lt_one (dG RT : ℝ) (hRT : 0 < RT) : foldedFraction dG RT < 1 := by
  rw [foldedFraction_eq_sigmoid _ hRT]
  exact Real.sigmoid_lt_one _

/-- The two population fractions sum to one at positive thermal energy. -/
theorem foldedFraction_complement (dG RT : ℝ) (_hRT : 0 < RT) :
    foldedFraction dG RT + unfoldedFraction dG RT = 1 := by
  unfold foldedFraction unfoldedFraction foldedFractionFromConstant equilibriumConstant
  rw [← add_div, add_comm (Real.exp _), div_self (by positivity)]

/-- The folded fraction decreases strictly with folding free energy. -/
theorem foldedFraction_strictAnti_freeEnergy {RT : ℝ} (hRT : 0 < RT) :
    StrictAnti (fun dG => foldedFraction dG RT) := by
  intro x y hxy
  simp only [foldedFraction_eq_sigmoid _ hRT]
  exact Real.sigmoid_strictMono (neg_lt_neg ((div_lt_div_iff_of_pos_right hRT).2 hxy))

/-- Denaturant lowers the folded fraction: the derivative of the folding free energy in the
denaturant concentration is the positive slope parameter. -/
theorem foldedFraction_strictAnti_denaturant {dG0 m RT : ℝ} (hm : 0 < m) (hRT : 0 < RT) :
    StrictAnti (fun C => foldedFraction (foldingFreeEnergy dG0 m C) RT) := by
  intro x y hxy
  exact foldedFraction_strictAnti_freeEnergy hRT
    (show dG0 + m * x < dG0 + m * y from add_lt_add_right (mul_lt_mul_of_pos_left hxy hm) _)

/-- A nonzero slope gives zero folding free energy at the midpoint. -/
theorem midpoint_eq_freeEnergy_zero {dG0 m : ℝ} (hm : m ≠ 0) :
    foldingFreeEnergy dG0 m (midpoint dG0 m) = 0 := by
  unfold foldingFreeEnergy midpoint
  field_simp
  ring

/-- At positive thermal energy half the population is folded at the midpoint. -/
theorem foldedFraction_at_midpoint {dG0 m RT : ℝ} (hm : m ≠ 0) (hRT : 0 < RT) :
    foldedFraction (foldingFreeEnergy dG0 m (midpoint dG0 m)) RT = 1 / 2 := by
  have hzero : foldingFreeEnergy dG0 m (midpoint dG0 m) / RT = 0 := by
    apply (div_eq_iff hRT.ne').2
    simpa using midpoint_eq_freeEnergy_zero hm
  rw [foldedFraction_eq_sigmoid _ hRT, hzero]
  norm_num

/-- The midpoint derivative is minus the denaturant slope divided by four times RT. -/
theorem foldedFraction_slope_at_midpoint {dG0 m RT : ℝ} (hm : 0 < m) (hRT : 0 < RT) :
    HasDerivAt (fun C => foldedFraction (foldingFreeEnergy dG0 m C) RT) (midpointSlope m RT)
      (midpoint dG0 m) := by
  let c := midpoint dG0 m
  have harg : HasDerivAt (fun C => -(foldingFreeEnergy dG0 m C / RT)) (-(m / RT)) c := by
    simpa [foldingFreeEnergy] using!
      ((((hasDerivAt_id c).const_mul m).const_add dG0).div_const RT).neg
  have hzero : foldingFreeEnergy dG0 m c = 0 := midpoint_eq_freeEnergy_zero hm.ne'
  simp_rw [foldedFraction_eq_sigmoid _ hRT]
  apply ((Real.hasDerivAt_sigmoid _).comp c harg).congr_deriv
  rw [hzero, zero_div, neg_zero, Real.sigmoid_zero]
  unfold midpointSlope
  field_simp [hRT.ne']
  ring

/-- The calorimetric enthalpy is the folded-population excess over the unfolded baseline: the same
direction in which the folding free energy and the folding constant are written. -/
theorem meanEnergy_eq_unfolded_add_foldedExcess (pF pU EF EU : ℝ) (hsum : pF + pU = 1) :
    meanEnergy pF pU EF EU = EU + pF * calorimetricEnthalpy EF EU := by
  unfold meanEnergy calorimetricEnthalpy
  linear_combination EU * hsum

/-- The folded fraction tends to zero as the folding free energy tends to infinity. -/
theorem foldedFraction_tendsto_zero {RT : ℝ} (hRT : 0 < RT) :
    Tendsto (fun dG => foldedFraction dG RT) atTop (nhds 0) := by
  simp_rw [foldedFraction_eq_sigmoid _ hRT]
  exact Real.tendsto_sigmoid_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_div_const_atTop_of_pos hRT).2 tendsto_id))

/-- The folded fraction tends to one as the folding free energy tends to minus infinity. -/
theorem foldedFraction_tendsto_one {RT : ℝ} (hRT : 0 < RT) :
    Tendsto (fun dG => foldedFraction dG RT) atBot (nhds 1) := by
  simp_rw [foldedFraction_eq_sigmoid _ hRT]
  exact Real.tendsto_sigmoid_atTop.comp
    (tendsto_neg_atBot_atTop.comp ((tendsto_div_const_atBot_of_pos hRT).2 tendsto_id))

/-- Boltzmann populations of the two states give the folded-over-unfolded population ratio written
as an exponential with the folding enthalpy over the gas constant as exponent coefficient. -/
theorem equilibrium_eq_boltzmann_ratio {EF EU R b : ℝ} (hR : 0 < R) :
    boltzmannRatio EF EU R b = Real.exp (-((EF - EU) / R) * b) := by
  rw [boltzmannRatio, ← Real.exp_sub]
  congr 1
  field_simp [hR.ne']
  ring

/-- The logarithmic derivative of the folded-over-unfolded Boltzmann ratio with respect to the
inverse temperature is minus the folding enthalpy over the gas constant. -/
theorem vanTHoff_slope {EF EU R b : ℝ} (hR : 0 < R) :
    HasDerivAt (fun t => Real.log (boltzmannRatio EF EU R t)) (-((EF - EU) / R)) b := by
  simp_rw [equilibrium_eq_boltzmann_ratio hR, Real.log_exp]
  simpa using (hasDerivAt_id b).const_mul (-((EF - EU) / R))

private theorem enthalpy_from_log_deriv {EF EU R : ℝ} (hR : 0 < R) (b : ℝ) :
    vanTHoffEnthalpy (deriv (fun t => Real.log (boltzmannRatio EF EU R t)) b) R =
      calorimetricEnthalpy EF EU := by
  rw [(vanTHoff_slope hR).deriv]
  unfold vanTHoffEnthalpy calorimetricEnthalpy
  field_simp

/-- Two-state consistency: the van 't Hoff enthalpy read off the temperature dependence of the
population ratio of the same two-state model equals the calorimetric enthalpy, the folded-minus-
unfolded endpoint difference. No identification of the two enthalpies is assumed. -/
theorem vanTHoffEnthalpy_eq_calorimetric {EF EU R : ℝ} (hR : 0 < R) :
    vanTHoffEnthalpy (-((EF - EU) / R)) R = calorimetricEnthalpy EF EU := by
  simpa only [(vanTHoff_slope hR).deriv] using enthalpy_from_log_deriv (EF := EF) (EU := EU) hR 1

open Chemlib.StatisticalMechanics Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations.Premises FinsetEnsemble

/-- Two nondegenerate levels with a fixed molar gap and unfolded energy zero.
The gap equals the folding free energy when both levels have the same internal entropy. -/
def twoStateFoldingCanonical (gap : ℝ) (t : ThermalState) : FinsetCanonical Bool :=
  ⟨Finset.univ, Finset.univ_nonempty, 1 / (t.R * t.T), fun folded => if folded then gap else 0⟩

/-- The unfolded reference contributes one unit of statistical weight. -/
theorem folding_partitionZ (gap : ℝ) (t : ThermalState) :
    CanonicalEnsemble.partitionZ (twoStateFoldingCanonical gap t) =
      1 + equilibriumConstant gap (t.R * t.T) := by
  change partition Finset.univ (1 / (t.R * t.T)) (fun f : Bool => if f then gap else 0) = _
  simp [partition, equilibriumConstant, div_eq_mul_inv, mul_comm, add_comm]

/-- The native Boltzmann probability is the folded fraction. -/
theorem canonical_foldedFraction (gap : ℝ) (t : ThermalState) :
    let s := twoStateFoldingCanonical gap t
    weight s.states s.β s.energy true = foldedFraction gap (t.R * t.T) := by
  intro s
  change Real.exp (-(1 / (t.R * t.T)) * gap) / CanonicalEnsemble.partitionZ s = _
  rw [folding_partitionZ]
  simp [foldedFraction, foldedFractionFromConstant, equilibriumConstant, div_eq_mul_inv, mul_comm]

/-- Ensemble free energy relative to the unfolded reference. -/
theorem folding_freeEnergy (gap : ℝ) (t : ThermalState) :
    CanonicalEnsemble.freeEnergy (twoStateFoldingCanonical gap t) =
      -(t.R * t.T) * Real.log (1 + equilibriumConstant gap (t.R * t.T)) := by
  rw [CanonicalEnsemble.freeEnergy_eq, folding_partitionZ]
  change -(1 / (1 / (t.R * t.T))) * _ = _
  rw [one_div_one_div]

/-- The energy variance is the squared gap times the Bernoulli variance. -/
theorem folding_energyVariance (gap : ℝ) (t : ThermalState) :
    let p := foldedFraction gap (t.R * t.T)
    CanonicalEnsemble.energyVariance (twoStateFoldingCanonical gap t) = gap ^ 2 * p * (1 - p) := by
  let s := twoStateFoldingCanonical gap t
  change variance s.states s.β s.energy s.energy = _
  have hp : weight Finset.univ s.β s.energy true = foldedFraction gap (t.R * t.T) :=
    canonical_foldedFraction gap t
  rw [variance]
  simp only [expectation, show s.states = Finset.univ from rfl, Fintype.sum_bool,
    show s.energy false = 0 from rfl, show s.energy true = gap from rfl, hp]
  ring

/-- The cooperative fluctuation factor peaks at equal populations. The full heat
capacity also contains the temperature-dependent squared reduced gap. -/
theorem folding_heatCapacity_deficit (gap : ℝ) (t : ThermalState) :
    let s := twoStateFoldingCanonical gap t
    (s.β * gap) ^ 2 / 4 - CanonicalEnsemble.heatCapacity s =
      (s.β * gap) ^ 2 * (foldedFraction gap (t.R * t.T) - 1 / 2) ^ 2 := by
  intro s
  rw [CanonicalEnsemble.heatCapacity_eq, folding_energyVariance]
  change _ - s.β ^ 2 * _ = _
  ring

/-- Upper envelope of the two-state heat capacity at a given reduced energy gap. -/
theorem folding_heatCapacity_le (gap : ℝ) (t : ThermalState) :
    let s := twoStateFoldingCanonical gap t
    CanonicalEnsemble.heatCapacity s ≤ (s.β * gap) ^ 2 / 4 := by
  intro s
  apply sub_nonneg.mp
  rw [folding_heatCapacity_deficit]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Linear denaturant correction to the molar folding free energy. -/
noncomputable def denaturantEnergy
    (g : Quantity MolarEnergy) (slope : Quantity (MolarEnergy - Concentration))
    (c : Quantity Concentration) :
    Quantity MolarEnergy :=
  g + Quantity.cast (by dim_eq) (slope * c)

/-- SI coordinate of the predicted quantity. -/
@[chemlib_simp] theorem denaturantEnergy_value
    (g : Quantity MolarEnergy) (slope : Quantity (MolarEnergy - Concentration))
    (c : Quantity Concentration) :
    (denaturantEnergy g slope c).value =
      foldingFreeEnergy g.value slope.value c.value := by
  unfold denaturantEnergy foldingFreeEnergy
  chemlib_units

/-- The same relation holds in any coherent system of units. -/
@[chemlib_simp] theorem denaturantEnergy_toUnits (u : UnitScale)
    (g : Quantity MolarEnergy) (slope : Quantity (MolarEnergy - Concentration))
    (c : Quantity Concentration) :
    toUnits u (denaturantEnergy g slope c) =
      toUnits u g + toUnits u slope * toUnits u c := by
  simp only [denaturantEnergy, toUnits_cast, toUnits_mul, toUnits_add]

end Chemlib.Biochemistry.TwoStateProteinFolding
