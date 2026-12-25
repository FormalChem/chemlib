/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.StatisticalMechanics.GrandCanonical
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
/-!
# Wyman linkage for two ligands

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (5 local fields — `countX`, `countY`, `coeff`,
  `nonneg`, `supported`; no parent).
- **Physical idealizations**: Two ligands exchange with a finite ensemble at fixed state
  coefficients.
- **Validity regime**: Log activities are real. Conditional averages use sectors of positive
  weight.
- **Failure modes**: An unsupported sector has zero weight and cannot define a conditional law.
- **Regime-independent results**: The partition sum is the moment of the constant observable one.

A finite equilibrium ensemble in one phase exchanges two nonreacting ligands. Each state
has natural occupancies and an activity-independent nonnegative coefficient. At least one
coefficient is positive. With log activities `u = β μX`, `v = β μY` (chemical potentials
relative to standard state), the statistical weight is `K exp(X u + Y v)`.
The dimensionless grand potential is minus the log partition function.

A conditional association constant compares two specified X-occupancy sectors with positive
support. Its logarithmic derivative measures their difference in mean Y occupancy. For a
single X step the sectors are adjacent. A positive derivative at one activity describes
a local ensemble response. With several Y sites it need not increase every stepwise affinity:
at unit activity the Y polynomials 1 + 2y + y² and 1 + y + 4y² have means 1 and 3/2,
while the first Y association constant decreases from 2 to 1. For binary Y binding the
mean is the bound probability, strictly increasing in the conditional association constant
at fixed positive activity. The saturation results require positive empty and full sectors
and a positive finite capacity. The median is defined by endpoint coefficients and proved
to satisfy Wyman's equal-area condition.

Reference: J. Wyman and S. J. Gill, *Binding and Linkage* (1990), Ch. 1.
-/
public section
namespace Chemlib.Biochemistry.WymanLinkage

open Chemlib.StatisticalMechanics
open Filter
open scoped Topology Interval

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- State occupancies and nonnegative coefficients with nonempty positive support. -/
structure ModelAssumptions (ι : Type*) where
  /-- Number of X ligands in each state. -/
  countX : ι → ℕ
  /-- Number of Y ligands in each state. -/
  countY : ι → ℕ
  /-- Activity-independent statistical coefficient of each state. -/
  coeff : ι → ℝ
  nonneg : ∀ s, 0 ≤ coeff s
  supported : ∃ s, 0 < coeff s

variable (M : ModelAssumptions ι)

/-- Real-valued X occupancy. -/
def X (s : ι) : ℝ := M.countX s
/-- Real-valued Y occupancy. -/
def Y (s : ι) : ℝ := M.countY s

-- Keep the projection transparent like the other model projections.
omit [Fintype ι] in
/-- The ligand coefficients satisfy the support conditions of the grand ensemble. -/
private theorem toGrandEnsemble (M : ModelAssumptions ι) : GrandCanonical.IsGrandEnsemble M.coeff :=
  ⟨M.nonneg, M.supported⟩

private def ligandObs : Bool → ι → ℝ := fun b => Bool.rec (X M) (Y M) b

private def ligandPot (u v : ℝ) : Bool → ℝ := Bool.rec u v

private theorem update_x (u v z : ℝ) :
    Function.update (ligandPot u v) false z = ligandPot z v := by
  funext b
  cases b <;> simp [ligandPot]

private theorem update_y (u v z : ℝ) :
    Function.update (ligandPot u v) true z = ligandPot u z := by
  funext b
  cases b <;> simp [ligandPot]

/-- State weight at log activities `u` and `v`. -/
def weight (u v : ℝ) (s : ι) : ℝ :=
  GrandCanonical.weight M.coeff (ligandObs M) (ligandPot u v) s

/-- Unnormalized weighted sum of an observable. -/
def moment (f : ι → ℝ) (u v : ℝ) : ℝ :=
  GrandCanonical.moment M.coeff (ligandObs M) f (ligandPot u v)

/-- Sum of all state weights. -/
def partition (u v : ℝ) : ℝ :=
  GrandCanonical.partition M.coeff (ligandObs M) (ligandPot u v)

/-- Natural logarithm of the partition function. -/
def logPartition (u v : ℝ) : ℝ :=
  GrandCanonical.logPartition M.coeff (ligandObs M) (ligandPot u v)

/-- Normalized ensemble average. -/
def mean (f : ι → ℝ) (u v : ℝ) : ℝ :=
  GrandCanonical.mean M.coeff (ligandObs M) f (ligandPot u v)

/-- Mean product of two centered observables. -/
def covariance (f g : ι → ℝ) (u v : ℝ) : ℝ :=
  GrandCanonical.covariance M.coeff (ligandObs M) f g (ligandPot u v)

omit [Fintype ι] in
private theorem weight_eq (u v : ℝ) (s : ι) :
    weight M u v s = M.coeff s * Real.exp (X M s * u + Y M s * v) := by
  simp [weight, GrandCanonical.weight, ligandPot, ligandObs, mul_comm, add_comm]

private theorem moment_eq (f : ι → ℝ) (u v : ℝ) :
    moment M f u v = ∑ s, weight M u v s * f s := rfl

private theorem partition_eq (u v : ℝ) : partition M u v = moment M (fun _ => 1) u v := rfl

omit [Fintype ι] in
private theorem weight_nn (u v : ℝ) (s : ι) : 0 ≤ weight M u v s :=
  GrandCanonical.weight_nonneg (toGrandEnsemble M) _ _ s

private theorem partition_pos (u v : ℝ) : 0 < partition M u v :=
  GrandCanonical.partition_pos (toGrandEnsemble M) _ _

omit [Fintype ι] in
theorem modelAssumptions_nonempty [Nonempty ι] : Nonempty (ModelAssumptions ι) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => zero_le_one,
    ⟨Classical.arbitrary ι, zero_lt_one⟩⟩⟩

private theorem moment_deriv (f : ι → ℝ) {p q : ℝ → ℝ} {a b t : ℝ}
    (hp : HasDerivAt p a t) (hq : HasDerivAt q b t) :
    HasDerivAt (fun z => moment M f (p z) (q z))
      (moment M (fun s => f s * (X M s * a + Y M s * b)) (p t) (q t)) t := by
  have hd (i : Bool) : HasDerivAt (fun z => ligandPot (p z) (q z) i) (ligandPot a b i) t := by
    cases i
    · exact hp
    · exact hq
  simpa [moment, Fintype.sum_bool, ligandObs, ligandPot, mul_comm, add_comm] using
    GrandCanonical.moment_hasDerivAt_curve M.coeff (ligandObs M) f
      (η := fun z => ligandPot (p z) (q z)) (η' := ligandPot a b) hd

private theorem moment_y (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (moment M f u) (moment M (fun s => f s * Y M s) u v) v := by
  simpa using moment_deriv M f (hasDerivAt_const v u) (hasDerivAt_id v)

theorem logPartition_hasDerivAt_X (u v : ℝ) :
    HasDerivAt (fun z => logPartition M z v) (mean M (X M) u v) u := by
  simpa only [update_x] using! GrandCanonical.logPartition_hasDerivAt_coord
    (toGrandEnsemble M) (ligandObs M) (ligandPot u v) false

theorem logPartition_hasDerivAt_Y (u v : ℝ) :
    HasDerivAt (logPartition M u) (mean M (Y M) u v) v := by
  simpa only [update_y] using! GrandCanonical.logPartition_hasDerivAt_coord
    (toGrandEnsemble M) (ligandObs M) (ligandPot u v) true

/-- Grand potential in chemical-potential coordinates, with positive inverse thermal energy β. -/
def grandPotential (β μX μY : ℝ) : ℝ := -logPartition M (β * μX) (β * μY) / β

/-- The model gives normalized populations and the thermodynamic responses to both chemical
potentials, including the sign and thermal-energy conversion from the log binding polynomial. -/
theorem modelAssumptions_bridge {β : ℝ} (hβ : 0 < β) (μX μY : ℝ) :
    let u := β * μX
    let v := β * μY
    0 < partition M u v ∧ (∀ s, 0 ≤ weight M u v s / partition M u v) ∧
    (∑ s, weight M u v s / partition M u v) = 1 ∧
    HasDerivAt (fun z => grandPotential M β z μY) (-mean M (X M) u v) μX ∧
    HasDerivAt (grandPotential M β μX) (-mean M (Y M) u v) μY := by
  dsimp only
  refine ⟨partition_pos M _ _, fun s => div_nonneg (weight_nn M _ _ s) (partition_pos M _ _).le,
    ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    simpa [partition_eq, moment_eq] using div_self (partition_pos M (β*μX) (β*μY)).ne'
  · have h := (((logPartition_hasDerivAt_X M (β*μX) (β*μY)).comp μX
      ((hasDerivAt_id μX).const_mul β)).neg).div_const β
    simpa [grandPotential, Function.comp_def, neg_div, hβ.ne'] using h
  · change HasDerivAt (fun z => grandPotential M β μX z) _ _
    have h := (((logPartition_hasDerivAt_Y M (β*μX) (β*μY)).comp μY
      ((hasDerivAt_id μY).const_mul β)).neg).div_const β
    simpa [grandPotential, Function.comp_def, neg_div, hβ.ne'] using h

private theorem covariance_swap (f g : ι → ℝ) (u v : ℝ) :
    covariance M f g u v = covariance M g f u v := by
  exact GrandCanonical.covariance_symm M.coeff (ligandObs M) f g (ligandPot u v)

private theorem mean_x (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (fun z => mean M f z v) (covariance M f (X M) u v) u := by
  simpa only [update_x] using! GrandCanonical.mean_hasDerivAt_coord
    (toGrandEnsemble M) (ligandObs M) f (ligandPot u v) false

private theorem mean_y (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (mean M f u) (covariance M f (Y M) u v) v := by
  simpa only [update_y] using! GrandCanonical.mean_hasDerivAt_coord
    (toGrandEnsemble M) (ligandObs M) f (ligandPot u v) true

theorem meanX_hasDerivAt_Y (u v : ℝ) :
    HasDerivAt (mean M (X M) u) (covariance M (X M) (Y M) u v) v := mean_y M _ u v

theorem meanY_hasDerivAt_X (u v : ℝ) :
    HasDerivAt (fun z => mean M (Y M) z v) (covariance M (X M) (Y M) u v) u := by
  rw [covariance_swap]
  exact mean_x M _ u v

/-- Both mixed derivatives of the log binding potential equal the same centered moment. -/
theorem mixedPartials_eq_covariance (u v : ℝ) :
    deriv (fun t => deriv (fun z => logPartition M z t) u) v = covariance M (X M) (Y M) u v ∧
    deriv (fun z => deriv (logPartition M z) v) u = covariance M (X M) (Y M) u v := by
  simp only [(logPartition_hasDerivAt_X M _ _).deriv, (logPartition_hasDerivAt_Y M _ _).deriv]
  have he : deriv (mean M (X M) u) v = deriv (fun z => mean M (Y M) z v) u := by
    simpa only [update_x, update_y] using! GrandCanonical.maxwell_linkage
      (toGrandEnsemble M) (ligandObs M) (ligandPot u v) false true
  exact ⟨(meanX_hasDerivAt_Y M u v).deriv, he.symm.trans (meanX_hasDerivAt_Y M u v).deriv⟩

private theorem variance_nn (f : ι → ℝ) (u v : ℝ) : 0 ≤ covariance M f f u v :=
  GrandCanonical.variance_nonneg (toGrandEnsemble M) (ligandObs M) f (ligandPot u v)

theorem selfResponses_eq_variances (u v : ℝ) :
    HasDerivAt (fun z => mean M (X M) z v) (covariance M (X M) (X M) u v) u ∧
    HasDerivAt (mean M (Y M) u) (covariance M (Y M) (Y M) u v) v ∧
    0 ≤ covariance M (X M) (X M) u v ∧ 0 ≤ covariance M (Y M) (Y M) u v :=
  ⟨mean_x M _ u v, mean_y M _ u v, variance_nn M _ u v, variance_nn M _ u v⟩

/-- Positive semidefiniteness of the full response matrix, including its off-diagonal term. -/
theorem responseMatrix_posSemidefinite (u v a b : ℝ) :
    0 ≤ a^2 * covariance M (X M) (X M) u v +
      2*a*b * covariance M (X M) (Y M) u v + b^2 * covariance M (Y M) (Y M) u v := by
  let dx := fun s => X M s - mean M (X M) u v
  let dy := fun s => Y M s - mean M (Y M) u v
  have h : 0 ≤ (∑ s, weight M u v s * (a * dx s + b * dy s)^2) / partition M u v :=
    div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (weight_nn M u v s) (sq_nonneg _))
      (partition_pos M u v).le
  convert h using 1
  simp only [covariance, mean, GrandCanonical.covariance, GrandCanonical.mean,
    GrandCanonical.moment, weight, partition, dx, dy, ← mul_div_assoc, ← add_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Selection of states with a specified number of X ligands. -/
def indicator (k : ℕ) (s : ι) : ℝ := if M.countX s = k then 1 else 0

/-- Positive support in the sector with exactly `k` X ligands. -/
def Occupied (k : ℕ) : Prop := ∃ s, M.countX s = k ∧ 0 < M.coeff s

/-- Coefficient of the X activity to power k, after summing over Y binding. -/
def sectorSum (k : ℕ) (v : ℝ) : ℝ := moment M (indicator M k) 0 v

/-- Conditional mean Y occupancy in X sector `k`. -/
def sectorMeanY (k : ℕ) (v : ℝ) : ℝ :=
  moment M (fun s => indicator M k s * Y M s) 0 v / sectorSum M k v

/-- Ratio of sector weights for the transition from `k` to `l`. -/
def association (k l : ℕ) (v : ℝ) : ℝ := sectorSum M l v / sectorSum M k v

/-- Change in mean Y occupancy from sector `k` to sector `l`. -/
def uptakeDifference (k l : ℕ) (v : ℝ) : ℝ := sectorMeanY M l v - sectorMeanY M k v

private theorem sector_pos {k : ℕ} (hk : Occupied M k) (v : ℝ) : 0 < sectorSum M k v := by
  obtain ⟨s, hs, hpos⟩ := hk
  apply Finset.sum_pos' (fun i _ => mul_nonneg (weight_nn M 0 v i)
    (show 0 ≤ indicator M k i by unfold indicator; split <;> norm_num))
  refine ⟨s, Finset.mem_univ _, ?_⟩
  simpa [indicator, hs, weight_eq] using mul_pos hpos (Real.exp_pos (Y M s * v))

private theorem sector_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (sectorSum M k) (moment M (fun s => indicator M k s * Y M s) 0 v) v :=
  moment_y M _ 0 v

private theorem conditional_mean_cont {k : ℕ} (hk : Occupied M k) :
    Continuous (sectorMeanY M k) :=
  continuous_iff_continuousAt.mpr fun v =>
    (moment_y M _ 0 v).continuousAt.div (sector_deriv M k v).continuousAt (sector_pos M hk v).ne'

/-- Wyman's linkage equation for the effective association between two populated X sectors. -/
theorem logAssociation_hasDerivAt {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (v : ℝ) :
    HasDerivAt (fun t => Real.log (association M k l t)) (uptakeDifference M k l v) v := by
  have h := ((sector_deriv M l v).log (sector_pos M hl v).ne').sub
    ((sector_deriv M k v).log (sector_pos M hk v).ne')
  simpa only [association, Real.log_div (sector_pos M hl _).ne' (sector_pos M hk _).ne',
    Pi.sub_def, uptakeDifference, sectorMeanY] using h

theorem positiveLinkage_iff {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (v : ℝ) :
    0 < deriv (fun t => Real.log (association M k l t)) v ↔
      sectorMeanY M k v < sectorMeanY M l v := by
  rw [(logAssociation_hasDerivAt M hk hl v).deriv, uptakeDifference, sub_pos]

/-- Two X sectors with Y coefficient rows (1,2,1) and (1,1,4). -/
def twoSiteExample : ModelAssumptions (Fin 2 × Fin 3) where
  countX := fun s => s.1.val
  countY := fun s => s.2.val
  coeff := fun s => if s.1 = 0 then (if s.2 = 1 then 2 else 1)
                     else (if s.2 = 2 then 4 else 1)
  nonneg := by intro s; split <;> split <;> norm_num
  supported := ⟨(0,0), by norm_num⟩

/-- Locally increasing X affinity is compatible with a smaller first Y association constant. -/
theorem positiveLinkage_stepwise_counterexample :
    deriv (fun t => Real.log (association twoSiteExample 0 1 t)) 0 = 1 / 2 ∧
    twoSiteExample.coeff (1,1) / twoSiteExample.coeff (1,0) <
      twoSiteExample.coeff (0,1) / twoSiteExample.coeff (0,0) := by
  have hk : Occupied twoSiteExample 0 := ⟨(0,0), rfl, by norm_num [twoSiteExample]⟩
  have hl : Occupied twoSiteExample 1 := ⟨(1,0), rfl, by norm_num [twoSiteExample]⟩
  rw [(logAssociation_hasDerivAt _ hk hl _).deriv]
  norm_num [uptakeDifference, sectorMeanY, sectorSum, moment_eq, indicator, weight_eq, Y,
    twoSiteExample, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Association free energy in energy units, with thermal energy τ = RT. -/
def linkageFreeEnergy (k l : ℕ) (τ v : ℝ) : ℝ := -τ * Real.log (association M k l v)

private theorem uptake_integral {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (a b : ℝ) :
    (∫ v in a..b, uptakeDifference M k l v) =
      Real.log (association M k l b) - Real.log (association M k l a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => logAssociation_hasDerivAt M hk hl v)
    (((conditional_mean_cont M hl).sub (conditional_mean_cont M hk)).intervalIntegrable ..)

theorem linkageFreeEnergy_integral {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l)
    (τ a b : ℝ) : linkageFreeEnergy M k l τ b - linkageFreeEnergy M k l τ a =
      -τ * ∫ v in a..b, uptakeDifference M k l v := by
  rw [uptake_integral M hk hl]
  unfold linkageFreeEnergy
  ring

/-- Bohr linkage for Y = proton: the base-ten log affinity has pH slope minus proton uptake. -/
theorem bohrSlope {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (pH : ℝ) :
    HasDerivAt (fun p => Real.log (association M k l (-Real.log 10 * p)) / Real.log 10)
      (-uptakeDifference M k l (-Real.log 10 * pH)) pH := by
  have h := ((logAssociation_hasDerivAt M hk hl _).comp pH
    ((hasDerivAt_id pH).const_mul (-Real.log 10))).div_const (Real.log 10)
  convert h using 1 <;> first | rfl | simp
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne']

/-- Activity at which the empty and saturated terms of the X polynomial balance. -/
def medianActivity (n : ℕ) (v : ℝ) : ℝ := Real.exp (-Real.log (association M 0 n v) / n)

/-- Shift in log median activity is the integrated empty-minus-saturated effector uptake
per ligand. The endpoint equation applies to any two populated endpoint coefficients. -/
theorem medianActivity_linkageIntegral {n : ℕ} (hn : 0 < n)
    (h0 : Occupied M 0) (hN : Occupied M n) (a b : ℝ) :
    (n : ℝ) * (Real.log (medianActivity M n b) - Real.log (medianActivity M n a)) =
      -(∫ v in a..b, uptakeDifference M 0 n v) := by
  simp only [medianActivity, Real.log_exp, uptake_integral M h0 hN]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

/-- At either endpoint the appropriately rescaled partition function retains only its
endpoint coefficient. The direction a is negative at the empty end and positive at saturation. -/
private theorem endpoint_limit {k : ℕ} (hk : Occupied M k) (v a : ℝ)
    (hd : ∀ s, M.coeff s ≠ 0 → M.countX s ≠ k → (X M s - k) * a < 0) :
    Tendsto (fun r => logPartition M (a*r) v - k*(a*r)) atTop (𝓝 (Real.log (sectorSum M k v))) := by
  let term := fun (s : ι) (r : ℝ) =>
    weight M 0 v s * Real.exp (((X M s - k) * a) * r)
  have ht (s : ι) : Tendsto (term s) atTop (𝓝 (weight M 0 v s * indicator M k s)) := by
    by_cases hs : M.countX s = k
    · simp [term, X, hs, indicator]
    by_cases hz : M.coeff s = 0
    · simp [term, weight_eq, hz]
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (hd s hz hs)).2 tendsto_id)
    simpa [term, indicator, hs, Function.comp_def] using h.const_mul (weight M 0 v s)
  have hsum := tendsto_finsetSum Finset.univ (fun s _ => ht s)
  have heq (r : ℝ) : ∑ s, term s r = partition M (a*r) v / Real.exp (k*(a*r)) := by
    simp only [partition_eq, moment_eq, mul_one, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp only [term, weight_eq, mul_zero, zero_add, mul_assoc, ← Real.exp_add, mul_div_assoc,
      ← Real.exp_sub]
    congr 2
    ring
  have hlog := hsum.log (show sectorSum M k v ≠ 0 from (sector_pos M hk v).ne')
  simpa only [heq, Real.log_div (partition_pos M _ _).ne' (Real.exp_pos _).ne',
    Real.log_exp, sectorSum, moment_eq] using! hlog

/-- The two improper areas on either side of the log median exist separately and are equal.
Only positive-weight states constrain the capacity. -/
theorem medianActivity_equalAreas {n : ℕ} (hn : 0 < n)
    (h0 : Occupied M 0) (hN : Occupied M n) (hcap : ∀ s, 0 < M.coeff s → M.countX s ≤ n)
    (v : ℝ) :
    let m := Real.log (medianActivity M n v)
    let area := logPartition M m v - Real.log (sectorSum M 0 v)
    Tendsto (fun r => ∫ u in (-r)..m, mean M (X M) u v) atTop (𝓝 area) ∧
    Tendsto (fun r => ∫ u in m..r, (n : ℝ) - mean M (X M) u v) atTop (𝓝 area) := by
  let m := Real.log (medianActivity M n v)
  change Tendsto (fun r => ∫ u in (-r)..m, _) _ _ ∧ Tendsto (fun r => ∫ u in m..r, _) _ _
  have hc : Continuous (fun u => mean M (X M) u v) :=
    continuous_iff_continuousAt.mpr fun u => (mean_x M _ u v).continuousAt
  have hi (a b : ℝ) : (∫ u in a..b, mean M (X M) u v) =
      logPartition M b v - logPartition M a v :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => logPartition_hasDerivAt_X M u v)
      (hc.intervalIntegrable ..)
  have hlow : Tendsto (fun r => logPartition M (-r) v) atTop (𝓝 (Real.log (sectorSum M 0 v))) := by
    simpa using endpoint_limit M h0 v (-1) (by
      intro s _ hs
      have h : (0 : ℝ) < X M s := by
        unfold X
        exact_mod_cast Nat.pos_of_ne_zero hs
      simpa using h)
  have hhigh : Tendsto (fun r => logPartition M r v - n*r) atTop (𝓝
      (Real.log (sectorSum M n v))) := by
    simpa using endpoint_limit M hN v 1 (by
      intro s hz hs
      have h : X M s < (n : ℝ) := by
        unfold X
        exact_mod_cast lt_of_le_of_ne (hcap s (lt_of_le_of_ne (M.nonneg s) hz.symm)) hs
      simpa using h)
  have hm : (n : ℝ) * m = Real.log (sectorSum M 0 v) - Real.log (sectorSum M n v) := by
    simp only [m, medianActivity, Real.log_exp, association,
      Real.log_div (sector_pos M hN _).ne' (sector_pos M h0 _).ne']
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
    ring
  constructor
  · simpa only [hi] using tendsto_const_nhds.sub hlow
  · have ht := (tendsto_const_nhds (x := logPartition M m v - n*m)).sub hhigh
    have harea : logPartition M m v - n*m - Real.log (sectorSum M n v) =
        logPartition M m v - Real.log (sectorSum M 0 v) := by rw [hm]; ring
    rw [harea] at ht
    refine ht.congr fun r => ?_
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hc.intervalIntegrable ..), hi]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring

open Chemlib.Foundations.Premises Chemlib.SurfaceAndCatalysis.IsothermClass

/-- Conditional binding between two adjacent X sectors at fixed Y activity and temperature. -/
structure SectorPair extends PositiveTemperature where
  /-- Lower sector partition sum. -/
  lower : ℝ
  /-- Upper sector partition sum. -/
  upper : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper

/-- Equal sector weights give unit stepwise association. -/
theorem sectorPair_nonempty : Nonempty SectorPair :=
  ⟨⟨⟨1, one_pos⟩, 1, 1, one_pos, one_pos⟩⟩

instance : AdsorptionIsotherm SectorPair :=
  AdsorptionIsotherm.comap fun m =>
    LangmuirSite.mk (m.upper / m.lower) (div_pos m.upper_pos m.lower_pos)

/-- Condition the ensemble on two neighboring occupied sectors at log activity v. -/
def adjacentPair (t : PositiveTemperature) {k : ℕ} (hk : Occupied M k)
    (hl : Occupied M (k + 1)) (v : ℝ) : SectorPair :=
  ⟨t, sectorSum M k v, sectorSum M (k + 1) v, sector_pos M hk v, sector_pos M hl v⟩

/-- The upper-to-lower probability ratio is the stepwise association times X activity. -/
theorem adjacentPair_odds (t : PositiveTemperature) {k : ℕ} (hk : Occupied M k)
    (hl : Occupied M (k + 1)) (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    occupancyOdds (adjacentPair M t hk hl v) a = association M k (k + 1) v * a :=
  LangmuirSite.occupancyOdds_eq ⟨_, div_pos (sector_pos M hl v) (sector_pos M hk v)⟩ ha

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

section

variable {ι : Type*} [Fintype ι]

/-- Molar linkage free energy for a transition between occupancy sectors. -/
noncomputable def linkageEnergy (m : ModelAssumptions ι) (k l : ℕ) (v : ℝ)
    (RT : Quantity MolarEnergy) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((⟨-Real.log (association m k l v)⟩ : Quantity Dimensionless) * RT)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem linkageEnergy_value (m : ModelAssumptions ι) (k l : ℕ) (v : ℝ)
    (RT : Quantity MolarEnergy) :
    (linkageEnergy m k l v RT).value = (-Real.log (association m k l v)) * RT.value := by
  simp only [linkageEnergy, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem linkageEnergy_toUnits (u : UnitScale)
    (m : ModelAssumptions ι) (k l : ℕ) (v : ℝ)
    (RT : Quantity MolarEnergy) :
    toUnits u (linkageEnergy m k l v RT) =
      (-Real.log (association m k l v)) * toUnits u RT := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [linkageEnergy_value]
  chemlib_units

/-- Recover the original linkage potential at the supplied thermal energy. -/
theorem linkageEnergy_eq (m : ModelAssumptions ι) (k l : ℕ) (v : ℝ)
    (RT : Quantity MolarEnergy) :
    (linkageEnergy m k l v RT).value = linkageFreeEnergy m k l RT.value v := by
  rw [linkageEnergy_value, linkageFreeEnergy]
  chemlib_thermo

end

end Chemlib.Biochemistry.WymanLinkage
