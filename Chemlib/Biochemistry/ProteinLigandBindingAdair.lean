/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.StatisticalMechanics.GrandCanonical
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Adair equilibrium binding and the Hill slope

A single ligand of activity x exchanges with a protein having n binding sites.
The unliganded weight is the reference state. There are no linked ligands.
See Wyman and Gill, Binding and Linkage (1990), Chapter 2.

The Hill slope is a local response of the occupancy odds to activity. Its site
count bound uses only the support of the occupancy distribution. For two sites
a slope above one detects increasing intrinsic step constants. With more sites
the converse fails, even at half saturation, as the four-site example shows.

## ModelAssumptions

- **Coefficients**: For positive site count, the unbound weight is one, all weights are
  nonnegative and the fully bound weight is positive.
- **Physical idealizations**: A single ligand binds at up to `n` sites with fixed Adair
  coefficients.
- **Validity regime**: Use positive activity for the log slope and a positive site count for
  normalization. At positive activity, the grand ensemble on occupancies `0,…,n` with field
  `log x` has the binding polynomial as its partition function and the same mean and variance.
- **Failure modes**: With only the unbound state populated, occupancy is constant and its variance
  vanishes.
- **Regime-independent results**: The binding polynomial is the zeroth weighted sum even at zero
  activity.
-/
@[expose] public section
namespace Chemlib.Biochemistry.ProteinLigandBindingAdair

noncomputable section
open Finset Set
open Chemlib.StatisticalMechanics

/-- Unnormalized sum of an observable of the number of bound ligands. -/
def weightedSum (n : ℕ) (β f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ range (n + 1), f i * (β i * x ^ i)

/-- Total statistical weight of all occupancy classes. -/
def bindingPolynomial (n : ℕ) (β : ℕ → ℝ) : ℝ → ℝ := weightedSum n β (fun _ => 1)

/-- Binding sum weighted by the number of bound ligands. -/
def firstMomentSum (n : ℕ) (β : ℕ → ℝ) : ℝ → ℝ := weightedSum n β (fun i => i)

/-- Binding sum weighted by the squared number of bound ligands. -/
def secondMomentSum (n : ℕ) (β : ℕ → ℝ) : ℝ → ℝ := weightedSum n β (fun i => (i : ℝ)^2)

/-- Mean number of bound ligands per protein. -/
def meanOccupancy (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  firstMomentSum n β x / bindingPolynomial n β x

/-- Mean fraction of occupied sites. -/
def fractionalOccupancy (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ := meanOccupancy n β x / n

/-- Population average of the squared deviation from the mean number bound. -/
def occupancyVariance (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  weightedSum n β (fun i => ((i : ℝ) - meanOccupancy n β x)^2) x / bindingPolynomial n β x

private theorem weightedSum_eq_grandMoment (n : ℕ) (β f : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    weightedSum n β f x = GrandCanonical.moment (fun i : Fin (n + 1) => β i)
      (fun (_ : Unit) i => (i : ℝ)) (fun i => f i) (fun _ => Real.log x) := by
  rw [weightedSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [GrandCanonical.weight, mul_comm (Real.log x), Real.exp_nat_mul, Real.exp_log hx,
    mul_comm (f i)]

/-- The binding polynomial is the grand partition sum at log activity. -/
theorem bindingPolynomial_eq_grandPartition (n : ℕ) (β : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    bindingPolynomial n β x = GrandCanonical.partition (fun i : Fin (n + 1) => β i)
      (fun (_ : Unit) i => (i : ℝ)) (fun _ => Real.log x) :=
  weightedSum_eq_grandMoment n β (fun _ => 1) hx

/-- Mean occupancy is the corresponding grand canonical mean. -/
theorem meanOccupancy_eq_grandMean (n : ℕ) (β : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    meanOccupancy n β x = GrandCanonical.mean (fun i : Fin (n + 1) => β i)
      (fun (_ : Unit) i => (i : ℝ)) (fun i => (i : ℝ)) (fun _ => Real.log x) := by
  rw [meanOccupancy, firstMomentSum, weightedSum_eq_grandMoment n β _ hx,
    bindingPolynomial_eq_grandPartition n β hx]
  rfl

/-- Occupancy fluctuations agree with the grand canonical variance. -/
theorem occupancyVariance_eq_grandVariance (n : ℕ) (β : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    occupancyVariance n β x = GrandCanonical.variance (fun i : Fin (n + 1) => β i)
      (fun (_ : Unit) i => (i : ℝ)) (fun i => (i : ℝ)) (fun _ => Real.log x) := by
  rw [occupancyVariance, weightedSum_eq_grandMoment n β _ hx,
    bindingPolynomial_eq_grandPartition n β hx, meanOccupancy_eq_grandMean n β hx]
  simp only [sq, GrandCanonical.variance, GrandCanonical.covariance, GrandCanonical.mean]

/-- Logarithmic activity derivative of the log odds, written as x times d/dx. -/
def hillCoefficient (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * deriv (fun t => Real.log (fractionalOccupancy n β t / (1 - fractionalOccupancy n β t))) x

/-- Adair coefficients for identical independent sites of affinity `K`. -/
def independentCoefficients (n : ℕ) (K : ℝ) (i : ℕ) : ℝ := n.choose i * K ^ i

/-- Intrinsic constant for the transition from i to i+1, corrected for multiplicity. -/
def intrinsicConstant (n : ℕ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * β (i + 1) / (((n : ℝ) - i) * β i)

variable {n : ℕ} {β : ℕ → ℝ} {x : ℝ}

/-- Expand the binding polynomial by ligand count. -/
theorem bindingPolynomial_expansion (n : ℕ) (β : ℕ → ℝ) (x : ℝ) :
    bindingPolynomial n β x = ∑ i ∈ range (n + 1), β i * x^i := by
  simp [bindingPolynomial, weightedSum]

private lemma weight_nonneg
    (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x)
    {i : ℕ} (hi : i ∈ range (n + 1)) : 0 ≤ β i * x^i :=
  mul_nonneg (hβ i (mem_range_succ_iff.mp hi)) (pow_nonneg hx.le _)

private lemma poly_pos
    (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x) : 0 < bindingPolynomial n β x := by
  rw [bindingPolynomial_expansion]
  exact sum_pos' (fun _ hi => weight_nonneg hβ hx hi) ⟨0, by simp, by simp [h₀]⟩

private lemma weightedSum_scale (c : ℝ) (n : ℕ) (β f : ℕ → ℝ) (x : ℝ) :
    weightedSum n (fun i => c * β i) f x = c * weightedSum n β f x := by
  unfold weightedSum
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- A common coefficient factor scales the binding polynomial. -/
theorem bindingPolynomial_scale (c : ℝ) (n : ℕ) (β : ℕ → ℝ) (x : ℝ) :
    bindingPolynomial n (fun i => c * β i) x = c * bindingPolynomial n β x :=
  weightedSum_scale c n β _ x

/-- A nonzero common coefficient factor cancels in fractional occupancy. -/
theorem fractionalOccupancy_scale {c : ℝ} (hc : c ≠ 0) (n : ℕ) (β : ℕ → ℝ) (x : ℝ) :
    fractionalOccupancy n (fun i => c * β i) x = fractionalOccupancy n β x := by
  unfold fractionalOccupancy meanOccupancy firstMomentSum
  rw [bindingPolynomial_scale, weightedSum_scale, mul_div_mul_left _ _ hc]

/-- At nonzero activity the first moment determines the polynomial derivative. -/
theorem bindingPolynomial_hasDerivAt_firstMoment (n : ℕ) (β : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (bindingPolynomial n β) (firstMomentSum n β x / x) x := by
  unfold bindingPolynomial firstMomentSum weightedSum
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  simp only [one_mul]
  convert (hasDerivAt_pow i x).const_mul (β i) using 1
  cases i with
  | zero => simp
  | succ j => simp [pow_succ]; field_simp

private lemma weightedSum_deriv (n : ℕ) (β f : ℕ → ℝ) (hx : 0 < x) :
    HasDerivAt (weightedSum n β f) (weightedSum n β (fun i => f i * i) x / x) x := by
  unfold weightedSum
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_pow i x).const_mul (β i)).const_mul (f i)) using 1
  cases i with
  | zero => simp
  | succ j => simp [pow_succ]; field_simp

private lemma first_deriv (n : ℕ) (β : ℕ → ℝ) (hx : 0 < x) :
    HasDerivAt (firstMomentSum n β) (secondMomentSum n β x / x) x := by
  simpa [firstMomentSum, secondMomentSum, sq] using weightedSum_deriv n β (fun i => (i : ℝ)) hx

/-- The log derivative of the binding polynomial gives occupancy per site. -/
theorem fractionalOccupancy_eq_logDerivative
    (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x) :
    fractionalOccupancy n β x = x * deriv (fun t => Real.log (bindingPolynomial n β t)) x / n := by
  rw [((bindingPolynomial_hasDerivAt_firstMoment n β hx.ne').log (poly_pos h₀ hβ hx).ne').deriv]
  unfold fractionalOccupancy meanOccupancy
  field_simp

private lemma mean_bounds
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x) :
    0 < meanOccupancy n β x ∧ meanOccupancy n β x < n := by
  have hp := poly_pos h₀ hβ hx
  have hm : 0 < firstMomentSum n β x := by
    apply sum_pos' (fun i hi => mul_nonneg (Nat.cast_nonneg i) (weight_nonneg hβ hx hi))
    exact ⟨n, by simp, mul_pos (Nat.cast_pos.mpr hsites)
      (mul_pos hfull (pow_pos hx _))⟩
  refine ⟨div_pos hm hp, (div_lt_iff₀ hp).mpr ?_⟩
  rw [bindingPolynomial_expansion, mul_sum]
  unfold firstMomentSum weightedSum
  apply sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range_succ_iff.mp hi))
      (weight_nonneg hβ hx hi)
  · exact ⟨0, by simp, by simpa [h₀] using (Nat.cast_pos.mpr hsites : 0 < (n : ℝ))⟩

/-- Positive endpoint weights keep fractional occupancy strictly between zero and one. -/
theorem fractionalOccupancy_mem_Ioo
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x) :
    fractionalOccupancy n β x ∈ Set.Ioo 0 1 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hsites
  obtain ⟨hl, hu⟩ := mean_bounds hsites h₀ hβ hfull hx
  exact ⟨div_pos hl hn, (div_lt_one hn).mpr hu⟩

private lemma variance_eq_moments
    (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x) :
    occupancyVariance n β x = secondMomentSum n β x / bindingPolynomial n β x -
      (meanOccupancy n β x)^2 := by
  let m := meanOccupancy n β x
  have he : weightedSum n β (fun i => ((i : ℝ) - m)^2) x =
      secondMomentSum n β x - 2 * m * firstMomentSum n β x + m^2 * bindingPolynomial n β x := by
    unfold weightedSum secondMomentSum firstMomentSum bindingPolynomial
    simp only [weightedSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change weightedSum n β _ x / _ = _
  rw [he]
  dsimp only [m, meanOccupancy]
  field_simp [(poly_pos h₀ hβ hx).ne']
  ring

private lemma saturation_deriv
    (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x) :
    HasDerivAt (fractionalOccupancy n β) (occupancyVariance n β x / (n * x)) x := by
  have hd := ((first_deriv n β hx).div (bindingPolynomial_hasDerivAt_firstMoment n β hx.ne')
    (poly_pos h₀ hβ hx).ne').div_const (n : ℝ)
  convert hd using 1
  · rfl
  rw [variance_eq_moments h₀ hβ hx, meanOccupancy]
  field_simp

/-- The occupancy slope equals the variance divided by site count and activity. -/
theorem fractionalOccupancy_deriv_eq_variance
    (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x) :
    deriv (fractionalOccupancy n β) x = occupancyVariance n β x / (n * x) :=
  (saturation_deriv h₀ hβ hx).deriv

/-- Both endpoint states contribute to a strictly positive occupancy slope. -/
theorem fractionalOccupancy_deriv_pos
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x) :
    0 < deriv (fractionalOccupancy n β) x := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hsites
  rw [fractionalOccupancy_deriv_eq_variance h₀ hβ hx]
  apply div_pos _ (mul_pos hn hx)
  apply div_pos _ (poly_pos h₀ hβ hx)
  apply sum_pos' (fun i hi => mul_nonneg (sq_nonneg _) (weight_nonneg hβ hx hi))
  refine ⟨0, by simp, ?_⟩
  simpa [h₀] using sq_pos_of_pos (mean_bounds hsites h₀ hβ hfull hx).1

/-- Fractional occupancy increases strictly with positive ligand activity. -/
theorem fractionalOccupancy_strictMonoOn
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) :
    StrictMonoOn (fractionalOccupancy n β) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hx => (saturation_deriv h₀ hβ hx).continuousAt.continuousWithinAt)
  exact fun _ hx => fractionalOccupancy_deriv_pos hsites h₀ hβ hfull (interior_subset hx)

private lemma hill_chain {Y : ℝ → ℝ} {s : ℝ} (hd : HasDerivAt Y s x) (hy : Y x ∈ Set.Ioo 0 1) :
    x * deriv (fun t => Real.log (Y t / (1 - Y t))) x = x * s / (Y x * (1 - Y x)) := by
  have hc : 0 < 1 - Y x := sub_pos.mpr hy.2
  have hd' := ((hd.div (hd.const_sub 1) hc.ne').log (div_pos hy.1 hc).ne').deriv
  simp only [Pi.div_apply] at hd'
  rw [hd']
  field_simp [hc.ne', hy.1.ne']
  ring

/-- The Hill coefficient is the variance relative to independent sites at equal occupancy. -/
theorem hillCoefficient_eq_variance
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x) :
    hillCoefficient n β x = occupancyVariance n β x /
      (n * fractionalOccupancy n β x * (1 - fractionalOccupancy n β x)) := by
  rw [hillCoefficient, hill_chain (saturation_deriv h₀ hβ hx)
    (fractionalOccupancy_mem_Ioo hsites h₀ hβ hfull hx)]
  field_simp

/-- At half saturation the Hill coefficient is four times the variance per site. -/
theorem halfSaturation_hillCoefficient
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x)
    (hy : fractionalOccupancy n β x = 1 / 2) :
    hillCoefficient n β x = 4 * occupancyVariance n β x / n := by
  rw [hillCoefficient_eq_variance hsites h₀ hβ hfull hx, hy]
  ring

private lemma secondMoment_le
    (hβ : ∀ i ≤ n, 0 ≤ β i) (hx : 0 < x) :
    secondMomentSum n β x ≤ n * firstMomentSum n β x := by
  unfold secondMomentSum firstMomentSum weightedSum
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  dsimp only
  rw [← mul_assoc (n : ℝ), sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range_succ_iff.mp hi)) (Nat.cast_nonneg i))
    (weight_nonneg hβ hx hi)

/-- The number of sites bounds the Hill coefficient. -/
theorem hillCoefficient_le_sites
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x) :
    hillCoefficient n β x ≤ n := by
  obtain ⟨hl, hu⟩ := fractionalOccupancy_mem_Ioo hsites h₀ hβ hfull hx
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hsites
  have hp := poly_pos h₀ hβ hx
  rw [hillCoefficient_eq_variance hsites h₀ hβ hfull hx,
    div_le_iff₀ (mul_pos (mul_pos hn hl) (sub_pos.mpr hu)),
    variance_eq_moments h₀ hβ hx]
  unfold fractionalOccupancy meanOccupancy
  field_simp [hn.ne', hp.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr (secondMoment_le hβ hx)) hp.le]

/-- Independent sites give the binomial binding polynomial. -/
theorem independent_bindingPolynomial (n : ℕ) (K x : ℝ) :
    bindingPolynomial n (independentCoefficients n K) x = (1 + K * x)^n := by
  rw [bindingPolynomial_expansion, add_comm 1, add_pow]
  apply sum_congr rfl
  intro i _
  simp only [independentCoefficients, one_pow, mul_one, mul_pow]
  ring

/-- Independent sites share the single-site binding curve. -/
theorem independent_fractionalOccupancy (hn : 0 < n) {K : ℝ} (hK : 0 < K) (hx : 0 < x) :
    fractionalOccupancy n (independentCoefficients n K) x = K * x / (1 + K * x) := by
  have h₀ : independentCoefficients n K 0 = 1 := by simp [independentCoefficients]
  have hβ (i : ℕ) (_ : i ≤ n) : 0 ≤ independentCoefficients n K i := by
    unfold independentCoefficients
    positivity
  rw [fractionalOccupancy_eq_logDerivative h₀ hβ hx]
  simp_rw [independent_bindingPolynomial]
  have ha : HasDerivAt (fun t : ℝ => 1 + K * t) K x := by
    simpa using (((hasDerivAt_id x).const_mul K).const_add 1)
  have hb : 0 < 1 + K * x := by positivity
  have hd := ((ha.pow n).log (pow_pos hb _).ne').deriv
  simp only [Pi.pow_apply] at hd
  rw [hd]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ _ m]
    field_simp

/-- The Hill coefficient of independent sites is one. -/
theorem independent_hillCoefficient (hn : 0 < n) {K : ℝ} (hK : 0 < K) (hx : 0 < x) :
    hillCoefficient n (independentCoefficients n K) x = 1 := by
  have he : (fun t => Real.log (fractionalOccupancy n (independentCoefficients n K) t /
      (1 - fractionalOccupancy n (independentCoefficients n K) t))) =ᶠ[nhds x]
      (fun t => Real.log (K * t)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [independent_fractionalOccupancy hn hK ht]
    congr 1
    have hp : 0 < 1 + K * t := by positivity
    field_simp [hp.ne']
    ring
  have hd := (((hasDerivAt_id x).const_mul K).log (mul_pos hK hx).ne').deriv
  simp only [id_eq, mul_one] at hd
  rw [hillCoefficient, he.deriv_eq, hd]
  field_simp

private lemma hill_gt_one_iff
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) (hx : 0 < x) :
    1 < hillCoefficient n β x ↔
      (secondMomentSum n β x - firstMomentSum n β x) *
          (n * bindingPolynomial n β x - firstMomentSum n β x) >
        firstMomentSum n β x * (n * firstMomentSum n β x - secondMomentSum n β x) := by
  obtain ⟨hl, hu⟩ := fractionalOccupancy_mem_Ioo hsites h₀ hβ hfull hx
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hsites
  have hp := poly_pos h₀ hβ hx
  rw [hillCoefficient_eq_variance hsites h₀ hβ hfull hx,
    lt_div_iff₀ (mul_pos (mul_pos hn hl) (sub_pos.mpr hu)),
    variance_eq_moments h₀ hβ hx]
  unfold fractionalOccupancy meanOccupancy
  field_simp [hn.ne', hp.ne']
  constructor <;> intro hlt <;> linarith

/-- For two sites, positive cooperativity is equivalent to increasing intrinsic affinity. -/
theorem twoSite_positiveCooperativity_iff (h₀ : β 0 = 1) (hb : 0 < β 1)
    (h₂ : 0 < β 2) (hx : 0 < x) :
    1 < hillCoefficient 2 β x ↔ intrinsicConstant 2 β 0 < intrinsicConstant 2 β 1 := by
  have hβ (i : ℕ) (hi : i ≤ 2) : 0 ≤ β i := by
    interval_cases i <;> simp [h₀, hb.le, h₂.le]
  rw [hill_gt_one_iff (by decide : 0 < 2) h₀ hβ h₂ hx]
  norm_num [firstMomentSum, secondMomentSum, bindingPolynomial, weightedSum,
    intrinsicConstant, sum_range_succ, h₀]
  field_simp
  constructor <;> intro hlt
  · nlinarith [mul_pos (sq_pos_of_pos hx) h₂]
  · nlinarith [mul_pos (sq_pos_of_pos hx) (show 0 < 4 * β 2 - β 1 ^ 2 by nlinarith)]

/-- At half occupancy this four-site model has a Hill slope above one despite
a decrease between its first two intrinsic association constants. -/
theorem fourSite_cooperativity_counterexample :
    ∃ β : ℕ → ℝ, β 0 = 1 ∧ (∀ i ≤ 4, 0 ≤ β i) ∧ 0 < β 4 ∧
      fractionalOccupancy 4 β 1 = 1 / 2 ∧
      hillCoefficient 4 β 1 = 16 / 11 ∧ intrinsicConstant 4 β 1 < intrinsicConstant 4 β 0 := by
  let β : ℕ → ℝ := fun i => if i = 1 ∨ i = 3 then 4 else 1
  have h₀ : β 0 = 1 := by norm_num [β]
  have hβ (i : ℕ) (_ : i ≤ 4) : 0 ≤ β i := by dsimp [β]; split <;> norm_num
  have h₄ : 0 < β 4 := by norm_num [β]
  have hy : fractionalOccupancy 4 β 1 = 1 / 2 := by
    norm_num [fractionalOccupancy, meanOccupancy, firstMomentSum, bindingPolynomial,
      weightedSum, sum_range_succ, β]
  refine ⟨β, h₀, hβ, h₄, hy, ?_, by norm_num [intrinsicConstant, β]⟩
  rw [halfSaturation_hillCoefficient (by decide : 0 < 4) h₀ hβ h₄ one_pos hy,
    variance_eq_moments h₀ hβ one_pos]
  norm_num [meanOccupancy, firstMomentSum, secondMomentSum, bindingPolynomial, weightedSum,
    sum_range_succ, β]

/-- Pairwise comparison of two strictly positive weight sequences: if their
ratio increases, the first sequence gives a larger mean index. -/
private lemma increasing_ratio_tilt {n : ℕ} (hn : 1 < n) (A B r : ℕ → ℝ)
    (hb : ∀ i < n, 0 < B i) (ha : ∀ i < n, A i = r i * B i)
    (hr : StrictMonoOn r (Set.Iio n)) :
    (∑ i ∈ range n, A i) * (∑ i ∈ range n, i * B i) <
      (∑ i ∈ range n, i * A i) * (∑ i ∈ range n, B i) := by
  let d (i j : ℕ) : ℝ := ((i : ℝ) - j) * (A i * B j - A j * B i)
  have factor {i j : ℕ} (hi : i < n) (hj : j < n) :
      d i j = (((i : ℝ) - j) * (r i - r j)) * (B i * B j) := by
    dsimp [d]
    rw [ha i hi, ha j hj]
    ring
  have nonneg {i j : ℕ} (hi : i < n) (hj : j < n) : 0 ≤ d i j := by
    rw [factor hi hj]
    apply mul_nonneg _ (mul_pos (hb i hi) (hb j hj)).le
    rcases le_total j i with hji | hij
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))
        (sub_nonneg.mpr (hr.monotoneOn hj hi hji))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij))
        (sub_nonpos.mpr (hr.monotoneOn hi hj hij))
  have hz : 0 < n := by omega
  have hs : 0 < ∑ i ∈ range n, ∑ j ∈ range n, d i j := by
    apply sum_pos' (fun i hi => sum_nonneg (fun j hj =>
      nonneg (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)))
    refine ⟨1, Finset.mem_range.mpr hn, sum_pos' (fun j hj => nonneg hn (Finset.mem_range.mp hj))
      ⟨0, Finset.mem_range.mpr hz, ?_⟩⟩
    rw [factor hn hz]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hr hz hn (by decide))))
      (mul_pos (hb 1 hn) (hb 0 hz))
  let term (i j : ℕ) : ℝ := (i * A i) * B j - A i * (j * B j)
  have decomp (i j : ℕ) : d i j = term i j + term j i := by dsimp [d, term]; ring
  simp only [decomp, sum_add_distrib] at hs
  rw [sum_comm (f := fun i j => term j i)] at hs
  simp only [term, sum_sub_distrib, ← mul_sum, ← sum_mul] at hs
  linarith

/-- The sufficient direction for arbitrary site count follows by comparing
the populations weighted by bound and vacant site counts. -/
theorem increasingIntrinsicConstants_hillCoefficient_gt_one (h₀ : β 0 = 1)
    (hn : 1 < n) (hβ : ∀ i ≤ n, 0 < β i)
    (hr : StrictMonoOn (intrinsicConstant n β) (Set.Iio n)) (hx : 0 < x) :
    1 < hillCoefficient n β x := by
  let w (i : ℕ) : ℝ := β i * x^i
  let A (i : ℕ) : ℝ := ((i : ℝ) + 1) * w (i + 1)
  let B (i : ℕ) : ℝ := ((n : ℝ) - i) * w i
  have hb (i : ℕ) (hi : i < n) : 0 < B i :=
    mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (mul_pos (hβ i hi.le) (pow_pos hx _))
  have ha (i : ℕ) (hi : i < n) : A i = (x * intrinsicConstant n β i) * B i := by
    have hd : 0 < ((n : ℝ) - i) * β i := mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (hβ i hi.le)
    dsimp [A, B, w, intrinsicConstant]
    rw [pow_succ]
    linear_combination -(x * x^i) * (div_mul_cancel₀ (((i : ℝ) + 1) * β (i + 1)) hd.ne')
  have tilt := increasing_ratio_tilt hn A B (fun i => x * intrinsicConstant n β i) hb ha
    (fun i hi j hj hij => mul_lt_mul_of_pos_left (hr hi hj hij) hx)
  have a0 : ∑ i ∈ range n, A i = firstMomentSum n β x := by
    unfold firstMomentSum weightedSum
    rw [sum_range_succ']
    simp [A, w]
  have a1 : ∑ i ∈ range n, i * A i = secondMomentSum n β x - firstMomentSum n β x := by
    unfold secondMomentSum firstMomentSum weightedSum
    rw [← sum_sub_distrib, sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, add_zero,
      Nat.cast_succ]
    apply sum_congr rfl
    intro i _
    dsimp [A, w]
    ring
  have b0 : ∑ i ∈ range n, B i = n * bindingPolynomial n β x - firstMomentSum n β x := by
    rw [bindingPolynomial_expansion]
    unfold firstMomentSum weightedSum
    rw [mul_sum, ← sum_sub_distrib, sum_range_succ]
    simp [B, w, sub_mul]
  have b1 : ∑ i ∈ range n, i * B i = n * firstMomentSum n β x - secondMomentSum n β x := by
    unfold secondMomentSum firstMomentSum weightedSum
    rw [mul_sum, ← sum_sub_distrib, sum_range_succ]
    simp only [sq, mul_assoc, sub_self, add_zero]
    apply sum_congr rfl
    intro i _
    dsimp [B, w]
    ring
  apply (hill_gt_one_iff (by omega : 0 < n) h₀ (fun i hi => (hβ i hi).le) (hβ n le_rfl) hx).mpr
  simpa only [a0, a1, b0, b1] using tilt

/-- Positive activity gives interior occupancy, positive slope and a bounded Hill coefficient. -/
theorem occupancy_bounds
    (hsites : 0 < n) (h₀ : β 0 = 1) (hβ : ∀ i ≤ n, 0 ≤ β i) (hfull : 0 < β n) :
    ∀ x > 0, fractionalOccupancy n β x ∈ Set.Ioo 0 1 ∧
      0 < deriv (fractionalOccupancy n β) x ∧ hillCoefficient n β x ≤ n := by
  intro x hx
  exact ⟨fractionalOccupancy_mem_Ioo hsites h₀ hβ hfull hx,
    fractionalOccupancy_deriv_pos hsites h₀ hβ hfull hx,
    hillCoefficient_le_sites hsites h₀ hβ hfull hx⟩

open Chemlib.Foundations.Premises Chemlib.SurfaceAndCatalysis.IsothermClass

/-- A fixed-temperature binding polynomial normalized by its unbound weight. -/
structure AdairIsotherm extends PositiveTemperature where
  /-- Number of ligand sites. -/
  sites : ℕ
  /-- Macroscopic formation constants. -/
  coeff : ℕ → ℝ
  /-- Normalized, nonnegative coefficients with support at both endpoints. -/
  valid : 0 < sites ∧ coeff 0 = 1 ∧ (∀ i ≤ sites, 0 ≤ coeff i) ∧ 0 < coeff sites

/-- A single site of unit affinity has both endpoint weights equal to one. -/
theorem adairIsotherm_nonempty : Nonempty AdairIsotherm :=
  ⟨⟨⟨1, one_pos⟩, 1, fun _ => 1, ⟨by decide, rfl, fun _ _ => zero_le_one, one_pos⟩⟩⟩

private theorem empty_fraction (m : AdairIsotherm) :
    fractionalOccupancy m.sites m.coeff 0 = 0 := by
  have hz : firstMomentSum m.sites m.coeff 0 = 0 := by
    unfold firstMomentSum weightedSum
    apply Finset.sum_eq_zero
    intro i _
    cases i <;> simp
  simp [fractionalOccupancy, meanOccupancy, hz]

/-- The normalized Adair curve defines a monotone adsorption isotherm. -/
instance : AdsorptionIsotherm AdairIsotherm where
  coverage m := fractionalOccupancy m.sites m.coeff
  coverage_nonneg m _ hx := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, empty_fraction]
    obtain ⟨hn, h₀, hβ, hf⟩ := m.valid
    exact (fractionalOccupancy_mem_Ioo hn h₀ hβ hf h).1.le
  coverage_le_one m _ hx := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, empty_fraction]
      exact zero_le_one
    obtain ⟨hn, h₀, hβ, hf⟩ := m.valid
    exact (fractionalOccupancy_mem_Ioo hn h₀ hβ hf h).2.le
  coverage_monoOn m := by
    obtain ⟨hn, h₀, hβ, hf⟩ := m.valid
    exact (fractionalOccupancy_strictMonoOn hn h₀ hβ hf).monotoneOn
  coverage_zero m := by exact empty_fraction m

/-- The occupied fraction is the normalized first moment of the binding polynomial. -/
theorem AdairIsotherm.coverage_eq (m : AdairIsotherm) (a : ℝ) :
    AdsorptionIsotherm.coverage m a = fractionalOccupancy m.sites m.coeff a := rfl

/-- At half coverage the Hill coefficient measures fluctuations per site. -/
theorem AdairIsotherm.hill_at_half (m : AdairIsotherm) {a : ℝ} (ha : 0 < a)
    (h : IsHalfCoverage m a) :
    hillCoefficient m.sites m.coeff a = 4 * occupancyVariance m.sites m.coeff a / m.sites := by
  obtain ⟨hn, h₀, hβ, hf⟩ := m.valid
  exact halfSaturation_hillCoefficient hn h₀ hβ hf ha h

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Occupied site concentration for Adair weights at ligand activity `x`. -/
noncomputable def occupiedSites (n : ℕ) (β : ℕ → ℝ) (x : ℝ)
    (sites : Quantity Concentration) : Quantity Concentration :=
  Quantity.cast (by dim_eq) ((⟨fractionalOccupancy n β x⟩ : Quantity Dimensionless) * sites)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem occupiedSites_value (n : ℕ) (β : ℕ → ℝ) (x : ℝ)
    (sites : Quantity Concentration) :
    (occupiedSites n β x sites).value = (fractionalOccupancy n β x) * sites.value := by
  simp only [occupiedSites, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem occupiedSites_toUnits (u : UnitScale) (n : ℕ) (β : ℕ → ℝ) (x : ℝ)
    (sites : Quantity Concentration) :
    toUnits u (occupiedSites n β x sites) =
      (fractionalOccupancy n β x) * toUnits u sites := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [occupiedSites_value]
  chemlib_units

end Chemlib.Biochemistry.ProteinLigandBindingAdair
