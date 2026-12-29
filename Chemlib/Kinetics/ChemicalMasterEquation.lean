module

public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Kinetics.DeficiencyZeroTheorem
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Pointwise chemical master equation and product Poisson stationarity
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

namespace Chemlib.Kinetics.ReactionNetwork

noncomputable section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
  {k : Rates R} {b : S → ℝ}

/-- The falling factorial automatically blocks unavailable reactants.
The volume factor is written as a quotient to allow order zero. -/
def propensity (k : Rates R) (V : ℝ) (r : R) (n : S → ℕ) : ℝ :=
  let y := N.complexVec (N.source r)
  k r * V / V ^ (∑ i, y i) * ∏ i, (Nat.descFactorial (n i) (y i) : ℝ)

/-- Missing even one reactant prevents firing. -/
theorem propensity_blocked (k : Rates R) (V : ℝ) (r : R) (n : S → ℕ)
    (h : ¬ N.complexVec (N.source r) ≤ n) : N.propensity k V r n = 0 := by
  change ¬ ∀ i, N.complexVec (N.source r) i ≤ n i at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  unfold propensity
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [Nat.descFactorial_of_lt (lt_of_not_ge hi), Nat.cast_zero]), mul_zero]

/-- Forward operator on count weights. The incoming term requires the entire target
complex to be present, avoiding spurious predecessors from truncated subtraction. -/
def master (k : Rates R) (V : ℝ) (P : (S → ℕ) → ℝ) (n : S → ℕ) : ℝ :=
  ∑ r, (let y := N.complexVec (N.source r)
        let z := N.complexVec (N.target r)
        let m := n - z + y
        (if z ≤ n then N.propensity k V r m * P m else 0) - N.propensity k V r n * P n)

/-- All count vectors below componentwise capacities, including the boundary. -/
def countBox (cap : S → ℕ) := Fintype.piFinset fun i => Finset.range (cap i + 1)

/-- The normalized product Poisson formula at a fixed count vector. -/
def poissonWeight (V : ℝ) (b : S → ℝ) (n : S → ℕ) : ℝ :=
  ∏ i, ((V * b i) ^ n i / (Nat.factorial (n i) : ℝ) * Real.exp (-(V * b i)))

omit [DecidableEq S] in
/-- Full support for positive means. -/
theorem poissonWeight_pos {V : ℝ} (hV : 0 < V) (hb : IsPos b) (n : S → ℕ) :
    0 < poissonWeight V b n := by
  apply Finset.prod_pos
  intro i _
  have := hb i
  have := Nat.factorial_pos (n i)
  positivity

private theorem poisson_factor {V c : ℝ} (m y : ℕ) :
    (Nat.descFactorial (m + y) y : ℝ) *
      ((V * c) ^ (m + y) / (Nat.factorial (m + y) : ℝ) * Real.exp (-(V * c))) =
      V ^ y * c ^ y * ((V * c) ^ m / (Nat.factorial m : ℝ) * Real.exp (-(V * c))) := by
  have h : (Nat.factorial m : ℝ) * (Nat.descFactorial (m + y) y : ℝ) =
      (Nat.factorial (m + y) : ℝ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left y m) :
      Nat.factorial m * Nat.descFactorial (m + y) y = Nat.factorial (m + y))
  have hd : 0 < (Nat.descFactorial (m + y) y : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_left y m)
  rw [← h, pow_add, mul_pow V c y]
  field_simp

/-- Removing a source complex turns the stochastic flux into a mass-action flux
times a common shifted Poisson weight. -/
theorem propensity_poisson {V : ℝ} (hV : 0 < V) (k : Rates R) (b : S → ℝ)
    (r : R) (m : S → ℕ) :
    N.propensity k V r (m + N.complexVec (N.source r)) *
        poissonWeight V b (m + N.complexVec (N.source r)) =
      k r * monomial (N.complexVec (N.source r)) b * (V * poissonWeight V b m) := by
  unfold propensity poissonWeight monomial
  dsimp only [Pi.add_apply]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp only [poisson_factor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  field_simp

/-- Anderson–Craciun–Kurtz cancellation pointwise on the full lattice, including
states with zero counts. No infinite sum over predecessor states is used. -/
theorem poisson_stationary {V : ℝ} (hV : 0 < V) (hb : N.IsComplexBalanced k b)
    (n : S → ℕ) : N.master k V (poissonWeight V b) n = 0 := by
  let f := fun a => if N.complexVec a ≤ n then V * poissonWeight V b (n - N.complexVec a)
    else 0
  have hz := N.laplacian_test k b f
  rw [hb.2, dotProduct_zero] at hz
  rw [hz, master]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only
  rw [mul_sub]
  congr 1
  · dsimp only [f]
    split
    · exact N.propensity_poisson hV k b r _
    rw [mul_zero]
  · dsimp only [f]
    split
    · rename_i h
      have he := N.propensity_poisson hV k b r (n - N.complexVec (N.source r))
      have eq : n - N.complexVec (N.source r) + N.complexVec (N.source r) = n :=
        funext fun i => Nat.sub_add_cancel (h i)
      rwa [eq] at he
    · rename_i h
      rw [N.propensity_blocked k V r n h, zero_mul, mul_zero]

/-- A channel contributes equal and opposite point masses only if its destination
remains inside the box. An unavailable source has zero propensity. -/
def reflectingMaster (cap : S → ℕ) (k : Rates R) (V : ℝ) (P : (S → ℕ) → ℝ)
    (n : S → ℕ) : ℝ :=
  ∑ m ∈ countBox cap, ∑ r,
    let d := m - N.complexVec (N.source r) + N.complexVec (N.target r)
    if d ∈ countBox cap then
      N.propensity k V r m * P m * ((if n = d then 1 else 0) - if n = m then 1 else 0)
    else 0

/-- Reflecting truncation conserves total mass exactly for arbitrary weights. -/
theorem reflecting_conservation (cap : S → ℕ) (k : Rates R) (V : ℝ)
    (P : (S → ℕ) → ℝ) :
    ∑ n ∈ countBox cap, N.reflectingMaster cap k V P n = 0 := by
  unfold reflectingMaster
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  dsimp only
  split
  · rename_i hd
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [hd, hm]
  · simp

open Filter Topology

omit [DecidableEq S] in
/-- The product weights have total mass one on the full count lattice.
Increasing cubes exhaust every finite set of states. -/
theorem poisson_normalized {V : ℝ} (hV : 0 < V) (hb : IsPos b) :
    HasSum (poissonWeight V b) 1 := by
  classical
  let g := fun i (m : ℕ) =>
    (V * b i) ^ m / (Nat.factorial m : ℝ) * Real.exp (-(V * b i))
  have hg (i : S) : HasSum (g i) 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (V * b i)).mul_right
      (Real.exp (-(V * b i)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    exact h
  let box := fun m => Fintype.piFinset (fun _ : S => Finset.range m)
  have ht : Tendsto (fun m => ∑ n ∈ box m, poissonWeight V b n) atTop (𝓝 1) := by
    have h := tendsto_finsetProd Finset.univ fun i _ => (hg i).tendsto_sum_nat
    rw [Finset.prod_const_one] at h
    exact h.congr' (Eventually.of_forall fun m => (Finset.sum_prod_piFinset _ g).symm)
  have hn (n : S → ℕ) := (poissonWeight_pos hV hb n).le
  apply hasSum_of_isLUB_of_nonneg _ hn
  constructor
  · rintro _ ⟨s, rfl⟩
    apply ge_of_tendsto ht
    have hsub : ∀ᶠ m in atTop, ∀ n ∈ s, n ∈ box m := by
      apply (Finset.eventually_all s).mpr
      intro n _
      simp only [box, Fintype.mem_piFinset, Finset.mem_range]
      exact eventually_all.mpr fun i => eventually_gt_atTop (n i)
    exact hsub.mono fun _ h => Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hn => h _ hn) (fun n _ _ => hn n)
  · intro z hz
    exact le_of_tendsto ht (Eventually.of_forall fun m => hz ⟨box m, rfl⟩)

/-- Pointwise forward equation for a time-dependent distribution. -/
def SolvesMaster (k : Rates R) (V : ℝ) (P : ℝ → (S → ℕ) → ℝ) : Prop :=
  ∀ t n, HasDerivAt (fun s => P s n) (N.master k V (P t) n) t

/-- The stationary solution is a strictly positive probability distribution. -/
theorem stationary_probability {V : ℝ} (hV : 0 < V) (hb : N.IsComplexBalanced k b) :
    HasSum (poissonWeight V b) 1 ∧ (∀ n, 0 < poissonWeight V b n) ∧
      N.SolvesMaster k V (fun _ => poissonWeight V b) := by
  refine ⟨poisson_normalized hV hb.1, poissonWeight_pos hV hb.1, ?_⟩
  intro t n
  rw [N.poisson_stationary hV hb n]
  exact hasDerivAt_const t _


end

noncomputable section


open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics.ReactionNetworkSystem

variable {M S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem M S] (m : M)

/-- A positive steady state at deficiency zero yields stationary count weights. -/
theorem stationary_of_system_steady {b : S → ℝ} (hb : IsPos b)
    (hd : (toNetwork m).deficiency = 0) (hs : netFlux m b = 0)
    {V : ℝ} (hV : 0 < V) (n : S → ℕ) :
    (toNetwork m).master (rateConst m) V (poissonWeight V b) n = 0 :=
  (toNetwork m).poisson_stationary hV (complexBalanced_of_steady m hb hd hs) n

/-- Expected count for a constant firing propensity. -/
def firingExposure
    (a : Quantity Frequency) (dt : Quantity (base .time)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (a * dt)

/-- SI value of the expected count for a constant firing propensity. -/
@[chemlib_simp] theorem firingExposure_value
    (a : Quantity Frequency) (dt : Quantity (base .time)) :
    (firingExposure a dt).value =
      a.value * dt.value := by
  unfold firingExposure
  chemlib_units

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_firingExposure (u : UnitScale)
    (a : Quantity Frequency) (dt : Quantity (base .time)) :
    toUnits u (firingExposure a dt) =
      toUnits u a * toUnits u dt := by
  rw [firingExposure, toUnits_cast, toUnits_mul]

/-- An unavailable reactant rules out firing over any frozen-state interval. -/
@[chemlib_simp] theorem exposure_blocked (V : ℝ) (r : ReactionLabel m) (n : S → ℕ)
    (h : ¬ (toNetwork m).complexVec ((toNetwork m).source r) ≤ n)
    (dt : Quantity (base .time)) :
    firingExposure ⟨(toNetwork m).propensity (rateConst m) V r n⟩ dt = 0 := by
  apply Quantity.ext
  rw [firingExposure_value, (toNetwork m).propensity_blocked _ _ _ _ h]
  exact zero_mul _

end

end Chemlib.Kinetics.ReactionNetwork

set_option linter.hashCommand false in
#lint only docBlame
