module
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.Kinetics.ActivatedRateInterface

public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Kinetics.FirstOrderRateLaws

/-!
# Parallel competing reactions and product branching selectivity

## Physical scope

In an isothermal closed batch of constant volume, each irreversible channel consumes one
unit of the common reactant and forms one unit of its own product. Integrating
the channel balances relates each product concentration to the amount consumed.
Time is real, with initially absent products at time zero. Product ratios and
selectivities describe positive times, when products are present.

Reference: K. J. Laidler, *Chemical Kinetics*, 3rd ed. (1987), Chapters 1–2.
-/

@[expose] public section

namespace Chemlib.Kinetics.ParallelReactions

noncomputable section
open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Overall first-order loss rate of the common reactant. -/
def totalRate (k : ι → ℝ) : ℝ := ∑ i, k i

/-- Differential balances and initial data for parallel channels with positive rates. -/
structure IsSolution (k : ι → ℝ) (A₀ : ℝ) (A : ℝ → ℝ) (P : ι → ℝ → ℝ) : Prop where
  rate_pos : ∀ i, 0 < k i
  initial_pos : 0 < A₀
  reactant_balance : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution (totalRate k) A
  product_balance : ∀ i t, HasDerivAt (P i) (k i * A t) t
  reactant_initial : A 0 = A₀
  product_initial : ∀ i, P i 0 = 0

/-- Fraction of the initial reactant still present at time `t`. -/
def remainingFraction (A₀ : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ := A t / A₀

/-- Fraction of the initial reactant consumed by time `t` (conversion). -/
def consumedFraction (A₀ : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ := (A₀ - A t) / A₀

/-- Concentration of product `i` as a fraction of the total product concentration. -/
def selectivity (P : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := P i t / ∑ j, P j t

variable {k : ι → ℝ} {A₀ : ℝ} {A : ℝ → ℝ} {P : ι → ℝ → ℝ}

private theorem first_order_trajectory {q : ℝ} {c : ℝ → ℝ}
    (hc : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution q c) (t : ℝ) :
    c t = c 0 * Real.exp (-q * t) := by
  have h (s : ℝ) : HasDerivAt (fun x => c x * Real.exp (q * x)) 0 s := by
    apply ((hc s).fun_mul (((hasDerivAt_id s).const_mul q).exp)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa using he

/-- An antiderivative of the channel flux, expressed in terms of reactant loss. -/
private theorem channel_primitive
    (hA : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution (totalRate k) A)
    (hk : 0 < totalRate k) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => (k i / totalRate k) * (A₀ - A s)) (k i * A t) t := by
  apply (((hA t).const_sub A₀).const_mul (k i / totalRate k)).congr_deriv
  field_simp

/-- A nonempty family of positive rates has positive total rate. -/
theorem totalRate_pos [Nonempty ι] (hk : ∀ i, 0 < k i) : 0 < totalRate k :=
  Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty

variable (h : IsSolution k A₀ A P)
include h

/-- Reactant and products together account for the initial concentration. -/
theorem mass_conservation (t : ℝ) : A t + ∑ i, P i t = A₀ := by
  have hd (s : ℝ) : HasDerivAt (fun u => A u + ∑ i, P i u) 0 s := by
    apply ((h.reactant_balance s).add (HasDerivAt.fun_sum
      fun i (_ : i ∈ Finset.univ) => h.product_balance i s)).congr_deriv
    simp [totalRate, ← Finset.sum_mul]
  simpa [h.reactant_initial, h.product_initial] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The common reactant decays exponentially at the total rate. -/
theorem reactant_trajectory (t : ℝ) : A t = A₀ * Real.exp (-totalRate k * t) := by
  rw [first_order_trajectory h.reactant_balance t, h.reactant_initial]

/-- Normalization removes the initial concentration from reactant decay. -/
theorem remainingFraction_eq_exp (t : ℝ) :
    remainingFraction A₀ A t = Real.exp (-totalRate k * t) := by
  rw [remainingFraction, reactant_trajectory h]
  field_simp [h.initial_pos.ne']

/-- The consumed fraction is the complement of exponential survival. -/
theorem consumedFraction_eq_one_sub_exp (t : ℝ) :
    consumedFraction A₀ A t = 1 - Real.exp (-totalRate k * t) := by
  rw [consumedFraction, sub_div, div_self h.initial_pos.ne']
  rw [← remainingFraction, remainingFraction_eq_exp h]

variable [Nonempty ι]

/-- The common reactant is exhausted in the long-time limit. -/
theorem reactant_tendsto_zero : Tendsto A atTop (𝓝 0) :=
  Chemlib.Kinetics.FirstOrderRateLaws.concentration_tendsto_zero h.reactant_balance
    (totalRate_pos h.rate_pos) (h.reactant_initial ▸ h.initial_pos)

/-- Each product receives its rate-weighted share of total consumption. -/
theorem product_eq_share_consumed (i : ι) (t : ℝ) :
    P i t = (k i / totalRate k) * (A₀ - A t) := by
  have hd (s : ℝ) : HasDerivAt (fun u => P i u - (k i / totalRate k) * (A₀ - A u)) 0 s := by
    simpa using (h.product_balance i s).fun_sub
      (channel_primitive (A₀ := A₀) h.reactant_balance (totalRate_pos h.rate_pos) i s)
  have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [h.reactant_initial, h.product_initial, sub_eq_zero] using heq

/-- The product trajectory approaches its limiting yield exponentially. -/
theorem product_trajectory (i : ι) (t : ℝ) :
    P i t = (k i / totalRate k) * A₀ * (1 - Real.exp (-totalRate k * t)) := by
  rw [product_eq_share_consumed h, reactant_trajectory h]
  ring

omit h in
/-- Fixed rate constants and initial concentration determine the closed batch trajectory. -/
theorem solution_existsUnique (k : ι → ℝ) (hk : ∀ i, 0 < k i) (A₀ : ℝ) (h₀ : 0 < A₀) :
    ∃! x : (ℝ → ℝ) × (ι → ℝ → ℝ), IsSolution k A₀ x.1 x.2 := by
  obtain ⟨a, ⟨ha, ha₀⟩, unique⟩ :=
    Chemlib.Kinetics.FirstOrderRateLaws.solution_existsUnique (totalRate k) A₀ (totalRate_pos hk) h₀
  refine ⟨(a, fun i t => (k i / totalRate k) * (A₀ - a t)),
    ⟨hk, h₀, ha, channel_primitive ha (totalRate_pos hk), ha₀, by simp [ha₀]⟩, ?_⟩
  rintro ⟨b, p⟩ hb
  have hab : b = a := unique b ⟨hb.reactant_balance, hb.reactant_initial⟩
  apply Prod.ext hab
  funext i t
  exact (product_eq_share_consumed hb i t).trans (by rw [← hab])

private theorem consumed_amount_pos {t : ℝ} (ht : 0 < t) : 0 < A₀ - A t := by
  have hdec := Chemlib.Kinetics.FirstOrderRateLaws.concentration_strictAnti h.reactant_balance
    (totalRate_pos h.rate_pos) (h.reactant_initial.symm ▸ h.initial_pos)
  exact sub_pos.mpr (h.reactant_initial ▸ hdec (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show t ∈ Set.Ici 0 from le_of_lt ht) ht)

/-- The branching ratio is independent of both positive sampling time and initial concentration. -/
theorem branching_ratio (i j : ι) {t : ℝ} (ht : 0 < t) :
    P i t / P j t = k i / k j := by
  simp only [product_eq_share_consumed h]
  field_simp [(consumed_amount_pos h ht).ne', (totalRate_pos h.rate_pos).ne', (h.rate_pos j).ne']

/-- At positive times selectivity equals the channel fraction of the total rate. -/
theorem selectivity_eq_rate_fraction (i : ι) {t : ℝ} (ht : 0 < t) :
    selectivity P i t = k i / totalRate k := by
  have hsum : ∑ j, P j t = A₀ - A t := by linarith [mass_conservation h t]
  rw [selectivity, hsum, product_eq_share_consumed h,
    mul_div_cancel_right₀ _ (consumed_amount_pos h ht).ne']

/-- Every active channel has positive selectivity at positive times. -/
theorem selectivity_pos (i : ι) {t : ℝ} (ht : 0 < t) : 0 < selectivity P i t := by
  rw [selectivity_eq_rate_fraction h i ht]
  exact div_pos (h.rate_pos i) (totalRate_pos h.rate_pos)

/-- A competing channel keeps each individual selectivity below unity. -/
theorem selectivity_lt_one (hcard : 2 ≤ Fintype.card ι) (i : ι) {t : ℝ} (ht : 0 < t) :
    selectivity P i t < 1 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨j, hji⟩ := exists_ne i
  rw [selectivity_eq_rate_fraction h i ht, div_lt_one (totalRate_pos h.rate_pos)]
  exact Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
    (h.rate_pos j) (fun l _ _ => (h.rate_pos l).le)

/-- The channel selectivities sum to unity at every positive time. -/
theorem sum_selectivity_eq_one {t : ℝ} (ht : 0 < t) : ∑ i, selectivity P i t = 1 := by
  simp only [selectivity_eq_rate_fraction h _ ht, ← Finset.sum_div]
  exact div_self (totalRate_pos h.rate_pos).ne'

/-- The initial reactant amount times the branching fraction gives the final yield. -/
theorem final_product_yield (i : ι) : Tendsto (P i) atTop (𝓝 ((k i / totalRate k) * A₀)) := by
  have hlim := (tendsto_const_nhds (x := A₀)).sub (reactant_tendsto_zero h)
  simpa [sub_zero, ← product_eq_share_consumed h] using hlim.const_mul (k i / totalRate k)

end
end Chemlib.Kinetics.ParallelReactions

namespace Chemlib.Kinetics.ParallelReactions

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Combined rate of reactant consumption. -/
noncomputable def totalLoss {ι : Type*} [Fintype ι] (ks : ι → ℝ)
    (c : Quantity Concentration) :
    Quantity ReactionRate :=
  Quantity.cast (by dim_eq) ((⟨totalRate ks⟩ : Quantity Frequency) * c)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem totalLoss_value {ι : Type*} [Fintype ι] (ks : ι → ℝ)
    (c : Quantity Concentration) :
    (totalLoss ks c).value =
      totalRate ks * c.value := by
  rfl

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_totalLoss (u : UnitScale)
    {ι : Type*} [Fintype ι] (ks : ι → ℝ)
    (c : Quantity Concentration) :
    toUnits u (totalLoss ks c) =
      toUnits u (⟨totalRate ks⟩ : Quantity Frequency) * toUnits u c := by
  unfold totalLoss
  chemlib_units

open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

/-- Activated channels consume a positive concentration at a positive total rate. -/
theorem activatedLoss_pos {M ι : Type*} [ActivatedRateLaw M] [Fintype ι] [Nonempty ι]
    (m : ι → M) {rt : ℝ} (ht : 0 < rt) (c : Quantity Concentration) (hc : 0 < c.value) :
    0 < (totalLoss (fun i => rate (m i) rt) c).value :=
  mul_pos (totalRate_pos (fun i => rate_pos (m i) ht)) hc

end Chemlib.Kinetics.ParallelReactions

noncomputable section

namespace Chemlib.Kinetics

open ReactionNetworkSystem

/-- Independent branches from A to B and C. -/
structure ParallelBranchingNetwork where
  /-- First rate. -/
  k₁ : ℝ
  /-- Second rate. -/
  k₂ : ℝ
  /-- Positive first coefficient. -/
  first : 0 < k₁
  /-- Positive second coefficient. -/
  second : 0 < k₂

instance ParallelBranchingNetwork.system :
    ReactionNetworkSystem ParallelBranchingNetwork (Fin 3) where
  complexCount _ := 3
  reactionCount _ := 2
  toNetwork _ :=
    { complexVec := ![![1, 0, 0],
        ![0, 1, 0],
        ![0, 0, 1]]
      source := ![0, 0]
      target := ![1, 2] }
  rateConst n := ![n.k₁, n.k₂]
  rateConst_pos n i := by
    fin_cases i
    · exact n.first
    · exact n.second

/-- Branching gives total first-order loss and two separate product rates. -/
theorem ParallelBranchingNetwork.flux (n : ParallelBranchingNetwork) (x : Fin 3 → ℝ) :
    netFlux n x =
      ![-ParallelReactions.totalRate ![n.k₁, n.k₂] * x 0, n.k₁ * x 0, n.k₂ * x 0] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.sum_univ_succ, Fin.prod_univ_succ, ReactionNetwork.rxnVec,
      ParallelReactions.totalRate]
  ring

end Chemlib.Kinetics

end
