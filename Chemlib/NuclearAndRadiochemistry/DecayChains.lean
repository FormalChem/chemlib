/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.NuclearAndRadiochemistry.RadiocarbonDating
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Serial radioactive decay and the Bateman solutions

## ModelAssumptions

- **Premise structure**: `SerialChain` (5 local fields — `lam`, `lam_pos`, `N`, `S`, `ode`; no
  parent).
- **Physical idealizations**: A closed unbranched chain transfers one nucleus per decay to the
  next member.
- **Validity regime**: Positive rates define dimensionless times `lam i * t`. Distinct-rate
  formulas use nonzero rate differences.
- **Failure modes**: Coincident rates make divided differences singular and require a separate
  limiting expression.
- **Regime-independent results**: Summing the balance equations cancels the internal fluxes even
  at coincident rates.

Every radioactive species undergoes first-order decay at a constant positive rate.
Each decay produces exactly one nucleus of the next species. The terminal daughter
is stable. The system is closed, with no external production, neutron activation,
or other sources or sinks. Populations are real-valued and have nonnegative initial
values in the positivity results. The serial-chain ODE holds at every real time.

For two radioactive species, distinct rates and equal positive rates use separate
solutions. Daughter peaks and activity ratios assume a positive initial parent
population and an initially absent radioactive daughter. Transient equilibrium
requires the parent rate to be smaller than the daughter rate. Secular equilibrium
takes the long-time limit first and then sends the ratio of rates to zero.
-/
@[expose] public section
noncomputable section

namespace Chemlib.NuclearAndRadiochemistry.DecayChains

open Filter Set
open scoped Topology BigOperators

/-- Inflow from the predecessor minus outflow to the next species. -/
def chainRate {n : ℕ} (lam : Fin (n + 1) → ℝ) (N : Fin (n + 1) → ℝ → ℝ)
    (k : Fin (n + 1)) (t : ℝ) : ℝ :=
  if (k : ℕ) = 0 then -lam k * N k t
  else
    let pred : Fin (n + 1) := ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    lam pred * N pred t - lam k * N k t

/-- A chain with indices zero through n for the radioactive species and a stable sink S. -/
structure SerialChain (n : ℕ) where
  /-- Decay constant of each radioactive member. -/
  lam : Fin (n + 1) → ℝ
  lam_pos : ∀ k, 0 < lam k
  /-- Population trajectory of each radioactive member. -/
  N : Fin (n + 1) → ℝ → ℝ
  /-- Population of the stable terminal daughter over time. -/
  S : ℝ → ℝ
  ode : ∀ t, (∀ k, HasDerivAt (N k) (chainRate lam N k t) t) ∧
    HasDerivAt S (lam (Fin.last n) * N (Fin.last n) t) t

/-- A closed serial chain conserves the sum of all populations. -/
theorem serialChain_total_conserved {n : ℕ} (c : SerialChain n) (t : ℝ) :
    (∑ k, c.N k t) + c.S t = (∑ k, c.N k 0) + c.S 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => (∑ k, c.N k u) + c.S u) 0 s := by
    let flux (k : Fin (n+1)) := c.lam k * c.N k s
    have cancel : (∑ k, chainRate c.lam c.N k s) + flux (Fin.last n) = 0 := by
      rw [Fin.sum_univ_succ]
      change -c.lam 0 * c.N 0 s + (∑ i : Fin n, (flux i.castSucc - flux i.succ)) +
        flux (Fin.last n) = 0
      rw [Finset.sum_sub_distrib]
      have balance := (Fin.sum_univ_castSucc flux).symm.trans (Fin.sum_univ_succ flux)
      dsimp only [flux] at *
      linarith
    rw [← cancel]
    exact (HasDerivAt.fun_sum (fun k _ => (c.ode s).1 k)).add (c.ode s).2
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-! ## Finite chains with a pure initial parent -/

/-- Bateman's divided differences on the prefix ending at `k`. A final rate of zero
also permits a stable last member. -/
def bateman {n : ℕ} (lam : Fin (n + 1) → ℝ) (P : ℝ) (k : Fin (n + 1)) (t : ℝ) : ℝ :=
  P * (∏ j ∈ Finset.Iio k, lam j) *
    ∑ i ∈ Finset.Iic k, Real.exp (-lam i * t) / ∏ j ∈ (Finset.Iic k).erase i, (lam j - lam i)

variable {n : ℕ} {lam : Fin (n + 1) → ℝ}

/-- The top coefficient of the constant interpolant at the nodes `-lam i` vanishes
on every prefix with at least two members. -/
theorem bateman_initial_population (hl : Function.Injective lam) (P : ℝ)
    (k : Fin (n + 1)) : bateman lam P k 0 = if k = 0 then P else 0 := by
  split_ifs with hk
  · subst k
    have he : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext; simp
    simp [bateman, he]
  have hcard : 1 < (Finset.Iic k).card := Finset.one_lt_card.mpr
    ⟨0, Finset.mem_Iic.mpr (Fin.zero_le k), k, Finset.mem_Iic.mpr le_rfl, Ne.symm hk⟩
  have hinj : Function.Injective (fun i => -lam i) := fun _ _ h => hl (neg_injective h)
  have hc := Lagrange.coeff_eq_sum (s := Finset.Iic k) hinj.injOn (P := 1)
    (by rw [Polynomial.degree_one]; exact_mod_cast Nat.zero_lt_of_lt hcard)
  have hn : (Finset.Iic k).card - 1 ≠ 0 := by omega
  rw [Polynomial.coeff_one, ite_eq_right (by omega)] at hc
  simp only [Polynomial.eval_one, neg_sub_neg] at hc
  simp only [bateman, mul_zero, Real.exp_zero, ← hc]

private theorem linear_unique {f g b : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, HasDerivAt f (b t - a * f t) t)
    (hg : ∀ t, HasDerivAt g (b t - a * g t) t) (h0 : f 0 = g 0) : f = g := by
  let w := fun t => (f t - g t) * Real.exp (a * t)
  have hd (t : ℝ) : HasDerivAt w 0 t := by
    apply (((hf t).sub (hg t)).mul ((hasDerivAt_id t).const_mul a).exp).congr_deriv
    simp only [id_eq, Pi.sub_apply]
    ring
  funext t
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [w, h0, Real.exp_ne_zero, sub_eq_zero] using h

/-- Global uniqueness for arbitrary initial data, including repeated and zero rates. -/
theorem chainRate_unique {N M : Fin (n + 1) → ℝ → ℝ}
    (hN : ∀ t k, HasDerivAt (N k) (chainRate lam N k t) t)
    (hM : ∀ t k, HasDerivAt (M k) (chainRate lam M k t) t)
    (h0 : ∀ k, N k 0 = M k 0) : N = M := by
  funext k
  induction k using Fin.induction with
  | zero =>
    apply linear_unique (a := lam 0) (b := fun _ => 0) _ _ (h0 0)
    · intro t
      simpa [chainRate] using hN t 0
    · intro t
      simpa [chainRate] using hM t 0
  | succ i ih =>
    apply linear_unique (a := lam i.succ) (b := fun t => lam i.castSucc * M i.castSucc t)
      _ (fun t => hM t i.succ) (h0 i.succ)
    rw [← ih]
    exact fun t => hN t i.succ

/-- For two closed chains the same initial populations also fix the stable sink. -/
theorem serialChain_unique (c d : SerialChain n) (hl : c.lam = d.lam)
    (h0 : ∀ k, c.N k 0 = d.N k 0) (hs : c.S 0 = d.S 0) :
    c.N = d.N ∧ c.S = d.S := by
  have hN := chainRate_unique (fun t => (c.ode t).1)
    (M := d.N) (fun t => by rw [hl]; exact (d.ode t).1) h0
  refine ⟨hN, funext fun t => ?_⟩
  have h := serialChain_total_conserved c t
  rw [hN, hs, ← serialChain_total_conserved d t] at h
  exact add_left_cancel h

/-- Population of the parent. -/
def batemanN1 (l1 N10 t : ℝ) : ℝ := N10 * Real.exp (-l1 * t)

/-- Radioactive daughter for distinct rates. -/
def batemanN2 (l1 l2 N10 N20 t : ℝ) : ℝ :=
  N10 * l1 / (l2 - l1) * (Real.exp (-l1 * t) - Real.exp (-l2 * t)) + N20 * Real.exp (-l2 * t)

/-- Stable daughter for distinct rates. -/
def batemanN3 (l1 l2 N10 N20 N30 t : ℝ) : ℝ :=
  N30 + N10 * (1 - (l2 * Real.exp (-l1 * t) - l1 * Real.exp (-l2 * t)) / (l2 - l1)) +
    N20 * (1 - Real.exp (-l2 * t))

/-- Radioactive daughter for equal rates. -/
def resonantN2 (l N10 N20 t : ℝ) : ℝ := (N10 * l * t + N20) * Real.exp (-l * t)

/-- Stable daughter for equal rates. -/
def batemanN3Res (l N10 N20 N30 t : ℝ) : ℝ :=
  N10 + N20 + N30 - batemanN1 l N10 t - resonantN2 l N10 N20 t

/-- Peak time for the initially absent radioactive daughter with distinct rates. -/
def daughterPeakTime (l1 l2 : ℝ) : ℝ := Real.log (l2 / l1) / (l2 - l1)

private theorem decayExp_deriv (l t : ℝ) :
    HasDerivAt (fun s => Real.exp (-l * s)) (Real.exp (-l * t) * -l) t := by
  simpa using ((hasDerivAt_id t).const_mul (-l)).exp

/-- Every component of the explicit formula satisfies the corresponding balance,
including the unforced parent equation at index zero. -/
theorem hasDerivAt_bateman (hl : Function.Injective lam) (P t : ℝ) (k : Fin (n + 1)) :
    HasDerivAt (bateman lam P k) (chainRate lam (bateman lam P) k t) t := by
  let D (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) := ∏ j ∈ s.erase i, (lam j - lam i)
  let E (i : Fin (n + 1)) := Real.exp (-lam i * t)
  apply ((HasDerivAt.fun_sum (u := Finset.Iic k) (fun i _ =>
    (decayExp_deriv (lam i) t).div_const (D (Finset.Iic k) i))).const_mul
      (P * ∏ j ∈ Finset.Iio k, lam j)).congr_deriv
  induction k using Fin.cases with
  | zero =>
    change _ = -lam 0 * bateman lam P 0 t
    simp [bateman, D]
    ring
  | succ i =>
    let s := Finset.Iic i.castSucc
    have hi : i.succ ∉ s := by simp [s]
    have hs : Finset.Iic i.succ = insert i.succ s := by
      ext j
      simp only [s, Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]
      omega
    have hp : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]
      omega
    have hsum :
        (∑ j ∈ Finset.Iic i.succ, E j * -lam j / D (Finset.Iic i.succ) j) +
          lam i.succ * (∑ j ∈ Finset.Iic i.succ, E j / D (Finset.Iic i.succ) j) =
        ∑ j ∈ s, E j / D s j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, hs, Finset.sum_insert hi]
      rw [show E i.succ * -lam i.succ / D (insert i.succ s) i.succ +
        lam i.succ * (E i.succ / D (insert i.succ s) i.succ) = 0 by ring, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i.succ ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
      have hdiff := sub_ne_zero.mpr (hl.ne hne)
      unfold D
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert
        (fun h => hi (Finset.mem_of_mem_erase h))]
      field_simp
      ring
    change _ = lam i.castSucc * bateman lam P i.castSucc t - lam i.succ * bateman lam P i.succ t
    unfold bateman
    rw [hp, Finset.prod_insert (by simp)]
    dsimp only [E, D, s] at hsum
    dsimp only [D]
    rw [← hsum]
    ring

/-- The parent population satisfies its first-order loss equation. -/
theorem hasDerivAt_batemanN1 {l1 : ℝ} (_hl1 : 0 < l1) (N10 t : ℝ) :
    HasDerivAt (batemanN1 l1 N10) (-l1 * batemanN1 l1 N10 t) t := by
  convert (decayExp_deriv l1 t).const_mul N10 using 1 <;> unfold batemanN1 <;> ring

/-- The daughter population gains parent decays and loses its own decays. -/
theorem hasDerivAt_batemanN2 {l1 l2 : ℝ} (_hl1 : 0 < l1) (_hl2 : 0 < l2)
    (hne : l1 ≠ l2) (N10 N20 t : ℝ) :
    HasDerivAt (batemanN2 l1 l2 N10 N20)
      (l1 * batemanN1 l1 N10 t - l2 * batemanN2 l1 l2 N10 N20 t) t := by
  convert (((decayExp_deriv l1 t).sub (decayExp_deriv l2 t)).const_mul
    (N10 * l1 / (l2 - l1))).add ((decayExp_deriv l2 t).const_mul N20) using 1
  · rfl
  · unfold batemanN1 batemanN2
    field_simp [sub_ne_zero.mpr hne.symm]
    ring

/-- The three Bateman populations sum to their initial inventory. -/
theorem bateman_total_conserved {l1 l2 : ℝ} (hne : l1 ≠ l2) (N10 N20 N30 t : ℝ) :
    batemanN1 l1 N10 t + batemanN2 l1 l2 N10 N20 t + batemanN3 l1 l2 N10 N20 N30 t =
      N10 + N20 + N30 := by
  unfold batemanN1 batemanN2 batemanN3
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

/-- The stable final population accumulates daughter decays. -/
theorem hasDerivAt_batemanN3 {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hne : l1 ≠ l2)
    (N10 N20 N30 t : ℝ) :
    HasDerivAt (batemanN3 l1 l2 N10 N20 N30) (l2 * batemanN2 l1 l2 N10 N20 t) t := by
  have terminal : batemanN3 l1 l2 N10 N20 N30 = fun s =>
      N10 + N20 + N30 - (batemanN1 l1 N10 s + batemanN2 l1 l2 N10 N20 s) := by
    funext s
    linarith [bateman_total_conserved hne N10 N20 N30 s]
  rw [terminal]
  convert ((hasDerivAt_batemanN1 hl1 N10 t).add
    (hasDerivAt_batemanN2 hl1 hl2 hne N10 N20 t)).const_sub (N10 + N20 + N30) using 1
  ring

/-- The equal-rate daughter formula satisfies the production and loss equation. -/
theorem hasDerivAt_resonantN2 {l : ℝ} (_hl : 0 < l) (N10 N20 t : ℝ) :
    HasDerivAt (resonantN2 l N10 N20)
      (l * batemanN1 l N10 t - l * resonantN2 l N10 N20 t) t := by
  convert ((((hasDerivAt_id t).const_mul (N10 * l)).add_const N20).mul
    (decayExp_deriv l t)) using 1
  · rfl
  · unfold batemanN1 resonantN2
    simp only [id_eq]
    ring

/-- The equal-rate terminal population starts at its prescribed value. -/
theorem batemanN3Res_zero (l N10 N20 N30 : ℝ) :
    batemanN3Res l N10 N20 N30 0 = N30 := by
  simp [batemanN3Res, batemanN1, resonantN2]
  ring

/-- The equal-rate terminal population accumulates daughter decays. -/
theorem hasDerivAt_batemanN3Res {l : ℝ} (hl : 0 < l) (N10 N20 N30 t : ℝ) :
    HasDerivAt (batemanN3Res l N10 N20 N30) (l * resonantN2 l N10 N20 t) t := by
  convert ((hasDerivAt_batemanN1 hl N10 t).const_sub (N10 + N20 + N30)).sub
    (hasDerivAt_resonantN2 hl N10 N20 t) using 1
  · rfl
  · ring

/-- The equal-rate chain conserves its initial inventory. -/
theorem resonant_total_conserved (l N10 N20 N30 t : ℝ) :
    batemanN1 l N10 t + resonantN2 l N10 N20 t + batemanN3Res l N10 N20 N30 t =
      N10 + N20 + N30 := by
  unfold batemanN3Res
  ring

/-- The Bateman populations attain their prescribed initial values. -/
theorem bateman_initial {l1 l2 : ℝ} (hne : l1 ≠ l2) (N10 N20 N30 : ℝ) :
    batemanN1 l1 N10 0 = N10 ∧ batemanN2 l1 l2 N10 N20 0 = N20 ∧
      batemanN3 l1 l2 N10 N20 N30 0 = N30 := by
  simp [batemanN1, batemanN2, batemanN3, sub_ne_zero.mpr hne.symm]

/-- The equal-rate daughter starts at its prescribed population. -/
theorem resonantN2_zero (l N10 N20 : ℝ) : resonantN2 l N10 N20 0 = N20 := by
  simp [resonantN2]

private theorem terminal_nonneg {f g : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s ≥ 0, 0 ≤ g s) (hzero : 0 ≤ f 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s).deriv ▸ hg s (interior_subset hs))
  exact hzero.trans (hm self_mem_Ici ht ht)

/-- The Bateman populations remain nonnegative at nonnegative times. -/
theorem bateman_nonneg {l1 l2 N10 N20 N30 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hne : l1 ≠ l2) (h1 : 0 ≤ N10) (h2 : 0 ≤ N20) (h3 : 0 ≤ N30) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ batemanN1 l1 N10 t ∧ 0 ≤ batemanN2 l1 l2 N10 N20 t ∧
      0 ≤ batemanN3 l1 l2 N10 N20 N30 t := by
  have daughter (s : ℝ) (hs : 0 ≤ s) : 0 ≤ batemanN2 l1 l2 N10 N20 s := by
    unfold batemanN2
    apply add_nonneg _ (mul_nonneg h2 (Real.exp_pos _).le)
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact mul_nonneg (div_nonneg (mul_nonneg h1 hl1.le) (sub_nonneg.mpr hab.le))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab.le) hs)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 hl1.le) (sub_nonpos.mpr hba.le))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hba.le) hs)))
  refine ⟨mul_nonneg h1 (Real.exp_pos _).le, daughter t ht, ?_⟩
  apply terminal_nonneg (hasDerivAt_batemanN3 hl1 hl2 hne N10 N20 N30)
    (fun s hs => mul_nonneg hl2.le (daughter s hs)) _ ht
  rwa [(bateman_initial hne N10 N20 N30).2.2]

/-- The equal-rate populations remain nonnegative at nonnegative times. -/
theorem resonant_nonneg {l N10 N20 N30 : ℝ} (hl : 0 < l) (h1 : 0 ≤ N10)
    (h2 : 0 ≤ N20) (h3 : 0 ≤ N30) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ batemanN1 l N10 t ∧ 0 ≤ resonantN2 l N10 N20 t ∧ 0 ≤ batemanN3Res l N10 N20 N30 t := by
  have daughter (s : ℝ) (hs : 0 ≤ s) : 0 ≤ resonantN2 l N10 N20 s :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg h1 hl.le) hs) h2) (Real.exp_pos _).le
  refine ⟨mul_nonneg h1 (Real.exp_pos _).le, daughter t ht, ?_⟩
  apply terminal_nonneg (hasDerivAt_batemanN3Res hl N10 N20 N30)
    (fun s hs => mul_nonneg hl.le (daughter s hs)) _ ht
  rwa [batemanN3Res_zero]

/-- The peak-time expression is positive for any two distinct positive rates. -/
theorem daughterPeakTime_pos {l1 l2 : ℝ} (h1 : 0 < l1) (h2 : 0 < l2)
    (hne : l1 ≠ l2) : 0 < daughterPeakTime l1 l2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos (Real.log_pos ((one_lt_div h1).2 h)) (sub_pos.2 h)
  · exact div_pos_of_neg_of_neg (Real.log_neg (div_pos h2 h1) ((div_lt_one h1).2 h)) (sub_neg.2 h)

-- Factoring out a positive exponential leaves a divided difference. Its denominator
-- changes sign together with its numerator when the two decay rates exchange order.
private theorem peak_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (P t : ℝ) :
    deriv (batemanN2 a b P 0) t = P * a ^ 2 * Real.exp (-b * t) *
      ((Real.exp ((b - a) * daughterPeakTime a b) - Real.exp ((b - a) * t)) / (b - a)) := by
  have hd := sub_ne_zero.mpr hne.symm
  have hp : (b - a) * daughterPeakTime a b = Real.log (b / a) := by
    unfold daughterPeakTime
    field_simp
  have he : Real.exp (-a * t) = Real.exp (-b * t) * Real.exp ((b - a) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [(hasDerivAt_batemanN2 ha hb hne P 0 t).deriv, hp, Real.exp_log (div_pos hb ha)]
  unfold batemanN1 batemanN2
  rw [he]
  field_simp [ha.ne', hd]
  ring

private theorem exp_diff_div_pos {d s t : ℝ} (hd : d ≠ 0) (hst : s < t) :
    0 < (Real.exp (d * t) - Real.exp (d * s)) / d := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst h))) h
  · exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst h))) h

private theorem peak_deriv_sign {a b P : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hP : 0 < P)
    (t : ℝ) : (t < daughterPeakTime a b → 0 < deriv (batemanN2 a b P 0) t) ∧
      (daughterPeakTime a b < t → deriv (batemanN2 a b P 0) t < 0) := by
  rw [peak_deriv ha hb hne]
  have hfac : 0 < P * a ^ 2 * Real.exp (-b * t) := by positivity
  constructor
  · exact fun ht => mul_pos hfac (exp_diff_div_pos (sub_ne_zero.mpr hne.symm) ht)
  · intro ht
    apply mul_neg_of_pos_of_neg hfac
    have h := exp_diff_div_pos (sub_ne_zero.mpr hne.symm) ht
    rwa [← neg_pos, ← neg_div, neg_sub]

/-- The daughter peak time is characterized by the balance of production and decay. -/
theorem daughterPeak_time_iff {a b P B : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hP : 0 < P) (hB : B = 0) (t : ℝ) :
    deriv (batemanN2 a b P B) t = 0 ↔ t = daughterPeakTime a b := by
  subst B
  constructor
  · intro h
    rcases lt_trichotomy t (daughterPeakTime a b) with ht | ht | ht
    · exact ((peak_deriv_sign ha hb hne hP t).1 ht).ne' h |>.elim
    · exact ht
    · exact ((peak_deriv_sign ha hb hne hP t).2 ht).ne h |>.elim
  · rintro rfl
    simp [peak_deriv ha hb hne]

/-- The daughter population rises up to its peak. -/
theorem daughterPeak_mono {a b P B : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hP : 0 < P) (hB : B = 0) :
    StrictMonoOn (batemanN2 a b P B) (Iic (daughterPeakTime a b)) := by
  subst B
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun t _ => (hasDerivAt_batemanN2 ha hb hne P 0 t).continuousAt.continuousWithinAt)
  simpa only [interior_Iic, mem_Iio] using fun t ht => (peak_deriv_sign ha hb hne hP t).1 ht

/-- The daughter population falls after its peak. -/
theorem daughterPeak_antitone {a b P B : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hP : 0 < P) (hB : B = 0) :
    StrictAntiOn (batemanN2 a b P B) (Ici (daughterPeakTime a b)) := by
  subst B
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (hasDerivAt_batemanN2 ha hb hne P 0 t).continuousAt.continuousWithinAt)
  simpa only [interior_Ici, mem_Ioi] using fun t ht => (peak_deriv_sign ha hb hne hP t).2 ht

/-- At resonance the sole stationary point is also a strict global maximum. -/
theorem resonantPeakTime {l P B : ℝ} (hl : 0 < l) (hP : 0 < P) (hB : B = 0) :
    (∀ t, deriv (resonantN2 l P B) t = 0 ↔ t = 1 / l) ∧
      ∀ t ≠ 1 / l, resonantN2 l P B t < resonantN2 l P B (1 / l) := by
  subst B
  have hd (t : ℝ) : deriv (resonantN2 l P 0) t =
      (P * l * Real.exp (-l * t)) * (1 - t * l) := by
    rw [(hasDerivAt_resonantN2 hl P 0 t).deriv]
    unfold batemanN1 resonantN2
    ring
  have hfac (t : ℝ) : 0 < P * l * Real.exp (-l * t) := by positivity
  have hc : Continuous (resonantN2 l P 0) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_resonantN2 hl P 0 t).continuousAt)
  constructor
  · intro t
    rw [hd, mul_eq_zero, or_iff_right (hfac t).ne', eq_div_iff hl.ne']
    constructor <;> intro h <;> linarith
  · intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have hm : StrictMonoOn (resonantN2 l P 0) (Iic (1 / l)) := by
        apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
        rw [interior_Iic]
        intro s hs
        rw [hd]
        exact mul_pos (hfac s) (sub_pos.mpr ((lt_div_iff₀ hl).mp hs))
      exact hm h.le self_mem_Iic h
    · have hm : StrictAntiOn (resonantN2 l P 0) (Ici (1 / l)) := by
        apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
        rw [interior_Ici]
        intro s hs
        rw [hd]
        exact mul_neg_of_pos_of_neg (hfac s) (sub_neg.mpr ((div_lt_iff₀ hl).mp hs))
      exact hm self_mem_Ici h.le h

private theorem population_ratio_eq {a b P : ℝ} (hP : 0 < P) (t : ℝ) :
    batemanN2 a b P 0 t / batemanN1 a P t =
      a / (b - a) * (1 - Real.exp ((a - b) * t)) := by
  have he : Real.exp (-b * t) = Real.exp (-a * t) * Real.exp ((a - b) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold batemanN1 batemanN2
  rw [he]
  field_simp [hP.ne', (Real.exp_pos (-a * t)).ne']
  ring

private theorem activity_ratio_eq (a b P t : ℝ) :
    b * batemanN2 a b P 0 t / (a * batemanN1 a P t) =
      (b / a) * (batemanN2 a b P 0 t / batemanN1 a P t) := by ring

/-- For faster daughter decay the daughter-to-parent population ratio approaches a limit. -/
theorem tendsto_transient_equilibrium {a b P : ℝ} (_ha : 0 < a) (hab : a < b) (hP : 0 < P) :
    Tendsto (fun t => batemanN2 a b P 0 t / batemanN1 a P t) atTop (𝓝 (a / (b - a))) := by
  have he : Tendsto (fun t : ℝ => Real.exp ((a - b) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hab))
  simp_rw [population_ratio_eq hP]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he |>.const_mul (a / (b - a))

/-- For faster daughter decay the activity ratio approaches its transient equilibrium value. -/
theorem tendsto_activity_ratio {a b P : ℝ} (ha : 0 < a) (hab : a < b) (hP : 0 < P) :
    Tendsto (fun t => b * batemanN2 a b P 0 t / (a * batemanN1 a P t)) atTop
      (𝓝 (b / (b - a))) := by
  simp_rw [activity_ratio_eq]
  convert (tendsto_transient_equilibrium ha hab hP).const_mul (b / a) using 2
  field_simp [ha.ne', sub_ne_zero.mpr hab.ne']

/-- The long-time activity ratio in terms of the rate ratio r = a / b. -/
theorem activityRatio_eq_of_rates {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    b / (b - a) = 1 / (1 - a / b) := by
  have hb := (ha.trans hab).ne'
  have hr := (div_lt_one (ha.trans hab)).2 hab
  field_simp [hb, sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hr.ne']

/-- Second limit of secular equilibrium, after the time limit at fixed rates. -/
theorem activityRatio_tendsto_one :
    Tendsto (fun r : ℝ => 1 / (1 - r)) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun r : ℝ => 1 / (1 - r)) 0 := by fun_prop (disch := norm_num)
  simpa using h.continuousWithinAt.tendsto (s := Ioi 0)

/-- For faster parent decay both daughter-to-parent ratios diverge. -/
theorem activityRatio_diverges_of_gt {a b P : ℝ} (hb : 0 < b) (hba : b < a) (hP : 0 < P) :
    Tendsto (fun t => batemanN2 a b P 0 t / batemanN1 a P t) atTop atTop ∧
      Tendsto (fun t => b * batemanN2 a b P 0 t / (a * batemanN1 a P t)) atTop atTop := by
  have ha := hb.trans hba
  have he : Tendsto (fun t : ℝ => Real.exp ((a - b) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 hba))
  have hp : Tendsto (fun t => batemanN2 a b P 0 t / batemanN1 a P t) atTop atTop := by
    simp_rw [population_ratio_eq hP]
    have hd := (tendsto_atTop_add_const_right _
        (-1) he).const_mul_atTop (div_pos ha (sub_pos.mpr hba))
    convert hd using 1
    funext t
    rw [show b - a = -(a - b) by ring, div_neg]
    ring
  refine ⟨hp, ?_⟩
  simp_rw [activity_ratio_eq]
  exact hp.const_mul_atTop (div_pos hb ha)

/-- Two radioactive species with distinct rates and an initially pure parent. -/
def batemanChain : SerialChain 1 where
  lam := ![1, 2]
  lam_pos := by intro k; fin_cases k <;> norm_num
  N := ![batemanN1 1 1, batemanN2 1 2 1 0]
  S := batemanN3 1 2 1 0 0
  ode := by
    intro t
    have h₂ : (0 : ℝ) < 2 := by norm_num
    have hne : (1 : ℝ) ≠ 2 := by norm_num
    constructor
    · intro k
      fin_cases k
      · exact hasDerivAt_batemanN1 zero_lt_one 1 t
      · exact hasDerivAt_batemanN2 zero_lt_one h₂ hne 1 0 t
    · exact hasDerivAt_batemanN3 zero_lt_one h₂ hne 1 0 0 t

/-! ### Dimensional bridge -/

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

variable (k₁ k₂ : Quantity Frequency)

/-- Daughter peak time for two distinct decay rates. -/
def peakTime (k₁ k₂ : Quantity Frequency) : Quantity (base .time) :=
  Quantity.cast (by dim_eq)
    ((Quantity.cast (by dim_eq) (k₂ / k₁) : Quantity Dimensionless).log / (k₂ - k₁))

/-- The dimensionless rate ratio recovers the scalar peak formula. -/
theorem peakTime_si (_h₁ : 0 < k₁.value) (_h₂ : 0 < k₂.value) (_hne : k₁.value ≠ k₂.value) :
    (peakTime k₁ k₂).value = daughterPeakTime k₁.value k₂.value := rfl

/-- The daughter peak occurs after the initial time for either ordering of rates. -/
theorem peakTime_pos (h₁ : 0 < k₁.value) (h₂ : 0 < k₂.value) (hne : k₁.value ≠ k₂.value) :
    0 < (peakTime k₁ k₂).value :=
  daughterPeakTime_pos h₁ h₂ hne

end

/-- One parent-to-daughter decay, tracking both populations in the closed pair. -/
structure DecayPair where
  /-- Parent decay constant. -/
  k : Quantity Frequency
  hk : 0 < k.value

/-- A Bateman parent population gives the correct age independently of daughter kinetics. -/
@[chemlib_simp] theorem DecayPair.age (m : DecayPair) {n₀ : ℝ} (hn : 0 < n₀) (t : ℝ) :
    RadiocarbonDating.age m.k.value n₀ (batemanN1 m.k.value n₀ t) = t := by
  rw [batemanN1, neg_mul]
  exact RadiocarbonDating.age_activity hn m.hk

/-- Reconstruct exposure from the surviving fraction. -/
theorem DecayPair.exposure (m : DecayPair) {n₀ : ℝ} (hn : 0 < n₀)
    (t : Quantity (base .time)) :
    (Quantity.cast (by dim_eq) (m.k * t) : Quantity Dimensionless).value =
      m.k.value * RadiocarbonDating.age m.k.value n₀ (batemanN1 m.k.value n₀ t.value) := by
  rw [m.age hn]
  chemlib_units

end Chemlib.NuclearAndRadiochemistry.DecayChains
