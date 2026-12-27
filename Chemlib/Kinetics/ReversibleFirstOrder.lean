/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Foundations.Premises
public import Chemlib.Kinetics.FirstOrderRateLaws
public import Chemlib.Foundations.StoichiometricSystemClass
public import Chemlib.Kinetics.MassAction
/-!
# Reversible first-order reaction and approach to equilibrium

## Physical Scope

- **Premise structure**: `ReversibleFirstOrderModel` (4 local fields — `kf`, `kr`, `forward_pos`,
  `reverse_pos`; no parent).
- **Physical idealizations**: A closed batch interconverts two species by first-order reactions at
  constant volume.
- **Validity regime**: Positive coefficients give a positive relaxation rate and dimensionless
  time `(kf + kr) * t`.
- **Failure modes**: If both rates vanish every composition is stationary, including distinct
  states at fixed total.
- **Regime-independent results**: Opposite species derivatives cancel independently of rate signs.

In a closed batch at constant volume and temperature, A and B interconvert with
constant positive forward and reverse rate coefficients. Each directional flux is
first order in its source concentration. The equilibrium ratio uses concentrations.
Time is extended to ℝ, with the initial measurement at zero and physical evolution
for nonnegative time.

Reference: K. J. Laidler, *Chemical Kinetics*, 3rd ed. (1987), Ch. 1–2.
-/
@[expose] public section
namespace Chemlib.Kinetics.ReversibleFirstOrder

noncomputable section
open Filter Topology

/-- Positive rate coefficients for the forward and reverse steps. -/
structure ReversibleFirstOrderModel where
  /-- Forward first-order coefficient. -/
  kf : ℝ
  /-- Reverse first-order coefficient. -/
  kr : ℝ
  forward_pos : 0 < kf
  reverse_pos : 0 < kr

variable (M : ReversibleFirstOrderModel)

/-- Coupled material balances for A ⇌ B. -/
def IsSolution (A B : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt A (-M.kf * A t + M.kr * B t) t ∧
    HasDerivAt B (M.kf * A t - M.kr * B t) t

/-- Both production rates vanish at an equilibrium state. -/
def IsEquilibrium (a b : ℝ) : Prop :=
  -M.kf * a + M.kr * b = 0 ∧ M.kf * a - M.kr * b = 0

/-- The pair of equilibrium concentrations at total concentration C. -/
def equilibrium (C : ℝ) : ℝ × ℝ :=
  (M.kr * C / (M.kf + M.kr), M.kf * C / (M.kf + M.kr))

private theorem rate_pos : 0 < M.kf + M.kr := add_pos M.forward_pos M.reverse_pos

variable {M} {A B : ℝ → ℝ}

theorem total_conserved (h : IsSolution M A B) (t : ℝ) : A t + B t = A 0 + B 0 := by
  have hd (s : ℝ) : HasDerivAt (fun x => A x + B x) 0 s := by
    apply ((h s).1.add (h s).2).congr_deriv
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0

theorem equilibrium_iff_derivatives_zero (h : IsSolution M A B) (t : ℝ) :
    IsEquilibrium M (A t) (B t) ↔ deriv A t = 0 ∧ deriv B t = 0 := by
  rw [(h t).1.deriv, (h t).2.deriv]
  rfl

/-- The stationary balances and total concentration determine both species uniquely. -/
theorem equilibrium_iff {a b C : ℝ} :
    IsEquilibrium M a b ∧ a + b = C ↔ (a, b) = equilibrium M C := by
  have hn := (rate_pos M).ne'
  constructor
  · rintro ⟨⟨hA, _⟩, rfl⟩
    apply Prod.ext <;> apply (eq_div_iff hn).2 <;> dsimp <;> linarith only [hA]
  · intro hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    unfold IsEquilibrium
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp [hn] <;> ring

private theorem equilibrium_balances (M : ReversibleFirstOrderModel) (C : ℝ) :
    IsEquilibrium M (equilibrium M C).1 (equilibrium M C).2 ∧
      (equilibrium M C).1 + (equilibrium M C).2 = C :=
  equilibrium_iff.mpr rfl

theorem equilibrium_existsUnique (M : ReversibleFirstOrderModel) (C : ℝ) :
    ∃! p : ℝ × ℝ, IsEquilibrium M p.1 p.2 ∧ p.1 + p.2 = C :=
  ⟨equilibrium M C, equilibrium_balances M C, fun _ hp => equilibrium_iff.mp hp⟩

/-- For a positive total, the concentration equilibrium constant is the rate ratio. -/
theorem equilibrium_ratio {a b C : ℝ} (he : IsEquilibrium M a b) (hc : a + b = C)
    (hC : 0 < C) : b / a = M.kf / M.kr := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (equilibrium_iff.mp ⟨he, hc⟩)
  field_simp [M.reverse_pos.ne', hC.ne', (rate_pos M).ne']

private theorem deviation_balances (h : IsSolution M A B) :
    FirstOrderRateLaws.IsSolution (M.kf + M.kr)
        (fun t => A t - (equilibrium M (A 0 + B 0)).1) ∧
    FirstOrderRateLaws.IsSolution (M.kf + M.kr)
        (fun t => B t - (equilibrium M (A 0 + B 0)).2) := by
  let e := equilibrium M (A 0 + B 0)
  obtain ⟨⟨ha, hb⟩, hs⟩ := equilibrium_balances M (A 0 + B 0)
  change -M.kf * e.1 + M.kr * e.2 = 0 at ha
  change M.kf * e.1 - M.kr * e.2 = 0 at hb
  change e.1 + e.2 = _ at hs
  constructor <;> intro t
  · apply ((h t).1.sub_const e.1).congr_deriv
    change _ = -(M.kf + M.kr) * (A t - e.1)
    linear_combination M.kr * (total_conserved h t - hs) + ha
  · apply ((h t).2.sub_const e.2).congr_deriv
    change _ = -(M.kf + M.kr) * (B t - e.2)
    linear_combination M.kf * (total_conserved h t - hs) + hb

/-- The scalar integrating factor makes the centered A trajectory constant. -/
theorem integrating_factor_hasDerivAt (h : IsSolution M A B) (t : ℝ) :
    HasDerivAt (fun s => Real.exp ((M.kf + M.kr) * s) *
      (A s - (equilibrium M (A 0 + B 0)).1)) 0 t := by
  have hc := (deviation_balances h).1
  have he := ((hasDerivAt_id t).const_mul (M.kf + M.kr)).exp
  apply (he.fun_mul (hc t)).congr_deriv
  dsimp
  ring

theorem deviation_decay (h : IsSolution M A B) (t : ℝ) :
    let e := equilibrium M (A 0 + B 0)
    A t - e.1 = (A 0 - e.1) * Real.exp (-(M.kf + M.kr) * t) ∧
    B t - e.2 = (B 0 - e.2) * Real.exp (-(M.kf + M.kr) * t) := by
  have hd := integrating_factor_hasDerivAt h
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  have hA : A t - (equilibrium M (A 0 + B 0)).1 =
      (A 0 - (equilibrium M (A 0 + B 0)).1) * Real.exp (-(M.kf + M.kr) * t) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
    simpa [mul_comm] using hc
  refine ⟨hA, ?_⟩
  have hs := (equilibrium_balances M (A 0 + B 0)).2
  linear_combination total_conserved h t - hA +
    (1 - Real.exp (-(M.kf + M.kr) * t)) * hs.symm

/-- Every initial pair determines exactly one solution to the coupled balances. -/
theorem solution_existsUnique (M : ReversibleFirstOrderModel) (a b : ℝ) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), IsSolution M p.1 p.2 ∧ p.1 0 = a ∧ p.2 0 = b := by
  let e := equilibrium M (a + b)
  obtain ⟨⟨ha, hb⟩, hs⟩ := equilibrium_balances M (a + b)
  change -M.kf * e.1 + M.kr * e.2 = 0 at ha
  change M.kf * e.1 - M.kr * e.2 = 0 at hb
  change e.1 + e.2 = a + b at hs
  -- A deviation from equilibrium can have either sign.
  let d := fun t : ℝ => (a - e.1) * Real.exp (-(M.kf + M.kr) * t)
  have h₀ : d 0 = a - e.1 := by simp [d]
  have hd : FirstOrderRateLaws.IsSolution (M.kf + M.kr) d := by
    intro t
    apply (((hasDerivAt_id t).const_mul (-(M.kf + M.kr))).exp.const_mul (a - e.1)).congr_deriv
    simp only [id, d]
    ring
  refine ⟨(fun t => e.1 + d t, fun t => e.2 - d t), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    constructor
    · apply ((hd t).const_add e.1).congr_deriv
      dsimp
      linear_combination -ha
    · apply ((hd t).const_sub e.2).congr_deriv
      dsimp
      linear_combination -hb
  · dsimp
    rw [h₀]
    ring
  · dsimp
    rw [h₀]
    linarith only [hs]
  · rintro ⟨A, B⟩ ⟨h, hA, hB⟩
    change IsSolution M A B at h
    change A 0 = a at hA
    change B 0 = b at hB
    have he : (fun t => A t - e.1) = d := by
      funext t
      have hdec := (deviation_decay h t).1
      rw [hA, hB] at hdec
      exact hdec
    apply Prod.ext <;> funext t
    · have := congrFun he t
      dsimp at this ⊢
      linarith only [this]
    · have htotal := total_conserved h t
      rw [hA, hB] at htotal
      have := congrFun he t
      change A t - e.1 = d t at this
      change B t = e.2 - d t
      linarith only [this, hs, htotal]

theorem concentrations_nonneg (h : IsSolution M A B) (hA : 0 ≤ A 0) (hB : 0 ≤ B 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A t ∧ 0 ≤ B t := by
  let w := Real.exp (-(M.kf + M.kr) * t)
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hw₁ : w ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos M).le) ht)
  have mix {x x₀ e : ℝ} (hx : x - e = (x₀ - e) * w) (h₀ : 0 ≤ x₀) (he : 0 ≤ e) :
      0 ≤ x := by
    calc
      0 ≤ x₀ * w + e * (1 - w) := add_nonneg (mul_nonneg h₀ hw) (mul_nonneg he (sub_nonneg.mpr hw₁))
      _ = x := by linarith only [hx]
  obtain ⟨ha, hb⟩ := deviation_decay h t
  have hC := add_nonneg hA hB
  exact ⟨mix ha hA (div_nonneg (mul_nonneg M.reverse_pos.le hC) (rate_pos M).le),
    mix hb hB (div_nonneg (mul_nonneg M.forward_pos.le hC) (rate_pos M).le)⟩

theorem concentrations_tendsto_equilibrium (h : IsSolution M A B) :
    Tendsto A atTop (𝓝 (equilibrium M (A 0 + B 0)).1) ∧
    Tendsto B atTop (𝓝 (equilibrium M (A 0 + B 0)).2) := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop (rate_pos M)))
  have restore {f : ℝ → ℝ} {e : ℝ}
      (hd : ∀ t, f t - e = (f 0 - e) * Real.exp (-(M.kf + M.kr) * t)) :
      Tendsto f atTop (𝓝 e) := by
    simpa only [Function.comp_def, id, ← neg_mul, ← hd, sub_add_cancel, mul_zero, zero_add] using
      (ht.const_mul (f 0 - e)).add_const e
  exact ⟨restore (fun t => (deviation_decay h t).1), restore (fun t => (deviation_decay h t).2)⟩

/-- AM–GM bounds the relaxation rate, with equality precisely at equal rates. -/
theorem relaxation_rate_bound (M : ReversibleFirstOrderModel) :
    2 * Real.sqrt (M.kf * M.kr) ≤ M.kf + M.kr ∧
    (2 * Real.sqrt (M.kf * M.kr) = M.kf + M.kr ↔ M.kf = M.kr) := by
  rw [Real.sqrt_mul M.forward_pos.le]
  have hf := Real.sq_sqrt M.forward_pos.le
  have hr := Real.sq_sqrt M.reverse_pos.le
  constructor
  · nlinarith only [hf, hr, sq_nonneg (Real.sqrt M.kf - Real.sqrt M.kr)]
  · constructor
    · intro h
      have hs : (Real.sqrt M.kf - Real.sqrt M.kr) ^ 2 = 0 := by nlinarith only [hf, hr, h]
      have he := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hs)
      calc
        M.kf = Real.sqrt M.kf ^ 2 := hf.symm
        _ = Real.sqrt M.kr ^ 2 := by rw [he]
        _ = M.kr := hr
    · intro h
      rw [h]
      nlinarith only [hr]

theorem relaxation_time_bound (M : ReversibleFirstOrderModel) :
    1 / (M.kf + M.kr) ≤ 1 / (2 * Real.sqrt (M.kf * M.kr)) :=
  one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.2
    (mul_pos M.forward_pos M.reverse_pos))) (relaxation_rate_bound M).1

theorem reversibleFirstOrderModel_nonempty : Nonempty ReversibleFirstOrderModel :=
  ⟨⟨2, 1, by norm_num, zero_lt_one⟩⟩

open Chemlib.Foundations.Premises

/-- Detailed balance expressed through a molar free energy difference. -/
theorem equilibrium_ratio_of_freeEnergy (s : ThermalState) {a b C G : ℝ}
    (he : IsEquilibrium M a b) (hc : a + b = C) (hC : 0 < C)
    (hg : G = -(s.R * s.T) * Real.log (M.kf / M.kr)) :
    b / a = Real.exp (-G / (s.R * s.T)) := by
  rw [equilibrium_ratio he hc hC, hg, neg_mul, neg_neg,
      mul_div_cancel_left₀ _ (mul_pos s.R_pos s.T_pos).ne',
      Real.exp_log (div_pos M.forward_pos M.reverse_pos)]

/-- Equal kinetic coefficients give a unit equilibrium constant. -/
@[chemlib_simp] theorem equilibrium_ratio_one (m : ReversibleFirstOrderModel) (h : m.kf = m.kr) :
    m.kf / m.kr = 1 := by
  rw [h, div_self m.reverse_pos.ne']

open Chemlib.Foundations Units

/-- One net extent consumes A and produces the same amount of B. -/
instance pairStoichiometry : StoichiometricSystem ReversibleFirstOrderModel (Fin 2) Unit where
  ν _ := Matrix.of fun i _ => ![-1, 1] i
  change _ v := ![-v (), v ()]
  balance _ v := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Stoichiometry.castReal]

/-- At fixed positive total concentration both equilibrium branches are strictly positive. -/
theorem equilibrium_pos (M : ReversibleFirstOrderModel) {C : ℝ} (hC : 0 < C) :
    0 < (equilibrium M C).1 ∧ 0 < (equilibrium M C).2 :=
  ⟨div_pos (mul_pos M.reverse_pos hC) (rate_pos M),
    div_pos (mul_pos M.forward_pos hC) (rate_pos M)⟩

/-- The two material balances are generated by the same net extent rate. -/
theorem solution_change (h : IsSolution M A B) (t : ℝ) :
    ![deriv A t, deriv B t] =
      StoichiometricSystem.change M (fun _ : Unit => M.kf * A t - M.kr * B t) := by
  rw [(h t).1.deriv, (h t).2.deriv, neg_mul, neg_add_eq_sub, ← neg_sub]
  rfl

/-- The dimensionless time in the relaxation exponential uses the sum of frequencies. -/
@[chemlib_simp] theorem relaxationExponent_value (kf kr : Quantity Frequency)
    (t : Quantity (base .time)) :
    (Quantity.exp (Quantity.cast (by dim_eq) (-(kf + kr) * t))).value =
      Real.exp (-(kf.value + kr.value) * t.value) := rfl

/-- The positive concentration pair carries the affinity of the two first-order branches. -/
instance concentrationPair : ReversibleInterface ReversibleFirstOrderModel (ℝ × ℝ) where
  domain _ := {x | 0 < x.1 ∧ 0 < x.2}
  fwd m x := m.kf * x.1
  rev m x := m.kr * x.2
  affinity m x := Real.log (m.kf * x.1 / (m.kr * x.2))
  fwd_pos m _ h := mul_pos m.forward_pos h.1
  rev_pos m _ h := mul_pos m.reverse_pos h.2
  ratio m _ h := (Real.exp_log (div_pos (mul_pos m.forward_pos h.1)
    (mul_pos m.reverse_pos h.2))).symm

/-- The rate of production of B has the sign of the dimensionless affinity. -/
theorem production_pos_iff_affinity (h : IsSolution M A B) (t : ℝ)
    (ha : 0 < A t) (hb : 0 < B t) :
    0 < deriv B t ↔ 0 < ReversibleInterface.affinity M (A t, B t) := by
  rw [(h t).2.deriv]
  exact ReversibleInterface.netFlux_pos_iff M (A t, B t) ⟨ha, hb⟩

/-- The equilibrium composition at positive total has zero affinity. -/
@[chemlib_simp] theorem equilibrium_affinity (m : ReversibleFirstOrderModel) {C : ℝ} (hc : 0 < C) :
    ReversibleInterface.affinity m (equilibrium m C) = 0 := by
  apply (ReversibleInterface.netFlux_eq_zero_iff m (equilibrium m C) (equilibrium_pos m hc)).mp
  exact (equilibrium_iff (M := m) (C := C) (a := (equilibrium m C).1)
    (b := (equilibrium m C).2) |>.mpr rfl).1.2

end
end Chemlib.Kinetics.ReversibleFirstOrder

noncomputable section

namespace Chemlib.Kinetics

/-- Two opposite unimolecular channels with species ordered A, B. -/
def exchangeNetwork : ReactionNetwork (Fin 2) (Fin 2) (Fin 2) where
  complexVec := ![![1, 0], ![0, 1]]
  source := id
  target := ![1, 0]

instance exchangeSystem :
    ReactionNetworkSystem ReversibleFirstOrder.ReversibleFirstOrderModel (Fin 2) where
  ComplexLabel _ := Fin 2
  ReactionLabel _ := Fin 2
  toNetwork _ := exchangeNetwork
  rateConst m := ![m.kf, m.kr]
  rateConst_pos m i := by
    fin_cases i
    · exact m.forward_pos
    · exact m.reverse_pos

namespace ReactionNetworkSystem

/-- The two directed channels reproduce signed production in the reversible interface. -/
theorem exchange_flux (m : ReversibleFirstOrder.ReversibleFirstOrderModel) (x : Fin 2 → ℝ) :
    netFlux m x 1 = ReversibleInterface.netFlux m (x 0, x 1) := by
  change exchangeNetwork.massActionVF ![m.kf, m.kr] x 1 = m.kf * x 0 - m.kr * x 1
  rw [ReactionNetwork.massActionVF_apply]
  simp [Fin.sum_univ_two, Fin.prod_univ_two, monomial, ReactionNetwork.rxnVec, exchangeNetwork]
  ring

end ReactionNetworkSystem

end Chemlib.Kinetics

end
