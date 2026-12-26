/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Foundations.Premises
public import Chemlib.Kinetics.ArrheniusLaw

/-!
# First-order batch kinetics

In a closed, constant-volume batch at fixed temperature, a single irreversible
first-order step consumes reactant at rate k times its concentration. Time is
extended to the real line, with the initial measurement at zero. Multiplying
the differential balance by an integrating factor gives the integrated law.

## Physical scope

- **Physical idealizations**: Closed, constant-volume, isothermal batch with a single
  irreversible first-order step obeying `dc/dt = -k * c(t)` on real time with initial
  measurement at zero and constant rate `k`.
- **Validity regime**: Positive constant rate `k` and positive initial concentration give
  strictly decreasing exponential decay, unique trajectory, and half-life `log 2 / k`
  independent of initial concentration. Sampling times and delays are nonnegative.
  The ODE uses a real-line extension for two-sided derivatives at the initial time.
  Arrhenius rates require positive prefactor, gas constant and absolute temperature.
- **Failure modes**: Reversible steps, variable volume or temperature, spatial gradients
  and other reaction orders lie outside this model.
- **Regime-independent results**: The integrating-factor proof uses the real-line extension.
-/

@[expose] public section

namespace Chemlib.Kinetics.FirstOrderRateLaws

open Filter Topology

/-- The differential balance for a concentration trajectory at fixed rate constant. -/
def IsSolution (k : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt c (-k * c t) t

variable {k : ℝ} {c : ℝ → ℝ}

private theorem exp_linear_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
  simpa using ((hasDerivAt_id t).const_mul a).exp

private theorem factor_identity (hc : IsSolution k c) (t : ℝ) :
    c t * Real.exp (k * t) = c 0 := by
  have h (s : ℝ) : HasDerivAt (fun x => c x * Real.exp (k * x)) 0 s := by
    apply ((hc s).fun_mul (exp_linear_hasDerivAt k s)).congr_deriv
    ring
  simpa using is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0

private theorem trajectory (hc : IsSolution k c) (t : ℝ) :
    c t = c 0 * Real.exp (-k * t) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact factor_identity hc t

/-- The integrating factor cancels decay at each sampling time. -/
theorem integrating_factor_constant (hc : IsSolution k c) (_hk : 0 < k) (_h₀ : 0 < c 0)
    (t : ℝ) (_ht : 0 ≤ t) : c t * Real.exp (k * t) = c 0 :=
  factor_identity hc t

/-- First-order decay from the initial concentration. -/
theorem integrated_rate_law (hc : IsSolution k c) (_hk : 0 < k) (_h₀ : 0 < c 0)
    (t : ℝ) (_ht : 0 ≤ t) : c t = c 0 * Real.exp (-k * t) :=
  trajectory hc t

/-- A positive rate and initial concentration determine a unique extended trajectory. -/
theorem solution_existsUnique (k c₀ : ℝ) (_hk : 0 < k) (_h₀ : 0 < c₀) :
    ∃! c : ℝ → ℝ, IsSolution k c ∧ c 0 = c₀ := by
  refine ⟨fun t => c₀ * Real.exp (-k * t), ⟨?_, by simp⟩, ?_⟩
  · intro t
    apply ((exp_linear_hasDerivAt (-k) t).const_mul c₀).congr_deriv
    ring
  · intro c h
    funext t
    rw [trajectory h.1 t, h.2]

theorem concentration_after_interval (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    c (s + t) = c s * Real.exp (-k * t) := by
  rw [integrated_rate_law hc hk h₀ (s + t) (add_nonneg hs ht), mul_add, Real.exp_add,
    ← mul_assoc, ← integrated_rate_law hc hk h₀ s hs]

theorem concentration_pos (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    (t : ℝ) (ht : 0 ≤ t) : 0 < c t := by
  rw [integrated_rate_law hc hk h₀ t ht]
  exact mul_pos h₀ (Real.exp_pos _)

theorem concentration_strictAnti (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) :
    StrictAntiOn c (Set.Ici 0) := by
  intro s hs t ht h
  rw [integrated_rate_law hc hk h₀ s hs, integrated_rate_law hc hk h₀ t ht]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hk))) h₀

theorem concentration_tendsto_zero (hc : IsSolution k c) (hk : 0 < k) (_h₀ : 0 < c 0) :
    Tendsto c atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hk))
  simpa [Function.comp_def, ← neg_mul, ← trajectory hc] using h.const_mul (c 0)

theorem log_concentration_affine (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.log (c t) = Real.log (c 0) - k * t := by
  rw [integrated_rate_law hc hk h₀ t ht, Real.log_mul h₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem log_concentration_hasDerivAt (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (c s)) (-k) t := by
  have ht := (concentration_pos hc hk h₀ t ht).ne'
  exact ((hc t).log ht).congr_deriv (mul_div_cancel_right₀ _ ht)

/-- Two distinct sampling times recover the same rate as the local log slope. -/
theorem rate_eq_neg_log_secant (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hne : t ≠ s) : k = -((Real.log (c t) - Real.log (c s)) / (t - s)) := by
  rw [log_concentration_affine hc hk h₀ t ht, log_concentration_affine hc hk h₀ s hs]
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem concentration_after_half_life (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    (s : ℝ) (hs : 0 ≤ s) :
    c (s + Real.log 2 / k) = c s / 2 := by
  have hd := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hk.le
  rw [concentration_after_interval hc hk h₀ s _ hs hd, neg_mul,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne',
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]

/-- A positive concentration reaches half its starting value at exactly one delay. -/
theorem half_life_iff (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) (s d : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) :
    c (s + d) = c s / 2 ↔ d = Real.log 2 / k := by
  have hl := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hk.le
  rw [← concentration_after_half_life hc hk h₀ s hs,
    (concentration_strictAnti hc hk h₀).injOn.eq_iff (add_nonneg hs hd) (add_nonneg hs hl),
    add_right_inj]

theorem half_life_independent_of_initial {b : ℝ → ℝ} (hc : IsSolution k c)
    (hb : IsSolution k b) (hk : 0 < k) (hc₀ : 0 < c 0) (hb₀ : 0 < b 0)
    (d : ℝ) (hd : 0 ≤ d) :
    c d = c 0 / 2 ↔ b d = b 0 / 2 := by
  simpa using (half_life_iff hc hk hc₀ 0 d le_rfl hd).trans
    (half_life_iff hb hk hb₀ 0 d le_rfl hd).symm

theorem concentration_after_n_half_lives (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    c (s + n * (Real.log 2 / k)) = c s / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hk.le
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      concentration_after_half_life hc hk h₀ _ (add_nonneg hs (mul_nonneg (Nat.cast_nonneg n) hl)),
      ih, div_div, pow_succ]

/-- A fixed-temperature Arrhenius rate fixes the halving time of its batch. -/
theorem half_life_iff_arrhenius {A Ea R T : ℝ} (hA : 0 < A) (_hR : 0 < R)
    (_hT : 0 < T) (hc : IsSolution (ArrheniusLaw.arrhenius A Ea R T) c) (h₀ : 0 < c 0) (s d : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) :
    c (s + d) = c s / 2 ↔ d = Real.log 2 / ArrheniusLaw.arrhenius A Ea R T :=
  half_life_iff hc (ArrheniusLaw.arrhenius_pos hA) h₀ s d hs hd

/-- At positive absolute temperature a positive activation barrier lowers the rate
below the prefactor, and the Arrhenius rate determines the unique halving delay. -/
theorem half_life_iff_arrhenius_of_pos_temp {A Ea R T : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hT : 0 < T) (hc : IsSolution (ArrheniusLaw.arrhenius A Ea R T) c)
    (h₀ : 0 < c 0) (s d : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 < ArrheniusLaw.arrhenius A Ea R T ∧
    (0 < Ea → ArrheniusLaw.arrhenius A Ea R T < A) ∧
    (c (s + d) = c s / 2 ↔ d = Real.log 2 / ArrheniusLaw.arrhenius A Ea R T) :=
  ⟨ArrheniusLaw.arrhenius_pos hA, fun hEa => ArrheniusLaw.arrhenius_lt_preExp hA hEa hR hT,
    half_life_iff_arrhenius hA hR hT hc h₀ s d hs hd⟩

open Chemlib.Foundations.Premises

/-- The fraction remaining from a positive initial concentration is independent of its size. -/
theorem fraction_remaining (initial : PositiveConcentration) (hc : IsSolution k c)
    (hk : 0 < k) (hinit : c 0 = initial.c) {t : ℝ} (ht : 0 ≤ t) :
    c t / initial.c = Real.exp (-k * t) := by
  rw [integrated_rate_law hc hk (hinit.symm ▸ initial.c_pos) t ht, hinit,
    mul_div_cancel_left₀ _ initial.c_pos.ne']

end Chemlib.Kinetics.FirstOrderRateLaws

namespace Chemlib.Kinetics.FirstOrderRateLaws

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Time to halve the initial concentration for positive k. -/
noncomputable def halfLife (k : Quantity Frequency) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) ((⟨Real.log 2⟩ : Quantity Dimensionless) / k)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem halfLife_value (k : Quantity Frequency) :
    (halfLife k).value =
      Real.log 2 / k.value := by
  unfold halfLife
  chemlib_units

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_halfLife (u : UnitScale)
    (k : Quantity Frequency) :
    toUnits u (halfLife k) =
      toUnits u (⟨Real.log 2⟩ : Quantity Dimensionless) / toUnits u k := by
  unfold halfLife
  rw [toUnits_cast, toUnits_div]

/-- Starting at any nonnegative time, one half-life halves the concentration. -/
theorem halfLife_solution (k : Quantity Frequency) (s : Quantity (base .time))
    {c : ℝ → ℝ} (hc : IsSolution k.value c) (hk : 0 < k.value)
    (h₀ : 0 < c 0) (hs : 0 ≤ s.value) :
    c (s + halfLife k).value = c s.value / 2 :=
  concentration_after_half_life hc hk h₀ s.value hs

end Chemlib.Kinetics.FirstOrderRateLaws

noncomputable section

namespace Chemlib.Kinetics.FirstOrderRateLaws

open Chemlib.Foundations Chemlib.Kinetics.ActivatedRateClass

/-- A first-order sink with a fixed nonnegative decay frequency. -/
structure Sink where
  /-- Decay frequency. -/
  k : ℝ
  nonneg : 0 ≤ k

/-- Positive loss flux, with the opposite sign to the concentration derivative. -/
instance sinkFlux : LinearTransportLaw Sink where
  L m := m.k
  J m c := m.k * c
  nonneg m := m.nonneg
  linear _ _ := rfl

/-- The concentration times its derivative is nonpositive at any concentration. -/
theorem sink_dissipates (m : Sink) (c : ℝ) :
    c * (-m.k * c) ≤ 0 := by
  have h : 0 ≤ c * (m.k * c) := LinearTransportLaw.dissipation_nonneg m (c)
  rw [neg_mul, mul_neg]
  exact neg_nonpos.mpr h

/-- The class half-life gives the exact halving interval for an activated decay. -/
theorem activated_halving {M : Type*} [ActivatedRateLaw M] (m : M) {rt : ℝ}
    (ht : 0 < rt) {c : ℝ → ℝ} (hc : IsSolution (ActivatedRateLaw.rate m rt) c)
    (h₀ : 0 < c 0) (s : ℝ) (hs : 0 ≤ s) :
    c (s + ActivatedRateClass.halfLife m rt) = c s / 2 :=
  concentration_after_half_life hc (ActivatedRateClass.rate_pos m ht) h₀ s hs

end Chemlib.Kinetics.FirstOrderRateLaws

end

noncomputable section

namespace Chemlib.Kinetics

open ReactionNetworkSystem

/-- Unimolecular conversion A → B. -/
structure FirstOrderDecayNetwork where
  /-- Decay rate. -/
  k : ℝ
  /-- Strict decay. -/
  positive : 0 < k

instance FirstOrderDecayNetwork.system :
    ReactionNetworkSystem FirstOrderDecayNetwork (Fin 2) where
  complexCount _ := 2
  reactionCount _ := 1
  toNetwork _ :=
    { complexVec := ![![1, 0],
        ![0, 1]]
      source := ![0]
      target := ![1] }
  rateConst n := ![n.k]
  rateConst_pos n i := by
    fin_cases i
    · exact n.positive

/-- Loss of A is gain of B. -/
theorem FirstOrderDecayNetwork.flux (n : FirstOrderDecayNetwork) (x : Fin 2 → ℝ) :
    netFlux n x = ![-n.k * x 0, n.k * x 0] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.prod_univ_succ, ReactionNetwork.rxnVec]

/-- The first coordinate obeys the integrated rate law's differential equation. -/
theorem FirstOrderDecayNetwork.solution (n : FirstOrderDecayNetwork) (x : ℝ → Fin 2 → ℝ) :
    FirstOrderRateLaws.IsSolution n.k (fun t => x t 0) ↔
      ∀ t, HasDerivAt (fun s => x s 0) (netFlux n (x t) 0) t := by
  simp [FirstOrderRateLaws.IsSolution, n.flux]

end Chemlib.Kinetics

end

noncomputable section

namespace Chemlib.Kinetics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open ReactionNetworkSystem

/-- Amount of product formed per volume in a frozen first-order step. -/
def decayIncrement
    (k : Quantity Frequency) (c : Quantity Concentration) (dt : Quantity (base .time)) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq) ((k * c) * dt)

/-- SI value of the amount of product formed per volume in a frozen first-order step. -/
@[chemlib_simp] theorem decayIncrement_value
    (k : Quantity Frequency) (c : Quantity Concentration) (dt : Quantity (base .time)) :
    (decayIncrement k c dt).value =
      k.value * c.value * dt.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_decayIncrement (u : UnitScale)
    (k : Quantity Frequency) (c : Quantity Concentration) (dt : Quantity (base .time)) :
    toUnits u (decayIncrement k c dt) =
      toUnits u k * toUnits u c * toUnits u dt := by
  unfold decayIncrement
  chemlib_units

/-- The product coordinate of the network step realizes the dimensional first-order law. -/
@[chemlib_simp] theorem FirstOrderDecayNetwork.product_step (n : FirstOrderDecayNetwork)
    (x : Fin 2 → ℝ) (dt : Quantity (base .time)) :
    concentrationStep n x 1 dt = decayIncrement ⟨n.k⟩ ⟨x 0⟩ dt := by
  apply Quantity.ext
  change netFlux n x 1 * dt.value = n.k * x 0 * dt.value
  rw [n.flux]
  rfl

end Chemlib.Kinetics

end
