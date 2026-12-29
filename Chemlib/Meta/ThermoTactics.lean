/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.DomainSimpSets
public import Chemlib.Meta.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith

/-!
# Thermodynamic algebra

All variables are real coordinates. The derivative and equilibrium relations are conditional
on the supplied constitutive equations. The tactic does not infer physical assumptions.

## Physical Scope

- **Premise structure**: `ThermoTactics` contains Lean metaprogramming declarations for the
  repository's formal syntax, attributes, simplification, or tactic interfaces.
- **Physical idealizations**: No physical model is introduced; behavior is determined by
  elaborator state, registered attributes, and explicit tactic hypotheses.
- **Validity regime**: The declarations apply to the imported Lean environment and the
  documented chemical expressions accepted by their types and typeclass instances.
- **Failure modes**: Missing imports, attributes, instances, or well-typed hypotheses
  prevent the corresponding elaboration, simplification, or tactic result.
- **Regime-independent results**: Soundness follows from Lean kernel checking of the
  generated terms and from the explicit propositions used by each tactic.
-/

@[expose] public section

namespace Chemlib.Meta.ThermoTactics

variable {F G H U T S p V R K : ℝ}

/-- Recover internal energy from the Helmholtz potential. -/
@[chemlib_thermo_simp] theorem helmholtz_add_heat (U T S : ℝ) :
    U - T * S + T * S = U := sub_add_cancel _ _

/-- Recover internal energy from enthalpy. -/
@[chemlib_thermo_simp] theorem enthalpy_sub_work (U p V : ℝ) :
    U + p * V - p * V = U := add_sub_cancel_right _ _

/-- The two Legendre transforms commute. -/
@[chemlib_thermo_simp] theorem gibbs_transforms (U T S p V : ℝ) :
    U + p * V - T * S = U - T * S + p * V := by ring

/-- The enthalpy and Helmholtz definitions yield the same Gibbs potential. -/
theorem gibbs_iff (hf : F = U - T * S) (hh : H = U + p * V) :
    G = H - T * S ↔ G = F + p * V := by rw [hf, hh, gibbs_transforms]

/-- The quotient rule numerator for Gibbs energy reduces to negative enthalpy. -/
@[chemlib_thermo_simp] theorem gibbs_numerator (G T S : ℝ) :
    -S * T - G = -(G + T * S) := by ring

/-- Quotient derivative after substituting the enthalpy relation. -/
@[chemlib_thermo_simp] theorem gibbs_quotient (G T S : ℝ) :
    (-S * T - G) / T ^ 2 = -(G + T * S) / T ^ 2 := by rw [gibbs_numerator]

/-- Gibbs–Helmholtz at a nonzero temperature along a fixed-pressure path. -/
theorem gibbs_helmholtz {g : ℝ → ℝ} (hg : HasDerivAt g (-S) T)
    (hh : H = g T + T * S) (ht : T ≠ 0) :
    HasDerivAt (fun t => g t / t) (-H / T ^ 2) T := by
  have h := hg.fun_div (hasDerivAt_id' T) ht
  simpa only [mul_one, gibbs_quotient, hh] using h

/-- Convert the standard Gibbs energy relation to the equilibrium constant. -/
@[chemlib_thermo_simp] theorem standard_state (G : ℝ)
    (hr : 0 < R) (ht : 0 < T) (hk : 0 < K) :
    G = -R * T * Real.log K ↔ K = Real.exp (-G / (R * T)) := by
  constructor
  · intro h
    rw [h, neg_mul, neg_mul, neg_neg, mul_div_cancel_left₀ _ (mul_pos hr ht).ne',
      Real.exp_log hk]
  · intro h
    have hl := congrArg Real.log h
    rw [Real.log_exp] at hl
    rw [hl]
    field_simp

/-- Integrated van 't Hoff form for constant enthalpy, written with one denominator. -/
@[chemlib_thermo_simp] theorem van_t_hoff (H : ℝ) {T₁ T₂ : ℝ}
    (hr : 0 < R) (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    -H / R * (1 / T₂ - 1 / T₁) = H * (T₂ - T₁) / (R * T₁ * T₂) := by
  field_simp
  ring

/-- Clausius–Clapeyron logarithmic pressure slope in the ideal vapor approximation. -/
@[chemlib_thermo_simp] theorem clausius_clapeyron (H R T : ℝ) (hp : 0 < p) :
    p * H / (R * T ^ 2) / p = H / (R * T ^ 2) := by
  rw [div_right_comm, mul_div_cancel_left₀ _ hp.ne']

/-- Normalize thermodynamic identities and discharge algebraic consequences of local laws. -/
syntax (name := chemlibThermo) "chemlib_thermo" : tactic

macro_rules
  | `(tactic| chemlib_thermo) =>
    `(tactic| first
      | (apply standard_state <;> first | assumption | chemlib_pos)
      | (refine (standard_state _ ?_ ?_ ?_).mp ?_ <;> first | assumption | chemlib_pos)
      | (refine (standard_state _ ?_ ?_ ?_).mpr ?_ <;> first | assumption | chemlib_pos)
      | (apply gibbs_helmholtz <;> first | assumption | chemlib_pos)
      | (apply gibbs_iff <;> assumption)
      | ring1
      | linarith
      | ((try simp (disch := first | assumption | chemlib_pos)
            [chemlib_thermo_simp, chemlib_simp]) <;>
          first
          | assumption | chemlib_pos | ring1 | linarith
          | (field_simp (disch := first | assumption | chemlib_pos) <;>
              first | ring1 | linarith)))

end Chemlib.Meta.ThermoTactics
