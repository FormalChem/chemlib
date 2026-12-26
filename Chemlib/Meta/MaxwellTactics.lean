/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ThermoTactics
public import Chemlib.Meta.DomainSimpSets
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Maxwell relations at fixed composition -/

@[expose] public section

/-- Simplifications for Jacobians, Legendre transforms and signed partial derivatives. -/
register_simp_attr chemlib_maxwell_simp

namespace Chemlib.Meta.MaxwellTactics

open Chemlib.Meta.ThermoTactics

noncomputable section

/-- Potential in two natural coordinates and an amount coordinate. -/
abbrev Potential := ℝ → ℝ → ℝ → ℝ

/-- Derivative in the first coordinate at fixed second coordinate and amount. -/
def dX (f : Potential) (x y n : ℝ) : ℝ := deriv (fun t => f t y n) x

/-- Derivative in the second coordinate at fixed first coordinate and amount. -/
def dY (f : Potential) (x y n : ℝ) : ℝ := deriv (fun t => f x t n) y

/-- Both mixed partials exist and agree. The chart and composition are common to both. -/
structure MixedPartials (f : Potential) (x y n : ℝ) : Prop where
  first : DifferentiableAt ℝ (fun t => f t y n) x
  second : DifferentiableAt ℝ (fun t => f x t n) y
  mixed : ∃ m, HasDerivAt (fun t => dX f x t n) m y ∧ HasDerivAt (fun t => dY f t y n) m x

/-- The common mixed derivative identifies the two orders of differentiation. -/
theorem MixedPartials.symmetry {f : Potential} {x y n : ℝ} (h : MixedPartials f x y n) :
    dY (dX f) x y n = dX (dY f) x y n := by
  obtain ⟨_, hxy, hyx⟩ := h.mixed
  exact hxy.deriv.trans hyx.deriv.symm

/-- Differentiate a negative conjugate in the first coordinate. -/
theorem dX_neg (f : Potential) (x y n : ℝ) : dX (-f) x y n = -dX f x y n :=
  deriv.fun_neg

/-- Differentiate a negative conjugate in the second coordinate. -/
theorem dY_neg (f : Potential) (x y n : ℝ) : dY (-f) x y n = -dY f x y n :=
  deriv.fun_neg

/-- Jacobian determinant from two rows of partial derivatives. -/
def jacobian (a b c d : ℝ) : ℝ := a * d - b * c

/-- The Jacobian of two identical rows vanishes. -/
theorem jacobian_self (a b : ℝ) : jacobian a b a b = 0 := by
  unfold jacobian
  ring

/-- The opposite row order cancels in a sum. -/
theorem jacobian_cancel (a b c d : ℝ) :
    jacobian a b c d + jacobian c d a b = 0 := by
  unfold jacobian
  ring

/-- The Jacobian of a composite is the product of the two Jacobians. -/
theorem jacobian_comp (a b c d e f g h : ℝ) :
    jacobian (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      jacobian a b c d * jacobian e f g h := by
  unfold jacobian
  ring

/-- A work transform followed by the inverse heat transform recovers enthalpy. -/
theorem gibbs_add_heat (U T S p V : ℝ) :
    U - T * S + p * V + T * S = U + p * V := by ring

/-- Normalize conjugate signs in G(T,p,n), F(T,V,n), H(S,p,n) and U(S,V,n).
A mixed derivative can only be exchanged with a symmetry witness at the same point. -/
syntax (name := chemlibMaxwell) "chemlib_maxwell" : tactic

macro_rules
  | `(tactic| chemlib_maxwell) =>
    `(tactic| solve
      | (simp (disch := assumption) only [*, chemlib_maxwell_simp, dX_neg, dY_neg,
          MixedPartials.symmetry, neg_neg, jacobian_self, jacobian_cancel, jacobian_comp,
          gibbs_add_heat, chemlib_thermo_simp] <;> first | assumption | ring1 | linarith)
      | (unfold jacobian <;> ring1)
      | chemlib_thermo)

end

end Chemlib.Meta.MaxwellTactics
