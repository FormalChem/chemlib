/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.MaxwellTactics

/-! # Thermodynamic chart, regularity and determinant checks -/

@[expose] public section

namespace ChemlibTest.V31TacticsMaxwell

open Chemlib.Meta.MaxwellTactics

section Charts

variable {f T P S V μ : Potential} {x y n : ℝ}

theorem internal (c : Internal f T P μ) (h : MixedPartials f x y n) :
    dY T x y n = -dX P x y n := by chemlib_maxwell

theorem enthalpy (c : Enthalpy f T V μ) (h : MixedPartials f x y n) :
    dY T x y n = dX V x y n := by chemlib_maxwell

theorem helmholtz (c : Helmholtz f S P μ) (h : MixedPartials f x y n) :
    dY S x y n = dX P x y n := by chemlib_maxwell

theorem gibbs (c : Gibbs f S V μ) (h : MixedPartials f x y n) :
    dY S x y n = -dX V x y n := by chemlib_maxwell

theorem molarVolume (c : Gibbs f S V μ) (h : MixedPartials (yAmount f) y n x) :
    dY μ x y n = dN V x y n := by chemlib_maxwell

theorem molarEntropy (c : Gibbs f S V μ) (h : MixedPartials (xAmount f) x n y) :
    dX μ x y n = -dN S x y n := by chemlib_maxwell

theorem pressureAmount (c : Internal f T P μ) (h : MixedPartials (yAmount f) y n x) :
    dY μ x y n + dN P x y n = 0 := by chemlib_maxwell

theorem composite (c : Gibbs f S V μ) (h : MixedPartials f x y n)
    (k : MixedPartials (xAmount f) x n y) :
    dX μ x y n * dY S x y n = dN S x y n * dX V x y n := by chemlib_maxwell

example : dY (dX f) x y n = dX (dY f) x y n ∨ True := by
  fail_if_success (left; chemlib_maxwell)
  exact Or.inr trivial

example (_h : MixedPartials f x y n) : dY (dX f) x y n = -dX (dY f) x y n ∨ True := by
  fail_if_success (left; chemlib_maxwell)
  exact Or.inr trivial

example (_h : MixedPartials f x y n) : dX (dN f) x y n = dN (dX f) x y n ∨ True := by
  fail_if_success (left; chemlib_maxwell)
  exact Or.inr trivial

end Charts

section Transforms

variable {U H F G t s p v : ℝ}

theorem work (h : Legendre U H F G t s p v) : G = F + p * v := by chemlib_maxwell

theorem heat (h : Legendre U H F G t s p v) : H = G + t * s := by chemlib_maxwell

theorem undoWork (h : Legendre U H F G t s p v) : U = H - p * v := by chemlib_maxwell

theorem undoHeat (h : Legendre U H F G t s p v) : U = F + t * s := by chemlib_maxwell

theorem both (h : Legendre U H F G t s p v) : U = G + t * s - p * v := by chemlib_maxwell

theorem quotient {g : ℝ → ℝ} (hg : HasDerivAt g (-s) t)
    (hh : H = g t + t * s) (ht : t ≠ 0) :
    HasDerivAt (fun u => g u / u) (-H / t ^ 2) t := by chemlib_maxwell

example : (2 + 2 : ℝ) = 4 := by
  fail_if_success chemlib_maxwell
  norm_num

example (a b : ℝ) : a + b = b + a := by
  fail_if_success chemlib_maxwell
  exact add_comm _ _

theorem chartAndWork {f S V μ : Potential} {n : ℝ} (c : Gibbs f S V μ)
    (h : MixedPartials f t p n) (l : Legendre U H F G t s p v) :
    dY S t p n = -dX V t p n ∧ G * dY S t p n = -(F + p * v) * dX V t p n := by
  constructor
  chemlib_maxwell
  chemlib_maxwell

end Transforms

section Slopes

variable {fx fy fz : ℝ → ℝ} {x y z a b c : ℝ}

theorem triple (hx : HasDerivAt fx a x) (hy : HasDerivAt fy b y) (hz : HasDerivAt fz c z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    slope fx fy x y * slope fy fz y z * slope fz fx z x = -1 := by chemlib_maxwell

example (_hx : HasDerivAt fx a x) (_hy : HasDerivAt fy b y) (_hz : HasDerivAt fz c z)
    (_ha : a ≠ 0) (_hb : b ≠ 0) :
    slope fx fy x y * slope fy fz y z * slope fz fx z x = -1 ∨ True := by
  fail_if_success (left; chemlib_maxwell)
  exact Or.inr trivial

theorem reordered (hx : HasDerivAt fx a x) (hy : HasDerivAt fy b y) (hz : HasDerivAt fz c z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    slope fy fz y z * (slope fx fy x y * slope fz fx z x) = -1 := by chemlib_maxwell

example (_hx : HasDerivAt fx a x) (_hy : HasDerivAt fy b y) (_hz : HasDerivAt fz c z)
    (_ha : a ≠ 0) (_hb : b ≠ 0) (_wrong : z ≠ 0) :
    slope fx fy x y * slope fy fz y z * slope fz fx z x = -1 ∨ True := by
  fail_if_success (left; chemlib_maxwell)
  exact Or.inr trivial

end Slopes

section Determinants

variable (a b c d e f g h : ℝ)

theorem swap : jacobian a b c d = -jacobian c d a b := by chemlib_maxwell

theorem chain : jacobian a b c d * jacobian e f g h =
    jacobian (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  chemlib_maxwell

theorem ratio (hne : jacobian e f g h ≠ 0) :
    jacobian (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) /
      jacobian e f g h = jacobian a b c d := by chemlib_maxwell

theorem inverse (hne : jacobian a b c d ≠ 0) :
    jacobian (d / jacobian a b c d) (-b / jacobian a b c d)
      (-c / jacobian a b c d) (a / jacobian a b c d) = (jacobian a b c d)⁻¹ := by
  chemlib_maxwell

theorem reciprocal (hne : jacobian a b c d ≠ 0) :
    jacobian a b c d * (jacobian a b c d)⁻¹ = 1 := by chemlib_maxwell

example : jacobian a b c d * (jacobian a b c d)⁻¹ = 1 ∨ True := by
  fail_if_success (left; chemlib_maxwell)
  exact Or.inr trivial

end Determinants

end ChemlibTest.V31TacticsMaxwell
