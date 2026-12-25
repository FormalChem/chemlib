/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.AdditionTheorem
/-!
# Radial attenuation of exterior multipoles
-/

@[expose] public section

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.AdditionTheorem

open scoped ComplexConjugate

/-- Dimension of both the reference radius and the observation radius. -/
abbrev Length := base .length

/-- Exterior multipole attenuation relative to the reference sphere. -/
def attenuation (l : ℕ) (r R : Quantity Length) : ℝ := (r.value / R.value) ^ (l + 1)

/-- For an interior radius `0 < r ≤ R`, the ratio satisfies `(r / R)^(l + 1) ≤ 1`. -/
theorem attenuation_le_one (l : ℕ) (r R : Quantity Length) (hr : 0 < r.value)
    (h : r.value ≤ R.value) : attenuation l r R ≤ 1 := by
  have hR := hr.trans_le h
  exact pow_le_one₀ (by chemlib_pos : 0 ≤ r.value / R.value) ((div_le_one hR).mpr h)

/-- Each additional angular degree introduces one more radial factor. -/
@[chemlib_simp] theorem attenuation_succ (l : ℕ) (r R : Quantity Length) :
    attenuation (l + 1) r R = attenuation l r R * (r.value / R.value) :=
  pow_succ _ _

/-- The exterior radial factor is independent of the chosen length unit. -/
@[chemlib_simp] theorem attenuation_units (u : UnitScale) (l : ℕ) (r R : Quantity Length) :
    (toUnits u r / toUnits u R) ^ (l + 1) = attenuation l r R := by
  rw [dimensionless_ratio_unit_invariant, attenuation]

/-- Harmonic expansion in any coherent unit system. The exterior multipole interpretation
requires `0 < r_inner ≤ r_outer`, with `r = r_inner` and `R = r_outer`, so `r / R ≤ 1`. -/
theorem exterior_expansion (s : UnitScale) (l : ℕ) (r R : Quantity Length) (u v : Direction) :
    ((toUnits s r / toUnits s R) ^ (l + 1) : ℝ) *
      (((4 * Real.pi / (2*l+1) : ℝ) : ℂ) *
        (∑ j : Fin (2*l+1), harmonic l j u * conj (harmonic l j v))) =
      (attenuation l r R : ℂ) * ((legendre l).eval (SpinHalf.dot u.val v.val) : ℝ) := by
  rw [attenuation_units, addition_theorem]

end Chemlib.QuantumChemistry.AdditionTheorem
