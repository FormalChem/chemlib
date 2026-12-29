/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.CoulombHardy
public import Chemlib.Meta.Basic
public import Chemlib.QuantumChemistry.AdditionTheorem
/-!
# Radial attenuation of exterior multipoles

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

@[expose] public section

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.AdditionTheorem
section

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

end

section

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Exterior multipole energy for a specified source coupling and radial degree. -/
noncomputable def multipoleEnergy (l : ℕ) (z : Quantity (Energy + base .length))
    (r d : Quantity Length) : Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨attenuation l r d⟩ : Quantity Dimensionless) * coulombEnergy z r)

/-- Relative to the source sphere the monopole recovers the Coulomb potential. -/
@[chemlib_simp] theorem monopole (z : Quantity (Energy + base .length))
    (r d : Quantity Length) (hr : 0 < r.value) :
    multipoleEnergy 0 z r d = coulombEnergy z d := by
  apply Quantity.ext
  change (r.value / d.value) ^ (0 + 1) * (z.value / r.value) = z.value / d.value
  rw [pow_one, div_mul_div_comm, mul_comm r.value, mul_div_mul_right _ _ hr.ne']

/-- Attenuation of a positive transition gap cannot exceed the original excitation. -/
theorem attenuated_gap
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x y : (op q).domain) (h : rayleigh q x ≤ rayleigh q y)
    (l : ℕ) (r d : Quantity Length) (hr : 0 < r.value) (hd : r.value ≤ d.value)
    (p : PlanckConstant) :
    attenuation l r d * (transitionEnergy q x y).value ≤ p.h * (bohrFrequency q x y p).value := by
  have he : (transitionEnergy q x y).value = p.h * (bohrFrequency q x y p).value :=
    congrArg Quantity.value (bohr_relation q x y p)
  rw [← he]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h) (attenuation_le_one l r d hr hd)

end

noncomputable section

section

open Chemlib.Foundations.Units Operators

/-- A positive Coulomb coefficient stays positive under exterior attenuation. -/
theorem attenuated_coulomb_pos (l : ℕ) (z : Quantity (Energy + Length))
    (r R : Quantity Length) (hz : 0 < z.value) (hr : 0 < r.value) (hR : 0 < R.value) :
    0 < attenuation l r R * (coulombEnergy z R).value :=
  mul_pos (pow_pos (div_pos hr hR) _) (coulombEnergy_pos z R hz hR)

end

end

end Chemlib.QuantumChemistry.AdditionTheorem

end
