/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.Meta.Basic
public import Chemlib.QuantumChemistry.ClebschGordan
/-!
# Angular momentum conservation in coupled states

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

namespace Chemlib.QuantumChemistry.ClebschGordan
section

open AngularMomentum

variable {a b : ℕ} (p : PlanckConstant) (i : ProductIndex a b) (j : CoupledIndex a b)

/-- Physical projection of the coupled basis state. -/
def coupledAction : Quantity Action := magneticAction p (weight (spin a b j.1) j.2)

/-- A nonzero Clebsch–Gordan coefficient identifies the total projection. -/
theorem action_conservation (h : cgMatrix a b i j ≠ 0) :
    (coupledAction p j : Quantity Action) =
      magneticAction p (weight a i.1) + magneticAction p (weight b i.2) := by
  rw [← magneticAction_add]
  have hw : weight a i.1 + weight b i.2 = weight _ j.2 :=
    Classical.byContradiction fun hn => h (magnetic_selection i j hn)
  rw [hw, coupledAction]

/-- A mismatch in the measured projection forbids the coupling. -/
theorem forbidden_units (u : UnitScale)
    (h : toUnits u (coupledAction p j : Quantity Action) ≠
      toUnits u (magneticAction p (weight a i.1)) + toUnits u (magneticAction p (weight b i.2))) :
    cgMatrix a b i j = 0 := by
  by_contra hn
  exact h (by rw [action_conservation p i j hn, toUnits_add])

/-- Measured coupled projection in multiples of the reduced Planck constant. -/
@[chemlib_simp] theorem coupledAction_units (u : UnitScale) :
    toUnits u (coupledAction p j : Quantity Action) =
      weight _ j.2 * toUnits u (SpinHalf.hbar p) := magneticAction_units _ _ _

/-- Reversing the coupled projection reverses the angular momentum. -/
@[chemlib_simp] theorem reversed_projection :
    magneticAction p (-weight _ j.2) = -(coupledAction p j : Quantity Action) := by
  unfold coupledAction magneticAction
  chemlib_units

end

section

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises
open AngularMomentum

/-- Rotating-frame energy shift for the projection of a coupled state. -/
noncomputable def rotationShift {a b : ℕ} (p : PlanckConstant) (j : CoupledIndex a b)
    (ω : Quantity Frequency) : Quantity Energy :=
  Quantity.cast (by dim_eq) (coupledAction p j * ω)

/-- Projection conservation makes the rotational energy additive. -/
theorem rotationShift_add {a b : ℕ} (p : PlanckConstant) (i : ProductIndex a b)
    (j : CoupledIndex a b) (h : cgMatrix a b i j ≠ 0) (ω : Quantity Frequency) :
    (rotationShift p j ω).value =
      (magneticAction p (weight a i.1)).value * ω.value +
      (magneticAction p (weight b i.2)).value * ω.value := by
  unfold rotationShift
  rw [action_conservation p i j h]
  exact add_mul _ _ _

/-- For eigenvalues split by rotation, the signed transition measures the shift difference. -/
theorem rotation_transition {a b : ℕ} (p : PlanckConstant) (i j : CoupledIndex a b)
    (ω : Quantity Frequency) (e : ℝ)
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x y : (op q).domain) (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (hi : (op q).op x = ((e - (rotationShift p i ω).value : ℝ) : ℂ) • x.val)
    (hj : (op q).op y = ((e - (rotationShift p j ω).value : ℝ) : ℂ) • y.val) :
    transitionEnergy q x y = rotationShift p i ω - rotationShift p j ω := by
  rw [transitionEnergy_of_eigen q x y hx hy hi hj]
  exact Quantity.ext (sub_sub_sub_cancel_left _ _ _)

end
end Chemlib.QuantumChemistry.ClebschGordan
