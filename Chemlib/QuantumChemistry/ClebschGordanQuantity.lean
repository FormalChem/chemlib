/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.ClebschGordan
/-!
# Angular momentum conservation in coupled states
-/

@[expose] public section

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.ClebschGordan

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

end Chemlib.QuantumChemistry.ClebschGordan
