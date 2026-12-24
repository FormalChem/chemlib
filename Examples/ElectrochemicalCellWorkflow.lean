/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.DimensionalLaws
public import Chemlib.Electrochemistry.TafelKinetics
public import Chemlib.Electrochemistry.NernstEquation

/-!
# From open-circuit voltage to an anodic Tafel decade
-/

@[expose] public section

namespace Examples.ElectrochemicalCellWorkflow
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.DimensionalLaws
open Chemlib.Electrochemistry NernstEquation TafelKinetics

noncomputable section

variable (s : ThermalState) (f : FaradayConstant)

/-- One-electron equilibrium potential for a given reaction quotient. -/
def equilibrium (E₀ : Quantity ElectricPotential) (Q : ℝ) (hQ : 0 < Q) :
    Quantity ElectricPotential :=
  let cell : NernstEquation.ModelAssumptions := ⟨s, f, E₀.value, 1, one_pos, Q, hQ⟩
  ⟨nernst cell.E0 cell.R cell.T cell.n cell.F cell.Q⟩

def scale : Quantity (-ElectricPotential) := ⟨f.F / (s.R * s.T)⟩

theorem scale_pos : 0 < (scale s f).value := div_pos f.F_pos (mul_pos s.R_pos s.T_pos)

-- A zero net current locates the equilibrium potential.
example (E E₀ : Quantity ElectricPotential) (Q : ℝ) (hQ : 0 < Q)
    (i₀ : Quantity (base .current - Area)) (α : Quantity Dimensionless)
    (hi : 0 < i₀.value) (ha : 0 < α.value) (ha' : α.value < 1) :
    (bvCurrentQ i₀ α (scale s f) (E - equilibrium s f E₀ Q hQ)).value = 0 ↔
      E.value = (equilibrium s f E₀ Q hQ).value := by
  rw [bvCurrentQ_value _ _ _ _ hi ha ha' (scale_pos s f),
    bvCurrent_eq_zero_iff hi ha ha' (scale_pos s f), Quantity.sub_value, sub_eq_zero]

-- The decade shift is exact for the forward branch alone.
example (E E₀ : Quantity ElectricPotential) (Q i₀ α : ℝ) (hQ : 0 < Q) (ha : 0 < α) :
    let η := (E - equilibrium s f E₀ Q hQ).value
    let k := (scale s f).value
    bvForward i₀ α k (η + tafelSlope α k) = 10 * bvForward i₀ α k η :=
  tafelLine_decade_shift ha (scale_pos s f)

end
end Examples.ElectrochemicalCellWorkflow
