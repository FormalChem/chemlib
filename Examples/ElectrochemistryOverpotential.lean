/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.DimensionalLaws
public import Chemlib.Meta.FunProp

/-!
# Electrode currents and concentration overpotential
-/

@[expose] public section

namespace Examples.ElectrochemistryOverpotential
open Chemlib.Electrochemistry NernstEquation LimitingCurrent
open Chemlib.Foundations.Units Chemlib.Foundations.DimensionalLaws

-- The measured current vanishes exactly at the Nernst potential.
example {i₀ α R T n F : ℝ} (hi : 0 < i₀) (ha : 0 < α) (ha' : α < 1)
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (E E₀ Q : ℝ) :
    bvCurrent i₀ α (n * F / (R * T)) (E - nernst E₀ R T n F Q) = 0 ↔
      E = nernst E₀ R T n F Q := by
  rw [bvCurrent_eq_zero_iff hi ha ha' (by positivity), sub_eq_zero]

example (i₀ α f Eeq : ℝ) :
    Differentiable ℝ (fun E => bvCurrent i₀ α f (E - Eeq)) := by fun_prop

-- Concentration polarization lowers the potential below the transport limit.
example {n F R T D δ cb i : ℝ} (hn : 0 < n) (hF : 0 < F) (hR : 0 < R)
    (hT : 0 < T) (hD : 0 < D) (hδ : 0 < δ) (hc : 0 < cb)
    (hi : 0 ≤ i) (hl : i < limitingCurrent n F D δ cb) (Eeq : ℝ) :
    Eeq + concentrationOverpotential R T n F D δ cb i ≤ Eeq :=
  add_le_of_nonpos_right (concentrationOverpotential_nonpos hn hF hR hT hD hδ hc hi hl)

example (i₀ : Quantity (base .current - Area)) (α : Quantity Dimensionless)
    (f : Quantity (-ElectricPotential)) (E : Quantity ElectricPotential) :
    bvCurrentQ i₀ α f (E - E) = 0 := by
  rw [sub_self, bvCurrentQ_zero_at_eq]

end Examples.ElectrochemistryOverpotential
