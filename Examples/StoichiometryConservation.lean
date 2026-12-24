/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.All

/-!
# Conservation in carbon monoxide oxidation
-/

@[expose] public section

namespace Examples.CarbonMonoxide
open Chemlib.Foundations Chemlib.Kinetics Matrix
open Chemlib.Kinetics.StoichiometryBridge Chemlib.Kinetics.OpenStoichiometryBridge
open Chemlib.Thermodynamics.StoichiometryBridge

/-- Internal species in order CO, CO₂. The oxygen supply is external. -/
def oxidation : ReactionNetwork (Fin 2) (Fin 2) Unit :=
  ⟨![![2, 0], ![0, 2]], fun _ => 0, fun _ => 1⟩

/-- Each internal species contains one carbon atom. -/
def carbon : Matrix Unit (Fin 2) ℤ := of fun _ _ => 1

example {x c : Fin 2 → ℝ} (hx : x ∈ CompatClass oxidation c) :
    Stoichiometry.castReal carbon *ᵥ x = Stoichiometry.castReal carbon *ᵥ c := by
  apply elementBalanced_conservation_on_compatClass oxidation _ hx
  intro e r
  rw [Fin.sum_univ_two]
  rfl

/-- Complete reaction 2 CO + O₂ → 2 CO₂, with no electron exchange. -/
def reactor := toOpenStoichWithReservoir oxidation (fun _ : Unit => fun _ => -1) 0

/-- Carbon and oxygen counts for CO, CO₂, reservoir O₂ and electrons. -/
def atoms : Matrix (Fin 2) (Fin 2 ⊕ (Unit ⊕ Unit)) ℤ :=
  of fun i => Sum.elim (!![1, 1; 1, 2] i) (Sum.elim (fun _ => ![0, 2] i) (fun _ => 0))

theorem balanced : Stoichiometry.ElementBalanced atoms (openFullMatrix reactor) := by
  intro i r
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two]
  fin_cases i <;> rfl

example (v : Unit → ℝ) :
    Stoichiometry.castReal atoms *ᵥ (Stoichiometry.castReal (openFullMatrix reactor) *ᵥ v) = 0 :=
  full_element_conservation oxidation (fun _ : Unit => fun _ => -1) 0 balanced v

example (v : Unit → ℝ) :
    let flux := Stoichiometry.castReal (openFullMatrix reactor) *ᵥ v
    flux ∘ Sum.inl = Chemlib.Thermodynamics.blockFlux reactor.nuX v ∧
    flux ∘ Sum.inr ∘ Sum.inl = fun _ => -v () := by
  refine ⟨fullMatrix_internal_flux_eq_blockFlux reactor v, ?_⟩
  rw [fullMatrix_reservoir_flux_eq_blockFlux]
  funext y
  change (∑ r : Unit, ((-1 : ℤ) : ℝ) * v r) = -v ()
  simp

end Examples.CarbonMonoxide
