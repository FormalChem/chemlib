/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Thermodynamics.OpenThermodynamics

/-!
# Open-system stoichiometry bridge

This module transports the conservation statements of
`OpenStoichiometry` into the matrix language of
`Chemlib.Foundations.Stoichiometry`, over the internal species, the reservoir species
and the electron row. The three-block matrix `openFullMatrix` reproduces the flux
decomposition of the open system: its internal and reservoir rows are the block fluxes
of `nuX` and `nuY` (`fullMatrix_internal_flux_eq_blockFlux`,
`fullMatrix_reservoir_flux_eq_blockFlux`). Element balance of the full matrix annihilates
every flux, and hence every point of a compatibility class
(`openSystem_full_element_conservation`,
`openSystem_full_element_conservation_on_compatClass`). When the reservoir and electron
blocks both vanish, the open system degenerates to a closed reactor and the internal
columns inherit element balance
(`internal_conservation_of_closed_reservoir_and_electron`). A two-species witness shows
that the non-degenerate case with all three blocks nonzero is inhabited and satisfies the
same balance (`openStoichiometry_conservation_witness`).

## ModelAssumptions

- **Premise structure**: A finite system has internal and reservoir blocks and an
  electron row indexed by the same reactions.
- **Physical idealizations**: A single flux vector drives all three blocks.
- **Validity regime**: Each conserved quantity must balance on every full column.
- **Failure modes**: Nonzero exchange can invalidate conservation on internal rows alone.
- **Regime-independent results**: Flux identities and full balance require no rate law
  or equilibrium assumption.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.StoichiometryBridge

open Chemlib.Foundations
open Matrix

variable {X Y R ε : Type*} [Fintype X] [Fintype Y] [Fintype R]

/-- The internal species, reservoir species and electron row of an open system. -/
def openFullMatrix (N : OpenStoichiometry X Y R) : Matrix (X ⊕ (Y ⊕ Unit)) R ℤ :=
  Stoichiometry.fullStoichMatrix N.nuX N.nuY N.nuElectron

/-- Restriction to the internal rows. -/
def openInternalMatrix (N : OpenStoichiometry X Y R) : Matrix X R ℤ := N.nuX

theorem internal_mulVec_eq_blockFlux (N : OpenStoichiometry X Y R) (v : R → ℝ) :
    Stoichiometry.castReal (openInternalMatrix N) *ᵥ v = blockFlux N.nuX v := rfl

theorem fullMatrix_internal_flux_eq_blockFlux (N : OpenStoichiometry X Y R) (v : R → ℝ) :
    (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) ∘ Sum.inl = blockFlux N.nuX v := rfl

theorem fullMatrix_reservoir_flux_eq_blockFlux (N : OpenStoichiometry X Y R) (v : R → ℝ) :
    (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) ∘ Sum.inr ∘ Sum.inl =
      blockFlux N.nuY v := rfl

variable (N : OpenStoichiometry X Y R) {E_full : Matrix ε (X ⊕ (Y ⊕ Unit)) ℤ}

theorem openSystem_full_element_conservation
    (h : Stoichiometry.ElementBalanced E_full (openFullMatrix N)) (v : R → ℝ) :
    Stoichiometry.castReal E_full *ᵥ (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) = 0 :=
  (Stoichiometry.elementBalanced_iff_range_le_ker E_full _).mp h ⟨v, rfl⟩

theorem openSystem_full_element_conservation_on_compatClass
    (h : Stoichiometry.ElementBalanced E_full (openFullMatrix N)) {x c : X ⊕ (Y ⊕ Unit) → ℝ}
    (hx : x - c ∈ Stoichiometry.stoichSubspace (Stoichiometry.castReal (openFullMatrix N))) :
    Stoichiometry.castReal E_full *ᵥ x = Stoichiometry.castReal E_full *ᵥ c :=
  Stoichiometry.element_conservation_on_compatClass h hx

/-- With both exchange blocks zero, the internal columns of the full element matrix
balance every reaction. -/
theorem internal_conservation_of_closed_reservoir_and_electron
    (h : Stoichiometry.ElementBalanced E_full (openFullMatrix N))
    (hY : N.nuY = 0) (he : N.nuElectron = 0) :
    Stoichiometry.ElementBalanced (fun e i => E_full e (.inl i)) N.nuX := by
  intro e r
  have hb := h e r
  simp only [Fintype.sum_sum_type] at hb
  change (∑ i, E_full e (.inl i) * N.nuX i r) +
    ((∑ j, E_full e (.inr (.inl j)) * N.nuY j r) +
      ∑ u : Unit, E_full e (.inr (.inr u)) * N.nuElectron r) = 0 at hb
  simpa [hY, he] using hb

theorem openStoichiometry_conservation_witness :
    ∃ (N : OpenStoichiometry Unit Unit Unit)
      (E_full : Matrix (Fin 2) (Unit ⊕ (Unit ⊕ Unit)) ℤ),
      N.nuX ≠ 0 ∧ N.nuY ≠ 0 ∧ N.nuElectron ≠ 0 ∧
      E_full 0 (.inl ()) = 1 ∧ E_full 1 (.inr (.inr ())) = -1 ∧
      Stoichiometry.ElementBalanced E_full (openFullMatrix N) ∧
      ∀ v : Unit → ℝ,
        Stoichiometry.castReal E_full *ᵥ (Stoichiometry.castReal (openFullMatrix N) *ᵥ v) = 0 := by
  let N : OpenStoichiometry Unit Unit Unit :=
    ⟨fun _ _ => -1, fun _ _ => 1, fun _ => 1⟩
  let E_full : Matrix (Fin 2) (Unit ⊕ (Unit ⊕ Unit)) ℤ :=
    of fun i => Sum.elim (fun _ => ![1, 0] i)
      (Sum.elim (fun _ => ![1, 1] i) (fun _ => ![0, -1] i))
  have hb : Stoichiometry.ElementBalanced E_full (openFullMatrix N) := by
    intro e r
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change ![1, 0] e * (-1 : ℤ) + (![1, 1] e * (1 : ℤ) + ![0, -1] e * (1 : ℤ)) = 0
    revert e
    decide
  refine ⟨N, E_full, ?_, ?_, ?_, rfl, rfl, hb, openSystem_full_element_conservation N hb⟩
  all_goals simp [N, funext_iff]

end Chemlib.Thermodynamics.StoichiometryBridge
