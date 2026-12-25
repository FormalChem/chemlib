/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Meta.DomainSimpSets
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Tactic.Linarith

/-!
# Reaction extents and conserved quantities

Use range and kernel witnesses before expanding matrix products into finite sums.
-/

@[expose] public section

namespace Chemlib.Foundations.Stoichiometry

open Matrix

attribute [chemlib_stoich_simp] castReal_apply ratCastReal_castRat
  fullStoichMatrix_internal_flux dotProduct_add add_dotProduct dotProduct_sub sub_dotProduct
  dotProduct_smul smul_dotProduct mulVec_add mulVec_sub mulVec_smul

variable {ι κ ε K : Type*} [Fintype ι] [Fintype κ] [Field K]

/-- A reaction extent contributes zero to every conserved linear observable. -/
@[chemlib_stoich_simp] theorem conserved_extent {S : Matrix ι κ K} {y : ι → K}
    (hy : y ∈ conservationSubspace S) (v : κ → K) : dotProduct y (S *ᵥ v) = 0 :=
  dotProduct_eq_zero_of_mem_conservationSubspace hy ⟨v, rfl⟩

/-- A balanced reaction preserves every element total, including a signed charge row. -/
@[chemlib_stoich_simp] theorem balanced_extent {E : ElementMatrix ε ι} {S : StoichMatrix ι κ}
    (h : ElementBalanced E S) (v : κ → ℝ) : castReal E *ᵥ (castReal S *ᵥ v) = 0 :=
  (elementBalanced_iff_range_le_ker E S).mp h (show castReal S *ᵥ v ∈
    stoichSubspace (castReal S) from ⟨v, rfl⟩)

/-- Prove conservation from subspace membership or normalize linear reaction expressions. -/
syntax (name := chemlibStoich) "chemlib_stoich" : tactic

macro_rules
  | `(tactic| chemlib_stoich) =>
    `(tactic| first
      | solve_by_elim [dotProduct_eq_zero_of_mem_conservationSubspace,
          conservation_on_compatClass, element_conservation_on_compatClass]
      | ((try simp (disch := assumption) only
            [chemlib_stoich_simp, chemlib_simp, add_zero, zero_add, sub_zero]) <;>
          first
          | ring1 | chemlib_pos | linarith
          | (simp [chemlib_stoich_simp, chemlib_simp, Matrix.mulVec, dotProduct,
              Finset.mul_sum, Finset.sum_mul] <;> first | ring1 | linarith)))

end Chemlib.Foundations.Stoichiometry
