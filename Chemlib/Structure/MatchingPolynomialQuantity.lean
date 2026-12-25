module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.MatchingPolynomial

/-!
# Topological resonance energy relative to the absolute root sum of the matching polynomial.
-/

@[expose] public section

namespace Chemlib.Structure.MatchingPolynomial

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Structure.SachsTheorem Chemlib.Structure.AdjacencySpectrum

/-- Topological resonance energy relative to the absolute root sum of the matching polynomial. -/
def resonanceEnergy {Z : Type*} [Fintype Z] [DecidableEq Z]
    (g : SimpleGraph Z) [DecidableRel g.Adj]
    (β : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((⟨(piEnergy g - ((matchingPoly g).roots.map abs).sum)⟩ : Quantity Dimensionless) * β)

@[chemlib_simp] theorem resonanceEnergy_value
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (g : SimpleGraph Z) [DecidableRel g.Adj]
    (β : Quantity Energy) :
    (resonanceEnergy g β).value =
      (piEnergy g - ((matchingPoly g).roots.map abs).sum) * β.value := by
  unfold resonanceEnergy
  chemlib_units

@[chemlib_simp] theorem resonanceEnergy_toUnits
    (u : UnitScale) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (g : SimpleGraph Z) [DecidableRel g.Adj]
    (β : Quantity Energy) :
    toUnits u (resonanceEnergy g β) =
      (piEnergy g - ((matchingPoly g).roots.map abs).sum) * toUnits u β := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [resonanceEnergy_value, Quantity.smul_value]

theorem resonanceEnergy_forest {Z : Type*} [Fintype Z] [DecidableEq Z]
    (g : SimpleGraph Z) [DecidableRel g.Adj] (h : ModelAssumptions g) (β : Quantity Energy) :
    resonanceEnergy g β = 0 := by
  apply Quantity.value_injective
  rw [resonanceEnergy_value, matchingPoly_eq_charPoly_of_isAcyclic g h, charPoly,
    (adjacency_hermitian g).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  change (piEnergy g - piEnergy g) * β.value = 0
  rw [sub_self, zero_mul]

end

end Chemlib.Structure.MatchingPolynomial
