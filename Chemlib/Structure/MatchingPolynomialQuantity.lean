module

public import Chemlib.Structure.SachsTheorem
public import Chemlib.Structure.AdjacencySpectrum
public import Chemlib.Structure.StructureClass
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

namespace Chemlib.Structure.MatchingPolynomial

open MolecularStructure

variable {M V Γ : Type*} (sys : MolecularStructure M V Γ) (m : M)

variable [Fintype V] [DecidableEq V] [DecidableRel (graph sys m).Adj]

open Chemlib.Foundations.Units

/-- Forests have zero resonance energy in any coherent system of units. -/
theorem forest_resonance_value (h : ModelAssumptions (graph sys m)) (β : Quantity Energy) :
    (resonanceEnergy (graph sys m) β).value = 0 := by
  rw [resonanceEnergy_forest _ h]
  rfl

end Chemlib.Structure.MatchingPolynomial

namespace Chemlib.Structure.MatchingPolynomial

open Chemlib.Foundations.Units SachsTheorem

/-- A symmetric Hückel spectrum reduces the orbital term to its positive half. -/
theorem resonance_half_filling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : CoulsonFormula.ModelAssumptions G)
    (β : Quantity Energy) :
    (resonanceEnergy G β).value =
      (2 * ∑ j ∈ Finset.univ.filter (fun i => 0 < eigenvalue G i), eigenvalue G j
        - ((matchingPoly G).roots.map abs).sum) * β.value := by
  rw [resonanceEnergy_value, CoulsonFormula.half_filling_of_symmetric G a.symmetricSpectrum]

end Chemlib.Structure.MatchingPolynomial
