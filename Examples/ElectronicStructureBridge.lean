/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Structure.All
public import Chemlib.QuantumChemistry.All
public import Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection
public import Chemlib.Electrochemistry.NernstEquation

/-!
# Examples of chirality, orbital coupling, dipole selection and the Nernst equation
-/

@[expose] public section

namespace Examples.MolecularModels
open Chemlib.Structure.MolecularCore Chemlib.Structure.TetrahedralChirality
open Chemlib.QuantumChemistry.ElectronicStructureCore
open Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection
open Chemlib.Electrochemistry.NernstEquation

noncomputable section

/-- Atomic numbers around the carbon in CHBrClF, ordered H, F, Cl, Br. -/
def ligands : Fin 4 → ℕ := ![1, 9, 17, 35]

def molecule := tetrahedralCarbon ligands

example : ¬ AchiralLabels (molecule.mol.elem ∘ (carbonCentre ligands).ligand) ∧
    (chiralSign ((carbonCentre ligands).position ∘ Equiv.swap 0 1) ↔
      ¬ chiralSign (carbonCentre ligands).position) := by
  refine ⟨bromochlorofluoromethane.2.2, ?_⟩
  exact oddRelabel molecule (v := none) (carbonCentre ligands)
    bromochlorofluoromethane.2.1 _ (Equiv.Perm.sign_swap (by decide))

/-- In a separate two-orbital model, a positive gap coexists with zero coupling. -/
example : ∃ S : FiniteBasisSystem 1 1, referenceEnergy S = -1 ∧
    rotationCoupling S 0 0 = 0 ∧
      fockMatrix S (.inl 0) (.inl 0) < fockMatrix S (.inr 0) (.inr 0) := by
  obtain ⟨S, _, hE, _, block, gap⟩ := twoOrbital
  refine ⟨S, hE, ?_, sub_pos.mp (gap.symm ▸ (by norm_num : (0 : ℝ) < 3))⟩
  rw [(rotation_response S 0 0).2.2]
  exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) block

/-- A three-level rotor permits the first adjacent transition but forbids a skip. -/
example : dipole (fun _ : Fin 3 => 1) 0 1 ≠ 0 ∧ dipole (fun _ : Fin 3 => 1) 0 2 = 0 := by
  have rule := allowed_iff (fun _ : Fin 3 => 1) (fun _ => one_ne_zero)
  exact ⟨(rule 0 1).mpr (by decide), not_ne_iff.mp (mt (rule 0 2).mp (by decide))⟩

/-- A two-electron cell at 298 K drops below its standard potential at Q = 10. -/
example (E R F : ℝ) (hR : 0 < R) (hF : 0 < F) : nernst E R 298 2 F 10 < E := by
  have laws := physicalLaws E hR (by norm_num : (0 : ℝ) < 298)
    (by norm_num : (0 : ℝ) < 2) hF (by norm_num : (0 : ℝ) < 10)
  calc
    _ < nernst E R 298 2 F 1 := laws.quotientOrder (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
    _ = E := laws.unit

end
end Examples.MolecularModels
