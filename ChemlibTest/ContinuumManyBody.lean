/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.ClosedSemiboundedForm
public import Chemlib.QuantumChemistry.Continuum.CoulombHardy3D
public import Chemlib.QuantumChemistry.Continuum.HohenbergKohnContinuum
public import Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric
public import Chemlib.QuantumChemistry.Continuum.ManyBodyConfig
public import Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian
public import Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticForm
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevH1
public import Chemlib.QuantumChemistry.Continuum.ManyBodySobolevL6

@[expose] public section

noncomputable section

namespace ChemlibTest.ContinuumManyBody

open MeasureTheory Set
open Chemlib.QuantumChemistry.Continuum
open scoped ContDiff InnerProductSpace ComplexConjugate

example (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) : InnerProductSpace ℂ S := inferInstance
example (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) : CompleteSpace S := inferInstance
example (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :
    (inferInstance : SeminormedAddCommGroup S) =
      (inferInstance : NormedAddCommGroup S).toSeminormedAddCommGroup := rfl

example (N q : ℕ) : InnerProductSpace ℂ (L2As N q) := inferInstance
example (N q : ℕ) : CompleteSpace (L2As N q) := inferInstance
example (N q : ℕ) :
    (inferInstance : SeminormedAddCommGroup (L2As N q)) =
      (inferInstance : NormedAddCommGroup (L2As N q)).toSeminormedAddCommGroup := rfl

example (N q : ℕ) : InnerProductSpace ℂ (H1As N q) := inferInstance
example (N q : ℕ) : CompleteSpace (H1As N q) := inferInstance
example (N q : ℕ) :
    (inferInstance : SeminormedAddCommGroup (H1As N q)) =
      (inferInstance : NormedAddCommGroup (H1As N q)).toSeminormedAddCommGroup := rfl

example {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (Config.equivSplit i) volume (volume.prod volume) :=
  Config.volume_preserving_equivSplit i

example {N q : ℕ} : Dense (Set.range (SobolevH1.toL2 (N := N) (q := q))) :=
  dense_H1_in_L2

example {N q : ℕ} : Dense (Set.range (H1As.toL2As (N := N) (q := q))) :=
  dense_H1As_in_L2As

example {N q : ℕ} (u : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    ∫ X, (‖particlePos i X - c‖ ^ 2)⁻¹ * ‖u.toL2 X‖ ^ 2 ≤
      4 * u.particleGradNormSq i :=
  hardy3D_shifted u i c

example {n q : ℕ} (u : SobolevH1 (n + 1) q) (j : Fin (n + 1)) :
    (∫ x, sliceL2Sq (SobolevH1.toL2 u) j x ^ 3) ^ (1 / 3 : ℝ) ≤
      sobolevConst3D ^ 2 * u.particleGradNormSq j :=
  sobolev_L6_L2_coord_real u j

example {n q : ℕ} (u : SobolevH1 (n + 1) q) (j : Fin (n + 1)) :
    MemLp (fun x => √(sliceL2Sq (SobolevH1.toL2 u) j x)) 6 volume ∧
      eLpNorm (sliceL2Sq (SobolevH1.toL2 u) j) 3 volume ≤
        ENNReal.ofReal (sobolevConst3D ^ 2 * u.particleGradNormSq j) :=
  sobolev_L6_L2_coord u j

example {N q : ℕ} (v : FixedRelBoundPotential N q) (u z : H1As N q) :
    oneBodyFormOfFixedBound v u z =
      ∑ j, ∫ X, (v.pot (particlePos j X) : ℂ) *
        ⟪SobolevH1.toL2 u.val X, SobolevH1.toL2 z.val X⟫_ℂ :=
  oneBodyFormOfFixedBound_apply v u z

#check ClosedSemiboundedForm.associatedOp_isSelfAdjoint
#check HasWeakPartialDeriv.unique
#check dense_smoothCompactSupport_H1
#check marginalDensity_integral
#check oneBodyPotential_pairing_eq_density_integral
#check potential_L32_Linfty_form_bound
#check potential_L32_Linfty_infinitesimal_form_bound
#check potential_mul_H1_mem_L65_loc
#check potential_mul_H1_mem_L1loc
#check hardy3D_pair
#check coulomb_repulsion_form_bound_sharp
#check coulomb_repulsion_form_bound
#check nuclear_attraction_quarter_bound
#check ClosedSemiboundedForm.associatedOp_mem_domain_iff
#check ClosedSemiboundedForm.associatedOp_mem_domain_iff_left
#check ClosedSemiboundedForm.mem_domain_of_form_eq
#check ClosedSemiboundedForm.mem_domain_of_form_eq_left
#check ClosedSemiboundedForm.associatedOp_eq_of_same_form
#check ClosedSemiboundedForm.variational_minimizer_is_eigenstate
#check oneBodyFormOfFixedBound_symm
#check oneBodyFormOfFixedBound_diag_re
#check oneBodyFormOfFixedBound_abs_diag_re_le
#check manyBodyFormOfFixedBound_symm
#check manyBodyFormOfFixedBound_diag_re
#check manyBodyFormOfFixedBound_lower
#check manyBodyFormOfFixedBound_upper
#check coulombHamiltonian_form_eq
#check coulombHamiltonianOfFixedBound_isSelfAdjoint
#check coulombHamiltonianOfFixedBound_form_eq
#check coulombHamiltonian_eq_ofFixedBound
#check nuclearCoulombHamiltonian_isSelfAdjoint
#check potentialSpaceV_hamiltonian_isSelfAdjoint
#check manyBodyForm_shifted_le_Mk_4E1

end ChemlibTest.ContinuumManyBody
