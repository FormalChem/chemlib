/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.ComputationalChemistry.ConfigurationInteraction
public import Chemlib.ComputationalChemistry.VariationalQuantumMonteCarlo
public import Chemlib.ComputationalChemistry.CoupledClusterField

public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Two-layer QM/MM energy partitioning

At fixed geometry each elementary energy term is supported inside the quantum
region, inside the environment, or across the interface. Terms may be many-body.
The index sets enumerate contributions once, with any pair-counting factors
already included. A classical force field is evaluated at that same geometry.

For electrostatic embedding we use a finite orthonormal configuration basis in
which positions are diagonal. Complex amplitudes describe the quantum state.
All quantum charges, including fixed nuclei if desired, interact with the
environmental point charges by the Coulomb law in atomic units. All sampled
separations are positive. The electrostatic energy shift assumes a normalized
state so the Born weights sum to one. Non-Coulomb boundary terms can be
included separately in the classical term table.

Reference: H. M. Senn and W. Thiel, Angew. Chem. Int. Ed. 48 (2009), 1198-1229.

## Physical scope

- **Physical idealizations**: Each energy term belongs to the quantum region, environment or
  boundary exactly once.
- **Validity regime**: All energies refer to one geometry and scale. The low level agrees with the
  force field outside the quantum region.
- **Failure modes**: A discrepancy in the retained terms can leave a residual between additive and
  subtractive energies.
- **Regime-independent results**: Splitting a sum over the three index sets needs no agreement of
  the energy models.
-/

@[expose] public section

namespace Chemlib.ComputationalChemistry.QMMMEnergyPartitioning

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

variable {Q M B : Type*} [Fintype Q] [Fintype M] [Fintype B]

/-- Evaluate the whole table once, dispatching each term by its support. -/
def additiveEnergy (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ) : ℝ :=
  ∑ t : Q ⊕ (M ⊕ B), Sum.elim qm (Sum.elim mm cross) t

theorem additive_partition (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ) :
    additiveEnergy qm mm cross = (∑ i, qm i) + (∑ j, mm j) + ∑ b, cross b := by
  simp [additiveEnergy, Fintype.sum_sum_type, add_assoc]

theorem coupling_vanishes (cross : B → ℝ) (h : ∀ b, cross b = 0) :
    (∑ b, cross b) = 0 := by simp [h]

theorem additive_energy_of_noninteracting (qm : Q → ℝ) (mm : M → ℝ)
    (cross : B → ℝ) (h : ∀ b, cross b = 0) :
    additiveEnergy qm mm cross = (∑ i, qm i) + ∑ j, mm j := by
  rw [additive_partition, coupling_vanishes cross h, add_zero]

variable {X A J : Type*} [Fintype X] [Fintype A] [Fintype J]

/-- Real part of the quantum quadratic form in an orthonormal basis. -/
def quantumEnergy (H : Matrix X X ℂ) (ψ : X → ℂ) : ℝ :=
  ∑ x, (conj (ψ x) * (H *ᵥ ψ) x).re

/-- Select the isolated quantum calculation or a classical force-field term. -/
def mechanicalEnergy (H : Matrix X X ℂ) (ψ : X → ℂ) (ff : M ⊕ B → ℝ) : ℝ :=
  ∑ t : Unit ⊕ (M ⊕ B), Sum.elim (fun _ => quantumEnergy H ψ) ff t

theorem mechanical_embedding_energy (H : Matrix X X ℂ) (ψ : X → ℂ)
    (ff : M ⊕ B → ℝ) : mechanicalEnergy H ψ ff =
      quantumEnergy H ψ + (∑ j, ff (.inl j)) + ∑ b, ff (.inr b) := by
  simp [mechanicalEnergy, Fintype.sum_sum_type, add_assoc]

theorem mechanical_energy_state_difference (H : Matrix X X ℂ) (ψ φ : X → ℂ)
    (ff : M ⊕ B → ℝ) : mechanicalEnergy H ψ ff - mechanicalEnergy H φ ff =
      quantumEnergy H ψ - quantumEnergy H φ := by
  rw [mechanical_embedding_energy, mechanical_embedding_energy]
  ring

/-- Distances from quantum charge a in configuration x to environment site j. -/
abbrev Separations (X A J : Type*) := X → A → J → {r : ℝ // 0 < r}

/-- Potential of the environmental charge distribution at one quantum site. -/
def pointPotential (q : J → ℝ) (r : Separations X A J) (x : X) (a : A) : ℝ :=
  ∑ j, q j / (r x a j).val

variable [DecidableEq X]

/-- Assemble the Hamiltonian from the local Coulomb operator of each MM charge. -/
def embeddedHamiltonian (H : Matrix X X ℂ) (z : A → ℝ) (q : J → ℝ)
    (r : Separations X A J) : Matrix X X ℂ :=
  H + ∑ j, Matrix.diagonal (fun x => ((∑ a, z a * q j / (r x a j).val : ℝ) : ℂ))

omit [Fintype X] in
theorem external_potential_operator (H : Matrix X X ℂ) (z : A → ℝ) (q : J → ℝ)
    (r : Separations X A J) : embeddedHamiltonian H z q r =
      H + Matrix.diagonal (fun x => ((∑ a, z a * pointPotential q r x a : ℝ) : ℂ)) := by
  unfold embeddedHamiltonian
  congr 1
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_comm]
    simp [pointPotential, Finset.mul_sum, mul_div_assoc]
  · simp [Matrix.sum_apply, h]

theorem embedded_hamiltonian_action (H : Matrix X X ℂ) (ψ : X → ℂ)
    (z : A → ℝ) (q : J → ℝ) (r : Separations X A J) (x : X) :
    (embeddedHamiltonian H z q r *ᵥ ψ) x =
      (H *ᵥ ψ) x + ((∑ a, z a * pointPotential q r x a : ℝ) : ℂ) * ψ x := by
  rw [external_potential_operator, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]

omit [Fintype X] in
theorem embedded_hamiltonian_hermitian {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (z : A → ℝ) (q : J → ℝ) (r : Separations X A J) :
    (embeddedHamiltonian H z q r).IsHermitian := by
  rw [external_potential_operator]
  apply hH.add
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext x
  simp

/-- The electrostatic shift weights the external potential by the Born density. -/
theorem electrostatic_embedding_energy (H : Matrix X X ℂ) (ψ : X → ℂ)
    (z : A → ℝ) (q : J → ℝ) (r : Separations X A J)
    (_hnorm : ∑ x, Complex.normSq (ψ x) = 1) :
    quantumEnergy (embeddedHamiltonian H z q r) ψ = quantumEnergy H ψ +
      ∑ x, Complex.normSq (ψ x) * ∑ a, z a * pointPotential q r x a := by
  unfold quantumEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [embedded_hamiltonian_action, mul_add, Complex.add_re]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Correct a full low-level calculation by the change on an isolated model. -/
def subtractiveEnergy {I : Type*} [Fintype I] (low : Q ⊕ (M ⊕ B) → ℝ)
    (highModel lowModel : I → ℝ) : ℝ :=
  (∑ t, low t) + ∑ i, (highModel i - lowModel i)

theorem subtractive_replaces_quantum_region (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ) :
    subtractiveEnergy low qm (fun i => low (.inl i)) =
      (∑ i, qm i) + (∑ j, low (.inr (.inl j))) + ∑ b, low (.inr (.inr b)) := by
  simp only [subtractiveEnergy, Fintype.sum_sum_type, Finset.sum_sub_distrib]
  ring

/-- Both schemes retain the same environment; their difference is supported on
the mixed terms when the isolated model is the same physical quantum region. -/
theorem scheme_difference (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ) (cross : B → ℝ) :
    subtractiveEnergy low qm (fun i => low (.inl i)) -
      additiveEnergy qm (fun j => low (.inr (.inl j))) cross =
      ∑ b, (low (.inr (.inr b)) - cross b) := by
  rw [subtractive_replaces_quantum_region, additive_partition, Finset.sum_sub_distrib]
  ring

theorem schemes_equal_iff (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ) (cross : B → ℝ) :
    subtractiveEnergy low qm (fun i => low (.inl i)) =
      additiveEnergy qm (fun j => low (.inr (.inl j))) cross ↔
      (∑ b, low (.inr (.inr b))) = ∑ b, cross b := by
  rw [← sub_eq_zero, scheme_difference, Finset.sum_sub_distrib, sub_eq_zero]

theorem schemes_equal_of_matched_terms (low : Q ⊕ (M ⊕ B) → ℝ) (qm : Q → ℝ)
    (cross : B → ℝ) (h : ∀ b, low (.inr (.inr b)) = cross b) :
    subtractiveEnergy low qm (fun i => low (.inl i)) =
      additiveEnergy qm (fun j => low (.inr (.inl j))) cross :=
  (schemes_equal_iff ..).2 (Finset.sum_congr rfl fun b _ => h b)

/-- The full low-level calculation includes one mixed term of value one.
An independent additive coupling of value two gives a different energy. -/
theorem whole_system_counterexample :
    ∃ (low : Unit ⊕ (Unit ⊕ Unit) → ℝ) (qm cross : Unit → ℝ),
      subtractiveEnergy low qm (fun i => low (.inl i)) ≠
        additiveEnergy qm (fun j => low (.inr (.inl j))) cross := by
  refine ⟨fun _ => 1, fun _ => 3, fun _ => 2, ?_⟩
  rw [ne_eq, schemes_equal_iff]
  norm_num

/-- Additional model terms involving a link atom contribute the difference
of their high- and low-level energies, even if all physical terms match. -/
theorem link_atom_residual {L : Type*} [Fintype L] (low : Q ⊕ (M ⊕ B) → ℝ)
    (qm : Q → ℝ) (highLink lowLink : L → ℝ) :
    subtractiveEnergy low (Sum.elim qm highLink)
      (Sum.elim (fun i => low (.inl i)) lowLink) -
      additiveEnergy qm (fun j => low (.inr (.inl j))) (fun b => low (.inr (.inr b))) =
      ∑ l, (highLink l - lowLink l) := by
  simp only [subtractiveEnergy, additive_partition, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]
  ring

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- QM, MM and boundary terms expressed in one common energy unit. -/
def hybridEnergy (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ)
    (scale : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨additiveEnergy qm mm cross⟩ : Quantity Dimensionless) * scale)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem hybridEnergy_value (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ)
    (scale : Quantity Energy) :
    (hybridEnergy qm mm cross scale).value =
      additiveEnergy qm mm cross * scale.value := by
  unfold hybridEnergy
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_hybridEnergy (u : UnitScale)
    (qm : Q → ℝ) (mm : M → ℝ) (cross : B → ℝ)
    (scale : Quantity Energy) :
    toUnits u (hybridEnergy qm mm cross scale) =
      additiveEnergy qm mm cross * toUnits u scale := by
  rw [hybridEnergy, toUnits_cast, toUnits_mul]
  simp only [Chemlib.Foundations.UnitSystems.toUnits, Dimensionless, dimScale_zero, div_one]

end

end

end Chemlib.ComputationalChemistry.QMMMEnergyPartitioning

namespace Chemlib.ComputationalChemistry.QMMMEnergyPartitioning

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A common classical environment cancels when comparing CI and Monte Carlo estimates. -/
theorem trial_difference (s : UnitScale) (A : Matrix I I ℂ) (x : ConfigurationInteraction.State I)
    (B : Matrix I I ℝ) (y : VariationalQuantumMonteCarlo.State I)
    (scale env : Quantity Energy) :
    toUnits s (ConfigurationInteraction.ciEnergy A x scale + env) -
      toUnits s (VariationalQuantumMonteCarlo.trialEnergy B y scale + env) =
    (ConfigurationInteraction.energy A x - VariationalQuantumMonteCarlo.rayleigh B y) *
      toUnits s scale := by
  rw [toUnits_add, toUnits_add, ConfigurationInteraction.toUnits_ciEnergy,
    VariationalQuantumMonteCarlo.toUnits_trialEnergy, sub_mul]
  ring

/-- A Rayleigh-certified cluster term keeps the electronic lower bound after embedding. -/
theorem embedded_cluster_bound
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x : (op q).domain) (hx : x.val ≠ 0) (A T : CoupledClusterField.Op ℝ I)
    (r : I) (scale env : Quantity Energy)
    (h : (CoupledClusterExponential.clusterEnergy A T r scale).value = rayleigh q x) :
    groundEnergy q + env.value ≤
      (CoupledClusterExponential.clusterEnergy A T r scale + env).value := by
  rw [Quantity.add_value, CoupledClusterExponential.clusterEnergy_value]
  exact add_le_add_left (CoupledClusterField.witnessed_cluster_bound q x hx A T r scale h) _

end Chemlib.ComputationalChemistry.QMMMEnergyPartitioning
