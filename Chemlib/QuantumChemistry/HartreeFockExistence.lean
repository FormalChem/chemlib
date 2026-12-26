/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.QuantumChemistry.LowdinOrthogonalization

public import Chemlib.Foundations.UnitSystems
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.Ring

/-!
# Finite-basis Hartree–Fock ground states

## Physical scope

The columns are occupied spin orbitals in an orthonormal basis of size `M`.
For density `D = C Cᴴ`, the interaction uses the direct contraction `Dqp Dsr`
minus the exchange contraction `Dsp Dqr`. The factor one half counts pairs once.
The minimum exists even for the real part of nonsymmetric input data. Hermitian
data make the full expression real. This result concerns a fixed finite basis
and does not assert convergence of a self-consistent field iteration.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.HartreeFockExistence

open Matrix Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open scoped Matrix.Norms.Frobenius

/-- Orthonormal complex frames of `N` occupied spin orbitals. -/
def Stiefel (M N : ℕ) : Set (Matrix (Fin M) (Fin N) ℂ) := {C | Cᴴ * C = 1}

variable {M N : ℕ}

/-- The first `N` coordinate vectors form an admissible frame. -/
theorem stiefel_nonempty (hNM : N ≤ M) : (Stiefel M N).Nonempty := by
  let C : Matrix (Fin M) (Fin N) ℂ := of fun i j => if i = j.castLE hNM then 1 else 0
  refine ⟨C, ?_⟩
  change Cᴴ * C = 1
  ext i j
  simp [C, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hNM).eq_iff, eq_comm]

/-- The Gram constraint is closed. -/
theorem stiefel_closed (M N : ℕ) : IsClosed (Stiefel M N) := by
  exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const

/-- A frame has one unit of squared Frobenius norm per orbital. -/
theorem stiefel_norm {C : Matrix (Fin M) (Fin N) ℂ} (hC : C ∈ Stiefel M N) :
    ‖C‖ = Real.sqrt N := by
  have col (j : Fin N) : ∑ i, ‖C i j‖ ^ 2 = 1 := by
    have e := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (A j j).re)
      (show Cᴴ * C = 1 from hC)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
      mul_comm _ (C _ _), Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm,
      Matrix.one_apply_eq, Complex.one_re] using e
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Finset.sum_comm]
  simp [col]

/-- The frame space lies in the closed ball of radius `√N`. -/
theorem stiefel_bounded (M N : ℕ) : Bornology.IsBounded (Stiefel M N) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨Real.sqrt N, fun C hC => by rw [Metric.mem_closedBall, dist_zero_right, stiefel_norm hC]⟩

/-- Compactness holds also for the empty frame space when `M < N`. -/
theorem stiefel_compact (M N : ℕ) : IsCompact (Stiefel M N) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨stiefel_closed M N, stiefel_bounded M N⟩

variable (h : Matrix (Fin M) (Fin M) ℂ) (V : Fin M → Fin M → Fin M → Fin M → ℂ)
  (C : Matrix (Fin M) (Fin N) ℂ)

/-- One-body plus antisymmetrized two-body energy before taking the real part. -/
def hfEnergyComplex : ℂ :=
  let D := C * Cᴴ
  (∑ p, ∑ q, h p q * D q p) +
    (∑ p, ∑ q, ∑ r, ∑ s, V p q r s * (D q p * D s r - D s p * D q r)) / 2

/-- Real energy in the common energy scale of the input integrals. -/
def hfEnergy : ℝ := (hfEnergyComplex h V C).re

private theorem star_pair_sum {f g : Fin M → Fin M → ℂ}
    (e : ∀ i j, star (f i j) = g j i) :
    star (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j := by
  simp_rw [star_sum, e]
  exact Finset.sum_comm

/-- Hermitian conjugation reverses the bra and ket indices of each pair. -/
theorem hfEnergyComplex_im (hh : hᴴ = h) (hV : ∀ p q r s, V p q r s = star (V q p s r)) :
    (hfEnergyComplex h V C).im = 0 := by
  have hd (i j : Fin M) : star ((C * Cᴴ) i j) = (C * Cᴴ) j i := by
    change (C * Cᴴ)ᴴ j i = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have he (i j : Fin M) : star (h i j) = h j i := by
    change hᴴ j i = _
    rw [hh]
  apply Complex.conj_eq_iff_im.mp
  change star (hfEnergyComplex h V C) = _
  unfold hfEnergyComplex
  dsimp only
  rw [star_add, star_div₀, star_ofNat]
  congr 1
  · apply star_pair_sum
    intro p q
    rw [star_mul, he, hd, mul_comm]
  · congr 1
    apply star_pair_sum
    intro p q
    apply star_pair_sum
    intro r s
    rw [star_mul, star_sub, star_mul, star_mul, hd, hd, hd, hd, ← hV q p s r]
    ring

/-- The density depends continuously on the coefficients. -/
theorem continuous_density (M N : ℕ) :
    Continuous (fun C : Matrix (Fin M) (Fin N) ℂ => C * Cᴴ) :=
  continuous_id.matrix_mul continuous_id.matrix_conjTranspose

/-- Polynomial contraction followed by real projection is continuous. -/
theorem continuous_hfEnergy (N : ℕ) :
    Continuous (hfEnergy h V (N := N)) := by
  have hd := (continuous_density M N).matrix_elem
  unfold hfEnergy hfEnergyComplex
  dsimp only
  fun_prop

/-- Right multiplication by a unitary preserves admissibility. -/
theorem stiefel_mul_unitary (hC : C ∈ Stiefel M N) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) : C * U ∈ Stiefel M N := by
  change (C * U)ᴴ * (C * U) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ,
    show Cᴴ * C = 1 from hC, Matrix.one_mul]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- Orbital rotations leave the density and the energy unchanged. -/
theorem hfEnergy_mul_unitary {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) : hfEnergy h V (C * U) = hfEnergy h V C := by
  have e : C * U * (C * U)ᴴ = C * Cᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  unfold hfEnergy hfEnergyComplex
  rw [e]

/-- A global minimizing frame exists for every feasible occupation number. -/
theorem exists_hfEnergy_minimizer (hNM : N ≤ M) :
    ∃ C ∈ Stiefel M N, IsMinOn (hfEnergy h V) (Stiefel M N) C :=
  (stiefel_compact M N).exists_isMinOn (stiefel_nonempty hNM)
    (continuous_hfEnergy h V N).continuousOn

/-- Restore the energy scale shared by the one- and two-electron integrals. -/
def hfEnergyQuantity (e : Quantity Energy) : Quantity Energy := hfEnergy h V C • e

/-- Rescaling the common energy unit scales the result linearly. -/
theorem hfEnergyQuantity_smul (a : ℝ) (e : Quantity Energy) :
    hfEnergyQuantity h V C (a • e) = a • hfEnergyQuantity h V C e := by
  unfold hfEnergyQuantity
  rw [smul_comm]

/-- Numerical energy in any coherent system of units. -/
@[chemlib_simp] theorem hfEnergyQuantity_units (u : UnitScale) (e : Quantity Energy) :
    toUnits u (hfEnergyQuantity h V C e) = hfEnergy h V C * toUnits u e :=
  toUnits_smul u _ _

/-- A single ground state minimizes the physical energy in every coherent unit system. -/
theorem exists_hfEnergy_minimizer_units (hNM : N ≤ M) (e : Quantity Energy) (he : 0 < e.value) :
    ∃ C ∈ Stiefel M N, ∀ u : UnitScale,
      IsMinOn (fun D => toUnits u (hfEnergyQuantity h V D e)) (Stiefel M N) C := by
  obtain ⟨D, hD, hm⟩ := exists_hfEnergy_minimizer h V hNM
  refine ⟨D, hD, fun u E hE => ?_⟩
  simp only [hfEnergyQuantity_units]
  exact mul_le_mul_of_nonneg_right (hm hE) (toUnits_pos u he).le

end Chemlib.QuantumChemistry.HartreeFockExistence

namespace Chemlib.QuantumChemistry.HartreeFockExistence

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises
open scoped Matrix ComplexOrder

variable {M N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ) (V : Fin M → Fin M → Fin M → Fin M → ℂ)
    (C : Matrix (Fin M) (Fin N) ℂ)

/-- Orthogonalizers for the same positive overlap yield the same occupied density energy. -/
theorem orthogonalizer_independent {S X Y : Matrix (Fin N) (Fin N) ℂ} (hs : S.PosDef)
    (hx : Xᴴ * S * X = 1) (hy : Yᴴ * S * Y = 1) :
    hfEnergy h V (C * Y) = hfEnergy h V (C * X) := by
  obtain ⟨U, rfl⟩ := LowdinOrthogonalization.unitary_between hs hx hy
  rw [← Matrix.mul_assoc]
  exact hfEnergy_mul_unitary h V (C * X) U.property

/-- Signed frequency error relative to a certified Hamiltonian bound. -/
noncomputable def trialOffset (scale ref : Quantity Energy) (p : PlanckConstant) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) ((hfEnergyQuantity h V C scale - ref) / planckQuantity p)

/-- A determinant with a Rayleigh witness cannot have a negative variational offset. -/
theorem trialOffset_nonneg
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x : (op q).domain) (hx : x.val ≠ 0) (e : Quantity Energy) (p : PlanckConstant)
    (hc : (hfEnergyQuantity h V C e).value = rayleigh q x) :
    0 ≤ (trialOffset h V C e ⟨groundEnergy q⟩ p).value := by
  change 0 ≤ ((hfEnergyQuantity h V C e).value - groundEnergy q) / p.h
  rw [hc]
  have hd := sub_nonneg.mpr (rayleigh_lower_bound q x hx)
  chemlib_pos

end Chemlib.QuantumChemistry.HartreeFockExistence
