/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.QuantumChemistry.Operators.SymmetricCore
public import Chemlib.QuantumChemistry.Operators.BoundedEvolution
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Variational bounds for the bottom of the energy spectrum

## Physical scope

Trial states give upper bounds even when no minimizing state exists. For bounded
self-adjoint Hamiltonians, a minimizing unit vector is an eigenvector. For partial
operators the infimum uses only unit vectors in the domain. The diagonal oscillator
attains its infimum at the zeroth coordinate.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Bounded

variable {T : H →L[ℂ] H}

/-- The complex quotient agrees with the real Rayleigh quotient for a self-adjoint map. -/
theorem rayleigh_real [CompleteSpace H] (hT : IsSelfAdjoint T) (ψ : H) :
    ⟪ψ, T ψ⟫_ℂ / (‖ψ‖ : ℂ) ^ 2 = (T.rayleighQuotient ψ : ℂ) := by
  rw [ContinuousLinearMap.rayleighQuotient, Complex.ofReal_div, Complex.ofReal_pow]
  exact congrArg (fun z : ℂ => z / (‖ψ‖ : ℂ) ^ 2)
    ((hT.isSymmetric ψ ψ).symm.trans (hT.isSymmetric.coe_reApplyInnerSelf_apply ψ).symm)

/-- Restricting the Rayleigh quotient to any nonempty set of nonzero trial states
can only raise the infimum. This order bound also holds without symmetry. -/
theorem rayleigh_inf_le_trials (T : H →L[ℂ] H) {s : Set H} (hs : s.Nonempty)
    (hzero : (0 : H) ∉ s) :
    (⨅ x : {x : H // x ≠ 0}, T.rayleighQuotient x) ≤ sInf (T.rayleighQuotient '' s) := by
  have hb : BddBelow (Set.range fun x : {x : H // x ≠ 0} => T.rayleighQuotient x) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (T.rayleighQuotient_le_norm x)).1
  apply le_csInf (hs.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact ciInf_le hb ⟨x, fun h => hzero (h ▸ hx)⟩

/-- If a unit vector minimizes the quotient on the sphere, it is an eigenvector
at the global infimum over all nonzero states. -/
theorem eigenvector_of_rayleigh_min [CompleteSpace H] (hT : IsSelfAdjoint T)
    {ψ : H} (hψ : ‖ψ‖ = 1) (hmin : IsMinOn T.rayleighQuotient (Metric.sphere 0 1) ψ) :
    Module.End.HasEigenvector T.toLinearMap
      (↑(⨅ x : {x : H // x ≠ 0}, T.rayleighQuotient x) : ℂ) ψ := by
  apply hT.hasEigenvector_of_isMinOn
  · exact norm_ne_zero_iff.mp (by rw [hψ]; exact one_ne_zero)
  rw [hψ]
  intro x hx
  have hx' : ‖x‖ = 1 := by simpa using hx
  change T.reApplyInnerSelf ψ ≤ T.reApplyInnerSelf x
  have h : T.rayleighQuotient ψ ≤ T.rayleighQuotient x := hmin hx
  simpa only [ContinuousLinearMap.rayleighQuotient, hx', hψ, one_pow, div_one] using h

open Chemlib.Dynamics.DynamicalFlowSystem

/-- Forward evolution preserves an upper cutoff on the unit-state Rayleigh quotient. -/
theorem rayleigh_cutoff [CompleteSpace H] (A : selfAdjoint (H →L[ℂ] H))
    (ψ : H) (hψ : ‖ψ‖ = 1) {c t : ℝ} (hc : A.val.rayleighQuotient ψ ≤ c) (ht : 0 ≤ t) :
    A.val.rayleighQuotient ((evolve A t).val ψ) ≤ c := by
  simp only [ContinuousLinearMap.rayleighQuotient, norm_evolve, hψ, one_pow, div_one] at hc ⊢
  unfold ContinuousLinearMap.reApplyInnerSelf at hc ⊢
  rw [inner_re_symm] at hc
  rw [inner_re_symm]
  exact sublevel_forward_invariant A (x := ψ) (Set.mem_univ _) hc ht

end Bounded

/-- Infimum of unit-vector energies. Its variational interpretation requires
a nonempty unit domain and a lower bound. -/
def groundEnergyInf (A : H →ₗ.[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ x : A.domain, ‖(x : H)‖ = 1 ∧ r = (⟪(x : H), A x⟫_ℂ).re}

/-- Every unit domain vector gives a variational upper bound. The trial vector
itself supplies nonemptiness, and this order statement only needs the real part. -/
theorem groundEnergyInf_le {A : H →ₗ.[ℂ] H} {b : ℝ}
    (hb : ∀ x : A.domain, ‖(x : H)‖ = 1 → b ≤ (⟪(x : H), A x⟫_ℂ).re)
    (x : A.domain) (hx : ‖(x : H)‖ = 1) :
    groundEnergyInf A ≤ (⟪(x : H), A x⟫_ℂ).re := by
  refine csInf_le (s := {r : ℝ | ∃ y : A.domain, ‖(y : H)‖ = 1 ∧
    r = (⟪(y : H), A y⟫_ℂ).re}) ⟨b, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hb y hy

/-- For a symmetric Hamiltonian the bound applies to the full, real-valued expectation. -/
theorem groundEnergyInf_le_expectation {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {b : ℝ} (hb : ∀ x : A.domain, ‖(x : H)‖ = 1 → b ≤ (⟪(x : H), A x⟫_ℂ).re)
    (x : A.domain) (hx : ‖(x : H)‖ = 1) :
    ∃ r : ℝ, ⟪(x : H), A x⟫_ℂ = r ∧ groundEnergyInf A ≤ r :=
  ⟨_, (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (expectation_im hA x))).symm,
    groundEnergyInf_le hb x hx⟩

namespace Diagonal

/-- A lower bound on each energy level bounds every normalized expectation. -/
theorem lower_bound {w : ℕ → ℝ} {b : ℝ} (hw : ∀ n, b ≤ w n)
    (x : (multiplier w).domain) (hx : ‖(x : Space)‖ = 1) :
    b ≤ (⟪(x : Space), multiplier w x⟫_ℂ).re := by
  have hs := (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) x.val x.val)).mul_left b
  rw [inner_self_eq_one_of_norm_eq_one hx, Complex.one_re, mul_one] at hs
  refine hasSum_le (fun n => ?_) hs (Complex.hasSum_re (lp.hasSum_inner _ _))
  change b * (⟪x.val n, x.val n⟫_ℂ).re ≤
    (⟪x.val n, (w n : ℂ) • x.val n⟫_ℂ).re
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  exact mul_le_mul_of_nonneg_right (hw n) (inner_self_nonneg (𝕜 := ℂ))

/-- A lowest diagonal level realizes the infimum, even for an unbounded multiplier. -/
theorem groundEnergyInf_eq {w : ℕ → ℝ} (k : ℕ) (hk : ∀ n, w k ≤ w n) :
    groundEnergyInf (multiplier w) = w k := by
  obtain ⟨x, hx, he⟩ := level w k
  apply le_antisymm
  · have h := groundEnergyInf_le (lower_bound hk) x hx
    rwa [he, inner_smul_right, inner_self_eq_one_of_norm_eq_one hx, mul_one,
      Complex.ofReal_re] at h
  · unfold groundEnergyInf
    refine le_csInf ⟨_, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact lower_bound hk y hy

/-- The oscillator on complex ℓ² has ground energy ℏω/2 in units of ℏω. -/
theorem oscillator_groundEnergyInf : groundEnergyInf (multiplier oscillator) = 1 / 2 := by
  have h : ∀ n, oscillator 0 ≤ oscillator n := by
    intro n
    exact add_le_add_left (Nat.cast_le.mpr (Nat.zero_le n)) _
  simpa [oscillator] using groundEnergyInf_eq 0 h

end Diagonal

end Chemlib.QuantumChemistry.Operators

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

namespace Diagonal

/-- Oscillator ground energy for a given quantum spacing. -/
def zeroPointEnergy (e : Quantity Energy) : Quantity Energy :=
  (groundEnergyInf (multiplier oscillator) : ℝ) • e

/-- Coordinate of the scaled energy. -/
@[chemlib_simp] theorem zeroPointEnergy_value (e : Quantity Energy) :
    (zeroPointEnergy e).value = (groundEnergyInf (multiplier oscillator)) * e.value := rfl

/-- Coherent conversion leaves the dimensionless coefficient unchanged. -/
@[chemlib_simp] theorem zeroPointEnergy_units (u : UnitScale)
    (e : Quantity Energy) :
    toUnits u (zeroPointEnergy e) = (groundEnergyInf (multiplier oscillator)) * toUnits u e := by
  unfold zeroPointEnergy
  chemlib_units

/-- The variational infimum lies half a quantum above zero. -/
theorem twice_zeroPointEnergy (e : Quantity Energy) :
    zeroPointEnergy e + zeroPointEnergy e = e := by
  unfold zeroPointEnergy
  rw [oscillator_groundEnergyInf]
  chemlib_units

end Diagonal

end Chemlib.QuantumChemistry.Operators
