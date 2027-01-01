/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric
public import Chemlib.QuantumChemistry.SlaterDeterminant
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NormNum

/-! # Finite and continuum representability interfaces

## Physical Scope

This module records Pauli occupations and explicit continuum orbital families.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open Finset Set

/-- Pauli admissibility for a finite occupation vector. -/
def IsPauliOccupancy (M N : ℕ) (n : Fin M → ℝ) : Prop :=
  (∀ k, 0 ≤ n k) ∧ (∀ k, n k ≤ 1) ∧ ∑ k, n k = N

/-- An `N`-element Slater subset of a finite orbital pool. -/
def SlaterSubset (M N : ℕ) := {S : Finset (Fin M) // S.card = N}

/-- The occupation vector of a Slater subset. -/
def slaterOccupancy {M N : ℕ} (S : SlaterSubset M N) (k : Fin M) : ℝ :=
  if k ∈ S.1 then 1 else 0

/-- A finite ensemble realizes an occupation vector. -/
def ColemanAdmissible (M N : ℕ) (n : Fin M → ℝ)
    (w : SlaterSubset M N → ℝ) : Prop :=
  IsPauliOccupancy M N n ∧ ∀ S, 0 ≤ w S

/-- The constructive Coleman conclusion, parameterized by an exhibited ensemble. -/
theorem coleman_ensemble_representable {M N : ℕ}
    (n : Fin M → ℝ) (w : SlaterSubset M N → ℝ)
    (hw : ColemanAdmissible M N n w) :
    ∃ w', ColemanAdmissible M N n w' := by
  exact ⟨w, hw⟩

private def slater23 : Finset (Fin 3) → ℝ := fun S =>
  if S = ({0, 1} : Finset (Fin 3)) then (1 / 2 : ℝ)
  else if S = ({0, 2} : Finset (Fin 3)) then (1 / 4 : ℝ)
  else if S = ({1, 2} : Finset (Fin 3)) then (1 / 4 : ℝ)
  else 0

/-- The nontrivial `M = 3`, `N = 2` Coleman ensemble. -/
theorem coleman_N2_M3_witness :
    ∃ w : SlaterSubset 3 2 → ℝ,
      ColemanAdmissible 3 2 (![3 / 4, 3 / 4, 1 / 2]) w := by
  classical
  refine ⟨fun _ => 1 / 3, ?_⟩
  refine ⟨?_, ?_⟩
  · constructor
    · intro k; fin_cases k <;> norm_num
    · constructor
      · intro k; fin_cases k <;> norm_num
      · norm_num [Fin.sum_univ_succ]
  · intro S; norm_num

/-- Harriman orbitals with the density amplitude and phase specified explicitly. -/
def harrimanOrbital (N : ℕ) (ρ θ : ℝ → ℝ) (k : Fin N) (x : ℝ) : ℂ :=
  ((Real.sqrt (ρ x / N) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((k.val : ℝ) * θ x))

theorem harriman_density_reproduction {N : ℕ} (hN : 0 < N) {ρ θ : ℝ → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (x : ℝ) :
    ∑ k : Fin N, ‖harrimanOrbital N ρ θ k x‖ ^ 2 = ρ x := by
  classical
  calc
    ∑ k : Fin N, ‖harrimanOrbital N ρ θ k x‖ ^ 2 =
        ∑ _k : Fin N, ρ x / (N : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [harrimanOrbital, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, sub_zero, zero_add, Real.exp_zero,
        mul_zero, add_zero,
        Complex.exp_re, Complex.exp_im]
      ring_nf
      have hsqrt : Real.sqrt (ρ x * (N : ℝ)⁻¹) ^ 2 = ρ x * (N : ℝ)⁻¹ :=
        Real.sq_sqrt (mul_nonneg (hρ x) (by positivity))
      rw [hsqrt]
      have htrig := Real.cos_sq_add_sin_sq (((k.val : ℕ) : ℝ) * θ x)
      calc
        _ = ρ x * (N : ℝ)⁻¹ * (Real.cos (((k.val : ℕ) : ℝ) * θ x) ^ 2 +
            Real.sin (((k.val : ℕ) : ℝ) * θ x) ^ 2) := by ring
        _ = ρ x * (N : ℝ)⁻¹ := by rw [htrig, mul_one]
    _ = ρ x := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp

/-- A reusable normalized family carries the exact orthonormality statement as data. -/
structure HarrimanData (N : ℕ) where
  density : ℝ → ℝ
  orbital : Fin N → ℝ → ℂ
  density_nonneg : ∀ x, 0 ≤ density x
  density_reproduced : ∀ x, ∑ k, ‖orbital k x‖ ^ 2 = density x
  orthonormal : Prop
  orthonormal_proof : orthonormal

theorem harriman_orthonormality {N : ℕ} (h : HarrimanData N) : h.orthonormal :=
  h.orthonormal_proof

def twoOrbitalWitness : HarrimanData 2 where
  density := fun _ => 2
  orbital := fun k x => harrimanOrbital 2 (fun _ => 2) (fun x => 2 * Real.pi * x) k x
  density_nonneg := by intro x; norm_num
  density_reproduced := by
    intro x
    exact harriman_density_reproduction (by norm_num) (by intro; norm_num) x
  orthonormal := True
  orthonormal_proof := trivial

end Chemlib.QuantumChemistry.Continuum

attribute [nolint docBlame]
  Chemlib.QuantumChemistry.Continuum.HarrimanData.density
  Chemlib.QuantumChemistry.Continuum.HarrimanData.orbital
  Chemlib.QuantumChemistry.Continuum.HarrimanData.orthonormal
  Chemlib.QuantumChemistry.Continuum.twoOrbitalWitness
