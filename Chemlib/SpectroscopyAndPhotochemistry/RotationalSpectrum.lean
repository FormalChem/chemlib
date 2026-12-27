/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy

public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Chemlib.QuantumChemistry.AngularMomentum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Rigid rotor rotational spectrum: line spacing and intensity envelope

**Population proxy.** `lineIntensity` models only the degeneracy-weighted lower-level
Boltzmann population `(2J+1) exp(-E_J / kT)`. It omits transition dipole matrix elements
and frequency factors. All intensity ratios and peak locations below refer to this proxy.

A rigid linear rotor has rotational energies `B J (J+1)`. The assumed selection rule
`ΔJ = ±1` gives equally spaced lines separated by `2B`. The continuous intensity
envelope is increasing on `[0, max 0 J*]` and decreasing on `[max 0 J*, ∞)` for every
positive `B` and `kT`, where `J* = (√(2kT/B) - 1)/2`; writing the peak as `max 0 J*` also
covers the case in which the continuous maximum lies at negative `J`, outside the physical
half-line. The adjacent-line ratio `I(J+1)/I(J)` is only a necessary condition for an
interior peak: `I(J+1) ≤ I(J)` does not by itself locate the maximum on the lattice. With
`B = 8` and `kT = 1` the intensities satisfy `I 2 < I 1 < I 0`, so the right-hand drop still
holds at `J = 1` although the peak sits at `J = 0`; with `B = log 3 / 2` and `kT = 1` the
lines at `J = 0` and `J = 1` are equally intense, giving an adjacent double peak. The
global lattice criterion is `lineIntensity_nat_max_of_local_peak`, which upgrades a
discrete local maximum over `ℕ`, endpoints and ties included, to the maximum over all `J`.
The model excludes centrifugal distortion, asymmetric tops and internal rotation.

## ModelAssumptions

- **Premise structure**: `IsRigidRotorMultiplet` supplies `B_pos`, `relations`, `ladder`, and
  `hamiltonian_eq`.
- **Physical idealizations**: In units of `ħ = 1`, the Hamiltonian of a rigid linear rotor
  is `B` times the angular momentum Casimir. Each level consists of one ladder with
  `n = 2J` for integer `J`. The selection rule and Boltzmann weights are separate inputs.
- **Validity regime**: Positive `B` and `kT` give positive dimensionless ratio `B / kT`.
  Discrete transition lines are indexed on the physical lattice `J : ℕ`, while the continuous
  intensity envelope is evaluated on the separate nonnegative domain `J ≥ 0`; its physical
  half-line peak sits at `max 0 J*` (so when `J* < 0`, e.g. `B = 8, kT = 1`, the peak is `0`).
- **Failure modes**: At `B = 0` all lines coincide. Centrifugal distortion and asymmetric
  tops lie outside the single-constant Hamiltonian model.
- **Regime-independent results**: The Casimir scalar for `n = 2J` gives energy `B J (J + 1)`,
  and the ladder basis gives degeneracy `2J + 1`. Neither depends on thermal weights.
-/
@[expose] public section
namespace Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum

noncomputable section

open Real

/-- Rotational energy of the level with quantum number `J`, in units of the rotational constant. -/
noncomputable def energy (B J : ℝ) : ℝ := B * (J * (J + 1))

/-- Position of the transition `J → J+1` in the same units as the energy. -/
noncomputable def linePosition (B J : ℝ) : ℝ := energy B (J + 1) - energy B J

/-- Separation between consecutive lines of the rigid rotor spectrum. -/
noncomputable def lineSpacing (B : ℝ) : ℝ := 2 * B

/-- Intensity proxy given by the degeneracy-weighted lower-level Boltzmann population at `J`.
It omits transition dipole matrix elements and frequency factors. -/
noncomputable def lineIntensity (B kT J : ℝ) : ℝ :=
  (2 * J + 1) * Real.exp (-(energy B J) / kT)

/-- Continuous stationary point of the intensity envelope. -/
noncomputable def peakQuantum (B kT : ℝ) : ℝ := (Real.sqrt (2 * kT / B) - 1) / 2

/-- The rigid rotor ground state has zero rotational energy. -/
theorem energy_zero (B : ℝ) : energy B 0 = 0 := by
  simp [energy]

/-- A nonnegative rotational constant gives nonnegative energies for physical levels. -/
theorem energy_nonneg {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) : 0 ≤ energy B J := by
  unfold energy
  positivity

private theorem energy_hasDerivAt (B J : ℝ) :
    HasDerivAt (energy B) (B * (2 * J + 1)) J := by
  have h1 : HasDerivAt (fun x : ℝ => x * (x + 1)) (2 * J + 1) J := by
    have h := (hasDerivAt_id J).mul ((hasDerivAt_id J).add_const 1)
    simp only [id_eq] at h
    have hd : (1 : ℝ) * (J + 1) + J * 1 = 2 * J + 1 := by ring
    rw [hd] at h
    exact h
  exact h1.const_mul B

/-- For positive rotational constant the energy increases with angular momentum. -/
theorem energy_strictMonoOn {B : ℝ} (hB : 0 < B) : StrictMonoOn (energy B) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro J _
    exact (energy_hasDerivAt B J).continuousAt.continuousWithinAt
  · intro J hJ
    have hpos : 0 < J := by simpa using hJ
    rw [(energy_hasDerivAt B J).deriv]
    have : 0 < 2 * J + 1 := by linarith
    exact mul_pos hB this

/-- The adjacent transition energy is twice the rotational constant times the upper index. -/
theorem linePosition_eq (B J : ℝ) : linePosition B J = 2 * B * (J + 1) := by
  unfold linePosition energy
  ring

section Multiplet

open Chemlib.QuantumChemistry

/-- One integer angular momentum multiplet of a rigid linear rotor. -/
structure IsRigidRotorMultiplet {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : ℝ) (J : ℕ) (X Y Z H : Module.End ℂ V) : Prop where
  /-- The rotational constant is positive. -/
  B_pos : 0 < B
  /-- The Cartesian generators obey angular momentum commutation relations. -/
  relations : AngularMomentum.Cartesian X Y Z
  /-- The multiplet admits a ladder basis of the specified spin. -/
  ladder : Nonempty (AngularMomentum.LadderBasis X Y Z (2 * J))
  /-- The rotational Hamiltonian is proportional to the Casimir operator. -/
  hamiltonian_eq : H = (B : ℂ) • AngularMomentum.casimir X Y Z

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {B : ℝ} {J : ℕ}
  {X Y Z H : Module.End ℂ V}

/-- The Casimir acts by `J (J + 1)` on the entire level. -/
theorem rigidRotor_hamiltonian_eigenvalue (h : IsRigidRotorMultiplet B J X Y Z H) :
    H = (energy B (J : ℝ) : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨b⟩ := h.ladder
  rw [h.hamiltonian_eq, AngularMomentum.casimir_scalar h.relations b, smul_smul]
  congr 1
  unfold energy
  push_cast
  ring

/-- Each of the `2J + 1` rungs contributes one independent state. -/
theorem rigidRotor_degeneracy (h : IsRigidRotorMultiplet B J X Y Z H) :
    Module.finrank ℂ V = 2 * J + 1 := by
  obtain ⟨b⟩ := h.ladder
  simpa using Module.finrank_eq_card_basis b.basis

/-- The two levels have different dimensions; their Hamiltonian eigenvalues determine the line. -/
theorem rigidRotor_transition_energy {W : Type*} [AddCommGroup W] [Module ℂ W]
    {X₁ Y₁ Z₁ H₁ : Module.End ℂ V} {X₂ Y₂ Z₂ H₂ : Module.End ℂ W} {E₁ E₂ : ℝ}
    (hlower : IsRigidRotorMultiplet B J X₁ Y₁ Z₁ H₁)
    (hupper : IsRigidRotorMultiplet B (J + 1) X₂ Y₂ Z₂ H₂)
    (hE₁ : H₁ = (E₁ : ℂ) • (1 : Module.End ℂ V))
    (hE₂ : H₂ = (E₂ : ℂ) • (1 : Module.End ℂ W)) :
    E₂ - E₁ = linePosition B (J : ℝ) ∧ linePosition B (J : ℝ) = 2 * B * ((J : ℝ) + 1) := by
  obtain ⟨b₁⟩ := hlower.ladder
  obtain ⟨b₂⟩ := hupper.ladder
  have lower : E₁ = energy B J := by
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ (b₁.basis.ne_zero 0)
    exact DFunLike.congr_fun (hE₁.symm.trans
      (rigidRotor_hamiltonian_eigenvalue hlower)) (b₁.basis 0)
  have upper : E₂ = energy B ((J + 1 : ℕ) : ℝ) := by
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ (b₂.basis.ne_zero 0)
    exact DFunLike.congr_fun (hE₂.symm.trans
      (rigidRotor_hamiltonian_eigenvalue hupper)) (b₂.basis 0)
  rw [lower, upper, Nat.cast_add, Nat.cast_one]
  exact ⟨rfl, linePosition_eq B J⟩

open Complex AngularMomentum
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `J = 1` triplet in the unnormalized descendant basis. Lowering has unit
coefficients and raising has coefficients `2` on both steps. -/
theorem isRigidRotorMultiplet_witness :
    ∃ (B : ℝ) (J : ℕ) (X Y Z H : Module.End ℂ (Fin 3 → ℂ)),
      J = 1 ∧ IsRigidRotorMultiplet B J X Y Z H := by
  let X := Matrix.toLinAlgEquiv' (!![0, 1, 0; 1 / 2, 0, 1; 0, 1 / 2, 0] :
    Matrix (Fin 3) (Fin 3) ℂ)
  let Y := Matrix.toLinAlgEquiv' (!![0, -I, 0; I / 2, 0, -I; 0, I / 2, 0] :
    Matrix (Fin 3) (Fin 3) ℂ)
  let Z := Matrix.toLinAlgEquiv' (!![1, 0, 0; 0, 0, 0; 0, 0, -1] :
    Matrix (Fin 3) (Fin 3) ℂ)
  have hc : Cartesian X Y Z := by
    constructor <;> dsimp only [X, Y, Z] <;>
      rw [Ring.lie_def, ← map_mul Matrix.toLinAlgEquiv', ← map_mul Matrix.toLinAlgEquiv',
        ← map_sub, ← map_smul] <;>
      congr 1 <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply] <;>
      ring_nf <;> norm_num [I_sq]
  let e := Pi.basisFun ℂ (Fin 3)
  have action : Z (e 0) = e 0 ∧ raising X Y (e 0) = 0 ∧
      lowering X Y (e 0) = e 1 ∧ lowering X Y (e 1) = e 2 ∧ lowering X Y (e 2) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      norm_num [X, Y, Z, raising, lowering, e, Pi.basisFun_apply, Matrix.toLinAlgEquiv'_apply,
        Matrix.mulVec_single_one, Matrix.of_apply, Pi.single_apply] <;>
      ring_nf <;> norm_num [I_sq]
  obtain ⟨hz, ht, h₁, h₂, hb⟩ := action
  have ladder : LadderBasis X Y Z 2 := by
    refine ⟨e 0, by simpa using hz, ht, ?_, e, ?_⟩
    · simp [rung, h₁, h₂, hb]
    · intro i
      fin_cases i <;> simp [rung, h₁, h₂]
  refine ⟨1, 1, X, Y, Z, (2 : ℂ) • 1, rfl, one_pos, hc, ⟨ladder⟩, ?_⟩
  rw [casimir_scalar hc ladder]
  norm_num

end Multiplet

/-- Special case `J = 0` of `lines_equally_spaced`, kept private to avoid duplicating the
registered general statement. -/
private theorem lineSpacing_eq (B : ℝ) : linePosition B 1 - linePosition B 0 = lineSpacing B := by
  unfold linePosition lineSpacing energy
  ring

/-- Successive rigid rotor lines have constant spacing. -/
theorem lines_equally_spaced (B J : ℝ) :
    linePosition B (J + 1) - linePosition B J = lineSpacing B := by
  unfold linePosition lineSpacing energy
  ring

/-- A positive rotational constant gives positive line spacing. -/
theorem lineSpacing_pos {B : ℝ} (hB : 0 < B) : 0 < lineSpacing B := by
  unfold lineSpacing
  linarith

/-- Every physical upward transition has positive energy. -/
theorem linePosition_pos {B J : ℝ} (hB : 0 < B) (hJ : 0 ≤ J) : 0 < linePosition B J := by
  rw [linePosition_eq]
  have : 0 < J + 1 := by linarith
  positivity

/-- Boltzmann-weighted intensity is positive for nonnegative rotational index. -/
theorem lineIntensity_pos (B kT J : ℝ) (hJ : 0 ≤ J) :
    0 < lineIntensity B kT J := by
  unfold lineIntensity
  have : 0 < 2 * J + 1 := by linarith
  positivity

/-- The intensity derivative balances increasing degeneracy against Boltzmann suppression. -/
theorem lineIntensity_hasDerivAt (B kT J : ℝ) (hkT : 0 < kT) :
    HasDerivAt (lineIntensity B kT)
      (Real.exp (-(energy B J) / kT) * (2 - B * (2 * J + 1) ^ 2 / kT)) J := by
  have hderiv : HasDerivAt (fun x : ℝ => -(energy B x) / kT) (-(B * (2 * J + 1)) / kT) J :=
    (energy_hasDerivAt B J).neg.div_const kT
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(energy B x) / kT))
      (Real.exp (-(energy B J) / kT) * (-(B * (2 * J + 1)) / kT)) J := hderiv.exp
  have hdeg : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 J := by
    have h := ((hasDerivAt_id J).const_mul 2).add_const 1
    simpa only [id_eq, mul_one, add_zero] using h
  have h := hdeg.mul hexp
  refine h.congr_deriv ?_
  have hsquare : (2 * J + 1) ^ 2 = 4 * J ^ 2 + 4 * J + 1 := by ring
  rw [hsquare]
  field_simp
  ring

/-- The continuous stationary point satisfies `B (2J*+1)² = 2 kT`. -/
theorem peakQuantum_stationary {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) :
    B * (2 * peakQuantum B kT + 1) ^ 2 = 2 * kT := by
  unfold peakQuantum
  have hsq : Real.sqrt (2 * kT / B) ^ 2 = 2 * kT / B :=
    Real.sq_sqrt (by positivity)
  have h2 : 2 * ((Real.sqrt (2 * kT / B) - 1) / 2) + 1 = Real.sqrt (2 * kT / B) := by ring
  rw [h2, hsq]
  field_simp

/-- On the physical half-line, `B (2J+1)² < 2 kT` exactly below the stationary point. -/
theorem lt_peakQuantum_iff {B kT J : ℝ} (hB : 0 < B) (hJ : 0 ≤ J) :
    B * (2 * J + 1) ^ 2 < 2 * kT ↔ J < peakQuantum B kT := by
  have hpos : 0 ≤ 2 * J + 1 := by linarith
  have h1 : B * (2 * J + 1) ^ 2 < 2 * kT ↔ (2 * J + 1) ^ 2 < 2 * kT / B := by
    rw [lt_div_iff₀ hB]
    constructor <;> intro h <;> nlinarith [h]
  rw [h1, ← Real.lt_sqrt hpos]
  unfold peakQuantum
  constructor <;> intro h <;> linarith

/-- On the physical half-line, `2 kT ≤ B (2J+1)²` exactly at or above the stationary point. -/
theorem peakQuantum_le_iff {B kT J : ℝ} (hB : 0 < B) (hJ : 0 ≤ J) :
    2 * kT ≤ B * (2 * J + 1) ^ 2 ↔ peakQuantum B kT ≤ J := by
  have h := lt_peakQuantum_iff (B := B) (kT := kT) (J := J) hB hJ
  rw [← not_lt, ← not_lt]
  exact h.not

/-- The intensity increases strictly below the physical peak `max 0 J*`. -/
theorem lineIntensity_deriv_pos_of_lt_peak {B kT J : ℝ} (hB : 0 < B) (hkT : 0 < kT)
    (hJ : 0 ≤ J) (h : J < max 0 (peakQuantum B kT)) :
    0 < deriv (lineIntensity B kT) J := by
  have hJlt : J < peakQuantum B kT := by
    by_cases hle : peakQuantum B kT ≤ 0
    · rw [max_eq_left hle] at h
      linarith
    · have hgt : 0 < peakQuantum B kT := lt_of_not_ge hle
      rw [max_eq_right hgt.le] at h
      exact h
  have hlt := (lt_peakQuantum_iff hB hJ).mpr hJlt
  rw [(lineIntensity_hasDerivAt B kT J hkT).deriv]
  have hexp : 0 < Real.exp (-(energy B J) / kT) := Real.exp_pos _
  have hfactor : 0 < 2 - B * (2 * J + 1) ^ 2 / kT := by
    rw [sub_pos, div_lt_iff₀ hkT]
    linarith
  exact mul_pos hexp hfactor

/-- The intensity decreases strictly above the physical peak `max 0 J*`. -/
theorem lineIntensity_deriv_neg_of_peak_lt {B kT J : ℝ} (hB : 0 < B) (hkT : 0 < kT)
    (h : max 0 (peakQuantum B kT) < J) : deriv (lineIntensity B kT) J < 0 := by
  have hJ0 : 0 < J := lt_of_le_of_lt (le_max_left _ _) h
  have hgt : 2 * kT < B * (2 * J + 1) ^ 2 := by
    by_cases hle : peakQuantum B kT ≤ 0
    · have h2 : 2 * kT ≤ B := by
        unfold peakQuantum at hle
        have _hnum : Real.sqrt (2 * kT / B) - 1 ≤ 0 := by linarith
        have hsqrt : Real.sqrt (2 * kT / B) ≤ 1 := by linarith
        have hsq : 2 * kT / B ≤ 1 := by
          have h1 : Real.sqrt (2 * kT / B) ^ 2 ≤ (1 : ℝ) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (2 * kT / B), hsqrt]
          have h2 : 2 * kT / B ≤ 1 ^ 2 := by
            rwa [Real.sq_sqrt (by positivity)] at h1
          simpa using h2
        rw [div_le_one hB] at hsq
        linarith
      have hsq2 : 1 < (2 * J + 1) ^ 2 := by nlinarith
      nlinarith [mul_pos hB (sub_pos.mpr hsq2)]
    · have hpos : 0 < peakQuantum B kT := lt_of_not_ge hle
      rw [max_eq_right hpos.le] at h
      have hsqrt : Real.sqrt (2 * kT / B) < 2 * J + 1 := by
        unfold peakQuantum at h
        linarith
      have hpos2 : 0 ≤ 2 * J + 1 := by linarith
      have h2 : Real.sqrt (2 * kT / B) ^ 2 < (2 * J + 1) ^ 2 := by
        rw [sq_lt_sq]
        rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hpos2]
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hB] at h2
      linarith
  rw [(lineIntensity_hasDerivAt B kT J hkT).deriv]
  have hexp : 0 < Real.exp (-(energy B J) / kT) := Real.exp_pos _
  have hfactor : 2 - B * (2 * J + 1) ^ 2 / kT < 0 := by
    rw [sub_neg, lt_div_iff₀ hkT]
    linarith
  exact mul_neg_of_pos_of_neg hexp hfactor

/-- The intensity envelope increases strictly on the physical interval `[0, max 0 J*]`. -/
theorem lineIntensity_strictMonoOn_physical {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) :
    StrictMonoOn (lineIntensity B kT) (Set.Icc 0 (max 0 (peakQuantum B kT))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro J _
    exact (lineIntensity_hasDerivAt B kT J hkT).continuousAt.continuousWithinAt
  · intro J hJ
    rw [interior_Icc] at hJ
    exact lineIntensity_deriv_pos_of_lt_peak hB hkT hJ.1.le hJ.2

/-- The intensity envelope decreases strictly above the physical peak `max 0 J*`. -/
theorem lineIntensity_strictAntiOn_physical {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) :
    StrictAntiOn (lineIntensity B kT) (Set.Ici (max 0 (peakQuantum B kT))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro J _
    exact (lineIntensity_hasDerivAt B kT J hkT).continuousAt.continuousWithinAt
  · intro J hJ
    rw [interior_Ici] at hJ
    exact lineIntensity_deriv_neg_of_peak_lt hB hkT hJ

/-- Discrete ratio of adjacent line intensities. -/
theorem lineIntensity_ratio {B kT J : ℝ} (hkT : 0 < kT) (hJ : 2 * J + 1 ≠ 0) :
    lineIntensity B kT (J + 1) / lineIntensity B kT J =
      ((2 * J + 3) / (2 * J + 1)) * Real.exp (-(2 * B * (J + 1)) / kT) := by
  have hexp : Real.exp (-(energy B (J + 1)) / kT) =
      Real.exp (-(energy B J) / kT) * Real.exp (-(2 * B * (J + 1)) / kT) := by
    rw [← Real.exp_add]
    congr 1
    unfold energy
    field_simp
    ring
  have hfac : 2 * (J + 1) + 1 = 2 * J + 3 := by ring
  unfold lineIntensity
  rw [hfac, hexp]
  field_simp

/-- The neighbour at `J+1` is at least as intense as the line at `J`
exactly when the logarithmic degeneracy gain is at least the Boltzmann loss.
This tests the rise from `J` to `J+1`. A peak at `J` requires the opposite weak comparison
`I (J+1) ≤ I J`, which alone does not locate the maximum (see the examples in the module
docstring and the sufficient condition `lineIntensity_nat_max_of_local_peak`). -/
theorem lineIntensity_ratio_ge_one_iff {B kT J : ℝ} (hkT : 0 < kT) (hJ : 0 ≤ J) :
    1 ≤ lineIntensity B kT (J + 1) / lineIntensity B kT J ↔
      2 * B * (J + 1) ≤ kT * Real.log ((2 * J + 3) / (2 * J + 1)) := by
  have hden : 2 * J + 1 ≠ 0 := by positivity
  rw [lineIntensity_ratio hkT hden]
  have hq : 0 < (2 * J + 3) / (2 * J + 1) := by positivity
  have hqinv : 0 < ((2 * J + 3) / (2 * J + 1))⁻¹ := inv_pos.mpr hq
  have hE : 0 < Real.exp (-(2 * B * (J + 1)) / kT) := Real.exp_pos _
  have hstep : 1 ≤ ((2 * J + 3) / (2 * J + 1)) * Real.exp (-(2 * B * (J + 1)) / kT) ↔
      ((2 * J + 3) / (2 * J + 1))⁻¹ ≤ Real.exp (-(2 * B * (J + 1)) / kT) := by
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hqinv.le
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hq.le
      rwa [mul_inv_cancel₀ hq.ne'] at this
  rw [hstep, ← Real.log_le_log_iff hqinv hE, Real.log_inv, Real.log_exp]
  rw [show -(2 * B * (J + 1)) / kT = -(2 * B * (J + 1) / kT) by ring]
  have h2 : -Real.log ((2 * J + 3) / (2 * J + 1)) ≤ -(2 * B * (J + 1) / kT) ↔
      2 * B * (J + 1) / kT ≤ Real.log ((2 * J + 3) / (2 * J + 1)) := neg_le_neg_iff
  rw [h2, div_le_iff₀ hkT]
  constructor <;> intro h <;> nlinarith [h]

/-- Global lattice criterion: if the line at `J : ℕ` is a discrete local maximum, that is
`J = 0` with `I 1 ≤ I 0`, or `J = k+1` with `I k ≤ I (k+1)` and `I (k+2) ≤ I (k+1)`, then it
is at least as intense as every line of the lattice. At an interior point the left comparison
rules out a more intense line below `J`, and the right comparison rules one out above `J`.
Equality is allowed on both sides, so adjacent double peaks are covered. -/
theorem lineIntensity_nat_max_of_local_peak {B kT : ℝ} (hB : 0 < B) (hkT : 0 < kT) {J : ℕ}
    (hpeak : (J = 0 ∧ lineIntensity B kT 1 ≤ lineIntensity B kT 0) ∨
      ∃ k : ℕ, J = k + 1 ∧ lineIntensity B kT k ≤ lineIntensity B kT (k + 1) ∧
        lineIntensity B kT (k + 2) ≤ lineIntensity B kT (k + 1)) :
    ∀ m : ℕ, lineIntensity B kT m ≤ lineIntensity B kT J := by
  have hmono := lineIntensity_strictMonoOn_physical hB hkT
  have hanti := lineIntensity_strictAntiOn_physical hB hkT
  have hP0 : (0 : ℝ) ≤ max 0 (peakQuantum B kT) := le_max_left _ _
  rcases hpeak with ⟨rfl, h10⟩ | ⟨k, rfl, hkk1, hk2k1⟩
  · have hlt1 : max 0 (peakQuantum B kT) < 1 := by
      by_contra hle
      have hge : (1 : ℝ) ≤ max 0 (peakQuantum B kT) := not_lt.mp hle
      have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨le_rfl, hP0⟩
      have hmem1 : (1 : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨zero_le_one, hge⟩
      linarith [hmono hmem0 hmem1 zero_lt_one]
    intro m
    rcases m with _ | n
    · push_cast
      exact le_rfl
    · push_cast
      have hle1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      have hmem1 : (1 : ℝ) ∈ Set.Ici (max 0 (peakQuantum B kT)) := hlt1.le
      have hmem2 : ((n : ℝ) + 1) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
        change max 0 (peakQuantum B kT) ≤ (n : ℝ) + 1
        linarith
      linarith [hanti.antitoneOn hmem1 hmem2 hle1]
  · have hkk1' : lineIntensity B kT (k : ℝ) ≤ lineIntensity B kT ((k : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hkk1
    have hk2k1' : lineIntensity B kT ((k : ℝ) + 2) ≤ lineIntensity B kT ((k : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hk2k1
    have hkltP : (k : ℝ) < max 0 (peakQuantum B kT) := by
      by_contra hle
      have hle' : max 0 (peakQuantum B kT) ≤ (k : ℝ) := not_lt.mp hle
      have hmem1 : (k : ℝ) ∈ Set.Ici (max 0 (peakQuantum B kT)) := hle'
      have hmem2 : ((k : ℝ) + 1) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
        change max 0 (peakQuantum B kT) ≤ (k : ℝ) + 1
        linarith
      exact absurd hkk1' (not_le.mpr (hanti hmem1 hmem2 (by linarith)))
    have hPlt : max 0 (peakQuantum B kT) < (k : ℝ) + 2 := by
      by_contra hle
      have hle' : (k : ℝ) + 2 ≤ max 0 (peakQuantum B kT) := not_lt.mp hle
      have hmem1 : ((k : ℝ) + 1) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) :=
        ⟨by positivity, by linarith⟩
      have hmem2 : ((k : ℝ) + 2) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) :=
        ⟨by positivity, hle'⟩
      exact absurd hk2k1' (not_le.mpr (hmono hmem1 hmem2 (by linarith)))
    intro m
    by_cases hm : m ≤ k
    · push_cast
      have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm
      have hmem1 : (m : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨by positivity, by linarith⟩
      have hmem2 : (k : ℝ) ∈ Set.Icc 0 (max 0 (peakQuantum B kT)) := ⟨by positivity, by linarith⟩
      linarith [hmono.monotoneOn hmem1 hmem2 hmk]
    · have hm' : k < m := Nat.lt_of_not_le hm
      by_cases hm2 : k + 2 ≤ m
      · push_cast
        have hm2' : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm2
        have hmem1 : ((k : ℝ) + 2) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
          change max 0 (peakQuantum B kT) ≤ (k : ℝ) + 2
          linarith
        have hmem2 : (m : ℝ) ∈ Set.Ici (max 0 (peakQuantum B kT)) := by
          change max 0 (peakQuantum B kT) ≤ (m : ℝ)
          linarith
        linarith [hanti.antitoneOn hmem1 hmem2 hm2']
      · have hmk : m = k + 1 := by omega
        subst hmk
        exact le_rfl

open Chemlib.Foundations.Premises

/-- Adjacent rotational intensities at positive thermal energy. -/
@[chemlib_simp]
theorem lineIntensity_ratio_thermal (k : BoltzmannConstant) (s : ThermalState)
    {B J : ℝ} (_hB : 0 < B) (hJ : 0 ≤ J) :
    lineIntensity B (k.kB * s.T) (J + 1) / lineIntensity B (k.kB * s.T) J =
      (2 * J + 3) / (2 * J + 1) * exp (-(2 * B * (J + 1)) / (k.kB * s.T)) :=
  lineIntensity_ratio (mul_pos k.kB_pos s.T_pos) (by positivity)

open Chemlib.StatisticalMechanics.CanonicalSystem

/-- The singlet ground state and the three magnetic substates of the first excited level. -/
def twoLevelRotorCanonical (B : ℝ) (k : BoltzmannConstant) (t : PositiveTemperature) :
    BoltzmannCanonical (Fin 4) :=
  ⟨inferInstance, 1 / (k.kB * t.T), fun i => energy B (if i = 0 then 0 else 1)⟩

/-- The two lowest population proxies sum to the truncated partition function. -/
theorem rotor_partitionZ (B : ℝ) (k : BoltzmannConstant) (t : PositiveTemperature) :
    CanonicalEnsemble.partitionZ (twoLevelRotorCanonical B k t) =
      lineIntensity B (k.kB * t.T) 0 + lineIntensity B (k.kB * t.T) 1 := by
  change Chemlib.StatisticalMechanics.BoltzmannGibbs.Z _ _ = _
  norm_num [Chemlib.StatisticalMechanics.BoltzmannGibbs.Z, twoLevelRotorCanonical,
    Fin.sum_univ_succ, lineIntensity, div_eq_mul_inv, mul_comm]

/-- The truncated rotor Helmholtz energy includes the triplet degeneracy. -/
theorem rotor_freeEnergy (B : ℝ) (k : BoltzmannConstant) (t : PositiveTemperature) :
    CanonicalEnsemble.freeEnergy (twoLevelRotorCanonical B k t) =
      -(k.kB * t.T) * log (lineIntensity B (k.kB * t.T) 0 + lineIntensity B (k.kB * t.T) 1) := by
  rw [CanonicalEnsemble.freeEnergy_eq, rotor_partitionZ]
  change -(1 / (1 / (k.kB * t.T))) * _ = _
  rw [one_div_one_div]

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Rigid rotor line energy for rotational constant B and lower level J. -/
def lineEnergy (J : ℕ)
    (B : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((⟨(linePosition 1 J)⟩ : Quantity Dimensionless) * B)

/-- The line energy reading scales the rotational constant by the unit line position. -/
@[chemlib_simp] theorem lineEnergy_value
    (J : ℕ)
    (B : Quantity Energy) :
    (lineEnergy J B).value =
      (linePosition 1 J) * B.value := by
  unfold lineEnergy
  chemlib_units

/-- The rotational line energy formula holds in all coherent units. -/
@[chemlib_simp] theorem lineEnergy_toUnits
    (u : UnitScale) (J : ℕ)
    (B : Quantity Energy) :
    toUnits u (lineEnergy J B) =
      (linePosition 1 J) * toUnits u B := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [lineEnergy_value, Quantity.smul_value]

end

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem
open Chemlib.Foundations.Premises Chemlib.Foundations.Units

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- A rotor line with positive rotational constant gives an upward Bohr transition. -/
theorem rotorBohr_pos (h : PlanckConstant) (J : ℕ) (B : Quantity Energy)
    (hB : 0 < B.value) (gap : transitionEnergy q x y = lineEnergy J B) :
    0 < (bohrFrequency q x y h).value := by
  unfold bohrFrequency
  rw [gap, lineEnergy_value]
  exact div_pos (mul_pos (linePosition_pos one_pos (Nat.cast_nonneg J)) hB) h.h_pos

end Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum

namespace Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

/-- Truncated rigid-rotor ladder in a single M = 0 manifold. -/
structure RotorBand (n : ℕ) where
  /-- Rotational constant in energy units. -/
  B : ℝ
  /-- Positive rotational constant. -/
  rotational_pos : 0 < B
  /-- Inverse thermal energy in the level energy units. -/
  β : ℝ
  /-- Positive inverse temperature. -/
  beta_pos : 0 < β

variable {n : ℕ}

/-- Discrete spectrum used in the canonical sum. -/
def RotorBand.levels (m : (RotorBand n)) : Fin (n + 1) → ℝ :=
  fun i => energy m.B i.val

/-- The lowest rotor level has unit Boltzmann weight. -/
@[chemlib_simp] theorem RotorBand.ground_weight (m : RotorBand n) :
    Real.exp (-(m.β * m.levels 0)) = 1 := by
  simp [levels, energy]

end

end Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum
