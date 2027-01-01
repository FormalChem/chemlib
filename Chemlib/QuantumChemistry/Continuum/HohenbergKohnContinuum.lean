/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Chemlib.QuantumChemistry.Continuum.HohenbergKohnContinuumHelpers

/-! # Continuum Hohenberg–Kohn stability statements

This module contains the core stability theorem and its quotient formulation.

## Physical Scope

This module provides the pure mathematical interface for continuum quantum chemistry.
-/

public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
attribute [-instance] Submodule.innerProductSpace
attribute [-instance] Submodule.seminormedAddCommGroup
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (H1As N q →L[ℂ] L2As N q) (fun _ => H1As N q → L2As N q) := inferInstance
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (H1As N q →L[ℂ] L2ManyBody N q) (fun _ => H1As N q → L2ManyBody N q) := inferInstance
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (StrongDual ℂ (H1As N q)) (fun _ => H1As N q → ℂ) := inferInstance
private local instance (priority := 2000) {N q : ℕ} :
    CoeFun (H1As N q →L⋆[ℂ] StrongDual ℂ (H1As N q))
      (fun _ => H1As N q → StrongDual ℂ (H1As N q)) := inferInstance
private local instance (priority := 2000) {N q : ℕ} : Norm (L2As N q) := inferInstance
private local instance (priority := 2000) {N q : ℕ} : Norm (H1As N q) := inferInstance


variable {N n qSpin : ℕ}

section GroundPair

variable (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂)

local notation "M₁₂" => max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)

include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam hg₁ hg₂
theorem theorem_4E1_stability :
    let p := X12SeminormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12DualNormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1 (densityDiffFunctional Ψ₁ Ψ₂)
    let M := M₁₂
    p (v₁ - v₂) ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧
    p (v₁ - v₂) ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
    ∀ h : PotentialSpaceV, |∫ x, h x * (marginalDensityFun (H1As.toL2As Ψ₁) x -
      marginalDensityFun (H1As.toL2As Ψ₂) x)| ≤ √2 * p h * ‖Ψ₁ - Ψ₂‖ := by
  exact theorem_4E1_stability_impl v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
end GroundPair


theorem seminorm_eq_of_quotient_eq
    {V H Pot : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot]
    (Q : TwoStatePairing V H Pot) [CompleteSpace V]
    (S : Submodule ℝ Pot) (hzero : ∀ s ∈ S, X12Seminorm Q s = 0)
    {x y : Pot} (he : (Submodule.Quotient.mk x : Pot ⧸ S) = Submodule.Quotient.mk y) :
    X12Seminorm Q x = X12Seminorm Q y := by
  have vanishes (u v : Pot)
      (hh : (Submodule.Quotient.mk u : Pot ⧸ S) = Submodule.Quotient.mk v) :
      X12Seminorm Q (u - v) = 0 := by
    exact hzero (u - v) ((Submodule.Quotient.eq S).mp hh)
  have bound (u v : Pot) (hz : X12Seminorm Q (u - v) = 0) :
      X12Seminorm Q u ≤ X12Seminorm Q v := by
    have ht := X12Seminorm_add_le Q (u - v) v
    simpa only [sub_add_cancel, hz, zero_add] using ht
  exact le_antisymm (bound x y (vanishes x y he)) (bound y x (vanishes y x he.symm))

section Separation

variable (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1)
local notation "P" => continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂

/-- The kernel consists of exactly the constant potential classes. -/
theorem X12_seminorm_eq_zero_iff_ae_const (hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂)
    (h : PotentialSpaceV) : X12Seminorm P h = 0 ↔ ∃ a, h = PotentialSpaceV.const a := by
  rw [X12Seminorm_eq_zero_iff]
  constructor
  · rintro ⟨c, hc₁, hc₂⟩
    exact ⟨_, hu.elim (fun hU => const_of_dual_eq h c Ψ₁ hU hc₁)
      (fun hU => const_of_dual_eq h c Ψ₂ hU hc₂)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, pairing_const Ψ₁ a, pairing_const Ψ₂ a⟩

/-- One-body potentials modulo the one-dimensional subspace of constants. -/
abbrev PotentialQuotient := PotentialSpaceV ⧸ (ℝ ∙ PotentialSpaceV.const 1)


theorem seminorm_eq_of_mk_eq {x y : PotentialSpaceV}
    (he : (Submodule.Quotient.mk x : PotentialQuotient) = Submodule.Quotient.mk y) :
    X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂ x = X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂ y := by
  exact seminorm_eq_of_mk_eq_impl Ψ₁ Ψ₂ h₁ h₂ he

/-- The two-state seminorm descends even before imposing unique continuation. -/
@[expose] def X12QuotientNorm (x : PotentialQuotient) : ℝ :=
  Quotient.liftOn' x (X12Seminorm P) fun _ _ h => seminorm_eq_of_mk_eq Ψ₁ Ψ₂ h₁ h₂
  (Quotient.sound' h)

theorem X12QuotientNorm_mk (h : PotentialSpaceV) :
    X12QuotientNorm Ψ₁ Ψ₂ h₁ h₂ (Submodule.Quotient.mk h) = X12Seminorm P h := by rfl

local notation "p" => X12QuotientNorm Ψ₁ Ψ₂ h₁ h₂

theorem X12QuotientNorm_eq_zero_iff (hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂)
    (x : PotentialQuotient) : p x = 0 ↔ x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rw [X12QuotientNorm_mk, X12_seminorm_eq_zero_iff_ae_const _ _ _ _ hu,
      Submodule.Quotient.mk_eq_zero, mem_const_line]

theorem X12QuotientNorm_add_le (x y : PotentialQuotient) : p (x + y) ≤ p x + p y := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y => exact X12Seminorm_add_le P x y

theorem X12QuotientNorm_smul (r : ℝ) (x : PotentialQuotient) : p (r • x) = |r| * p x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact X12Seminorm_smul P r x

theorem X12QuotientNorm_parallelogram (x y : PotentialQuotient) :
    p (x+y)^2 + p (x-y)^2 = 2 * p x^2 + 2 * p y^2 := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      have he := X12SeminormSq_parallelogram P x y
      simp only [← X12Seminorm_sq] at he
      exact he

/-- The norm depends on the states, so it is provided as a value rather than a global instance. -/
@[expose] def X12QuotientAddGroupNorm (hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂) :
    AddGroupNorm PotentialQuotient where
  toFun := p
  map_zero' := (X12QuotientNorm_eq_zero_iff _ _ _ _ hu _).2 rfl
  add_le' := X12QuotientNorm_add_le _ _ _ _
  neg' x := by simpa using X12QuotientNorm_smul Ψ₁ Ψ₂ h₁ h₂ (-1) x
  eq_zero_of_map_eq_zero' x := (X12QuotientNorm_eq_zero_iff _ _ _ _ hu x).1

end Separation


/-- The density difference descends to the same quotient because both states have unit mass. -/
def quotientDensityDiff (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) : PotentialQuotient →ₗ[ℝ] ℝ :=
  (ℝ ∙ PotentialSpaceV.const 1).liftQ (densityDiffFunctional Ψ₁ Ψ₂) (by
    intro h hh
    obtain ⟨a, rfl⟩ := (mem_const_line h).mp hh
    exact sub_eq_zero.mpr ((density_const Ψ₁ h₁ a).trans (density_const Ψ₂ h₂ a).symm))

theorem quotientDensityDiff_mk (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ h₂) (h : PotentialSpaceV) :
    quotientDensityDiff Ψ₁ Ψ₂ h₁ h₂ (Submodule.Quotient.mk h) = densityDiffFunctional Ψ₁ Ψ₂ h
  := by rfl

/-- The dual seminorm evaluates a quotient functional on representatives of the unit ball. -/
@[expose] def X12QuotientDualNorm (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ : ‖H1As.toL2As Ψ₁‖ = 1)
    (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) (Λ : PotentialQuotient →ₗ[ℝ] ℝ) : ℝ :=
  X12DualNorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂) (Λ.comp (ℝ ∙ PotentialSpaceV.const 1).mkQ)

section QuotientStability

variable (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂)

include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam in
theorem theorem_4E1_quotient_stability :
    let p := X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
    p w ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖ := by
  have H := theorem_4E1_stability v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
  refine ⟨H.1, H.2.1, H.2.2.1, fun x => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    exact (congrArg abs (densityDiffFunctional_integral Ψ₁ Ψ₂ x)).le.trans (H.2.2.2 x)

end QuotientStability

/-- Stability indexed by the actual positive electron count. Only the coordinate
    split used by the marginal requires writing this count as a successor. -/
theorem theorem_4E1_stability_N (N : ℕ) (hN : 1 ≤ N) (qSpin : ℕ)
    (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
    (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
    {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) :
    match N with
    | 0 => False
    | n+1 => ∀ (u₁ u₂ : H1As (n+1) qSpin)
        (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) u₁ E₁)
        (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) u₂ E₂),
      let p := X12SeminormContinuum u₁ u₂ hg₁.1 hg₂.1
      let d := X12DualNormContinuum u₁ u₂ hg₁.1 hg₂.1 (densityDiffFunctional u₁ u₂)
      let M := max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
      p (v₁-v₂)^2 ≤ M * HKBregmanDivergence v₁ v₂ u₁ u₂ ∧
      p (v₁-v₂) ≤ M * d ∧ d ≤ √2 * ‖u₁-u₂‖ ∧
      ∀ h : PotentialSpaceV, |∫ x, h x * (marginalDensityFun (H1As.toL2As u₁) x -
        marginalDensityFun (H1As.toL2As u₂) x)| ≤ √2 * p h * ‖u₁-u₂‖ := by
  cases N with
  | zero => omega
  | succ n =>
    intro u₁ u₂ hg₁ hg₂
    exact theorem_4E1_stability v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam u₁ u₂ hg₁ hg₂
end Chemlib.QuantumChemistry.Continuum
