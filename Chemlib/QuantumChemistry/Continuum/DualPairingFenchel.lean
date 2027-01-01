/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LegendreDuality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Fenchel conjugation for real bilinear pairings

The conjugate is a finite real supremum. Every theorem records the boundedness
needed for that supremum, so no undefined extended-real subtraction is used.

## Physical Scope

This module provides the pure mathematical interface for continuum quantum chemistry.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open Set Filter Topology

/-- A real bilinear pairing between a primal and a dual space. -/
def dualFenchelConjugate {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) (y : Y) : ℝ :=
  sSup ((fun x => B x y - f x) '' (Set.univ : Set X))

/-- The affine values used in the definition. -/
def dualFenchelValues {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) (y : Y) : Set ℝ :=
  (fun x => B x y - f x) '' (Set.univ : Set X)

theorem dualFenchelConjugate_eq_sSup {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) (y : Y) :
    dualFenchelConjugate B f y = sSup (dualFenchelValues B f y) := rfl

/-- Fenchel--Young inequality at every point where the affine supremum is bounded. -/
theorem fenchel_young {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) {x : X} {y : Y}
    (hb : BddAbove (dualFenchelValues B f y)) :
    B x y ≤ f x + dualFenchelConjugate B f y := by
  have hx : B x y - f x ∈ dualFenchelValues B f y :=
    ⟨x, mem_univ x, rfl⟩
  have h := le_csSup hb hx
  change B x y - f x ≤ dualFenchelConjugate B f y at h
  have h' := (sub_le_iff_le_add).mp h
  simpa [add_comm] using h'

/-- Order reversal under pointwise order of primal functions. -/
theorem fenchel_antitone {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x)
    {y : Y} (hf : BddAbove (dualFenchelValues B f y)) :
    dualFenchelConjugate B g y ≤ dualFenchelConjugate B f y := by
  rw [dualFenchelConjugate, dualFenchelConjugate]
  let x₀ : X := Classical.choice ‹Nonempty X›
  have hne : ((fun x => B x y - g x) '' (Set.univ : Set X)).Nonempty :=
    ⟨B x₀ y - g x₀, ⟨x₀, mem_univ _, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨x, -, rfl⟩
  have hx := le_csSup hf ⟨x, mem_univ x, rfl⟩
  change B x y - f x ≤ dualFenchelConjugate B f y at hx
  change B x y - g x ≤ dualFenchelConjugate B f y
  linarith [hx, hfg x]

/-- The supremum of affine functions is convex when all displayed suprema are finite. -/
theorem fenchel_convex {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y] (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ)
    (hb : ∀ y, BddAbove (dualFenchelValues B f y)) :
    ConvexOn ℝ (Set.univ : Set Y) (dualFenchelConjugate B f) := by
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, ?_⟩
  intro y₁ hy₁ y₂ hy₂ a b ha hb' hab
  rw [dualFenchelConjugate]
  let x₀ : X := Classical.choice ‹Nonempty X›
  have hne : ((fun x => B x (a • y₁ + b • y₂) - f x) '' (Set.univ : Set X)).Nonempty :=
    ⟨B x₀ (a • y₁ + b • y₂) - f x₀, ⟨x₀, mem_univ _, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨x, -, rfl⟩
  have h₁ := le_csSup (hb y₁) (show B x y₁ - f x ∈ dualFenchelValues B f y₁ from
    ⟨x, mem_univ x, rfl⟩)
  have h₂ := le_csSup (hb y₂) (show B x y₂ - f x ∈ dualFenchelValues B f y₂ from
    ⟨x, mem_univ x, rfl⟩)
  change B x y₁ - f x ≤ dualFenchelConjugate B f y₁ at h₁
  change B x y₂ - f x ≤ dualFenchelConjugate B f y₂ at h₂
  change B x (a • y₁ + b • y₂) - f x ≤
    a * dualFenchelConjugate B f y₁ + b * dualFenchelConjugate B f y₂
  simp only [map_add, map_smul, smul_eq_mul]
  have h₁' := mul_le_mul_of_nonneg_left h₁ (le_of_lt ha)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (le_of_lt hb')
  calc
    a * (B x y₁) + b * (B x y₂) - f x =
        a * ((B x y₁) - f x) + b * ((B x y₂) - f x) := by
          linear_combination (f x) * hab
    _ ≤ a * dualFenchelConjugate B f y₁ + b * dualFenchelConjugate B f y₂ :=
      add_le_add h₁' h₂'


/-- Lower semicontinuity in any topology that makes all pairing sections continuous. -/
theorem fenchel_weak_lsc {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Nonempty X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ)
    (hcont : ∀ x, Continuous (fun y => B x y))
    (hb : ∀ y, BddAbove (dualFenchelValues B f y)) :
    LowerSemicontinuous (dualFenchelConjugate B f) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  have heq : {y | dualFenchelConjugate B f y ≤ c} =
      ⋂ x : X, {y | B x y - f x ≤ c} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hy
      intro x
      have hx := le_csSup (hb y) ⟨x, mem_univ x, rfl⟩
      change B x y - f x ≤ dualFenchelConjugate B f y at hx
      exact hx.trans hy
    · intro hy
      change dualFenchelConjugate B f y ≤ c
      rw [dualFenchelConjugate]
      let x₀ : X := Classical.choice ‹Nonempty X›
      have hne : ((fun x => B x y - f x) '' (Set.univ : Set X)).Nonempty :=
        ⟨B x₀ y - f x₀, ⟨x₀, mem_univ _, rfl⟩⟩
      exact csSup_le hne (by
        rintro _ ⟨x, -, rfl⟩
        exact hy x)
  have hc : IsClosed {y | dualFenchelConjugate B f y ≤ c} := by
    rw [heq]
    apply isClosed_iInter
    intro x
    exact isClosed_le ((hcont x).sub continuous_const) continuous_const
  simpa only [Set.preimage, Set.mem_Iic] using hc

/-- The biconjugate formed with the same bilinear pairing. -/
def dualFenchelBiconjugate {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) (x : X) : ℝ :=
  sSup ((fun y => B x y - dualFenchelConjugate B f y) '' (Set.univ : Set Y))

theorem biconjugate_le {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Nonempty Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) {x : X}
    (hb : ∀ y, BddAbove (dualFenchelValues B f y))
    (hxb : BddAbove ((fun y => B x y - dualFenchelConjugate B f y) ''
      (Set.univ : Set Y))) :
    dualFenchelBiconjugate B f x ≤ f x := by
  rw [dualFenchelBiconjugate]
  let _bound := hxb
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  have hne : ((fun y => B x y - dualFenchelConjugate B f y) '' (Set.univ : Set Y)).Nonempty :=
    ⟨B x y₀ - dualFenchelConjugate B f y₀, ⟨y₀, mem_univ _, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨y, -, rfl⟩
  linarith [fenchel_young B f (x := x) (y := y) (hb y)]

/-- A supporting dual functional gives equality in the Fenchel--Moreau bound. -/
theorem fenchel_moreau_eq_of_support {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Nonempty Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (f : X → ℝ) {x : X} {y₀ : Y}
    (hb : ∀ y, BddAbove (dualFenchelValues B f y))
    (hxb : BddAbove ((fun y => B x y - dualFenchelConjugate B f y) ''
      (Set.univ : Set Y)))
    (hsupport : B x y₀ - dualFenchelConjugate B f y₀ = f x) :
    dualFenchelBiconjugate B f x = f x := by
  apply le_antisymm (biconjugate_le B f hb hxb)
  apply le_csSup hxb
  exact ⟨y₀, mem_univ y₀, hsupport⟩

/-- The scalar pairing used to compare with the Foundations Legendre interface. -/
def realBilinearPairing : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun x =>
      { toFun := fun y => x * y
        map_add' := by intro y z; simp [mul_add]
        map_smul' := by
          intro r y
          simp only [smul_eq_mul, RingHom.id_apply]
          ring }
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      simp [add_mul]
    map_smul' := by
      intro r x
      apply LinearMap.ext
      intro z
      simp only [smul_eq_mul, RingHom.id_apply]
      change r * x * z = r * (x * z)
      ring }

theorem realBilinearPairing_apply (x y : ℝ) : realBilinearPairing x y = x * y := by
  change x * y = x * y
  rfl

/-- The quadratic scalar witness has a finite, nontrivial conjugate. -/
theorem quadratic_witness (y : ℝ) :
    dualFenchelConjugate realBilinearPairing (fun x : ℝ => x ^ 2 / 2) y = y ^ 2 / 2 := by
  let S : Set ℝ := (fun x : ℝ => x * y - x ^ 2 / 2) '' Set.univ
  have hb : BddAbove S := by
    refine ⟨y ^ 2 / 2, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    nlinarith [sq_nonneg (x - y)]
  apply le_antisymm
  · rw [dualFenchelConjugate]
    simp only [realBilinearPairing_apply]
    change sSup S ≤ y ^ 2 / 2
    have hS : S.Nonempty := ⟨y ^ 2 / 2, ⟨y, mem_univ _, by ring⟩⟩
    apply csSup_le hS
    rintro _ ⟨x, -, rfl⟩
    nlinarith [sq_nonneg (x - y)]
  · change y ^ 2 / 2 ≤ sSup S
    apply le_csSup hb
    exact ⟨y, mem_univ y, by ring⟩

/-- On the scalar pairing this conjugate is the Foundations real Fenchel conjugate. -/
theorem quadratic_witness_is_realFenchelConjugate (y : ℝ) :
    dualFenchelConjugate realBilinearPairing (fun x : ℝ => x ^ 2 / 2) y =
      Chemlib.Foundations.LegendreDuality.realFenchelConjugate
        (fun x : ℝ => x ^ 2 / 2) y := by
  unfold dualFenchelConjugate Chemlib.Foundations.LegendreDuality.realFenchelConjugate
    Chemlib.Foundations.LegendreDuality.fenchelConjugate
  congr 1
  ext z
  simp [realBilinearPairing_apply, Chemlib.Foundations.LegendreDuality.realPairing, mul_comm]

end Chemlib.QuantumChemistry.Continuum
