/-
Copyright (c) 2027 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Dynamics.Continuum.C0Semigroup
public import Chemlib.Foundations.ReversibleGenerator
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Spectral-gap convergence

## Physical Scope

This module proves exponential estimates from a Hilbert-space dissipation inequality and
records a finite two-state reversible trajectory.
-/

@[expose] public section
noncomputable section

namespace Chemlib.Dynamics.Continuum

open Set
open Chemlib.Foundations.ReversibleGenerator
open Matrix
open scoped InnerProductSpace

private theorem norm_sq_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : ℝ → H} {t : ℝ}
    (hderiv : HasDerivAt u (v t) t) :
    HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * ⟪u t, v t⟫_ℝ) t := by
  have h := HasDerivAt.inner ℝ hderiv hderiv
  convert h using 1
  · funext s
    exact (real_inner_self_eq_norm_sq (u s)).symm
  · rw [real_inner_comm]
    ring

theorem exponential_norm_sq_decay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) (u v : ℝ → H)
    (hderiv : ∀ t ≥ 0, HasDerivAt u (v t) t)
    (hgap : ∀ t ≥ 0, lam * ‖u t‖ ^ 2 ≤ -⟪u t, v t⟫_ℝ) :
    ∀ t ≥ 0, ‖u t‖ ^ 2 ≤ Real.exp (-2 * lam * t) * ‖u 0‖ ^ 2 := by
  let energy : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * ‖u s‖ ^ 2
  have henergy : ∀ s ≥ 0, HasDerivAt energy
      (Real.exp (2 * lam * s) *
        (2 * lam * ‖u s‖ ^ 2 + 2 * ⟪u s, v s⟫_ℝ)) s := by
    intro s hs
    have hscale : HasDerivAt (fun z : ℝ => 2 * lam * z) (2 * lam) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * lam)
    have he0 := (Real.hasDerivAt_exp (2 * lam * s)).comp s hscale
    have he : HasDerivAt (fun z : ℝ => Real.exp (2 * lam * z))
        (Real.exp (2 * lam * s) * (2 * lam)) s := by
      simpa [Function.comp_def] using he0
    have hn := norm_sq_hasDerivAt (hderiv s hs)
    convert he.mul hn using 1
    ring
  have hnonpos : ∀ s ≥ 0, 2 * lam * ‖u s‖ ^ 2 + 2 * ⟪u s, v s⟫_ℝ ≤ 0 := by
    intro s hs
    nlinarith [hgap s hs]
  have hcont : ContinuousOn energy (Ici 0) := by
    intro s hs
    exact (henergy s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ energy (interior (Ici 0)) := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    exact (henergy s hs').differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ s ∈ interior (Ici 0), deriv energy s ≤ 0 := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    rw [(henergy s hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hnonpos s hs')
  have hanti : AntitoneOn energy (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hderiv_nonpos
  intro t ht
  have hle : Real.exp (2 * lam * t) * ‖u t‖ ^ 2 ≤ ‖u 0‖ ^ 2 := by
    have h := hanti (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
    simpa [energy] using h
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * lam * t)).le
  calc
    ‖u t‖ ^ 2 = Real.exp (-2 * lam * t) *
        (Real.exp (2 * lam * t) * ‖u t‖ ^ 2) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-2 * lam * t) * ‖u 0‖ ^ 2 := hmul

theorem exponential_norm_decay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lam : ℝ) (u v : ℝ → H)
    (hderiv : ∀ t ≥ 0, HasDerivAt u (v t) t)
    (hgap : ∀ t ≥ 0, lam * ‖u t‖ ^ 2 ≤ -⟪u t, v t⟫_ℝ) :
    ∀ t ≥ 0, ‖u t‖ ≤ Real.exp (-lam * t) * ‖u 0‖ := by
  intro t ht
  have hs := exponential_norm_sq_decay lam u v hderiv hgap t ht
  have hsq : ‖u t‖ ^ 2 ≤ (Real.exp (-lam * t) * ‖u 0‖) ^ 2 := by
    calc
      ‖u t‖ ^ 2 ≤ Real.exp (-2 * lam * t) * ‖u 0‖ ^ 2 := hs
      _ = (Real.exp (-lam * t) * ‖u 0‖) ^ 2 := by
        rw [mul_pow]
        congr 1
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _))).mp hsq

theorem semigroup_spectral_gap_decay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : C0ContractionSemigroup H)
    (f eq : H) (A : H → H) (lam : ℝ)
    (hderiv : ∀ t ≥ 0, HasDerivAt (fun s => S.T s f - eq)
      (A (S.T t f - eq)) t)
    (hgap : ∀ t ≥ 0, lam * ‖S.T t f - eq‖ ^ 2 ≤
      -⟪S.T t f - eq, A (S.T t f - eq)⟫_ℝ) :
    ∀ t ≥ 0, ‖S.T t f - eq‖ ≤ Real.exp (-lam * t) * ‖f - eq‖ := by
  have h := exponential_norm_decay lam (fun t => S.T t f - eq)
    (fun t => A (S.T t f - eq)) hderiv hgap
  intro t ht
  simpa [S.map_zero] using h t ht

private theorem weighted_norm_sq_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Generator ι) {u : ℝ → ι → ℝ} {t : ℝ} (_ht : 0 ≤ t)
    (hderiv : ∀ i, HasDerivAt (fun s => u s i) ((G.Q *ᵥ u t) i) t) :
    HasDerivAt (fun s => weightedInner G.π (u s) (u s))
      (2 * weightedInner G.π (G.Q *ᵥ u t) (u t)) t := by
  let hterm : ∀ i, HasDerivAt (fun s => G.π i * u s i * u s i)
      (2 * (G.π i * (G.Q *ᵥ u t) i * u t i)) t := by
    intro i
    have hi := hderiv i
    have hleft := hi.const_mul (G.π i)
    convert hleft.mul hi using 1
    ring
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset ι))
    (fun i hi => hterm i)
  convert hsum using 1
  · funext s
    simp [weightedInner]
  · simp only [weightedInner, Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem reversibleGenerator_poincare_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Generator ι) (lam : ℝ) (u : ℝ → ι → ℝ)
    (hderiv : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => u s i)
      ((G.Q *ᵥ u t) i) t)
    (hgap : ∀ t ≥ 0, lam * weightedInner G.π (u t) (u t) ≤
      -weightedInner G.π (u t) (G.Q *ᵥ u t)) :
    ∀ t ≥ 0, weightedInner G.π (u t) (u t) ≤
      Real.exp (-2 * lam * t) * weightedInner G.π (u 0) (u 0) := by
  let energy : ℝ → ℝ := fun s => Real.exp (2 * lam * s) *
    weightedInner G.π (u s) (u s)
  have henergy : ∀ s ≥ 0, HasDerivAt energy
      (Real.exp (2 * lam * s) *
        (2 * lam * weightedInner G.π (u s) (u s) +
          2 * weightedInner G.π (u s) (G.Q *ᵥ u s))) s := by
    intro s hs
    have hscale : HasDerivAt (fun z : ℝ => 2 * lam * z) (2 * lam) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * lam)
    have he0 := (Real.hasDerivAt_exp (2 * lam * s)).comp s hscale
    have he : HasDerivAt (fun z : ℝ => Real.exp (2 * lam * z))
        (Real.exp (2 * lam * s) * (2 * lam)) s := by
      simpa [Function.comp_def] using he0
    have hn0 := weighted_norm_sq_hasDerivAt G hs (fun i => hderiv s hs i)
    have hn : HasDerivAt (fun z => weightedInner G.π (u z) (u z))
        (2 * weightedInner G.π (u s) (G.Q *ᵥ u s)) s := by
      simpa [weighted_self_adjoint G (u s) (u s)] using hn0
    convert he.mul hn using 1
    ring
  have hnonpos : ∀ s ≥ 0, 2 * lam * weightedInner G.π (u s) (u s) +
      2 * weightedInner G.π (u s) (G.Q *ᵥ u s) ≤ 0 := by
    intro s hs
    nlinarith [hgap s hs]
  have hcont : ContinuousOn energy (Ici 0) := by
    intro s hs
    exact (henergy s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ energy (interior (Ici 0)) := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    exact (henergy s hs').differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ s ∈ interior (Ici 0), deriv energy s ≤ 0 := by
    intro s hs
    have hs' : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    rw [(henergy s hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hnonpos s hs')
  have hanti : AntitoneOn energy (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hderiv_nonpos
  intro t ht
  have hle : Real.exp (2 * lam * t) * weightedInner G.π (u t) (u t) ≤
      weightedInner G.π (u 0) (u 0) := by
    have h := hanti (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
    simpa [energy] using h
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * lam * t)).le
  calc
    weightedInner G.π (u t) (u t) = Real.exp (-2 * lam * t) *
        (Real.exp (2 * lam * t) * weightedInner G.π (u t) (u t)) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-2 * lam * t) * weightedInner G.π (u 0) (u 0) := hmul

theorem twoStateGenerator_decay_witness :
    let u : ℝ → Fin 2 → ℝ := fun t => ![Real.exp (-2 * t), -Real.exp (-2 * t)]
    u 0 ≠ 0 ∧
      (∀ t i, HasDerivAt (fun s => u s i) ((twoStateGenerator.Q *ᵥ u t) i) t) ∧
      (∀ t ≥ 0, 2 * weightedInner twoStateGenerator.π (u t) (u t) ≤
        -weightedInner twoStateGenerator.π (u t) (twoStateGenerator.Q *ᵥ u t)) ∧
      (∀ t ≥ 0, weightedInner twoStateGenerator.π (u t) (u t) ≤
        Real.exp (-4 * t) * weightedInner twoStateGenerator.π (u 0) (u 0)) := by
  dsimp
  let u : ℝ → Fin 2 → ℝ := fun t => ![Real.exp (-2 * t), -Real.exp (-2 * t)]
  have hcoord (t : ℝ) (i : Fin 2) :
      HasDerivAt (fun s => u s i) ((twoStateGenerator.Q *ᵥ u t) i) t := by
    have harg : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    have he : HasDerivAt (fun s : ℝ => Real.exp (-2 * s))
        (-2 * Real.exp (-2 * t)) t := by
      convert (Real.hasDerivAt_exp (-2 * t)).comp t harg using 1
      · funext z
        simp
      · simp
        ring
    fin_cases i
    · convert he using 1
      · funext s
        simp [u]
      · simp [u, twoStateGenerator, Matrix.mulVec, dotProduct]
        ring
    · have hn := he.neg
      convert hn using 1
      · funext s
        simp [u]
      · simp [u, twoStateGenerator, Matrix.mulVec, dotProduct]
        ring
  have hnonzero : u 0 ≠ 0 := by
    intro h
    have hentry := congrFun h 0
    simp [u] at hentry
  have hgap : ∀ t ≥ 0, 2 * weightedInner twoStateGenerator.π (u t) (u t) ≤
      -weightedInner twoStateGenerator.π (u t) (twoStateGenerator.Q *ᵥ u t) := by
    intro t _ht
    have hcenter : weightedInner twoStateGenerator.π (u t) (fun _ => 1) = 0 := by
      simp [u, weightedInner, twoStateGenerator]
    have h := twoStateGenerator_gap (u t) hcenter
    rw [weightedNormSq] at h
    rw [weighted_self_adjoint twoStateGenerator (u t) (u t)]
    nlinarith
  have hcoord_all : ∀ t ≥ 0, ∀ i,
      HasDerivAt (fun s => u s i) ((twoStateGenerator.Q *ᵥ u t) i) t := by
    intro t _ht i
    exact hcoord t i
  have hdec := reversibleGenerator_poincare_decay twoStateGenerator 2 u
    hcoord_all hgap
  have hfinal : ∀ t ≥ 0, weightedInner twoStateGenerator.π (u t) (u t) ≤
      Real.exp (-4 * t) * weightedInner twoStateGenerator.π (u 0) (u 0) := by
    intro t ht
    have h := hdec t ht
    rw [show -2 * 2 * t = -4 * t by ring] at h
    simpa [u] using h
  exact ⟨hnonzero, hcoord, hgap, hfinal⟩

end Chemlib.Dynamics.Continuum
