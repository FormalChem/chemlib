/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Flux continuity and conservation balances

## Physical Scope

The module formalizes control-volume balances, one-dimensional steady fluxes, and
left-nullspace conservation laws.  Internal exchange cancels after summing connected
compartments.  A spatially constant source gives an affine flux profile, while a
stoichiometric left-nullspace weight gives a conserved moiety along an ODE trajectory.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Foundations

open Matrix

namespace FluxContinuity

/-- Primitive data for a scalar control-volume balance. -/
structure ControlVolumeBalance where
  /-- Flux entering the control volume. -/
  inflow : ℝ
  /-- Flux leaving the control volume. -/
  outflow : ℝ
  /-- Net source generated inside the control volume. -/
  generation : ℝ
  /-- Rate of accumulation inside the control volume. -/
  accumulation : ℝ
  /-- Accumulation equals inflow minus outflow plus generation. -/
  balance : accumulation = inflow - outflow + generation

namespace ControlVolumeBalance

/-- At steady state the outlet equals inlet plus generation. -/
theorem steady_state_outflow (B : ControlVolumeBalance) (hsteady : B.accumulation = 0) :
    B.outflow = B.inflow + B.generation := by
  linarith [B.balance]

/-- A steady balance without generation has equal inlet and outlet. -/
theorem steady_state_no_generation (B : ControlVolumeBalance)
    (hsteady : B.accumulation = 0) (hgen : B.generation = 0) :
    B.outflow = B.inflow := by
  linarith [B.steady_state_outflow hsteady]

end ControlVolumeBalance

/-- Summing connected compartment balances cancels internal exchanges. -/
theorem conservation_sum {ι : Type*} [Fintype ι]
    (inflow outflow generation accumulation : ι → ℝ)
    (hbalance : ∀ i, accumulation i = inflow i - outflow i + generation i)
    (hinternal : ∑ i, inflow i = ∑ i, outflow i) :
    ∑ i, accumulation i = ∑ i, generation i := by
  calc
    ∑ i, accumulation i = ∑ i, (inflow i - outflow i + generation i) :=
      Finset.sum_congr rfl (fun i _ => hbalance i)
    _ = (∑ i, inflow i - ∑ i, outflow i) + ∑ i, generation i := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ i, generation i := by rw [hinternal, sub_self, zero_add]

/-- A differentiable flux with zero derivative is spatially constant. -/
theorem flux_const_of_deriv_zero (J : ℝ → ℝ)
    (hJ : ∀ x, HasDerivAt J 0 x) (x y : ℝ) : J x = J y := by
  exact is_const_of_deriv_eq_zero (fun z => (hJ z).differentiableAt)
    (fun z => (hJ z).deriv) x y

/-- A zero-derivative flux is constant on a closed interval. -/
theorem flux_const_on_Icc (J : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hJ : ∀ x ∈ Set.Icc a b, HasDerivAt J 0 x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : J x = J y := by
  rcases hab.eq_or_lt with rfl | hab
  · have hx' : x = a := le_antisymm hx.2 hx.1
    have hy' : y = a := le_antisymm hy.2 hy.1
    simp [hx', hy']
  · apply (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hJ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_) hx hy
    rw [fderivWithin_eq_fderiv ((uniqueDiffOn_Icc hab) z hz) (hJ z hz).differentiableAt]
    simpa using (hJ z hz).hasFDerivAt.fderiv

/-- A constant source gives an affine one-dimensional flux profile. -/
theorem flux_eq_initial_add_source_mul (J : ℝ → ℝ) (s : ℝ)
    (hJ : ∀ x, HasDerivAt J s x) (x : ℝ) : J x = J 0 + s * x := by
  have hconst : ∀ z, HasDerivAt (fun y => J y - s * y) 0 z := by
    intro z
    have hd := (hJ z).sub ((hasDerivAt_id z).mul_const s)
    have hd0 := hd.congr_deriv (show s - 1 * s = 0 by ring)
    have heq : (fun y => J y - s * y) = (J - fun y => id y * s) := by
      funext y
      dsimp
      ring
    rw [heq]
    exact hd0
  have heq := flux_const_of_deriv_zero (fun y => J y - s * y) hconst x 0
  linarith

/-- A weight is in the left nullspace of a stoichiometric matrix. -/
def IsLeftNullspace {σ ρ : Type*} [Fintype σ]
    (N : Matrix σ ρ ℝ) (w : σ → ℝ) : Prop :=
  ∀ r, ∑ s, w s * N s r = 0

/-- A left-nullspace weight annihilates every reaction-rate vector. -/
theorem left_nullspace_dot_zero {σ ρ : Type*} [Fintype σ] [Fintype ρ]
    {N : Matrix σ ρ ℝ} {w : σ → ℝ} (hw : IsLeftNullspace N w)
    (rVec : ρ → ℝ) : ∑ s, w s * (N *ᵥ rVec) s = 0 := by
  have htranspose : Nᵀ *ᵥ w = 0 := by
    funext r
    change ∑ s, N s r * w s = 0
    rw [show (∑ s, N s r * w s) = ∑ s, w s * N s r by
      apply Finset.sum_congr rfl
      intro s hs
      ring]
    exact hw r
  change dotProduct w (N *ᵥ rVec) = 0
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htranspose]
  simp

/-- The weighted species sum has zero derivative under a left-nullspace law. -/
theorem moiety_deriv_zero {σ ρ : Type*} [Fintype σ] [Fintype ρ]
    {N : Matrix σ ρ ℝ} {w : σ → ℝ} (hw : IsLeftNullspace N w)
    (c : ℝ → σ → ℝ) (v : ℝ → ρ → ℝ)
    (hc : ∀ t s, HasDerivAt (fun τ => c τ s) ((N *ᵥ v t) s) t) (t : ℝ) :
    HasDerivAt (fun τ => ∑ s, w s * c τ s) 0 t := by
  have hsum : HasDerivAt (fun τ => ∑ s, w s * c τ s)
      (∑ s, w s * (N *ᵥ v t) s) t := by
    apply HasDerivAt.fun_sum
    intro s hs
    simpa using (hc t s).const_mul (w s)
  convert hsum using 1
  exact (left_nullspace_dot_zero hw (v t)).symm

/-- A left-nullspace weight is conserved along a differentiable trajectory. -/
theorem moiety_conserved {σ ρ : Type*} [Fintype σ] [Fintype ρ]
    {N : Matrix σ ρ ℝ} {w : σ → ℝ} (hw : IsLeftNullspace N w)
    (c : ℝ → σ → ℝ) (v : ℝ → ρ → ℝ)
    (hc : ∀ t s, HasDerivAt (fun τ => c τ s) ((N *ᵥ v t) s) t)
    (t : ℝ) : ∑ s, w s * c t s = ∑ s, w s * c 0 s := by
  exact is_const_of_deriv_eq_zero
      (fun u => (moiety_deriv_zero hw c v hc u).differentiableAt)
      (fun u => (moiety_deriv_zero hw c v hc u).deriv) t 0

/-- The two-species reversible isomerization stoichiometric matrix. -/
def isomerizationN : Matrix (Fin 2) (Fin 1) ℝ := ![![-1], ![1]]

/-- The conserved total amount for the isomerization. -/
def isomerizationWeight : Fin 2 → ℝ := ![1, 1]

/-- The exponential relaxation trajectory for the isomerization. -/
def isomerizationTrajectory (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-t), 1 - Real.exp (-t)]

/-- The nonzero reaction rate for the isomerization. -/
def isomerizationRate (t : ℝ) : Fin 1 → ℝ := ![Real.exp (-t)]

theorem isomerization_left_nullspace :
    IsLeftNullspace isomerizationN isomerizationWeight := by
  intro r
  fin_cases r
  simp [IsLeftNullspace, isomerizationN, isomerizationWeight, Matrix.mulVec,
    Fin.sum_univ_two]

theorem isomerization_ode :
    ∀ t s, HasDerivAt (fun τ => isomerizationTrajectory τ s)
      ((isomerizationN *ᵥ isomerizationRate t) s) t := by
  intro t s
  fin_cases s
  · simpa [isomerizationTrajectory, isomerizationN, isomerizationRate,
      Matrix.mulVec, dotProduct, Function.comp_def] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  · have h := (hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    convert h using 1
    · funext x
      rfl
    · simp [isomerizationTrajectory, isomerizationN, isomerizationRate,
        Matrix.mulVec, dotProduct, Function.comp_def]

theorem isomerization_total_conserved (t : ℝ) :
    isomerizationTrajectory t 0 + isomerizationTrajectory t 1 = 1 := by
  simp [isomerizationTrajectory]

theorem isomerization_moiety_conserved (t : ℝ) :
    ∑ s, isomerizationWeight s * isomerizationTrajectory t s =
      ∑ s, isomerizationWeight s * isomerizationTrajectory 0 s := by
  exact moiety_conserved isomerization_left_nullspace isomerizationTrajectory
    isomerizationRate isomerization_ode t

end FluxContinuity

end Chemlib.Foundations
