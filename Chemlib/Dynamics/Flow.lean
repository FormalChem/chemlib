/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Dynamics.FlowClass

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Kinetics.MassAction
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# Forward solutions, continuation and stability of flows

## ModelAssumptions

- **Premise structure**: `BoundedSpeedDescent` (10 local fields — `compactSet`, `compact`,
  `confined`, `speedBound`, `speed`, `continuousDissipation`, `nonneg`, `lowerBound`,
  `boundedBelow`, `descent`; no parent).
- **Physical idealizations**: A confined path dissipates a bounded-below energy with bounded
  speed.
- **Validity regime**: The estimates hold for all nonnegative times with continuous nonnegative
  dissipation on a compact set.
- **Failure modes**: Without a lower bound, constant positive dissipation can accompany energy
  decreasing linearly forever.
- **Regime-independent results**: The half-line solution characterization uses only derivatives on
  the time domain.
-/
@[expose] public section
namespace Chemlib.Dynamics

open Chemlib.Kinetics
open Set Filter
open scoped BigOperators Topology NNReal
noncomputable section

variable {ι : Type*} [Fintype ι]
variable (vf : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (x : ℝ → ι → ℝ)

/-- Initial condition and within-domain ODE on the nonnegative half-line. -/
def IsForwardSolutionIci : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (vf (x t)) (Ici 0) t

/-- Functions represent forward trajectories up to agreement on the half-line. -/
def IsGlobalForwardSolution : Prop :=
  IsForwardSolutionIci vf x₀ x ∧ ∀ t > 0, HasDerivAt x (vf (x t)) t

-- The trajectory in the initial condition is arbitrary, so this rule is opt-in.
set_option warning.simp.varHead false in
omit [Fintype ι] in
@[chemlib_simp] theorem IsForwardSolutionIci.apply_zero
    {vf : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {x : ℝ → ι → ℝ}
    (h : IsForwardSolutionIci vf x₀ x) : x 0 = x₀ :=
  h.1

set_option warning.simp.varHead false in
omit [Fintype ι] in
@[chemlib_simp] theorem IsGlobalForwardSolution.apply_zero
    {vf : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {x : ℝ → ι → ℝ}
    (h : IsGlobalForwardSolution vf x₀ x) : x 0 = x₀ :=
  h.1.1

omit [Fintype ι] in
theorem isGlobalForwardSolution_iff_ici [Finite ι] :
    IsGlobalForwardSolution vf x₀ x ↔ IsForwardSolutionIci vf x₀ x := by
  let := Fintype.ofFinite ι
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro t ht
  exact (h.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Initial condition and within-domain ODE on the segment from zero to `T`. -/
def IsForwardSolutionSegment (T : ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (vf (x t)) (Icc 0 T) t

variable (D : Set (ι → ℝ)) (xStar : ι → ℝ)

/-- Includes existence, and extension of every finite trajectory from the initial state. -/
def HasForwardContinuation (vf : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) : Prop :=
  (∃ x, IsGlobalForwardSolution vf z x) ∧
  ∀ T > 0, ∀ x, IsForwardSolutionSegment vf z x T →
    ∃ y, IsGlobalForwardSolution vf z y ∧ EqOn y x (Icc 0 T)

/-- Local stability in `M` together with nearby continuation and attraction. -/
def LocallyAsymptoticallyStableWithin (M : Set (ι → ℝ)) (vf : (ι → ℝ) → (ι → ℝ))
    (xStar : ι → ℝ) : Prop :=
  xStar ∈ M ∧ vf xStar = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ z ∈ M, dist z xStar < δ →
    ∀ T > 0, ∀ x, IsForwardSolutionSegment vf z x T →
      ∀ t ∈ Icc 0 T, x t ∈ M ∧ dist (x t) xStar < ε) ∧
  ∃ δ > 0, ∀ z ∈ M, dist z xStar < δ →
    HasForwardContinuation vf z ∧ ∀ x, IsGlobalForwardSolution vf z x →
      Tendsto x atTop (𝓝 xStar)

/-- Equilibrium in `D` attracting every forward solution from `D`, with continuation. -/
def GloballyConvergesTo (D : Set (ι → ℝ)) (vf : (ι → ℝ) → (ι → ℝ)) (xStar : ι → ℝ) : Prop :=
  xStar ∈ D ∧ vf xStar = 0 ∧ ∀ z ∈ D, HasForwardContinuation vf z ∧
    ∀ x, IsGlobalForwardSolution vf z x → Tendsto x atTop (𝓝 xStar)

/-- Global convergence with forward uniqueness on the nonnegative half-line. -/
def UniquelyGloballyConvergesTo (D : Set (ι → ℝ)) (vf : (ι → ℝ) → (ι → ℝ))
    (xStar : ι → ℝ) : Prop :=
  GloballyConvergesTo D vf xStar ∧ ∀ z ∈ D, ∀ x y,
    IsGlobalForwardSolution vf z x → IsGlobalForwardSolution vf z y → EqOn x y (Ici 0)

/-- Horn–Jackson relative entropy functional with reference state `xStar`. -/
def hornJacksonEnergy (xStar x : ι → ℝ) : ℝ :=
  ∑ i, (x i * (Real.log (x i / xStar i) - 1) + xStar i)

@[chemlib_simp] theorem hornJacksonEnergy_self {xStar : ι → ℝ} (hs : IsPos xStar) :
    hornJacksonEnergy xStar xStar = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [(hs i).ne']

theorem hornJacksonEnergy_nonneg {xStar x : ι → ℝ} (hs : IsPos xStar) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ hornJacksonEnergy xStar x := by
  apply Finset.sum_nonneg
  intro i _
  rcases (hx i).eq_or_lt with hi | hi
  · simp [← hi, (hs i).le]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hs i) hi)) hi.le
    rw [Real.log_div (hs i).ne' hi.ne'] at h
    rw [Real.log_div hi.ne' (hs i).ne']
    have hid : x i * (xStar i / x i) = xStar i := by field_simp
    linarith only [h, hid]

/-- Hypotheses for the bounded-speed descent argument along a single trajectory. -/
structure BoundedSpeedDescent (x : ℝ → ι → ℝ) (energy dissipation : (ι → ℝ) → ℝ) where
  /-- Compact region containing the forward trajectory. -/
  compactSet : Set (ι → ℝ)
  compact : IsCompact compactSet
  confined : ∀ t ≥ 0, x t ∈ compactSet
  /-- Lipschitz bound on the forward trajectory. -/
  speedBound : ℝ≥0
  speed : LipschitzOnWith speedBound x (Ici 0)
  continuousDissipation : ContinuousOn dissipation compactSet
  nonneg : ∀ z ∈ compactSet, 0 ≤ dissipation z
  /-- Uniform lower bound on energy along the trajectory. -/
  lowerBound : ℝ
  boundedBelow : ∀ t ≥ 0, lowerBound ≤ energy (x t)
  descent : ∀ t ≥ 0, HasDerivWithinAt (energy ∘ x) (-dissipation (x t)) (Ici 0) t

/-- First-order depletion from unit concentration, with energy lost at the reaction rate. -/
def exponentialDescent :
    BoundedSpeedDescent (fun t (_ : Unit) => Real.exp (-t)) (fun z => z ()) (fun z => z ()) := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have bound (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  refine { compactSet := Icc 0 1
           compact := isCompact_Icc
           confined := fun t ht => ⟨fun _ => (Real.exp_pos _).le, fun _ => bound t ht⟩
           speedBound := 1
           speed := ?_
           continuousDissipation := (continuous_apply ()).continuousOn
           nonneg := fun _ hz => hz.1 ()
           lowerBound := 0
           boundedBelow := fun _ _ => (Real.exp_pos _).le
           descent := fun t _ => (hd t).hasDerivWithinAt }
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t (_ : Unit) => -Real.exp (-t))
  · exact fun t _ => (hasDerivAt_pi.mpr fun _ => hd t).hasDerivWithinAt
  · intro t ht
    apply pi_nnNorm_le_iff.mpr
    intro _
    change ‖-Real.exp (-t)‖ ≤ (1 : ℝ)
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using bound t ht

section

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- GAC at a positive initial state, with existence and uniqueness made explicit.
Trajectory uniqueness is only on nonnegative times, as required by the forward solution predicate;
arbitrary values at negative times never enter the assertion. -/
def ComplexBalancedGACAt (N : ReactionNetwork S C R) (k : Rates R)
    (x₀ : S → ℝ) : Prop :=
  ∃ xStar : S → ℝ,
    (N.PosCompatClass x₀ xStar ∧ N.IsComplexBalanced k xStar) ∧
    (∀ y, N.PosCompatClass x₀ y ∧ N.IsComplexBalanced k y → y = xStar) ∧
    (∃ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x) ∧
    (∀ x, IsGlobalForwardSolution (N.massActionVF k) x₀ x →
      (∀ t ≥ 0, IsPos (x t)) ∧ Filter.Tendsto x Filter.atTop (𝓝 xStar)) ∧
    (∀ x y, IsGlobalForwardSolution (N.massActionVF k) x₀ x →
      IsGlobalForwardSolution (N.massActionVF k) x₀ y →
      Set.EqOn x y (Set.Ici 0))

end

end
end Chemlib.Dynamics

namespace Chemlib.Dynamics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

variable {ι : Type*}

/-- Frozen velocity increment of species i over a time step. -/
noncomputable def speciesStep (vf : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι)
    (dt : Quantity (base .time)) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq) ((⟨vf x i⟩ : Quantity ReactionRate) * dt)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem speciesStep_value (vf : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι)
    (dt : Quantity (base .time)) :
    (speciesStep vf x i dt).value =
      vf x i * dt.value := by
  rfl

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_speciesStep (u : UnitScale)
    (vf : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι)
    (dt : Quantity (base .time)) :
    toUnits u (speciesStep vf x i dt) =
      toUnits u (⟨vf x i⟩ : Quantity ReactionRate) * toUnits u dt := by
  unfold speciesStep
  chemlib_units

end Chemlib.Dynamics

namespace Chemlib.Dynamics

open DynamicalFlowSystem

/-- The derivative law on a forward semiflow supplies a half-line solution. -/
theorem orbit_solution {M S : Type*} [DynamicalFlowSystem M (S → ℝ)]
    (m : M) (f : (S → ℝ) → S → ℝ) {x : S → ℝ} (hx : x ∈ invariantSet m)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s => flow m s x)
      (f (flow m t x)) (Set.Ici 0) t) :
    IsForwardSolutionIci f x (fun s => flow m s x) :=
  ⟨flow_zero m x hx, hd⟩

end Chemlib.Dynamics
