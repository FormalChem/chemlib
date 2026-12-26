/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Dynamics.LotkaVolterra
public import Chemlib.Dynamics.BendixsonDulac

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Dynamics.LinearSystems
public import Chemlib.Kinetics.ReactionNetworkClass
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance
/-!
# Lyapunov functions and the LaSalle invariance principle

## ModelAssumptions

- **Flow** A continuous real-time flow solves the autonomous equation at every time.
- **Observable** The real-valued observable is differentiable.
- **LaSalle's principle** Only the chosen forward orbit must stay in a compact set
  and have nonpositive orbital derivative.
- **Asymptotic stability** The observable is positive definite with compact sublevels.
  Its orbital derivative is strictly negative away from the equilibrium.
- **Linear systems** Two positive definite real matrices satisfying the Lyapunov
  equation are supplied.

Reference: J. P. LaSalle, *Some extensions of Liapunov's second method*,
IRE Transactions on Circuit Theory 7 (1960), 520–527.
-/
@[expose] public section
namespace Chemlib.Dynamics.LaSalle

open Set Filter Topology
open scoped Matrix
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complete autonomous flow, with time derivative given by the vector field. -/
structure ModelAssumptions (f : E → E) where
  /-- A continuous flow defined for all real times. -/
  flow : Flow ℝ E
  /-- Each trajectory has the prescribed velocity at every time. -/
  solves : ∀ z t, HasDerivAt (fun s => flow s z) (f (flow t z)) t

/-- Energy vanishes at the reference state and is strictly positive elsewhere. -/
def PositiveDefinite (V : E → ℝ) (p : E) : Prop :=
  V p = 0 ∧ ∀ x, x ≠ p → 0 < V x

/-- The Fréchet differential applied to the instantaneous velocity. -/
def orbitalDerivative (f : E → E) (V : E → ℝ) (x : E) : ℝ := fderiv ℝ V x (f x)

/-- States where the observable is at most `c`. -/
def sublevel (V : E → ℝ) (c : ℝ) : Set E := {x | V x ≤ c}

/-- Cluster states at arbitrarily late forward times. -/
abbrev omega (φ : Flow ℝ E) (z : E) : Set E := omegaLimit atTop φ {z}

/-- States whose entire real-time orbit lies in the specified set. -/
def invariantCore (φ : Flow ℝ E) (S : Set E) : Set E := {y | ∀ t, φ t y ∈ S}

omit [NormedSpace ℝ E] in
/-- The invariant core is the greatest invariant subset of `S`. -/
theorem invariantCore_greatest (φ : Flow ℝ E) (S : Set E) :
    IsGreatest {U : Set E | U ⊆ S ∧ IsInvariant φ U} (invariantCore φ S) := by
  refine ⟨⟨fun y hy => ?_, fun t y hy s => ?_⟩, fun U hU y hy t => hU.1 (hU.2 t hy)⟩
  · simpa using hy 0
  · simpa only [← φ.map_add] using hy (s + t)

variable {f : E → E} {V : E → ℝ} (m : ModelAssumptions f)

/-- A nonpositive orbital derivative makes energy nonincreasing along the solution. -/
theorem energy_antitone {x : ℝ → E}
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hV : Differentiable ℝ V) (hd : ∀ t ≥ 0, orbitalDerivative f V (x t) ≤ 0) :
    AntitoneOn (V ∘ x) (Ici 0) := by
  have h t ht := (hV (x t)).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hd t (interior_subset ht))

/-- A nonpositive orbital derivative keeps each sublevel forward invariant. -/
theorem sublevel_forwardInvariant (hV : Differentiable ℝ V)
    (hd : ∀ y, orbitalDerivative f V y ≤ 0) (c : ℝ) :
    IsForwardInvariant m.flow (sublevel V c) := by
  intro t ht z hz
  have h := energy_antitone (fun s _ => (m.solves z s).hasDerivWithinAt) hV
    (fun s _ => hd (m.flow s z)) (show (0 : ℝ) ∈ Ici 0 from by simp) ht ht
  exact (show V (m.flow t z) ≤ V z by simpa using h).trans hz

omit [NormedSpace ℝ E] in
private theorem eventual_orbit_mem {φ : Flow ℝ E} {K U : Set E} {z : E}
    (hK : IsCompact K) (hx : ∀ t ≥ 0, φ t z ∈ K)
    (hU : IsOpen U) (hω : omega φ z ⊆ U) : ∀ᶠ t in atTop, φ t z ∈ U := by
  have habs : ∀ᶠ t in atTop, MapsTo (φ t) {z} K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa using hx t ht
  simpa using eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop φ {z} hK habs hU hω

omit [NormedSpace ℝ E] in
private theorem distance_tendsTo_zero {φ : Flow ℝ E} {K S : Set E} {z : E}
    (hK : IsCompact K) (hx : ∀ t ≥ 0, φ t z ∈ K) (hω : omega φ z ⊆ S) :
    Tendsto (fun t => Metric.infDist (φ t z) S) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventual_orbit_mem hK hx (isOpen_lt ((Metric.continuous_infDist_pt S).dist continuous_const)
    continuous_const)
  intro y hy
  change dist (Metric.infDist y S) (0 : ℝ) < ε
  rw [Metric.infDist_zero_of_mem (hω hy), dist_self]
  exact hε

omit [NormedSpace ℝ E] in
/-- Compact confinement and continuous real time give a connected omega-limit set. -/
theorem omega_connected {φ : Flow ℝ E} {K : Set E} {z : E} (hK : IsCompact K)
    (hx : ∀ t ≥ 0, φ t z ∈ K) : IsConnected (omega φ z) := by
  have htail (T : ℝ) : omega φ z ⊆ closure ((fun t => φ t z) '' Ici T) := by
    simpa using omegaLimit_subset_closure_image2 atTop φ {z} (Ici_mem_atTop T)
  have habs : closure (image2 (⇑φ) (Ici 0) {z}) ⊆ K :=
    closure_minimal (image2_subset_iff.mpr (by rintro t ht y (rfl : y = z); exact hx t ht))
      hK.isClosed
  refine ⟨nonempty_omegaLimit_of_isCompact_absorbing _ _ _ hK
    ⟨_, Ici_mem_atTop 0, habs⟩ (singleton_nonempty _), ?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_omegaLimit ..)).mpr
  intro u v hu hv hcover huv
  obtain ⟨U, D, hU, hD, huU, hvD, hUD⟩ := normal_separation hu hv huv
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventual_orbit_mem hK hx (hU.union hD)
    (hcover.trans (union_subset_union huU hvD)))
  let tail := (fun t => φ t z) '' Ici T
  have hc : IsPreconnected tail :=
    isPreconnected_Ici.image _ (continuous_id.flow φ continuous_const).continuousOn
  have hsub : tail ⊆ U ∪ D := by rintro _ ⟨t, ht, rfl⟩; exact hT t ht
  by_cases hmeet : (tail ∩ U).Nonempty
  · have havoid : tail ⊆ Dᶜ :=
      (hc.subset_left_of_subset_union hU hD hUD hsub hmeet).trans hUD.subset_compl_right
    have hw := (htail T).trans (closure_minimal havoid hD.isClosed_compl)
    exact Or.inl fun y hy => (hcover hy).resolve_right fun h => hw hy (hvD h)
  · have havoid : tail ⊆ Uᶜ := fun y hy h => hmeet ⟨y, hy, h⟩
    have hw := (htail T).trans (closure_minimal havoid hU.isClosed_compl)
    exact Or.inr fun y hy => (hcover hy).resolve_left fun h => hw hy (huU h)

/-- The limiting energy is the same at every cluster state, even when the
derivative is controlled only along the chosen positive orbit. -/
theorem omega_energy_constant {K : Set E} {z : E} (hK : IsCompact K)
    (hx : ∀ t ≥ 0, m.flow t z ∈ K) (hV : Differentiable ℝ V)
    (hd : ∀ t ≥ 0, orbitalDerivative f V (m.flow t z) ≤ 0) :
    ∃ L, Tendsto (fun t => V (m.flow t z)) atTop (𝓝 L) ∧ ∀ y ∈ omega m.flow z, V y = L := by
  let g := fun t : ℝ => V (m.flow (max t 0) z)
  have ha := energy_antitone (fun t _ => (m.solves z t).hasDerivWithinAt) hV hd
  have hg : Antitone g := fun s t h =>
    ha (mem_Ici.mpr (le_max_right s 0)) (mem_Ici.mpr (le_max_right t 0)) (max_le_max_right 0 h)
  obtain ⟨a, _, hmin⟩ := hK.exists_isMinOn ⟨_, hx 0 le_rfl⟩ hV.continuous.continuousOn
  have hb : BddBelow (range g) := ⟨V a, by rintro _ ⟨t, rfl⟩; exact hmin (hx _ (le_max_right t 0))⟩
  have hlim : Tendsto (fun t => V (m.flow t z)) atTop (𝓝 (⨅ t, g t)) :=
    (tendsto_atTop_ciInf hg hb).congr' (show g =ᶠ[atTop] _ from
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [g, max_eq_left ht])
  refine ⟨_, hlim, fun y hy => ?_⟩
  have hcl := (mem_omegaLimit_singleton_iff_mapClusterPt atTop m.flow z y).mp hy
  obtain ⟨u, huy, hu⟩ := hcl.exists_seq_tendsto
  exact tendsto_nhds_unique ((hV.continuous.tendsto y).comp huy) (hlim.comp hu)

/-- LaSalle's principle for a compactly confined orbit. The distance is the
metric infimum distance to the greatest two-sided invariant subset. -/
theorem laSalle_invariance {K : Set E} {z : E} (hK : IsCompact K)
    (hx : ∀ t ≥ 0, m.flow t z ∈ K) (hV : Differentiable ℝ V)
    (hd : ∀ t ≥ 0, orbitalDerivative f V (m.flow t z) ≤ 0) :
    let W := omega m.flow z
    let M := invariantCore m.flow {y ∈ K | orbitalDerivative f V y = 0}
    IsConnected W ∧ IsCompact W ∧ IsInvariant m.flow W ∧ W ⊆ M ∧
      Tendsto (fun t => Metric.infDist (m.flow t z) M) atTop (𝓝 0) := by
  dsimp only
  have htail : closure (image2 (⇑m.flow) (Ici 0) {z}) ⊆ K :=
    closure_minimal (image2_subset_iff.mpr (by rintro t ht y (rfl : y = z); exact hx t ht))
      hK.isClosed
  have hWK := (omegaLimit_subset_closure_image2 atTop m.flow {z} (Ici_mem_atTop 0)).trans htail
  have hi := Flow.isInvariant_omegaLimit atTop m.flow {z}
    (fun t => tendsto_atTop.2 fun b => (eventually_ge_atTop (b - t)).mono fun s hs => by linarith)
  obtain ⟨L, _, hL⟩ := omega_energy_constant m hK hx hV hd
  have hzero (y : E) (hy : y ∈ omega m.flow z) : orbitalDerivative f V y = 0 := by
    have he : (fun t => V (m.flow t y)) = fun _ => L := funext (fun t => hL _ (hi t hy))
    have h := (hV _).hasFDerivAt.comp_hasDerivAt 0 (m.solves y 0)
    change HasDerivAt (fun t => V (m.flow t y)) (orbitalDerivative f V (m.flow 0 y)) 0 at h
    rw [he, Flow.map_zero_apply] at h
    exact h.unique (hasDerivAt_const 0 L)
  have hcore : omega m.flow z ⊆ invariantCore m.flow {y ∈ K | orbitalDerivative f V y = 0} :=
    fun y hy t => ⟨hWK (hi t hy), hzero _ (hi t hy)⟩
  exact ⟨omega_connected hK hx, hK.of_isClosed_subset (isClosed_omegaLimit ..) hWK,
    hi, hcore, distance_tendsTo_zero hK hx hcore⟩

/-- In a proper state space (in particular in finite dimension), boundedness
of the forward orbit suffices for attraction to the full zero-derivative core. -/
theorem bounded_orbit_approaches_invariantCore [ProperSpace E] {z : E}
    (hb : Bornology.IsBounded ((fun t => m.flow t z) '' Ici 0)) (hV : Differentiable ℝ V)
    (hd : ∀ t ≥ 0, orbitalDerivative f V (m.flow t z) ≤ 0) :
    Tendsto (fun t => Metric.infDist (m.flow t z)
      (invariantCore m.flow {y | orbitalDerivative f V y = 0})) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hx (t : ℝ) (ht : 0 ≤ t) := hR (mem_image_of_mem (fun s => m.flow s z) ht)
  obtain ⟨_, _, _, hcore, _⟩ := laSalle_invariance m (isCompact_closedBall 0 R) hx hV hd
  exact distance_tendsTo_zero (isCompact_closedBall 0 R) hx fun y hy t => (hcore hy t).2

/-- Stability in the metric of the state space, uniform over all forward times. -/
def StableAt (φ : Flow ℝ E) (p : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z, dist z p < δ → ∀ t ≥ 0, dist (φ t z) p < ε

private theorem derivative_nonpos {p : E} (hp : PositiveDefinite V p)
    (hd : ∀ y, y ≠ p → orbitalDerivative f V y < 0) (y : E) : orbitalDerivative f V y ≤ 0 := by
  by_cases h : y = p
  · subst y
    have hmin : IsLocalMin V p := Eventually.of_forall fun y => by
      by_cases he : y = p
      · simp [he]
      · exact hp.1 ▸ (hp.2 y he).le
    simp [orbitalDerivative, hmin.fderiv_eq_zero]
  · exact (hd y h).le

omit [NormedSpace ℝ E] in
private theorem small_sublevel {p : E} (hp : PositiveDefinite V p) (hc : Continuous V)
    (hk : IsCompact (sublevel V 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∀ y, V y < a → dist y p < ε := by
  let S := sublevel V 1 \ Metric.ball p ε
  by_cases hs : S.Nonempty
  · obtain ⟨q, hq, hmin⟩ := (hk.diff Metric.isOpen_ball).exists_isMinOn hs hc.continuousOn
    have hqp : q ≠ p := fun he => hq.2 (he ▸ Metric.mem_ball_self hε)
    refine ⟨min 1 (V q), lt_min zero_lt_one (hp.2 q hqp), fun y hy => ?_⟩
    by_contra h
    exact (hy.trans_le (min_le_right ..)).not_ge
      (hmin (show y ∈ S from ⟨(hy.trans_le (min_le_left ..)).le, h⟩))
  · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    by_contra h
    exact hs ⟨y, hy.le, h⟩

/-- A strict Lyapunov function gives a stable equilibrium attracting every
initial state. Its singleton is exactly the invariant core of zero dissipation. -/
theorem lyapunov_asymptotic_stability {p : E} (hp : PositiveDefinite V p)
    (hV : Differentiable ℝ V) (hk : ∀ c, IsCompact (sublevel V c))
    (hd : ∀ y, y ≠ p → orbitalDerivative f V y < 0) :
    f p = 0 ∧ invariantCore m.flow {y | orbitalDerivative f V y = 0} = {p} ∧
    StableAt m.flow p ∧ ∀ z, Tendsto (fun t => m.flow t z) atTop (𝓝 p) := by
  have hn := derivative_nonpos hp hd
  have hdec (z : E) (t : ℝ) (ht : 0 ≤ t) : V (m.flow t z) ≤ V z :=
    sublevel_forwardInvariant m hV hn (V z) ht (show z ∈ sublevel V (V z) from le_refl (V z))
  have hpos (t : ℝ) (ht : 0 ≤ t) : m.flow t p = p := by
    by_contra he
    exact (hp.2 _ he).not_ge (hp.1 ▸ hdec p t ht)
  have hfix (t : ℝ) : m.flow t p = p := by
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · calc
        m.flow t p = m.flow t (m.flow (-t) p) := by rw [hpos (-t) (neg_nonneg.mpr ht)]
        _ = p := by rw [← m.flow.map_add]; simp
  have hf : f p = 0 := by
    have he : (fun t => m.flow t p) = fun _ => p := funext hfix
    have h := m.solves p 0
    rw [he, Flow.map_zero_apply] at h
    exact h.unique (hasDerivAt_const 0 p)
  have hz {y : E} (hy : orbitalDerivative f V y = 0) : y = p := by
    by_contra he
    exact (hd y he).ne hy
  refine ⟨hf, Subset.antisymm (fun y hy => hz (by simpa using hy 0)) ?_, ?_, ?_⟩
  · rintro y (rfl : y = p) t
    simp [hfix, orbitalDerivative, hf]
  · intro ε hε
    obtain ⟨a, ha, hsmall⟩ := small_sublevel hp hV.continuous (hk 1) hε
    have hev : ∀ᶠ z in 𝓝 p, V z < a := hV.continuous.continuousAt.eventually_lt_const (hp.1 ▸ ha)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨δ, hδ, fun z h t ht => hsmall _ ((hdec z t ht).trans_lt (hball h))⟩
  · intro z
    have hx := hdec z
    obtain ⟨_, _, _, hcore, _⟩ := laSalle_invariance m (hk (V z)) hx hV (fun t _ => hn _)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply eventual_orbit_mem (hk (V z)) hx Metric.isOpen_ball
    intro y hy
    have h := (hcore hy 0).2
    simpa [hz (by simpa using h : orbitalDerivative f V y = 0)] using
      (Metric.mem_ball_self hε (x := p))

section ForwardSolutions

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → (ι → ℝ)} (model : ModelAssumptions F)

/-- A full orbit supplies a forward solution with the library's one-sided initial derivative. -/
theorem orbit_globalForward (z : ι → ℝ) :
    Chemlib.Dynamics.IsGlobalForwardSolution F z (fun t => model.flow t z) :=
  ⟨⟨model.flow.map_zero_apply z, fun t _ => (model.solves z t).hasDerivWithinAt⟩,
    fun t _ => model.solves z t⟩

private theorem segment_eq_flow (hF : LocallyLipschitz F) {z : ι → ℝ} {T : ℝ}
    {x : ℝ → ι → ℝ} (hx : Chemlib.Dynamics.IsForwardSolutionSegment F z x T) :
    EqOn x (fun t => model.flow t z) (Icc 0 T) := by
  let y := fun t => model.flow t z
  have cx : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) :=
    fun t _ => (model.solves z t).continuousAt.continuousWithinAt
  let S := x '' Icc 0 T ∪ y '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn cx).union
    (isCompact_Icc.image_of_continuousOn cy)
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hK) cx ?_ ?_ cy ?_ ?_ ?_
  · intro t ht
    exact (hx.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact fun t ht => Or.inl (mem_image_of_mem x (Ico_subset_Icc_self ht))
  · exact fun t _ => (model.solves z t).hasDerivWithinAt
  · exact fun t ht => Or.inr (mem_image_of_mem y (Ico_subset_Icc_self ht))
  · simpa [y] using hx.1

include model in
/-- With local uniqueness, stability, continuation and attraction hold for
every solution in the repository's finite-segment and half-line formulations. -/
theorem sublevel_asymptoticallyStable {V : (ι → ℝ) → ℝ} {p : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hF : LocallyLipschitz F) (hp : PositiveDefinite V p) (hV : Differentiable ℝ V)
    (hk : ∀ a, IsCompact (sublevel V a)) (hd : ∀ y, y ≠ p → orbitalDerivative F V y < 0) :
    Chemlib.Dynamics.LocallyAsymptoticallyStableWithin (sublevel V c) F p ∧
    Chemlib.Dynamics.GloballyConvergesTo (sublevel V c) F p := by
  obtain ⟨heq, _, hs, hlim⟩ := lyapunov_asymptotic_stability model hp hV hk hd
  have hpc : p ∈ sublevel V c := show V p ≤ c by simpa only [hp.1] using hc
  have hinv := sublevel_forwardInvariant model hV (derivative_nonpos hp hd) c
  have hcont (z : ι → ℝ) : Chemlib.Dynamics.HasForwardContinuation F z :=
    ⟨⟨_, orbit_globalForward model z⟩, fun _ _ _ hx =>
      ⟨_, orbit_globalForward model z, (segment_eq_flow model hF hx).symm⟩⟩
  have hall (z : ι → ℝ) (x : ℝ → ι → ℝ) (hx : Chemlib.Dynamics.IsGlobalForwardSolution F z x) :
      Tendsto x atTop (𝓝 p) := by
    apply (hlim z).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (segment_eq_flow model hF (T := t) (x := x)
      ⟨hx.1.1, fun s hs => (hx.1.2 s hs.1).mono Icc_subset_Ici_self⟩ ⟨ht, le_rfl⟩).symm
  refine ⟨⟨hpc, heq, ?_, 1, zero_lt_one, fun z _ _ => ⟨hcont z, hall z⟩⟩,
    hpc, heq, fun z _ => ⟨hcont z, hall z⟩⟩
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hs ε hε
  refine ⟨δ, hδ, fun z hz hzδ T _ x hx t ht => ?_⟩
  rw [segment_eq_flow model hF hx ht]
  exact ⟨hinv ht.1 hz, hsmall z hzδ t ht.1⟩

end ForwardSolutions

section Linear

open NormedSpace
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The flow of the real constant-coefficient system in its original coordinates. -/
def linearModel (A : Matrix n n ℝ) : ModelAssumptions A.mulVec where
  flow := {
    toFun := fun t z => exp (t • A) *ᵥ z
    cont' := by
      change Continuous (fun p : ℝ × (n → ℝ) => exp (p.1 • A) *ᵥ p.2)
      fun_prop
    map_add' := fun s t z => by
      rw [Chemlib.Dynamics.LinearSystems.fundamental_add, Matrix.mulVec_mulVec]
    map_zero' := fun z => by simp }
  solves := Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt A

/-- The quadratic observable in the same state coordinates as the linear flow. -/
def quadratic (P : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

private abbrev bilinear (P : Matrix n n ℝ) :=
  (Matrix.toLinearMap₂' ℝ (S₁ := ℝ) (S₂ := ℝ) P).toContinuousBilinearMap

private theorem bilinear_apply (P : Matrix n n ℝ) (x y : n → ℝ) :
    bilinear P x y = x ⬝ᵥ (P *ᵥ y) := Matrix.toLinearMap₂'_apply' P x y

private theorem quadratic_fderiv (P : Matrix n n ℝ) (x : n → ℝ) :
    HasFDerivAt (quadratic P)
      ((bilinear P).precompR (n → ℝ) x (.id ℝ _) +
       (bilinear P).precompL (n → ℝ) (.id ℝ _) x) x := by
  rw [show quadratic P = fun y => bilinear P y y from funext fun y => (bilinear_apply P y y).symm]
  exact
    (bilinear P).hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)

omit [DecidableEq n] in
/-- A positive definite matrix gives a positive definite quadratic energy. -/
theorem quadratic_positiveDefinite {P : Matrix n n ℝ} (hP : P.PosDef) :
    PositiveDefinite (quadratic P) 0 :=
  ⟨by simp [quadratic], fun x hx => by simpa [quadratic] using hP.dotProduct_mulVec_pos hx⟩

-- Preserve the original theorem signature, including [DecidableEq n].
set_option linter.unusedDecidableInType false in
/-- The matrix Lyapunov equation computes the orbital derivative at every state. -/
theorem quadratic_orbitalDerivative {A P Q : Matrix n n ℝ} (heq : Aᵀ * P + P * A = -Q)
    (x : n → ℝ) : orbitalDerivative A.mulVec (quadratic P) x = -quadratic Q x := by
  rw [orbitalDerivative, (quadratic_fderiv P x).fderiv]
  change bilinear P x (A *ᵥ x) + bilinear P (A *ᵥ x) x = _
  rw [bilinear_apply, bilinear_apply, dotProduct_comm (A *ᵥ x),
    ← Matrix.dotProduct_transpose_mulVec A x (P *ᵥ x), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← dotProduct_add, ← Matrix.add_mulVec, add_comm (P * A), heq]
  rw [Matrix.neg_mulVec, dotProduct_neg, quadratic]

-- Preserve the original theorem signature, including [DecidableEq n].
set_option linter.unusedDecidableInType false in
/-- Strict dissipation away from the origin follows from definiteness of the right-hand side. -/
theorem quadratic_orbitalDerivative_neg {A P Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (heq : Aᵀ * P + P * A = -Q) (x : n → ℝ) (hx : x ≠ 0) :
    orbitalDerivative A.mulVec (quadratic P) x < 0 := by
  rw [quadratic_orbitalDerivative heq]
  exact neg_lt_zero.mpr ((quadratic_positiveDefinite hQ).2 x hx)

omit [DecidableEq n] in
private theorem quadratic_smul (P : Matrix n n ℝ) (a : ℝ) (x : n → ℝ) :
    quadratic P (a • x) = a ^ 2 * quadratic P x := by
  simp [quadratic, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, pow_two, mul_assoc]

-- Preserve the original theorem signature, including [DecidableEq n].
set_option linter.unusedDecidableInType false in
/-- Uniform coercivity and upper bound in the coordinate supremum norm. -/
theorem quadratic_bounds {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ a > 0, ∃ b > 0, ∀ x : n → ℝ,
      a * ‖x‖ ^ 2 ≤ quadratic P x ∧ quadratic P x ≤ b * ‖x‖ ^ 2 := by
  let S := Metric.sphere (0 : n → ℝ) 1
  have hs := isCompact_sphere (0 : n → ℝ) 1
  have hc := (show Differentiable ℝ (quadratic P) from
    fun x => (quadratic_fderiv P x).differentiableAt).continuous.continuousOn (s := S)
  have hunit (x : n → ℝ) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ S :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx)
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hs.exists_isMinOn hS hc
    obtain ⟨v, hv, hmax⟩ := hs.exists_isMaxOn hS hc
    have hpos (y : n → ℝ) (hy : y ∈ S) := (quadratic_positiveDefinite hP).2 y
      (show y ≠ 0 by rintro rfl; simp [S] at hy)
    refine ⟨_, hpos u hu, _, hpos v hv, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, quadratic]
    have he : x = ‖x‖ • (‖x‖⁻¹ • x) := by simp [smul_smul, norm_ne_zero_iff.mpr hx]
    have hscale : quadratic P x = ‖x‖ ^ 2 * quadratic P (‖x‖⁻¹ • x) :=
      (congrArg (quadratic P) he).trans (quadratic_smul ..)
    rw [hscale]
    constructor
    · rw [mul_comm]
      gcongr
      exact hmin (hunit x hx)
    · rw [mul_comm (quadratic P v)]
      gcongr
      exact hmax (hunit x hx)
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x => ?_⟩
    have hx : x = 0 := by by_contra h; exact hS ⟨_, hunit x h⟩
    simp [hx, quadratic]

-- Preserve the original theorem signature, including [DecidableEq n].
set_option linter.unusedDecidableInType false in
/-- Each sublevel of a positive definite quadratic energy is compact. -/
theorem quadratic_compact_sublevel {P : Matrix n n ℝ} (hP : P.PosDef) (c : ℝ) :
    IsCompact (sublevel (quadratic P) c) := by
  obtain ⟨a, ha, _, _, hb⟩ := quadratic_bounds hP
  apply (isCompact_closedBall (0 : n → ℝ) (Real.sqrt (c / a))).of_isClosed_subset
  · exact isClosed_le (show Differentiable ℝ (quadratic P) from
      fun x => (quadratic_fderiv P x).differentiableAt).continuous continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (hb x).1.trans hx)

/-- The Lyapunov pair confines every exponential orbit and makes the origin
stable and globally attractive. -/
theorem quadratic_confinement {A P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (heq : Aᵀ * P + P * A = -Q) :
    (∀ c, IsForwardInvariant (linearModel A).flow (sublevel (quadratic P) c)) ∧
    StableAt (linearModel A).flow 0 ∧
    ∀ z, Tendsto (fun t : ℝ => exp (t • A) *ᵥ z) atTop (𝓝 0) := by
  have hp := quadratic_positiveDefinite hP
  have hc : Differentiable ℝ (quadratic P) := fun x => (quadratic_fderiv P x).differentiableAt
  have hd := quadratic_orbitalDerivative_neg hQ heq
  exact ⟨sublevel_forwardInvariant _ hc (derivative_nonpos hp hd),
    (lyapunov_asymptotic_stability (linearModel A) hp hc (quadratic_compact_sublevel hP) hd).2.2⟩

/-- A positive definite Lyapunov pair supplies constants independent of the
initial state in the exponential estimate for the state norm. -/
theorem quadratic_exponential_decay {A P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (heq : Aᵀ * P + P * A = -Q) :
    ∃ C > 0, ∃ k > 0, ∀ (z : n → ℝ) (t : ℝ), 0 ≤ t →
      ‖exp (t • A) *ᵥ z‖ ≤ C * ‖z‖ * Real.exp (-(k * t)) := by
  obtain ⟨a, ha, b, hb, hPbounds⟩ := quadratic_bounds hP
  obtain ⟨q, hq, _, _, hQbounds⟩ := quadratic_bounds hQ
  let r := q / b
  have hr : 0 < r := div_pos hq hb
  have hrb : r * b = q := div_mul_cancel₀ _ hb.ne'
  have hdec (y : n → ℝ) : r * quadratic P y ≤ quadratic Q y := calc
    _ ≤ r * (b * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (hPbounds y).2 hr.le
    _ = q * ‖y‖ ^ 2 := by rw [← mul_assoc, hrb]
    _ ≤ _ := (hQbounds y).1
  refine ⟨Real.sqrt (b / a), Real.sqrt_pos.2 (div_pos hb ha), r / 2, half_pos hr, ?_⟩
  intro z t ht
  let x := fun s : ℝ => exp (s • A) *ᵥ z
  have hv (s : ℝ) : HasDerivAt (fun u => quadratic P (x u)) (-quadratic Q (x s)) s := by
    rw [← quadratic_orbitalDerivative heq]
    exact (quadratic_fderiv P (x s)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      (Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt A z s)
  have hw (s : ℝ) : HasDerivAt (fun u => Real.exp (r * u) * quadratic P (x u))
      (Real.exp (r * s) * r * quadratic P (x s) + Real.exp (r * s) * -quadratic Q (x s)) s := by
    simpa [Pi.mul_def] using (((hasDerivAt_id s).const_mul r).exp.mul (hv s))
  have hwdec := antitone_of_hasDerivAt_nonpos hw (fun s => by
    dsimp
    nlinarith only [mul_le_mul_of_nonneg_left (hdec (x s)) (Real.exp_pos (r * s)).le])
  have hwt := hwdec ht
  change Real.exp (r * t) * quadratic P (x t) ≤ Real.exp (r * 0) * quadratic P (x 0) at hwt
  have hw0 : Real.exp (r * t) * quadratic P (x t) ≤ quadratic P z := by simpa [x] using hwt
  have hsq : ‖x t‖ ^ 2 ≤ b / a * ‖z‖ ^ 2 * Real.exp (-(r * t)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div b a, le_div_iff₀ ha]
    calc
      _ = Real.exp (r * t) * (a * ‖x t‖ ^ 2) := by ring
      _ ≤ Real.exp (r * t) * quadratic P (x t) :=
        mul_le_mul_of_nonneg_left (hPbounds _).1 (Real.exp_pos _).le
      _ ≤ b * ‖z‖ ^ 2 := hw0.trans (hPbounds _).2
  have hexp : Real.exp (-(r / 2 * t)) ^ 2 = Real.exp (-(r * t)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  change ‖x t‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [mul_pow, Real.sq_sqrt (div_pos hb ha).le, hexp] using hsq

end Linear
end

/-- The one-dimensional identity matrix supplies a complete linear flow. -/
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (1 : Matrix Unit Unit ℝ).mulVec) :=
  ⟨linearModel 1⟩

end Chemlib.Dynamics.LaSalle

namespace Chemlib.Dynamics.LaSalle

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Energy for a dimensionless quadratic Lyapunov function. -/
noncomputable def quadraticEnergy {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (z : ι → ℝ)
    (e : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨quadratic P z⟩ : Quantity Dimensionless) * e)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem quadraticEnergy_value {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (z : ι → ℝ)
    (e : Quantity Energy) :
    (quadraticEnergy P z e).value =
      quadratic P z * e.value := by
  unfold quadraticEnergy
  chemlib_units

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_quadraticEnergy (u : UnitScale)
    {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (z : ι → ℝ)
    (e : Quantity Energy) :
    toUnits u (quadraticEnergy P z e) =
      toUnits u (⟨quadratic P z⟩ : Quantity Dimensionless) * toUnits u e := by
  unfold quadraticEnergy
  rw [toUnits_cast, toUnits_mul]

end Chemlib.Dynamics.LaSalle

namespace Chemlib.Dynamics.LaSalle

open Set Filter Topology

variable {ι : Type*} [Fintype ι] {x : ℝ → ι → ℝ} {V D : (ι → ℝ) → ℝ}

/-- Bounded speed gives uniform continuity of dissipation along the forward orbit.
A short forward difference quotient of the converging energy then controls its derivative. -/
theorem tendsto_dissipation (h : BoundedSpeedDescent x V D) :
    Tendsto (D ∘ x) atTop (𝓝 0) := by
  have ha : AntitoneOn (V ∘ x) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (h.descent t ht).continuousWithinAt)
      (fun t ht => (h.descent t (interior_subset ht)).mono interior_subset)
      (fun t ht => neg_nonpos.mpr (h.nonneg _ (h.confined t (interior_subset ht))))
  let g (t : ℝ) := V (x (max t 0))
  have hg : Antitone g := fun s t hst =>
    ha (mem_Ici.mpr (le_max_right s 0)) (mem_Ici.mpr (le_max_right t 0)) (max_le_max_right 0 hst)
  have hb : BddBelow (range g) :=
    ⟨h.lowerBound, by rintro _ ⟨t, rfl⟩; exact h.boundedBelow _ (le_max_right t 0)⟩
  have hv : Tendsto (V ∘ x) atTop (𝓝 (⨅ t, g t)) :=
    (tendsto_atTop_ciInf hg hb).congr' (show g =ᶠ[atTop] _ from
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [g, max_eq_left ht])
  have hu := (h.compact.uniformContinuousOn_of_continuous h.continuousDissipation).comp
    h.speed.uniformContinuousOn (show MapsTo x (Ici 0) h.compactSet from h.confined)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp hu _ (half_pos hε)
  let a := δ / 2
  have hp : 0 < a := half_pos hδ
  have hq := ((hv.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).sub hv).div_const a
  rw [sub_self, zero_div] at hq
  filter_upwards [eventually_ge_atTop (0 : ℝ), Metric.tendsto_nhds.mp hq _ (half_pos hε)]
    with t ht hsmall
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (V ∘ x) (fun r => -D (x r))
    (lt_add_of_pos_right t hp)
    (fun u hu => (h.descent u (ht.trans hu.1)).continuousWithinAt.mono
      (fun _ hz => ht.trans hz.1))
    (fun u hu => (h.descent u (ht.trans hu.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hu.1)))
  have hdist : dist t s < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.1)]
    unfold a at hs
    linarith [hs.2]
  have hnear := hc t ht s (ht.trans hs.1.le) hdist
  rw [add_sub_cancel_left] at he
  have hfar : dist ((D ∘ x) s) 0 < ε / 2 := by
    change dist (((V ∘ x) (t + a) - (V ∘ x) t) / a) 0 < ε / 2 at hsmall
    rw [← he, Real.dist_eq, sub_zero, abs_neg] at hsmall
    simpa [Real.dist_eq] using hsmall
  exact (dist_triangle _ ((D ∘ x) s) _).trans_lt ((add_lt_add hnear hfar).trans_eq
    (add_halves ε))

/-- One-sided LaSalle principle. The forward maps need only be continuous on the open
domain and propagate the given orbit. Its cluster set stays inside the domain, is
forward invariant and attracts the orbit. No extension of the energy or its derivative
to the boundary is required. -/
theorem lasalle_forward_open_domain (h : BoundedSpeedDescent x V D) {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hK : h.compactSet ⊆ U) (φ : ℝ → (ι → ℝ) → ι → ℝ)
    (hc : ∀ t ≥ 0, ContinuousOn (φ t) U)
    (hshift : ∀ s ≥ 0, ∀ t ≥ 0, φ t (x s) = x (s + t)) :
    let W := {y | MapClusterPt y atTop x}
    W.Nonempty ∧ W ⊆ {y ∈ U | D y = 0} ∧ (∀ t ≥ 0, MapsTo (φ t) W W) ∧
      Tendsto (fun t => Metric.infDist (x t) W) atTop (𝓝 0) := by
  let W := {y | MapClusterPt y atTop x}
  have hm : ∀ᶠ s in atTop, x s ∈ h.compactSet :=
    (eventually_ge_atTop (0 : ℝ)).mono h.confined
  have hmem {y : ι → ℝ} (hy : y ∈ W) : y ∈ h.compactSet := by
    obtain ⟨u, hu, hu'⟩ := MapClusterPt.exists_seq_tendsto hy
    exact h.compact.isClosed.mem_of_tendsto hu (hu'.eventually hm)
  obtain ⟨y, _, hy⟩ := h.compact.exists_mapClusterPt (le_principal_iff.mpr hm)
  refine ⟨⟨y, hy⟩, fun z hz => ⟨hK (hmem hz), ?_⟩, fun t ht z hz => ?_, ?_⟩
  · obtain ⟨u, hu, hu'⟩ := MapClusterPt.exists_seq_tendsto hz
    have hd := (h.continuousDissipation z (hmem hz)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu, hu'.eventually hm⟩)
    exact tendsto_nhds_unique hd ((tendsto_dissipation h).comp hu')
  · obtain ⟨u, hu, hu'⟩ := MapClusterPt.exists_seq_tendsto hz
    have hp := ((hc t ht).continuousAt (hU.mem_nhds (hK (hmem hz)))).tendsto.comp hu
    have hlim : Tendsto (x ∘ fun n => u n + t) atTop (𝓝 (φ t z)) := by
      apply hp.congr'
      filter_upwards [hu'.eventually (eventually_ge_atTop 0)] with n hn
      exact hshift _ hn t ht
    exact MapClusterPt.of_comp (tendsto_atTop_add_const_right _ _ hu') hlim.mapClusterPt
  · have hw : Tendsto x atTop (𝓝ˢ W) :=
      h.compact.tendsto_nhdsSet_of_mapClusterPt hm fun _ _ hcl => hcl
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    refine hw.eventually (p := fun z => dist (Metric.infDist z W) 0 < ε) ?_
    apply (isOpen_lt ((Metric.continuous_infDist_pt W).dist continuous_const)
      continuous_const).mem_nhdsSet.mpr
    intro z hz
    change dist (Metric.infDist z W) (0 : ℝ) < ε
    rwa [Metric.infDist_zero_of_mem hz, dist_self]

/-- Both Horn–Jackson formulas agree even at the totalized logarithm's boundary. -/
theorem hornJacksonEnergy_eq_system (xStar z : ι → ℝ) :
    hornJacksonEnergy xStar z =
      Chemlib.Kinetics.ReactionNetworkSystem.hornJacksonEnergy xStar z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Chemlib.Dynamics.LaSalle

namespace Chemlib.Dynamics.LaSalle

open DynamicalFlowSystem

/-- Every forward orbit stays in the closed energy sublevel of its starting point. -/
theorem orbit_sublevel {M X : Type*} [DynamicalFlowSystem M X] (m : M)
    {x : X} (hx : x ∈ invariantSet m) :
    Set.MapsTo (fun t => flow m t x) (Set.Ici 0)
      (invariantSet m ∩ {y | energy m y ≤ energy m x}) :=
  fun _ ht => invariant_inter_sublevel m (energy m x) ht
    ⟨hx, show energy m x ≤ energy m x from le_rfl⟩

end Chemlib.Dynamics.LaSalle

namespace Chemlib.Dynamics.LaSalle

open FirstIntegrals

/-- A Lotka–Volterra orbit in the positive quadrant has both constant energy
and zero normal boundary flux over any observation interval. -/
theorem predator_prey_invariants (p : LotkaVolterra.Rates) {u : ℝ → Plane}
    (hu : IsTrajectory (LotkaVolterra.field p) u) (hq : ∀ t, u t ∈ LotkaVolterra.quadrant)
    (T : ℝ) : LotkaVolterra.energy p (u T) = LotkaVolterra.energy p (u 0) ∧
      BendixsonDulac.boundaryFlux (LotkaVolterra.field p) u T = 0 :=
  ⟨LotkaVolterra.energy_conserved p (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (fun t _ => (hu t).hasDerivWithinAt) (fun t _ => hq t) (Set.mem_univ _) (Set.mem_univ _),
    BendixsonDulac.boundaryFlux_zero hu T⟩

end Chemlib.Dynamics.LaSalle
