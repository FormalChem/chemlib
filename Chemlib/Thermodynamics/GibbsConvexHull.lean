/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.ExcessGibbsPhaseEq
public import Chemlib.Thermodynamics.PhaseClass
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Lower Gibbs hull at fixed temperature and pressure

A vertical fiber minimum describes equilibrium. Positive barycentric coordinates allow
small vertical displacements whenever the projected phases are dependent. Separation
in independent composition coordinates yields one plane for every optimal split.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Thermodynamics.GibbsConvexHull

open ExcessGibbsPhaseEq Finset Set Filter
open scoped Topology

/-- Closed mole-fraction simplex. -/
abbrev Simplex (n : ℕ) := simplex n

variable {n : ℕ} {g : Mix n → ℝ} {x : Mix n}

/-- Graph of the homogeneous energy over all compositions. -/
def K (g : Mix n → ℝ) := (fun y => (y, g y)) '' Simplex n

/-- Composition and energy pairs realizable by finite mixtures. -/
abbrev convK (g : Mix n → ℝ) := mixtures g

/-- Upward closure of the mixture hull. -/
def epigraph (g : Mix n → ℝ) : Set (Mix n × ℝ) :=
  {p | ∃ q ∈ convK g, q.1 = p.1 ∧ q.2 ≤ p.2}

/-- Minimum mixture energy at prescribed composition, defined via the epigraph. -/
def lowerConvexEnvelope (g : Mix n → ℝ) (x : Mix n) :=
  sInf {t : ℝ | (x, t) ∈ epigraph g}

/-- Continuity on the closed simplex suffices for compactness of the graph. -/
theorem compact_graph (hg : ContinuousOn g (Simplex n)) : IsCompact (K g) :=
  (simplex_compact n).image_of_continuousOn (continuousOn_id.prodMk hg)

private theorem hull_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let N := Module.finrank ℝ E + 2
  let mix (n : ℕ) (q : Mix n × (Fin n → E)) := ∑ i, q.1 i • q.2 i
  have he : convexHull ℝ s =
      ⋃ n : Fin N, mix n '' (simplex n ×ˢ {z | ∀ i, z i ∈ s}) := by
    ext u
    constructor
    · intro hu
      obtain ⟨ι, _, z, w, hz, hi, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hu
      have hb := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let n : Fin N := ⟨Fintype.card ι, Nat.lt_succ_of_le hb⟩
      let e : Fin n.val ≃ ι := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨n, (w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · exact (e.sum_comp w).trans hw1
      · exact fun i => hz (mem_range_self (e i))
      · exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hu
      obtain ⟨n, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := mem_iUnion.mp hu
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 hz rfl
  rw [he]
  exact isCompact_iUnion fun n => ((simplex_compact _).prod
    (isCompact_pi_infinite (fun _ => hs))).image (by unfold mix; fun_prop)


/-- The graph hull is compact by the finite Carathéodory parametrization. -/
theorem compact_convK (hg : ContinuousOn g (Simplex n)) : IsCompact (convK g) :=
  hull_compact (compact_graph hg)

/-- Projection along the compact hull factor preserves closedness. -/
theorem closed_epigraph (hg : ContinuousOn g (Simplex n)) : IsClosed (epigraph g) := by
  let : CompactSpace (convK g) := isCompact_iff_compactSpace.mp (compact_convK hg)
  let s : Set ((Mix n × ℝ) × convK g) :=
    {p | p.2.val.1 = p.1.1 ∧ p.2.val.2 ≤ p.1.2}
  have hs : IsClosed s := by
    change IsClosed ({p : (Mix n × ℝ) × convK g | p.2.val.1 = p.1.1} ∩
      {p | p.2.val.2 ≤ p.1.2})
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have he : epigraph g = Prod.fst '' s := by
    ext p
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨(p, ⟨q, hq⟩), h, rfl⟩
    · rintro ⟨⟨p, q⟩, h, rfl⟩
      exact ⟨q.val, q.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace s hs

/-- Epigraph witnesses combine with the same weights as the two points. -/
theorem convex_epigraph (g : Mix n → ℝ) : Convex ℝ (epigraph g) := by
  rintro p ⟨q, hq, eq, lq⟩ r ⟨s, hs, es, ls⟩ a b ha hb hab
  refine ⟨_, convex_convexHull ℝ _ hq hs ha hb hab, ?_, ?_⟩
  · simp [eq, es]
  · exact add_le_add (mul_le_mul_of_nonneg_left lq ha) (mul_le_mul_of_nonneg_left ls hb)

private theorem pure (g : Mix n → ℝ) (hx : x ∈ Simplex n) : (x, g x) ∈ convK g :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

private theorem fiber (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n) :
    (x, lowerConvexEnvelope g x) ∈ convK g ∧
    ∀ t, (x, t) ∈ epigraph g → lowerConvexEnvelope g x ≤ t := by
  obtain ⟨⟨y, r⟩, ⟨hy, he⟩, hm⟩ := ((compact_convK hg).inter_right
    (isClosed_eq continuous_fst (continuous_const (y := x)))).exists_isMinOn
      ⟨(x, g x), pure g hx, rfl⟩ continuous_snd.continuousOn
  change y = x at he
  subst y
  have hl : IsLeast {t : ℝ | (x, t) ∈ epigraph g} r := by
    refine ⟨⟨_, hy, rfl, le_rfl⟩, ?_⟩
    rintro t ⟨q, hq, eq, h⟩
    exact (hm (a := q) ⟨hq, eq⟩).trans h
  unfold lowerConvexEnvelope
  rw [hl.csInf_eq]
  exact ⟨hy, fun _ ht => hl.2 ht⟩

/-- The fiber infimum is realized in the hull itself. -/
theorem lowerConvexEnvelope_attained (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n) :
    (x, lowerConvexEnvelope g x) ∈ convK g :=
  (fiber hg hx).1

/-- The primal minimum agrees with the supremum of all affine minorants. -/
theorem lowerConvexEnvelope_eq (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n) :
    lowerConvexEnvelope g x = envelope g x :=
  le_antisymm ((fiber hg hx).2 _ ⟨_, envelope_mem_mixtures hg hx, rfl, le_rfl⟩)
    (envelope_le_mixture hg (lowerConvexEnvelope_attained hg hx))

/-- A single homogeneous phase gives an upper bound. -/
theorem lowerConvexEnvelope_le (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n) :
    lowerConvexEnvelope g x ≤ g x :=
  (fiber hg hx).2 _ ⟨_, pure g hx, rfl, le_rfl⟩

/-- Mixing two optimal assemblages proves convexity. -/
theorem lowerConvexEnvelope_convexOn (hg : ContinuousOn g (Simplex n)) :
    ConvexOn ℝ (Simplex n) (lowerConvexEnvelope g) := by
  refine ⟨simplex_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (fiber hg (simplex_convex hx hy ha hb hab)).2 _
    ⟨_, convex_convexHull ℝ _ (fiber hg hx).1 (fiber hg hy).1 ha hb hab, rfl, le_rfl⟩

private theorem graph_point {q : Mix n × ℝ}
    (h : q ∈ (fun z => (z, g z)) '' Simplex n) : q.1 ∈ Simplex n ∧ q.2 = g q.1 := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨hz, rfl⟩

private theorem local_positive {ι : Type} [Finite ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (d : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < w i + t * d i := by
  refine eventually_all.mpr fun i => ?_
  exact (show Continuous (fun t => w i + t * d i) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by simp [hw i]))

/-- Positive barycentric weights give a relative neighborhood in the lifted simplex.
A dependence of the projected phases would give a vertical line in that neighborhood.
Testing both signs of a small displacement rules out a nonzero vertical component. -/
private theorem independent_phases (hx : x ∈ Simplex n)
    (hg : ContinuousOn g (Simplex n))
    {ι : Type} [Fintype ι] {z : ι → Mix n × ℝ} {w : ι → ℝ}
    (hz : Set.range z ⊆ (fun y => (y, g y)) '' Simplex n)
    (hi : AffineIndependent ℝ z) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (he : ∑ i, w i • z i = (x, lowerConvexEnvelope g x)) :
    LinearIndependent ℝ (fun i => (z i).1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro d hd
  have hmass : ∑ i, d i = 0 := by
    have h := congrArg (fun v : Mix n => ∑ j, v j) hd
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at h
    rw [sum_comm] at h
    simpa only [← mul_sum, fun i => (graph_point (hz (mem_range_self i))).1.2, mul_one] using h
  let e := ∑ i, d i • z i
  have hfst : e.1 = 0 := by
    simpa only [e, Prod.fst_sum, Prod.smul_fst] using hd
  have hline : ∀ᶠ t : ℝ in 𝓝 0, (x, lowerConvexEnvelope g x + t * e.2) ∈ convK g := by
    filter_upwards [local_positive hw d] with t ht
    refine mem_convexHull_of_exists_fintype (fun i => w i + t * d i) z
      (fun i => (ht i).le) ?_ (fun i => hz (mem_range_self i)) ?_
    · rw [sum_add_distrib, hw1, ← mul_sum, hmass, mul_zero, add_zero]
    · simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, he]
      change (x, lowerConvexEnvelope g x) + t • e = _
      ext <;> simp [hfst]
  have hmin : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t * e.2 := by
    filter_upwards [hline] with t ht
    have h := (fiber hg hx).2 _ ⟨_, ht, rfl, le_rfl⟩
    linarith
  have he' : e.2 = 0 := by
    obtain ⟨t, ht, h⟩ := ((eventually_mem_nhdsWithin.and
      (hmin.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)))).exists
    obtain ⟨s, hs, h'⟩ := ((eventually_mem_nhdsWithin.and
      (hmin.filter_mono (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)))).exists
    exact le_antisymm (nonpos_of_mul_nonneg_right h' hs) (nonneg_of_mul_nonneg_right h ht)
  have hzero : e = 0 := Prod.ext hfst he'
  exact fun i => hi.eq_zero_of_sum_eq_zero hmass hzero i (mem_univ i)

/-- At fixed temperature and pressure there exists an optimal split into at most
`n` phases. This bounds the size needed for a representation, not the contact set.
For example, zero energy has every composition in contact with the zero plane. -/
theorem gibbs_caratheodory_phase_bound (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n) :
    ∃ (k : ℕ) (w : Mix k) (z : Fin k → Mix n), k ≤ n ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, z i ∈ Simplex n) ∧
      ∑ i, w i • z i = x ∧ ∑ i, w i * g (z i) = lowerConvexEnvelope g x := by
  obtain ⟨ι, _, z, w, hz, hi, hw, hw1, he⟩ :=
    eq_pos_convex_span_of_mem_convexHull (lowerConvexEnvelope_attained hg hx)
  have hb := (independent_phases hx hg hz hi hw hw1 he).fintype_card_le_finrank
  let e := (Fintype.equivFin ι).symm
  have hp (i : ι) := graph_point (hz (mem_range_self i))
  refine ⟨Fintype.card ι, w ∘ e, fun i => (z (e i)).1, ?_, fun i => hw _, (e.sum_comp w).trans hw1,
    fun i => (hp _).1, ?_, ?_⟩
  · simpa [Mix] using hb
  · have h := congrArg Prod.fst ((e.sum_comp (fun i => w i • z i)).trans he)
    simpa only [Function.comp_apply, Prod.fst_sum, Prod.smul_fst] using h
  · have h := congrArg Prod.snd ((e.sum_comp (fun i => w i • z i)).trans he)
    simpa only [Function.comp_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
      fun i => (hp i).2] using h

section Reduced

variable {d : ℕ} {G : Mix (d + 1) → ℝ}

/-- Restore the final mole fraction by normalization. -/
def liftComposition (u : Mix d) : Mix (d + 1) :=
  Fin.snoc (α := fun _ => ℝ) u (1 - ∑ i, u i)

private theorem restore {y : Mix (d + 1)} (hy : y ∈ Simplex (d + 1)) :
    liftComposition (fun i : Fin d => y i.castSucc) = y := by
  have h := hy.2
  rw [Fin.sum_univ_castSucc] at h
  funext i
  cases i using Fin.lastCases with
  | last => simpa [liftComposition] using (sub_eq_of_eq_add' h.symm)
  | cast j => simp [liftComposition]

private theorem lift_cont : Continuous (liftComposition (d := d)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases <;>
    simp only [liftComposition, Fin.snoc_castSucc, Fin.snoc_last] <;> fun_prop

/-- Epigraph in independent composition coordinates and one energy coordinate. -/
def reducedEpigraph (G : Mix (d + 1) → ℝ) : Set (Mix d × ℝ) :=
  {p | (liftComposition p.1, p.2) ∈ epigraph G}

private theorem reduced_convex (G : Mix (d + 1) → ℝ) : Convex ℝ (reducedEpigraph G) := by
  intro p hp q hq a b ha hb hab
  have e : liftComposition (a • p.1 + b • q.1) =
      a • liftComposition p.1 + b • liftComposition q.1 := by
    funext i
    cases i using Fin.lastCases <;>
      simp [liftComposition, sum_add_distrib, ← mul_sum]
    linarith
  change (liftComposition (a • p.1 + b • q.1), a • p.2 + b • q.2) ∈ epigraph G
  rw [e]
  exact convex_epigraph G (x := (liftComposition p.1, p.2)) hp
    (y := (liftComposition q.1, q.2)) hq ha hb hab

private theorem lift_simplex (u : Mix d) (hu : ∀ i, 0 < liftComposition u i) :
    liftComposition u ∈ Simplex (d + 1) := by
  refine ⟨fun i => (hu i).le, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [liftComposition]

private theorem above_graph (hg : ContinuousOn G (Simplex (d + 1)))
    {u : Mix d} (hu : ∀ i, 0 < liftComposition u i) {t : ℝ} (ht : G (liftComposition u) < t) :
    (u, t) ∈ interior (reducedEpigraph G) := by
  have h : ∀ᶠ p : Mix d × ℝ in 𝓝 (u, t), liftComposition p.1 ∈ Simplex (d + 1) := by
    suffices h : ∀ᶠ p : Mix d × ℝ in 𝓝 (u, t), ∀ i, 0 < liftComposition p.1 i from
      h.mono fun _ hp => lift_simplex _ hp
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp (lift_cont.comp continuous_fst)).continuousAt.eventually
      (lt_mem_nhds (hu i))
  have hc : ContinuousAt (fun p : Mix d × ℝ => G (liftComposition p.1)) (u, t) :=
    (hg _ (lift_simplex u hu)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(lift_cont.comp continuous_fst).continuousAt, h⟩)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h, hc.eventually_lt continuous_snd.continuousAt ht] with p hp hlt
  exact ⟨_, pure G hp, rfl, hlt.le⟩

/-- Above the lower hull, strict positivity of all restored fractions gives interior
points, even below the homogeneous graph. -/
theorem reduced_interior (hg : ContinuousOn G (Simplex (d + 1)))
    {u : Mix d} (hu : ∀ i, 0 < liftComposition u i) {t : ℝ}
    (ht : lowerConvexEnvelope G (liftComposition u) < t) :
    (u, t) ∈ interior (reducedEpigraph G) := by
  let r := lowerConvexEnvelope G (liftComposition u)
  obtain ⟨s, hs, hst⟩ := exists_gt (max (G (liftComposition u)) t) |>.imp
    fun _ h => max_lt_iff.mp h
  have hr : r < t := ht
  let a := (t - r) / (s - r)
  have ha : 0 < a := div_pos (sub_pos.mpr hr) (sub_pos.mpr (hr.trans hst))
  have hb : a ≤ 1 := (div_le_one (sub_pos.mpr (hr.trans hst))).mpr (by linarith)
  have h : (u, r) ∈ reducedEpigraph G :=
    ⟨_, lowerConvexEnvelope_attained hg (lift_simplex u hu), rfl, le_rfl⟩
  have he : a • (u, s) + (1 - a) • (u, r) = (u, t) := by
    apply Prod.ext
    · change a • u + (1 - a) • u = u
      rw [← add_smul, add_sub_cancel, one_smul]
    · change a * s + (1 - a) * r = t
      have hh : a * (s - r) = t - r := div_mul_cancel₀ _ (sub_pos.mpr (hr.trans hst)).ne'
      linarith
  rw [← he]
  exact (reduced_convex G).combo_interior_self_mem_interior (above_graph hg hu hs)
    h ha (sub_nonneg.mpr hb) (by ring)

private theorem reduced_boundary (hg : ContinuousOn G (Simplex (d + 1)))
    {u : Mix d} (hu : ∀ i, 0 < liftComposition u i) :
    (u, lowerConvexEnvelope G (liftComposition u)) ∉ interior (reducedEpigraph G) := by
  intro hi
  let r := lowerConvexEnvelope G (liftComposition u)
  have h : ∀ᶠ t : ℝ in 𝓝 r, (u, t) ∈ reducedEpigraph G :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t, ht, he⟩ := (eventually_mem_nhdsWithin.and
    (h.filter_mono (nhdsWithin_le_nhds : 𝓝[<] r ≤ 𝓝 r))).exists
  exact (not_lt.mpr ((fiber hg (lift_simplex u hu)).2 t he)) ht

private theorem reduced_support (hg : ContinuousOn G (Simplex (d + 1)))
    {u : Mix d} (hu : ∀ i, 0 < liftComposition u i) :
    ∃ L : (Mix d × ℝ) →L[ℝ] ℝ, L (0, 1) < 0 ∧
      ∀ p ∈ reducedEpigraph G, L p ≤ L (u, lowerConvexEnvelope G (liftComposition u)) := by
  let r := lowerConvexEnvelope G (liftComposition u)
  have hi : (u, r + 1) ∈ interior (reducedEpigraph G) :=
    reduced_interior hg hu (lt_add_one r)
  obtain ⟨L, hn, hL⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (reduced_convex G) (reduced_boundary hg hu) ⟨_, hi⟩
  refine ⟨L, ?_, hL⟩
  by_contra! h
  have hm : IsLocalMax L (u, r + 1) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with p hp
    apply (hL p hp).trans
    rw [show (u, r + 1) = (u, r) + (0, 1) by simp, map_add]
    exact le_add_of_nonneg_right h
  exact hn (hm.hasFDerivAt_eq_zero L.hasFDerivAt)

end Reduced

private theorem support (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n)
    (hpos : ∀ i, 0 < x i) :
    ∃ μ ∈ minorants g, plane μ x = lowerConvexEnvelope g x := by
  cases n with
  | zero => simpa using hx.2
  | succ d =>
    let P : Mix (d + 1) →L[ℝ] Mix d :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
    have he (y : Mix (d + 1)) (hy : y ∈ Simplex (d + 1)) :
        liftComposition (P y) = y := restore hy
    have hu : ∀ i, 0 < liftComposition (P x) i := by rw [he x hx]; exact hpos
    obtain ⟨L, hneg, hL⟩ := reduced_support hg hu
    rw [he x hx] at hL
    let a := -L (0, 1)
    have ha : 0 < a := neg_pos.mpr hneg
    let F := (L.comp (ContinuousLinearMap.inl ℝ (Mix d) ℝ)).comp P
    let c := L (P x, lowerConvexEnvelope g x)
    have split (y : Mix (d + 1)) (t : ℝ) : L (P y, t) = F y - t * a := by
      change _ = L (P y, 0) - t * -L (0, 1)
      rw [mul_neg, sub_neg_eq_add, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    let B := a⁻¹ • F
    let μ := fun i => B (Pi.single i 1) + -c / a
    have hp (y : Mix (d + 1)) (hy : y ∈ Simplex (d + 1)) :
        plane μ y = (F y - c) / a := by
      rw [show plane μ y = _ from plane_affine B _ hy]
      simp only [B, smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    refine ⟨μ, ?_, ?_⟩
    · intro y hy
      have h : (P y, g y) ∈ reducedEpigraph g := by
        change (liftComposition (P y), g y) ∈ epigraph g
        rw [he y hy]
        exact ⟨_, pure g hy, rfl, le_rfl⟩
      have hs : L (P y, g y) ≤ c := hL _ h
      rw [split] at hs
      rw [hp y hy, div_le_iff₀ ha]
      linarith
    · rw [hp x hx, div_eq_iff ha.ne']
      unfold c
      rw [split]
      ring

private theorem plane_sum (μ y : Mix n) : plane μ y = ∑ i, μ i * y i := by
  simp [plane, mul_comm]

/-- A single vector of chemical potentials supports the hull at a relative-interior
composition and touches every positively weighted phase of every optimal decomposition.
Contact includes boundary phases, where derivative equality can fail. -/
theorem gibbs_common_tangent_exists (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n)
    (hpos : ∀ i, 0 < x i) :
    ∃ μ : Mix n, (∀ y ∈ Simplex n, ∑ i, μ i * y i ≤ g y) ∧
      ∑ i, μ i * x i = lowerConvexEnvelope g x ∧
      ∀ {k : ℕ} (w : Mix k) (z : Fin k → Mix n), (∀ j, 0 < w j) →
        ∑ j, w j = 1 → (∀ j, z j ∈ Simplex n) → ∑ j, w j • z j = x →
        ∑ j, w j * g (z j) = lowerConvexEnvelope g x →
        ∀ j, ∑ i, μ i * z j i = g (z j) := by
  obtain ⟨μ, hm, he⟩ := support hg hx hpos
  refine ⟨μ, fun y hy => (plane_sum μ y).symm.le.trans (hm y hy),
    (plane_sum μ x).symm.trans he, ?_⟩
  intro k w z hw _ hz hsum henergy j
  have hl (i : Fin k) (_ : i ∈ Finset.univ) :
      w i * plane μ (z i) ≤ w i * g (z i) :=
    mul_le_mul_of_nonneg_left (hm _ (hz i)) (hw i).le
  have hs : ∑ i, w i * plane μ (z i) = ∑ i, w i * g (z i) := by
    rw [henergy, ← he, ← hsum]
    simp only [plane, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum,
      mul_assoc]
    rw [sum_comm]
  rw [← plane_sum]
  exact mul_left_cancel₀ (hw j).ne' ((sum_eq_sum_iff_of_le hl).mp hs j (mem_univ j))

/-- At boundary contacts the normal cone gives a one-sided inequality for every
inward feasible direction. For example, the zero plane touches the binary energy
`x(1-x)` at zero, where the right derivative is strictly positive. -/
theorem gibbs_inward_derivative {μ : Mix n}
    (hm : ∀ y ∈ Simplex n, ∑ i, μ i * y i ≤ g y) (he : ∑ i, μ i * x i = g x)
    (hd : DifferentiableAt ℝ g x) {v : Mix n}
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Simplex n) :
    ∑ i, μ i * v i ≤ fderiv ℝ g x v := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hh.tendsto_slope_zero_right
  filter_upwards [hv, self_mem_nhdsWithin] with t ht htpos
  have hp : 0 < t := htpos
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [le_inv_mul_iff₀ hp, le_sub_iff_add_le, ← he, mul_sum, ← sum_add_distrib]
  apply le_trans _ (hm _ ht)
  refine sum_le_sum fun i _ => le_of_eq ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem feasible (hx : x ∈ Simplex n) (hpos : ∀ i, 0 < x i)
    {v : Mix n} (hv : ∑ i, v i = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Simplex n := by
  filter_upwards [(local_positive hpos v).filter_mono nhdsWithin_le_nhds] with t ht
  refine ⟨fun i => (ht i).le, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hx.2, hv, mul_zero, add_zero]

/-- All differentiable interior contacts have the same chemical potential differences
on the entire tangent space of the composition simplex. -/
theorem gibbs_tangent_derivative {μ : Mix n}
    (hm : ∀ y ∈ Simplex n, ∑ i, μ i * y i ≤ g y) (he : ∑ i, μ i * x i = g x)
    (hx : x ∈ Simplex n) (hpos : ∀ i, 0 < x i) (hd : DifferentiableAt ℝ g x)
    {v : Mix n} (hv : ∑ i, v i = 0) :
    fderiv ℝ g x v = ∑ i, μ i * v i := by
  refine le_antisymm ?_ (gibbs_inward_derivative hm he hd (feasible hx hpos hv))
  have hn : ∑ i, (-v) i = 0 := by simp [sum_neg_distrib, hv]
  simpa only [Pi.neg_apply, mul_neg, sum_neg_distrib, map_neg, neg_le_neg_iff] using
    gibbs_inward_derivative hm he hd (feasible hx hpos hn)

/-- At a smooth interior contact the usual tangent-plane distance is precisely
the gap above the common plane, including when the comparison phase is on a face. -/
theorem gibbs_tpd_eq_gap {μ : Mix n}
    (hm : ∀ y ∈ Simplex n, ∑ i, μ i * y i ≤ g y) (he : ∑ i, μ i * x i = g x)
    (hx : x ∈ Simplex n) (hpos : ∀ i, 0 < x i) (hd : DifferentiableAt ℝ g x)
    {y : Mix n} (hy : y ∈ Simplex n) :
    tpd g x y = g y - ∑ i, μ i * y i := by
  have hv : ∑ i, (y - x) i = 0 := by simp [sum_sub_distrib, hx.2, hy.2]
  rw [tpd, gibbs_tangent_derivative hm he hx hpos hd hv]
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, he]
  ring

/-- At a differentiable interior composition, global TPD nonnegativity characterizes
absence of an energy advantage from phase separation. -/
theorem gibbs_stable_iff_tpd (hg : ContinuousOn g (Simplex n)) (hx : x ∈ Simplex n)
    (hpos : ∀ i, 0 < x i) (hd : DifferentiableAt ℝ g x) :
    lowerConvexEnvelope g x = g x ↔ ∀ y ∈ Simplex n, 0 ≤ tpd g x y := by
  rw [lowerConvexEnvelope_eq hg hx]
  exact envelope_eq_iff_tpd hg hx hpos hd

open Chemlib.Foundations Chemlib.Foundations.Units ChemicalMixture

/-- When the model gives the phase's molar Gibbs energy and passes the global
TPD test, its equilibrium energy quantity agrees with the thermodynamic phase. -/
theorem phase_gibbs_quantity {P : Type*} [ChemicalMixture P (Fin n)]
    [ThermodynamicPhase P (Fin n)] (p : P) (hg : ContinuousOn g (Simplex n))
    (hmodel : g (moleFraction p) = ChemicalMixture.molarGibbs p)
    (ht : ∀ y ∈ Simplex n, 0 ≤ tpd g (moleFraction p) y) :
    (⟨lowerConvexEnvelope g (moleFraction p)⟩ : Quantity MolarEnergy) =
      ThermodynamicPhase.gibbsQuantity p := by
  rw [lowerConvexEnvelope_eq hg (mixture_simplex p), mixture_envelope p hg ht, hmodel,
    ← ThermodynamicPhase.mixture_eq]
  rfl

end Chemlib.Thermodynamics.GibbsConvexHull

end
