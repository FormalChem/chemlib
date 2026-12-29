module

public import Chemlib.Foundations.MatrixTree
public import Chemlib.Foundations.QuantityBridge
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Directed Kirchhoff weights

The column of a source records arrivals minus departures. A marked edge out of a
tree root creates a unique cycle. Moving the mark along that cycle preserves all
edge labels and weights, including for loops and parallel channels.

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

namespace Chemlib.Foundations.DirectedMatrixTree

open Finset Matrix

/-- Directed edges are labeled individually, even at coincident endpoints. -/
structure DirectedGraph (V E : Type*) where
  /-- Tail of the directed edge. -/
  source : E → V
  /-- Head of the directed edge. -/
  target : E → V
  /-- Transition rate, with signs unrestricted for the algebraic identity. -/
  weight : E → ℝ

variable {V E : Type*}

namespace DirectedGraph

variable (G : DirectedGraph V E) {a b : V} {T U : Finset E} {r s : E}

/-- Strong connectivity of the subgraph of strictly positive rates. -/
def StronglyConnected : Prop :=
  ∀ a b, Relation.ReflTransGen
    (fun i j => ∃ e, G.source e = i ∧ G.target e = j ∧ 0 < G.weight e) a b

/-- Forward closure along a selection of labels. -/
def treePath (T : Finset E) (a b : V) : Prop :=
  ∀ P : V → Prop, P a → (∀ e ∈ T, P (G.source e) → P (G.target e)) → P b

/-- A spanning arborescence oriented toward the root. -/
structure IsRootedInTree (a : V) (T : Finset E) : Prop where
  /-- The root has no outgoing edge. -/
  sink : ∀ e ∈ T, G.source e ≠ a
  /-- Each vertex has at most one outgoing edge. -/
  det : Set.InjOn G.source T
  /-- Every vertex reaches the root along selected edges. -/
  span : ∀ x, G.treePath T x a

section Enumeration

variable [Fintype E]

/-- All labeled spanning in-trees with sink at the given vertex. -/
def inTrees (a : V) : Finset (Finset E) := by
  classical
  exact univ.filter (G.IsRootedInTree a)

/-- The rooted tree polynomial evaluated at the edge rates. -/
def treeWeightVec (a : V) := ∑ T ∈ G.inTrees a, ∏ e ∈ T, G.weight e

/-- Membership in the finite enumeration. -/
theorem mem_tree : T ∈ G.inTrees a ↔ G.IsRootedInTree a T := by
  classical
  simp [inTrees]

/-- A maximal partial in-tree of positive edges must cover every vertex. -/
theorem positive_tree (hw : G.StronglyConnected) (a : V) :
    ∃ T ∈ G.inTrees a, ∀ e ∈ T, 0 < G.weight e := by
  classical
  let ok := fun T : Finset E => Set.InjOn G.source T ∧
    ∀ e ∈ T, G.source e ≠ a ∧ 0 < G.weight e ∧
      G.treePath T (G.source e) a
  obtain ⟨T, ht, hm⟩ := exists_max_image (univ.filter ok) card
    ⟨∅, by simp [ok]⟩
  obtain ⟨hd, ha⟩ := (mem_filter.mp ht).2
  refine ⟨T, G.mem_tree.mpr ⟨fun e h => (ha e h).1, hd, ?_⟩, fun e h => (ha e h).2.1⟩
  intro x
  have path := hw x a
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ h _ => h
  | head he hp ih =>
    obtain ⟨e, rfl, rfl, pos⟩ := he
    by_contra hn
    have fresh (j) (hj : j ∈ T) : G.source j ≠ G.source e :=
      fun h => hn (h ▸ (ha j hj).2.2)
    have grow : ok (insert e T) := by
      constructor
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl | hi₁ <;> rcases mem_insert.mp hj with rfl | hj₁
        · rfl
        · exact (fresh j hj₁ hij.symm).elim
        · exact (fresh i hi₁ hij).elim
        · exact hd hi₁ hj₁ hij
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · refine ⟨fun h => hn (fun _ h₀ _ => h ▸ h₀), pos, ?_⟩
        exact fun P h step => ih P (step j (mem_insert_self ..) h)
          (fun i hi => step i (mem_insert_of_mem hi))
      exact ⟨(ha j hj).1, (ha j hj).2.1, fun P h step =>
        (ha j hj).2.2 P h (fun i hi => step i (mem_insert_of_mem hi))⟩
    have hc := hm _ (mem_filter.mpr ⟨mem_univ _, grow⟩)
    rw [card_insert_of_notMem (fun h => fresh e h rfl)] at hc
    exact Nat.not_succ_le_self _ hc

/-- A single positive summand suffices in the presence of zero-rate channels. -/
theorem treeWeightVec_pos (hn : ∀ e, 0 ≤ G.weight e) (hw : G.StronglyConnected)
    (a : V) : 0 < G.treeWeightVec a := by
  obtain ⟨T, ht, hp⟩ := G.positive_tree hw a
  exact sum_pos' (fun _ _ => prod_nonneg fun e _ => hn e) ⟨T, ht, prod_pos hp⟩

variable [DecidableEq V]

/-- Column generator. A loop cancels within its own summand. -/
def directedLaplacian : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ e, (if G.source e = j then G.weight e else 0) *
    ((Pi.single (G.target e) 1 : V → ℝ) i - (Pi.single (G.source e) 1 : V → ℝ) i)

/-- Evaluation as a sum over labeled transitions. -/
theorem directedLaplacian_mulVec [Fintype V] (x : V → ℝ) (i : V) :
    (G.directedLaplacian *ᵥ x) i = ∑ e, G.weight e * x (G.source e) *
      ((Pi.single (G.target e) 1 : V → ℝ) i - (Pi.single (G.source e) 1 : V → ℝ) i) := by
  simp only [mulVec, dotProduct, directedLaplacian, of_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [ite_mul, mul_right_comm]

end Enumeration

section Exchange

private theorem path_step (h : G.treePath U a (G.source r)) (hr : r ∈ U) :
    G.treePath U a (G.target r) :=
  fun P ha step => step r hr (h P ha step)

private theorem path_trans (h : G.treePath U a b) {c : V} (g : G.treePath U b c) :
    G.treePath U a c := fun P ha step => g P (h P ha step) step

variable [DecidableEq E]

private theorem cut_path (h : G.treePath U a (G.source r)) :
    G.treePath (U.erase r) a (G.source r) := by
  intro P ha step
  by_contra hn
  exact hn (h P ha fun e he hs => step e (mem_erase.mpr
    ⟨fun eq => hn (eq ▸ hs), he⟩) hs)

/-- A tree with a marked extra edge out of its root. -/
private def Marked (U : Finset E) (r : E) :=
  r ∈ U ∧ G.IsRootedInTree (G.source r) (U.erase r)

private theorem augment (h : G.IsRootedInTree (G.source r) T) :
    G.Marked (insert r T) r := by
  exact ⟨mem_insert_self .., by rwa [erase_insert (fun hr => h.sink r hr rfl)]⟩

private theorem marked_det (h : G.Marked U r) : Set.InjOn G.source U := by
  intro i hi j hj eq
  by_cases ir : i = r
  · subst i
    exact (by_contra fun hjr => h.2.sink j (mem_erase.mpr
      ⟨Ne.symm hjr, hj⟩) eq.symm)
  by_cases jr : j = r
  · exact (h.2.sink i (mem_erase.mpr ⟨ir, hi⟩) (eq.trans (congrArg _ jr))).elim
  exact h.2.det (mem_erase.mpr ⟨ir, hi⟩) (mem_erase.mpr ⟨jr, hj⟩) eq

private theorem reroot (h : G.Marked U r) (hs : s ∈ U)
    (p : G.treePath U (G.source r) (G.source s)) : G.Marked U s := by
  refine ⟨hs,
    fun e he eq => (mem_erase.mp he).1 (G.marked_det h (mem_of_mem_erase he) hs eq),
    (G.marked_det h).mono (erase_subset _ _), ?_⟩
  intro x
  apply G.cut_path
  apply G.path_trans _ p
  exact fun P h₀ step => h.2.span x P h₀
    (fun e he => step e (mem_of_mem_erase he))

private theorem outgoing (h : G.Marked U r) :
    ∃ s ∈ U, G.source s = G.target r := by
  by_contra hn
  have eq := h.2.span (G.target r) (· = G.target r) rfl
    (fun e he eq => (hn ⟨e, mem_of_mem_erase he, eq⟩).elim)
  exact hn ⟨r, h.1, eq⟩

private theorem incoming (h : G.Marked U s) :
    ∃ r, G.Marked U r ∧ G.target r = G.source s := by
  let P := fun x => ∃ r ∈ U, G.treePath U (G.source s) (G.source r) ∧ G.target r = x
  have start : P (G.target s) := ⟨s, h.1, fun _ h _ => h, rfl⟩
  have step (e) (he : e ∈ U.erase s) (hp : P (G.source e)) : P (G.target e) := by
    obtain ⟨j, hj, p, eq⟩ := hp
    exact ⟨e, mem_of_mem_erase he, eq ▸ G.path_step p hj, rfl⟩
  obtain ⟨r, hr, p, eq⟩ := h.2.span (G.target s) P start step
  exact ⟨r, G.reroot h hr p, eq⟩

private theorem first_step (h : G.Marked U s) (he : r ∈ U.erase s)
    (p : G.treePath (U.erase s) (G.source r) a) :
    G.source r = a ∨ G.treePath (U.erase s) (G.target r) a := by
  apply p (fun x => G.source r = x ∨ G.treePath (U.erase s) (G.target r) x) (.inl rfl)
  intro e he' hx
  rcases hx with eq | hx
  · rw [G.marked_det h (mem_of_mem_erase he) (mem_of_mem_erase he') eq]
    exact .inr fun _ h _ => h
  exact .inr (G.path_step hx he')

private theorem incoming_unique (h : G.Marked U s) (hr : G.Marked U r)
    {q : E} (hq : G.Marked U q) (er : G.target r = G.source s)
    (eq : G.target q = G.source s) : r = q := by
  by_contra ne
  let reach := G.treePath (U.erase s)
  have fromNext (j) (hj : G.Marked U j) : reach (G.target s) (G.source j) := by
    apply hj.2.span (G.target s) (reach (G.target s)) (fun _ h _ => h)
    · intro e he hp
      by_cases es : e = s
      · subst e
        exact fun _ h _ => h
      exact G.path_step hp (mem_erase.mpr ⟨es, mem_of_mem_erase he⟩)
  have stop (x) (p : reach (G.source s) x) : x = G.source s :=
    p (· = G.source s) rfl (fun e he heq => (h.2.sink e he heq).elim)
  let P := fun x => reach x (G.source r) ∧ reach x (G.source q)
  have step (e) (he : e ∈ U.erase s) (hp : P (G.source e)) : P (G.target e) := by
    have advance (i j) (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j)
        (ei : G.target i = G.source s) (ej : G.target j = G.source s)
        (pi : reach (G.source e) (G.source i)) (pj : reach (G.source e) (G.source j)) :
        reach (G.target e) (G.source i) := by
      rcases G.first_step h he pi with h₁ | h₁
      · have ee := G.marked_det h (mem_of_mem_erase he) hi h₁
        subst i
        rcases G.first_step h he pj with h₂ | h₂
        · exact (ij (G.marked_det h (mem_of_mem_erase he) hj h₂)).elim
        rw [ei] at h₂
        have js := G.marked_det h hj h.1 (stop _ h₂)
        subst j
        have p := fromNext r hr
        have p' := fromNext q hq
        rw [ej] at p p'
        exact (ne (G.marked_det h hr.1 hq.1 ((stop _ p).trans (stop _ p').symm))).elim
      exact h₁
    exact ⟨advance r q hr.1 hq.1 ne er eq hp.1 hp.2,
      advance q r hq.1 hr.1 (Ne.symm ne) eq er hp.2 hp.1⟩
  obtain ⟨pr, pq⟩ := h.2.span (G.target s) P ⟨fromNext _ hr, fromNext _ hq⟩ step
  exact ne (G.marked_det h hr.1 hq.1 ((stop _ pr).trans (stop _ pq).symm))

private abbrev Pair (E : Type*) := Σ _ : E, Finset E

private def full (p : Pair E) := insert p.1 p.2

variable [Fintype E] [DecidableEq V]

private def pairs (f : E → V) (a : V) : Finset (Pair E) :=
  (univ.filter (fun r => f r = a)).sigma fun r => G.inTrees (G.source r)

omit [DecidableEq E] in
private theorem mem_pairs {p : Pair E} {f : E → V} :
    p ∈ G.pairs f a ↔ f p.1 = a ∧ G.IsRootedInTree (G.source p.1) p.2 := by
  simp [pairs, mem_tree]

private theorem restore {p : Pair E} {f : E → V} (h : p ∈ G.pairs f a) :
    (full p).erase p.1 = p.2 :=
  erase_insert fun hp => (G.mem_pairs.mp h).2.sink _ hp rfl

private theorem pair_eq {p q : Pair E} {f : E → V} (hp : p ∈ G.pairs f a)
    (hq : q ∈ G.pairs f a) (hf : full p = full q) (he : p.1 = q.1) : p = q := by
  have ht : p.2 = q.2 := by rw [← G.restore hp, ← G.restore hq, hf, he]
  exact Sigma.ext he (heq_of_eq ht)

/-- Exchange the marked edge with the unique outgoing edge at its target. -/
private theorem swap_exists (a : V) (p : Pair E) (hp : p ∈ G.pairs G.target a) :
    ∃ q ∈ G.pairs G.source a, full q = full p := by
  obtain ⟨eq, ht⟩ := G.mem_pairs.mp hp
  by_cases loop : G.source p.1 = G.target p.1
  · exact ⟨p, G.mem_pairs.mpr ⟨loop.trans eq, ht⟩, rfl⟩
  have h : G.Marked (full p) p.1 := G.augment ht
  obtain ⟨s, hs, es⟩ := G.outgoing h
  have path : G.treePath (full p) (G.source p.1) (G.source s) := by
    rw [es]
    exact G.path_step (fun _ h _ => h) h.1
  have ne : p.1 ≠ s := fun e => loop ((congrArg G.source e).trans es)
  have cut : (full p).erase s = insert p.1 (p.2.erase s) := erase_insert_of_ne ne
  refine ⟨⟨s, insert p.1 (p.2.erase s)⟩, ?_, ?_⟩
  · rw [← cut]
    exact G.mem_pairs.mpr ⟨es.trans eq, (G.reroot h hs path).2⟩
  rw [← cut]
  exact insert_erase hs

/-- Undo the exchange by removing the unique cycle edge entering the root. -/
private theorem inverse_exists (a : V) (p : Pair E) (hp : p ∈ G.pairs G.source a) :
    ∃ q ∈ G.pairs G.target a, full q = full p := by
  obtain ⟨eq, ht⟩ := G.mem_pairs.mp hp
  by_cases loop : G.target p.1 = G.source p.1
  · exact ⟨p, G.mem_pairs.mpr ⟨loop.trans eq, ht⟩, rfl⟩
  obtain ⟨r, hr, er⟩ := G.incoming (G.augment ht)
  exact ⟨⟨r, (full p).erase r⟩, G.mem_pairs.mpr ⟨er.trans eq, hr.2⟩, insert_erase hr.1⟩

omit [DecidableEq E] in
private theorem flux_sum (f : E → V) (a : V) :
    (∑ r, G.weight r * G.treeWeightVec (G.source r) * (Pi.single (f r) 1 : V → ℝ) a) =
      ∑ p ∈ G.pairs f a, G.weight p.1 * ∏ e ∈ p.2, G.weight e := by
  rw [pairs, sum_sigma, sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases eq : f r = a
  · simp [eq, treeWeightVec, mul_sum]
  simp [eq, Ne.symm eq]

omit [DecidableEq E] in
/-- The edge exchange preserves the product on the full set of labels. -/
theorem directedLaplacian_treeWeightVec [Fintype V] :
    G.directedLaplacian *ᵥ G.treeWeightVec = 0 := by
  classical
  ext a
  rw [G.directedLaplacian_mulVec]
  simp only [Pi.zero_apply, mul_sub, sum_sub_distrib, sub_eq_zero, G.flux_sum]
  choose i hi fi using G.swap_exists a
  choose j hj fj using G.inverse_exists a
  refine sum_bij' i j hi hj ?_ ?_ ?_
  · intro p hp
    have hf := (fj _ (hi p hp)).trans (fi p hp)
    apply G.pair_eq (hj _ (hi p hp)) hp hf
    have hs : G.Marked (full p) (i p hp).1 := fi p hp ▸
      G.augment (G.mem_pairs.mp (hi p hp)).2
    have hr : G.Marked (full p) (j _ (hi p hp)).1 := hf ▸
      G.augment (G.mem_pairs.mp (hj _ (hi p hp))).2
    exact G.incoming_unique hs hr (G.augment (G.mem_pairs.mp hp).2)
      ((G.mem_pairs.mp (hj _ (hi p hp))).1.trans (G.mem_pairs.mp (hi p hp)).1.symm)
      ((G.mem_pairs.mp hp).1.trans (G.mem_pairs.mp (hi p hp)).1.symm)
  · intro p hp
    have hf := (fi _ (hj p hp)).trans (fj p hp)
    apply G.pair_eq (hi _ (hj p hp)) hp hf
    apply G.marked_det (G.augment (G.mem_pairs.mp hp).2) _ (mem_insert_self ..)
    · exact (G.mem_pairs.mp (hi _ (hj p hp))).1.trans (G.mem_pairs.mp hp).1.symm
    · change _ ∈ full p
      rw [← hf]
      exact mem_insert_self ..
  · intro p hp
    have prod {f : E → V} (q) (hq : q ∈ G.pairs f a) :
        (∏ e ∈ full q, G.weight e) = G.weight q.1 * ∏ e ∈ q.2, G.weight e :=
      prod_insert (fun h => (G.mem_pairs.mp hq).2.sink _ h rfl)
    rw [← prod p hp, ← prod _ (hi p hp), fi]

end Exchange

end DirectedGraph

section Generator

variable [Fintype V] {Q : Matrix V V ℝ}

/-- The pair labels include zero-rate channels. Diagonal entries encode holding rates. -/
def generatorGraph [DecidableEq V] (Q : Matrix V V ℝ) : DirectedGraph V (V × V) :=
  ⟨Prod.fst, Prod.snd, fun p => if p.1 = p.2 then 0 else Q p.1 p.2⟩

/-- The directed column convention is the transpose of a row generator. -/
theorem generatorGraph_laplacian [DecidableEq V] (h : ∀ i, ∑ j, Q i j = 0) :
    (generatorGraph Q).directedLaplacian = Qᵀ := by
  ext i j
  rw [DirectedGraph.directedLaplacian, of_apply, Fintype.sum_prod_type]
  change (∑ a, ∑ b, (if a = j then (if a = b then 0 else Q a b) else 0) *
    ((Pi.single b 1 : V → ℝ) i - (Pi.single a 1 : V → ℝ) i)) = Q j i
  rw [sum_eq_single j]
  · simp only [↓reduceIte]
    calc
      _ = ∑ b, Q j b * ((Pi.single b 1 : V → ℝ) i - (Pi.single j 1 : V → ℝ) i) := by
        apply sum_congr rfl
        intro b _
        by_cases eq : j = b <;> simp [eq]
      _ = _ := by simp [mul_sub, sum_sub_distrib, h, Pi.single_apply]
  · intro a _ ne
    simp [ne]
  · simp

/-- Positive-rate paths suffice for positivity, even for sparse generators. -/
theorem generator_treeWeight_pos [DecidableEq V]
    (hn : ∀ ⦃i j⦄, i ≠ j → 0 ≤ Q i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j) (i : V) :
    0 < (generatorGraph Q).treeWeightVec i := by
  refine DirectedGraph.treeWeightVec_pos _ ?_ ?_ i
  · rintro ⟨a, b⟩
    by_cases eq : a = b
    · simp [generatorGraph, eq]
    simpa [generatorGraph, eq] using hn eq
  intro a b
  induction hc a b with
  | refl => exact .refl
  | @tail j k _ hk ih =>
    by_cases eq : j = k
    · exact eq ▸ ih
    exact ih.tail ⟨(j, k), rfl, rfl, by simpa [generatorGraph, eq] using hk⟩

/-- At a minimum of the density relative to a positive stationary law,
the excess vanishes and this zero propagates backwards along every positive edge. -/
theorem stationary_proportional [Nonempty V]
    (hn : ∀ ⦃i j⦄, i ≠ j → 0 ≤ Q i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j)
    {p x : V → ℝ} (hp : ∀ i, 0 < p i) (hpk : p ᵥ* Q = 0) (hx : x ᵥ* Q = 0) :
    ∃ c : ℝ, x = c • p := by
  obtain ⟨m, _, hm⟩ := exists_min_image univ (fun i => x i / p i) univ_nonempty
  let c := x m / p m
  let y := x - c • p
  have pos (i) : 0 ≤ y i := sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (hm i (mem_univ i)))
  have ker : y ᵥ* Q = 0 := by simp [y, sub_vecMul, smul_vecMul, hx, hpk]
  have prop (i j) (he : 0 < Q i j) (hj : y j = 0) : y i = 0 := by
    have nonneg (k) (_ : k ∈ univ) : 0 ≤ y k * Q k j := by
      by_cases eq : k = j
      · simp [eq, hj]
      exact mul_nonneg (pos k) (hn eq)
    have hz := (sum_eq_zero_iff_of_nonneg nonneg).mp (congrFun ker j) i (mem_univ i)
    exact (mul_eq_zero.mp hz).resolve_right he.ne'
  refine ⟨c, sub_eq_zero.mp (show y = 0 from funext fun i => ?_)⟩
  change y i = 0
  induction hc i m using Relation.ReflTransGen.head_induction_on with
  | refl => simp [y, c, div_mul_cancel₀ _ (hp m).ne']
  | head he _ ih => exact prop _ _ he ih

/-- An irreducible finite generator has a unique normalized stationary distribution.
The witness is the vector of directed tree weights divided by its total mass. -/
theorem stationary_unique_of_irreducible [Nonempty V]
    (hs : ∀ i, ∑ j, Q i j = 0) (hn : ∀ ⦃i j⦄, i ≠ j → 0 ≤ Q i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j) :
    ∃! p : V → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ p ᵥ* Q = 0 := by
  classical
  let w := (generatorGraph Q).treeWeightVec
  have hw : ∀ i, 0 < w i := generator_treeWeight_pos hn hc
  have hk : w ᵥ* Q = 0 := by
    rw [← mulVec_transpose, ← generatorGraph_laplacian hs]
    exact DirectedGraph.directedLaplacian_treeWeightVec _
  let z := ∑ i, w i
  have hz : 0 < z := sum_pos (fun i _ => hw i) univ_nonempty
  let p := z⁻¹ • w
  have hp (i) : 0 < p i := mul_pos (inv_pos.mpr hz) (hw i)
  have hsum : ∑ i, p i = 1 := by
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hz.ne'
  have hpk : p ᵥ* Q = 0 := by simp [p, smul_vecMul, hk]
  refine ⟨p, ⟨hp, hsum, hpk⟩, ?_⟩
  rintro x ⟨_, hnorm, hx⟩
  obtain ⟨c, rfl⟩ := stationary_proportional hn hc hp hpk hx
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hsum, mul_one] at hnorm
  rw [hnorm, one_smul]

end Generator

/-- Replace each undirected label by two opposite unit-rate channels. -/
def symmetricDirected (G : MatrixTree.Graph V E) : DirectedGraph V (E ⊕ E) :=
  ⟨Sum.elim G.tail G.head, Sum.elim G.head G.tail, fun _ => 1⟩

/-- The generator sign is opposite to the positive semidefinite graph Laplacian. -/
theorem symmetricDirected_laplacian [Fintype E] [DecidableEq V] (G : MatrixTree.Graph V E) :
    (symmetricDirected G).directedLaplacian = -G.laplacian := by
  ext i j
  change _ = -(G.laplacian i j)
  simp only [DirectedGraph.directedLaplacian, symmetricDirected, of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, MatrixTree.Graph.laplacian, Matrix.mul_apply,
    Matrix.transpose_apply, MatrixTree.Graph.incidence, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Pi.single_apply, eq_comm (a := G.tail e) (b := j), eq_comm (a := G.head e) (b := j)]
  ring

/-- The undirected kernel characterization equates root weights across each edge. -/
theorem symmetricDirected_treeWeight [Finite V] [Fintype E] (G : MatrixTree.Graph V E)
    (e : E) : (symmetricDirected G).treeWeightVec (G.tail e) =
      (symmetricDirected G).treeWeightVec (G.head e) := by
  classical
  let := Fintype.ofFinite V
  apply (MatrixTree.laplacian_kernel_iff G _).mp _ e
  have h := (symmetricDirected G).directedLaplacian_treeWeightVec
  rw [symmetricDirected_laplacian, neg_mulVec, neg_eq_zero] at h
  exact h

open Chemlib.Foundations.Units

/-- At tree equilibrium, total incoming and outgoing jump rates agree at each vertex. -/
theorem transitionRate_balance [Finite V] [Fintype E] [DecidableEq V]
    (s t : E → V) (k : E → Quantity Frequency) (i : V) :
    let G : DirectedGraph V E := ⟨s, t, fun e => (k e).value⟩
    (∑ e, if t e = i then G.treeWeightVec (s e) • k e else 0) =
      ∑ e, if s e = i then G.treeWeightVec (s e) • k e else 0 := by
  intro G
  let := Fintype.ofFinite V
  have h := congrFun G.directedLaplacian_treeWeightVec i
  rw [G.directedLaplacian_mulVec, Pi.zero_apply] at h
  apply Quantity.ext
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero, Pi.single_apply, mul_ite, mul_one,
    mul_zero] at h
  let val : Quantity Frequency →+ ℝ := ⟨⟨Quantity.value, rfl⟩, fun _ _ => rfl⟩
  change val _ = val _
  rw [map_sum, map_sum]
  simpa [G, val, apply_ite Quantity.value, eq_comm, mul_comm] using h

end Chemlib.Foundations.DirectedMatrixTree

open Chemlib.Foundations

variable {V E : Type*}

/-- Orient each simple edge once, toward its larger endpoint. -/
def SimpleGraph.toMatrixTreeGraph [LinearOrder V] (G : SimpleGraph V) :
    MatrixTree.Graph V {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2} :=
  ⟨fun p => p.val.1, fun p => p.val.2⟩

namespace Chemlib.Foundations.MatrixTree.Graph

/-- A reversible conversion needs no loops and no repeated unordered endpoint pairs. -/
structure SimpleLoopless (G : MatrixTree.Graph V E) : Prop where
  /-- An edge joins distinct vertices. -/
  distinct : ∀ e, G.tail e ≠ G.head e
  /-- An unordered pair identifies at most one label. -/
  unique : ∀ e f, (G.tail e = G.tail f ∧ G.head e = G.head f) ∨
    (G.tail e = G.head f ∧ G.head e = G.tail f) → e = f

/-- Forget the chosen orientation of a simple loopless labeled graph. -/
def toSimpleGraph (G : MatrixTree.Graph V E) (h : G.SimpleLoopless) : SimpleGraph V where
  Adj i j := ∃ e, (G.tail e = i ∧ G.head e = j) ∨ (G.tail e = j ∧ G.head e = i)
  symm := ⟨by rintro i j ⟨e, he⟩; exact ⟨e, he.symm⟩⟩
  loopless := ⟨by
    rintro i ⟨e, he | he⟩ <;> exact h.distinct e (he.1.trans he.2.symm)⟩

/-- Each adjacency in the reverse conversion recovers a unique original label. -/
theorem toSimpleGraph_adj_iff (G : MatrixTree.Graph V E) (h : G.SimpleLoopless) (i j : V) :
    (G.toSimpleGraph h).Adj i j ↔
      ∃! e, (G.tail e = i ∧ G.head e = j) ∨ (G.tail e = j ∧ G.head e = i) := by
  refine ⟨?_, fun he => he.exists⟩
  rintro ⟨e, he⟩
  refine ⟨e, he, fun f hf => h.unique f e ?_⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf
  exact hf.symm

/-- Orienting by a linear order introduces neither duplicate labels nor loops. -/
theorem simpleLoopless_of_simple [LinearOrder V] (G : SimpleGraph V) :
    G.toMatrixTreeGraph.SimpleLoopless := by
  refine ⟨fun e => e.property.1.ne, ?_⟩
  rintro ⟨⟨a, b⟩, h, _⟩ ⟨⟨c, d⟩, k, _⟩ (⟨ac, bd⟩ | ⟨ad, bc⟩)
  · exact Subtype.ext (Prod.ext ac bd)
  · change a = d at ad
    change b = c at bc
    exact (h.not_ge (by simpa [← ad, ← bc] using k.le)).elim

/-- The orientation is forgotten exactly, without changing adjacency. -/
theorem toSimpleGraph_of_simple [LinearOrder V] (G : SimpleGraph V) :
    G.toMatrixTreeGraph.toSimpleGraph (simpleLoopless_of_simple G) = G := by
  ext i j
  constructor
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact e.property.2
    · exact e.property.2.symm
  intro h
  rcases lt_or_gt_of_ne h.ne with lt | gt
  · exact ⟨⟨(i, j), lt, h⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨⟨(j, i), gt, h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

end Chemlib.Foundations.MatrixTree.Graph

end

set_option linter.hashCommand false in
#lint only docBlame
