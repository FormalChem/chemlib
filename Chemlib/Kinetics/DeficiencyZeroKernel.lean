module

public import Chemlib.Kinetics.DeficiencyZeroTheorem

/-! # Kirchhoff weights and the deficiency-zero lift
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

namespace Chemlib.Kinetics.ReactionNetwork

noncomputable section

open Finset LinearMap

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
  {k : Rates R} {a b : C} {T U : Finset R} {r s : R}

/-- Reachability using only the selected reaction labels, by forward closure. -/
def treePath (T : Finset R) (a b : C) : Prop :=
  ∀ P : C → Prop, P a → (∀ e ∈ T, P (N.source e) → P (N.target e)) → P b

private theorem stay (e : R) :
    N.linkageClassOf (N.source e) = N.linkageClassOf (N.target e) :=
  Quotient.sound (.rel _ _ ⟨e, rfl, rfl⟩)

/-- A directed spanning tree on the linkage class of its sink. -/
structure IsInTree (a : C) (T : Finset R) : Prop where
  /-- All selected reactions belong to the class. -/
  linked : ∀ e ∈ T, N.linkageClassOf (N.source e) = N.linkageClassOf a
  /-- The root has no outgoing edge. -/
  sink : ∀ e ∈ T, N.source e ≠ a
  /-- Outgoing labels are unique. -/
  det : Set.InjOn N.source T
  /-- Every vertex in the class reaches the root. -/
  span : ∀ x, N.linkageClassOf x = N.linkageClassOf a → N.treePath T x a

/-- Finite enumeration retaining parallel channels as separate labels. -/
def inTrees (a : C) : Finset (Finset R) := by
  classical
  exact univ.filter (N.IsInTree a)

/-- Kirchhoff's sum of products of edge rates. -/
def treeWeight (k : Rates R) (a : C) := ∑ T ∈ N.inTrees a, ∏ e ∈ T, k e

private theorem mem_tree : T ∈ N.inTrees a ↔ N.IsInTree a T := by
  classical
  simp [inTrees]

private theorem linked_path (hw : N.IsWeaklyReversible)
    (h : N.linkageClassOf a = N.linkageClassOf b) : N.Reaches a b := by
  have he : Relation.EqvGen N.HasEdge a b := Quotient.exact h
  suffices N.Reaches a b ∧ N.Reaches b a from this.1
  clear h
  induction he with
  | rel x y h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨.single ⟨e, rfl, rfl⟩, hw e⟩
  | refl => exact ⟨.refl, .refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ⟨ih.1.trans ij.1, ij.2.trans ih.2⟩

/-- Grow a maximal partial tree by adjoining any edge entering its basin. -/
theorem inTrees_nonempty (hw : N.IsWeaklyReversible) (a : C) : (N.inTrees a).Nonempty := by
  classical
  let ok := fun T : Finset R => Set.InjOn N.source T ∧
    ∀ e ∈ T, N.source e ≠ a ∧ N.linkageClassOf (N.source e) = N.linkageClassOf a ∧
      N.treePath T (N.source e) a
  obtain ⟨T, ht, hm⟩ := exists_max_image (univ.filter ok) card
    ⟨∅, by simp [ok]⟩
  obtain ⟨hd, ha⟩ := (mem_filter.mp ht).2
  refine ⟨T, N.mem_tree.mpr ⟨fun e h => (ha e h).2.1, fun e h => (ha e h).1, hd, ?_⟩⟩
  intro x hx
  have path := N.linked_path hw hx
  clear hx
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ h _ => h
  | head he hp ih =>
    obtain ⟨e, rfl, rfl⟩ := he
    by_contra hn
    have fresh (j) (hj : j ∈ T) : N.source j ≠ N.source e :=
      fun h => hn (h ▸ (ha j hj).2.2)
    have hl := ih (fun y => N.linkageClassOf (N.target e) = N.linkageClassOf y)
      rfl (fun j _ h => h.trans (N.stay j))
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
      · refine ⟨fun h => hn (fun _ h₀ _ => h ▸ h₀), (N.stay j).trans hl, ?_⟩
        exact fun P h step => ih P (step j (mem_insert_self ..) h)
          (fun i hi => step i (mem_insert_of_mem hi))
      exact ⟨(ha j hj).1, (ha j hj).2.1, fun P h step =>
        (ha j hj).2.2 P h (fun i hi => step i (mem_insert_of_mem hi))⟩
    have hc := hm _ (mem_filter.mpr ⟨mem_univ _, grow⟩)
    rw [card_insert_of_notMem (fun h => fresh e h rfl)] at hc
    exact Nat.not_succ_le_self _ hc

/-- Isolated complexes contribute exactly the empty product. -/
theorem isolated_tree (ha : a ∉ N.reactionEndpoints)
    (k : Rates R) : N.inTrees a = {∅} ∧ N.treeWeight k a = 1 := by
  have only (T) (ht : T ∈ N.inTrees a) : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := (N.mem_tree.mp ht).span _ ((N.mem_tree.mp ht).linked e he)
    exact ha (h (· ∈ N.reactionEndpoints)
      (mem_union_left _ (mem_image_of_mem _ (mem_univ e)))
      (fun j _ _ => mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
  have fixed (x y) (h : Relation.EqvGen N.HasEdge x y) : x = a ↔ y = a := by
    induction h with
    | rel x y h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact iff_of_false
        (fun eq => ha (eq ▸ mem_union_left _ (mem_image_of_mem N.source (mem_univ e))))
        (fun eq => ha (eq ▸ mem_union_right _ (mem_image_of_mem N.target (mem_univ e))))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  have ht : ∅ ∈ N.inTrees a := by
    refine N.mem_tree.mpr ⟨by simp, by simp, by simp, ?_⟩
    intro x hx
    rw [(fixed x a (Quotient.exact hx)).mpr rfl]
    exact fun _ h _ => h
  have eq := eq_singleton_iff_unique_mem.mpr ⟨ht, only⟩
  exact ⟨eq, by simp [treeWeight, eq]⟩

/-- Positive rates give strictly positive tree weights at every root. -/
theorem treeWeight_pos (hk : PosRates k) (hw : N.IsWeaklyReversible) (a : C) :
    0 < N.treeWeight k a :=
  sum_pos (fun _ _ => prod_pos fun e _ => hk e) (N.inTrees_nonempty hw a)

private theorem path_step (h : N.treePath U a (N.source r)) (hr : r ∈ U) :
    N.treePath U a (N.target r) :=
  fun P ha step => step r hr (h P ha step)

private theorem path_trans (h : N.treePath U a b) {c : C} (g : N.treePath U b c) :
    N.treePath U a c := fun P ha step => g P (h P ha step) step

private theorem cut_path (h : N.treePath U a (N.source r)) :
    N.treePath (U.erase r) a (N.source r) := by
  intro P ha step
  by_contra hn
  exact hn (h P ha fun e he hs => step e (mem_erase.mpr
    ⟨fun eq => hn (eq ▸ hs), he⟩) hs)

/-- A tree with a marked extra reaction out of its root. -/
private def Marked (U : Finset R) (r : R) :=
  r ∈ U ∧ N.IsInTree (N.source r) (U.erase r)

private theorem augment (h : N.IsInTree (N.source r) T) :
    N.Marked (insert r T) r := by
  exact ⟨mem_insert_self .., by rwa [erase_insert (fun hr => h.sink r hr rfl)]⟩

private theorem marked_det (h : N.Marked U r) : Set.InjOn N.source U := by
  intro i hi j hj eq
  by_cases ir : i = r
  · subst i
    exact (by_contra fun hjr => h.2.sink j (mem_erase.mpr
      ⟨Ne.symm hjr, hj⟩) eq.symm)
  by_cases jr : j = r
  · exact (h.2.sink i (mem_erase.mpr ⟨ir, hi⟩) (eq.trans (congrArg _ jr))).elim
  exact h.2.det (mem_erase.mpr ⟨ir, hi⟩) (mem_erase.mpr ⟨jr, hj⟩) eq

private theorem reroot (h : N.Marked U r) (hs : s ∈ U)
    (p : N.treePath U (N.source r) (N.source s)) : N.Marked U s := by
  have hl (e) (he : e ∈ U) : N.linkageClassOf (N.source e) = N.linkageClassOf (N.source r) := by
    by_cases eq : e = r
    · rw [eq]
    exact h.2.linked e (mem_erase.mpr ⟨eq, he⟩)
  refine ⟨hs, fun e he => (hl e (mem_of_mem_erase he)).trans (hl s hs).symm,
    fun e he eq => (mem_erase.mp he).1 (N.marked_det h (mem_of_mem_erase he) hs eq),
    (N.marked_det h).mono (erase_subset _ _), ?_⟩
  intro x hx
  apply N.cut_path
  apply N.path_trans _ p
  exact fun P h₀ step => h.2.span x (hx.trans (hl s hs)) P h₀
    (fun e he => step e (mem_of_mem_erase he))

private theorem outgoing (h : N.Marked U r) :
    ∃ s ∈ U, N.source s = N.target r := by
  by_contra hn
  have eq := h.2.span (N.target r) (N.stay r).symm (· = N.target r) rfl
    (fun e he eq => (hn ⟨e, mem_of_mem_erase he, eq⟩).elim)
  exact hn ⟨r, h.1, eq⟩

private theorem incoming (h : N.Marked U s) :
    ∃ r, N.Marked U r ∧ N.target r = N.source s := by
  let P := fun x => ∃ r ∈ U, N.treePath U (N.source s) (N.source r) ∧ N.target r = x
  have start : P (N.target s) := ⟨s, h.1, fun _ h _ => h, rfl⟩
  have step (e) (he : e ∈ U.erase s) (hp : P (N.source e)) : P (N.target e) := by
    obtain ⟨j, hj, p, eq⟩ := hp
    exact ⟨e, mem_of_mem_erase he, eq ▸ N.path_step p hj, rfl⟩
  obtain ⟨r, hr, p, eq⟩ := h.2.span _ (N.stay s).symm P start step
  exact ⟨r, N.reroot h hr p, eq⟩

private theorem first_step (h : N.Marked U s) (he : r ∈ U.erase s)
    (p : N.treePath (U.erase s) (N.source r) a) :
    N.source r = a ∨ N.treePath (U.erase s) (N.target r) a := by
  apply p (fun x => N.source r = x ∨ N.treePath (U.erase s) (N.target r) x) (.inl rfl)
  intro e he' hx
  rcases hx with eq | hx
  · rw [N.marked_det h (mem_of_mem_erase he) (mem_of_mem_erase he') eq]
    exact .inr fun _ h _ => h
  exact .inr (N.path_step hx he')

private theorem incoming_unique (h : N.Marked U s) (hr : N.Marked U r)
    {q : R} (hq : N.Marked U q) (er : N.target r = N.source s)
    (eq : N.target q = N.source s) : r = q := by
  by_contra ne
  let reach := N.treePath (U.erase s)
  have fromNext (j) (hj : N.Marked U j) : reach (N.target s) (N.source j) := by
    apply hj.2.span (N.target s) _ (reach (N.target s)) (fun _ h _ => h)
    · intro e he hp
      by_cases es : e = s
      · subst e
        exact fun _ h _ => h
      exact N.path_step hp (mem_erase.mpr ⟨es, mem_of_mem_erase he⟩)
    · have link : N.linkageClassOf (N.source s) = N.linkageClassOf (N.source j) := by
        by_cases sj : s = j
        · rw [sj]
        exact hj.2.linked _ (mem_erase.mpr ⟨sj, h.1⟩)
      exact (N.stay s).symm.trans link
  have stop (x) (p : reach (N.source s) x) : x = N.source s :=
    p (· = N.source s) rfl (fun e he heq => (h.2.sink e he heq).elim)
  let P := fun x => reach x (N.source r) ∧ reach x (N.source q)
  have step (e) (he : e ∈ U.erase s) (hp : P (N.source e)) : P (N.target e) := by
    have advance (i j) (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j)
        (ei : N.target i = N.source s) (ej : N.target j = N.source s)
        (pi : reach (N.source e) (N.source i)) (pj : reach (N.source e) (N.source j)) :
        reach (N.target e) (N.source i) := by
      rcases N.first_step h he pi with h₁ | h₁
      · have ee := N.marked_det h (mem_of_mem_erase he) hi h₁
        subst i
        rcases N.first_step h he pj with h₂ | h₂
        · exact (ij (N.marked_det h (mem_of_mem_erase he) hj h₂)).elim
        rw [ei] at h₂
        have js := N.marked_det h hj h.1 (stop _ h₂)
        subst j
        have p := fromNext r hr
        have p' := fromNext q hq
        rw [ej] at p p'
        exact (ne (N.marked_det h hr.1 hq.1 ((stop _ p).trans (stop _ p').symm))).elim
      exact h₁
    exact ⟨advance r q hr.1 hq.1 ne er eq hp.1 hp.2,
      advance q r hq.1 hr.1 (Ne.symm ne) eq er hp.2 hp.1⟩
  obtain ⟨pr, pq⟩ := h.2.span _ (N.stay s).symm P ⟨fromNext _ hr, fromNext _ hq⟩ step
  exact ne (N.marked_det h hr.1 hq.1 ((stop _ pr).trans (stop _ pq).symm))

private abbrev Pair (R : Type*) := Σ _ : R, Finset R

private def full (p : Pair R) := insert p.1 p.2

private def pairs (f : R → C) (a : C) : Finset (Pair R) :=
  (univ.filter (fun r => f r = a)).sigma fun r => N.inTrees (N.source r)

private theorem mem_pairs {p : Pair R} {f : R → C} :
    p ∈ N.pairs f a ↔ f p.1 = a ∧ N.IsInTree (N.source p.1) p.2 := by
  simp [pairs, mem_tree]

private theorem restore {p : Pair R} {f : R → C} (h : p ∈ N.pairs f a) :
    (full p).erase p.1 = p.2 :=
  erase_insert fun hp => (N.mem_pairs.mp h).2.sink _ hp rfl

private theorem pair_eq {p q : Pair R} {f : R → C} (hp : p ∈ N.pairs f a)
    (hq : q ∈ N.pairs f a) (hf : full p = full q) (he : p.1 = q.1) : p = q := by
  have ht : p.2 = q.2 := by rw [← N.restore hp, ← N.restore hq, hf, he]
  exact Sigma.ext he (heq_of_eq ht)

/-- Exchange the marked edge with the unique outgoing edge at its target. -/
private theorem swap_exists (a : C) (p : Pair R) (hp : p ∈ N.pairs N.target a) :
    ∃ q ∈ N.pairs N.source a, full q = full p := by
  obtain ⟨eq, ht⟩ := N.mem_pairs.mp hp
  by_cases loop : N.source p.1 = N.target p.1
  · exact ⟨p, N.mem_pairs.mpr ⟨loop.trans eq, ht⟩, rfl⟩
  have h : N.Marked (full p) p.1 := N.augment ht
  obtain ⟨s, hs, es⟩ := N.outgoing h
  have path : N.treePath (full p) (N.source p.1) (N.source s) := by
    rw [es]
    exact N.path_step (fun _ h _ => h) h.1
  have ne : p.1 ≠ s := fun e => loop ((congrArg N.source e).trans es)
  have cut : (full p).erase s = insert p.1 (p.2.erase s) := erase_insert_of_ne ne
  refine ⟨⟨s, insert p.1 (p.2.erase s)⟩, ?_, ?_⟩
  · rw [← cut]
    exact N.mem_pairs.mpr ⟨es.trans eq, (N.reroot h hs path).2⟩
  rw [← cut]
  exact insert_erase hs

/-- Undo the exchange by removing the unique cycle edge entering the root. -/
private theorem inverse_exists (a : C) (p : Pair R) (hp : p ∈ N.pairs N.source a) :
    ∃ q ∈ N.pairs N.target a, full q = full p := by
  obtain ⟨eq, ht⟩ := N.mem_pairs.mp hp
  by_cases loop : N.target p.1 = N.source p.1
  · exact ⟨p, N.mem_pairs.mpr ⟨loop.trans eq, ht⟩, rfl⟩
  obtain ⟨r, hr, er⟩ := N.incoming (N.augment ht)
  exact ⟨⟨r, (full p).erase r⟩, N.mem_pairs.mpr ⟨er.trans eq, hr.2⟩, insert_erase hr.1⟩

private theorem flux_sum (k : Rates R) (f : R → C) (a : C) :
    (∑ r, k r * N.treeWeight k (N.source r) * (Pi.single (f r) 1 : C → ℝ) a) =
      ∑ p ∈ N.pairs f a, k p.1 * ∏ e ∈ p.2, k e := by
  rw [pairs, sum_sigma, sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases eq : f r = a
  · simp [eq, treeWeight, mul_sum]
  simp [eq, Ne.symm eq]

/-- The edge exchange preserves the product on the full set of labels. -/
theorem laplacian_treeWeight (k : Rates R) : N.laplacian k (N.treeWeight k) = 0 := by
  ext a
  change (∑ r, (k r * N.treeWeight k (N.source r)) • N.incidenceColumn r) a = 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidenceColumn, Pi.sub_apply,
    mul_sub, sum_sub_distrib, sub_eq_zero, N.flux_sum]
  choose i hi fi using N.swap_exists a
  choose j hj fj using N.inverse_exists a
  refine sum_bij' i j hi hj ?_ ?_ ?_
  · intro p hp
    have hf := (fj _ (hi p hp)).trans (fi p hp)
    apply N.pair_eq (hj _ (hi p hp)) hp hf
    have hs : N.Marked (full p) (i p hp).1 := fi p hp ▸
      N.augment (N.mem_pairs.mp (hi p hp)).2
    have hr : N.Marked (full p) (j _ (hi p hp)).1 := hf ▸
      N.augment (N.mem_pairs.mp (hj _ (hi p hp))).2
    exact N.incoming_unique hs hr (N.augment (N.mem_pairs.mp hp).2)
      ((N.mem_pairs.mp (hj _ (hi p hp))).1.trans (N.mem_pairs.mp (hi p hp)).1.symm)
      ((N.mem_pairs.mp hp).1.trans (N.mem_pairs.mp (hi p hp)).1.symm)
  · intro p hp
    have hf := (fi _ (hj p hp)).trans (fj p hp)
    apply N.pair_eq (hi _ (hj p hp)) hp hf
    apply N.marked_det (N.augment (N.mem_pairs.mp hp).2) _ (mem_insert_self ..)
    · exact (N.mem_pairs.mp (hi _ (hj p hp))).1.trans (N.mem_pairs.mp hp).1.symm
    · change _ ∈ full p
      rw [← hf]
      exact mem_insert_self ..
  · intro p hp
    have prod {f : R → C} (q) (hq : q ∈ N.pairs f a) :
        (∏ e ∈ full q, k e) = k q.1 * ∏ e ∈ q.2, k e :=
      prod_insert (fun h => (N.mem_pairs.mp hq).2.sink _ h rfl)
    rw [← prod p hp, ← prod _ (hi p hp), fi]

private theorem lift_log (hd : N.deficiency = 0) (w : C → ℝ) :
    ∃ μ : S → ℝ, ∀ r, μ ⬝ᵥ N.rxnVec r = w (N.target r) - w (N.source r) := by
  let V := range N.incidenceMap
  let f := N.complexMap.domRestrict V
  have hinj : Function.Injective f := injective_domRestrict_iff.mpr
    (disjoint_iff.mpr (by rw [inf_comm]; exact N.deficiency_zero_kernel hd))
  let e := LinearEquiv.ofInjective f hinj
  obtain ⟨W, hw⟩ := (range f).exists_isCompl
  let g := V.subtype.comp (e.symm.toLinearMap.comp ((range f).projectionOnto W hw))
  have left (v : V) : g (f v) = v := by
    change V.subtype (e.symm ((range f).projectionOnto W hw (e v))) = _
    rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]
    rfl
  refine ⟨fun i => w ⬝ᵥ g (Pi.single i 1), fun r => ?_⟩
  have expand (v : S → ℝ) : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have rep (v : S → ℝ) :
      (fun i => w ⬝ᵥ g (Pi.single i 1)) ⬝ᵥ v = w ⬝ᵥ g v := by
    conv_rhs => rw [← expand v, map_sum, dotProduct_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  let v : V := ⟨N.incidenceColumn r, Pi.single r 1, N.incidenceMap_single r⟩
  have eq : f v = N.rxnVec r := N.complexMap_incidenceColumn r
  rw [rep, ← eq, left]
  simp [v, incidenceColumn, dotProduct_sub, dotProduct_single]

omit [DecidableEq S] in
/-- The logarithm of a mass-action monomial is linear in log concentrations. -/
theorem log_monomial_eq {x : S → ℝ} (hx : IsPos x) (y : S → ℕ) :
    Real.log (monomial y x) = (Real.log ∘ x) ⬝ᵥ (fun i => (y i : ℝ)) := by
  rw [monomial, Real.log_prod (fun i _ => (pow_pos (hx i) _).ne')]
  exact sum_congr rfl fun i _ => by rw [Real.log_pow, mul_comm]; rfl

private theorem scale_kernel {z w : C → ℝ} (hz : N.laplacian k z = 0)
    (h : ∀ r, w (N.source r) = w (N.target r)) :
    N.laplacian k (fun a => w a * z a) = 0 := by
  ext a
  have eq := congrFun hz a
  change (∑ r, (k r * z (N.source r)) • N.incidenceColumn r) a = 0 at eq
  change (∑ r, (k r * (w (N.source r) * z (N.source r))) • N.incidenceColumn r) a = 0
  rw [← mul_zero (w a), ← eq, Finset.sum_apply, Finset.sum_apply, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [Pi.smul_apply, smul_eq_mul, incidenceColumn, Pi.sub_apply]
  by_cases hs : N.source r = a
  · rw [hs]; ring
  by_cases ht : N.target r = a
  · rw [h, ht]; ring
  simp [Ne.symm hs, Ne.symm ht]

/-- Deficiency zero lifts the positive Kirchhoff kernel to a complex-balanced state. -/
theorem exists_complexBalanced (hk : PosRates k) (hd : N.deficiency = 0)
    (hw : N.IsWeaklyReversible) : ∃ x, N.IsComplexBalanced k x := by
  let z := N.treeWeight k
  have hz : ∀ a, 0 < z a := N.treeWeight_pos hk hw
  obtain ⟨μ, hμ⟩ := N.lift_log hd (Real.log ∘ z)
  let x := Real.exp ∘ μ
  have hx : IsPos x := fun _ => Real.exp_pos _
  let m := fun a => monomial (N.complexVec a) x
  have hm (a) : 0 < m a := prod_pos fun i _ => pow_pos (hx i) _
  let w := fun a => m a / z a
  have he (r) : w (N.source r) = w (N.target r) := by
    apply Real.log_injOn_pos (div_pos (hm _) (hz _)) (div_pos (hm _) (hz _))
    have logm (a) : Real.log (m a) = μ ⬝ᵥ (fun i => (N.complexVec a i : ℝ)) := by
      unfold m
      rw [log_monomial_eq hx]
      simp [x, Function.comp_def]
    rw [Real.log_div (hm _).ne' (hz _).ne', Real.log_div (hm _).ne' (hz _).ne',
      logm, logm]
    have h := hμ r
    change μ ⬝ᵥ ((fun i => (N.complexVec (N.target r) i : ℝ)) -
      (fun i => (N.complexVec (N.source r) i : ℝ))) = _ at h
    rw [dotProduct_sub] at h
    simp only [Function.comp_apply] at h
    linarith
  have eq : (fun a => w a * z a) = m := funext fun a => div_mul_cancel₀ _ (hz a).ne'
  refine ⟨x, hx, ?_⟩
  change N.laplacian k m = 0
  rw [← eq]
  exact N.scale_kernel (N.laplacian_treeWeight k) he


end

noncomputable section


open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- A complex activity relative to a reference of the same dimension. -/
def relativeActivity (c ref : Quantity Concentration) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (c / ref)

/-- The logarithmic potential in the kernel lift is independent of concentration units. -/
@[chemlib_simp] theorem log_relativeActivity (u : UnitScale) (c ref : Quantity Concentration) :
    Real.log (toUnits u (relativeActivity c ref)) = Real.log (c.value / ref.value) := by
  rw [relativeActivity, toUnits_cast, toUnits_div, dimensionless_ratio_unit_invariant]

/-- Reference scaling recovers the positive concentrations used in the logarithmic lift. -/
@[chemlib_simp] theorem relativeActivity_scale (a : ℝ) (ref : Quantity Concentration)
    (hr : 0 < ref.value) : (relativeActivity (a • ref) ref).value = a := by
  unfold relativeActivity
  chemlib_units

end

end Chemlib.Kinetics.ReactionNetwork

set_option linter.hashCommand false in
#lint only docBlame
