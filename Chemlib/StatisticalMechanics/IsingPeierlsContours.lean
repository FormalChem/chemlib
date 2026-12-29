/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.IsingPeierlsGrid

/-!
# A rooted Peierls walk in any finite square

Follow the oriented boundary until the first repeated edge. The repeated segment
is Eulerian, hence it exhausts the minimal cut. Thus the walk started on this cycle
and every edge occurs once before the return.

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

namespace Chemlib.StatisticalMechanics.IsingPhaseTransition

namespace Peierls

open Finset

variable {L : ℕ} {A : Finset (Site L)}

/-- A step follows the orientation induced by the occupied side. -/
def Follows (A : Finset (Site L)) (e f : Bond L) := head A e = tail A f

/-- Local balance ensures an outgoing continuation. -/
theorem has_next (e : ↥(cut A)) : ∃ f : ↥(cut A), Follows A e f := by
  have h : 0 < ((cut A).filter fun f => head A f = head A e).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨e.property, rfl⟩⟩
  rw [balanced] at h
  obtain ⟨f, hf⟩ := card_pos.mp h
  obtain ⟨hm, he⟩ := mem_filter.mp hf
  exact ⟨⟨f, hm⟩, he.symm⟩

/-- A straight step or a turn onto one of the two perpendicular directions. -/
def turn (A : Finset (Site L)) (e f : Bond L) : Fin 3 :=
  if e.1 = f.1 then 0 else if startSide A f then 1 else 2

/-- An oriented step along the same axis must continue forward. -/
theorem straight {e f : Bond L} (h : Follows A e f) (hd : e.1 = f.1) :
    startSide A f = startSide A e := by
  by_contra hn
  have hb : (!startSide A e) = startSide A f := by grind
  unfold Follows head tail at h
  rw [hb] at h
  exact hn (congrArg (startSide A) (corner_inj hd h).symm)

private theorem decode {B : Finset (Site L)} {e f g : Bond L}
    (he : startSide A e = startSide B e) (hf : Follows A e f) (hg : Follows B e g)
    (ht : turn A e f = turn B e g) : f = g ∧ startSide A f = startSide B g := by
  have hs := straight hf
  have hs' := straight hg
  have hd : f.1 = g.1 ∧ startSide A f = startSide B g := by
    have alt : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
    have := alt e.1 f.1 g.1
    unfold turn at ht
    split_ifs at ht <;> first | contradiction | grind
  refine ⟨corner_inj hd.1 (b := startSide B g) ?_, hd.2⟩
  unfold Follows head tail at hf hg
  rw [he, hd.2] at hf
  exact hf.symm.trans hg

/-- Select the least available direction, preferring straight continuation. -/
theorem least_turn (e : ↥(cut A)) :
    ∃! f : ↥(cut A), Follows A e f ∧
      ∀ g : ↥(cut A), Follows A e g → turn A e f ≤ turn A e g := by
  classical
  let S := univ.filter fun f : ↥(cut A) => Follows A e f
  obtain ⟨g, hg⟩ := has_next e
  obtain ⟨f, hf, hm⟩ := exists_min_image S (fun f => turn A e f)
    ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  have h := (mem_filter.mp hf).2
  have hmin (k : ↥(cut A)) (hk : Follows A e k) : turn A e f ≤ turn A e k :=
    hm k (mem_filter.mpr ⟨mem_univ _, hk⟩)
  refine ⟨f, ⟨h, hmin⟩, fun k hk => Subtype.ext ?_⟩
  exact (decode rfl hk.1 h (le_antisymm (hk.2 f h) (hmin k hk.1))).1

/-- Fix a single outgoing edge for each incoming edge. -/
def nextEdge (e : ↥(cut A)) := (least_turn e).exists.choose

/-- Successive edges meet at the terminal corner. -/
theorem follows_next (e : ↥(cut A)) : Follows A e (nextEdge e) :=
  (least_turn e).exists.choose_spec.1

/-- A deterministic oriented walk starting at a cut bond. -/
def walk (e : ↥(cut A)) (n : ℕ) : Bond L := (nextEdge^[n] e).val

/-- All steps of the walk stay on the boundary. -/
theorem walk_mem (e : ↥(cut A)) (n : ℕ) : walk e n ∈ cut A := (nextEdge^[n] e).property

/-- The oriented boundary condition holds throughout the walk. -/
theorem walk_step (e : ↥(cut A)) (n : ℕ) : Follows A (walk e n) (walk e (n + 1)) := by
  unfold walk
  rw [Function.iterate_succ_apply']
  exact follows_next _

private theorem repeat_le (e : ↥(cut A)) :
    ∃ m, (∃ i < m, walk e i = walk e m) ∧ m ≤ (cut A).card := by
  obtain ⟨i, j, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin ((cut A).card + 1) => nextEdge^[i.val] e) (by simp)
  rcases lt_or_gt_of_ne hn with hij | hij
  · exact ⟨j.val, ⟨i.val, hij, congrArg Subtype.val he⟩, Nat.le_of_lt_succ j.isLt⟩
  exact ⟨i.val, ⟨j.val, hij, congrArg Subtype.val he.symm⟩, Nat.le_of_lt_succ i.isLt⟩

private theorem segment {a n : ℕ} (e : ↥(cut A)) (h : walk e a = walk e (a + n))
    (hi : Set.InjOn (fun i => walk e (a + i)) ↑(range n)) :
    Eulerian ((range n).image fun i => walk e (a + i)) := by
  intro f
  rw [sum_image hi]
  let g (i : ℕ) := f (tail A (walk e (a + i)))
  calc
    _ = ∑ i ∈ range n, (g (i + 1) - g i) := by
      refine sum_congr rfl fun i _ => ?_
      dsimp only [g]
      rw [← Nat.add_assoc, ← show head A (walk e (a + i)) =
        tail A (walk e (a + i + 1)) from walk_step e (a + i)]
      unfold head tail
      cases startSide A (walk e (a + i)) <;>
        simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    _ = 0 := by rw [sum_range_sub]; simp [g, ← h]

/-- The first return has period exactly the perimeter, with no repeated edges. -/
theorem walk_cycle {s : SpinConfig L} {o : Site L} (hs : s o = false)
    (e : ↥(cut (filled s o))) :
    let p := (cut (filled s o)).card
    walk e 0 = walk e p ∧ Set.InjOn (walk e) ↑(range p) ∧
      (range p).image (walk e) = cut (filled s o) := by
  classical
  let m := Nat.find (repeat_le e)
  obtain ⟨⟨a, ha, he⟩, hm⟩ := Nat.find_spec (repeat_le e)
  change a < m at ha
  change walk e a = walk e m at he
  change m ≤ _ at hm
  have distinct (i j : ℕ) (hij : i < j) (hj : j < m) (h : walk e i = walk e j) : False :=
    (Nat.find_min (repeat_le e) hj) ⟨⟨i, hij, h⟩, hj.le.trans hm⟩
  have hi : Set.InjOn (fun i => walk e (a + i)) ↑(range (m - a)) := by
    intro i h₁ j h₂ h
    simp only [mem_coe, mem_range] at h₁ h₂
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (distinct (a + i) (a + j) (by omega) (by omega) h).elim
    · exact h'
    exact (distinct (a + j) (a + i) (by omega) (by omega) h.symm).elim
  have hull := segment (a := a) (n := m - a) e (by rwa [Nat.add_sub_of_le ha.le]) hi
  have eq := minimal_eulerian hs (image_subset_iff.mpr fun _ _ => walk_mem e _)
    ((nonempty_range_iff.mpr (by omega : m - a ≠ 0)).image _) hull
  have hc := congrArg Finset.card eq
  rw [card_image_of_injOn hi, card_range] at hc
  have hz : a = 0 := by omega
  subst a
  have hp : m = (cut (filled s o)).card := by omega
  simpa only [hp, Nat.sub_zero, Nat.zero_add] using And.intro he (And.intro hi eq)

/-- Distinct filled interiors enclosing o at perimeter n + 4. -/
def layer (o : Site L) (n : ℕ) : Finset (Finset (Site L)) := by
  classical
  exact univ.filter fun A => (cut A).card = n + 4 ∧
    ∃ s : SpinConfig L, s o = false ∧ A = filled s o

variable {o : Site L} {n : ℕ}

/-- The layer records the perimeter and has a realizing minus configuration. -/
theorem mem_layer {A : Finset (Site L)} :
    A ∈ layer o n ↔ (cut A).card = n + 4 ∧
      ∃ s : SpinConfig L, s o = false ∧ A = filled s o := by
  classical
  simp [layer]

/-- A layer member encloses the marked site. -/
theorem encloses (a : ↥(layer o n)) : o ∈ a.val := by
  obtain ⟨_, s, hs, he⟩ := mem_layer.mp a.property
  rw [he]
  exact marked hs

/-- First bond strictly east of the marked site. -/
def root (a : ↥(layer o n)) : ↥(cut a.val) :=
  ⟨(false, o.2, (first_east (encloses a)).choose),
    (mem_filter.mp (first_east (encloses a)).choose_spec.1).1⟩

/-- The contour starts northward. -/
theorem root_side (a : ↥(layer o n)) : startSide a.val (root a) = false :=
  (first_east (encloses a)).choose_spec.2.2.1

/-- Coordinate of the first eastward crossing. -/
theorem root_east (a : ↥(layer o n)) : o.1.val + 1 ≤ (root a).val.2.2.val :=
  (mem_filter.mp (first_east (encloses a)).choose_spec.1).2.2.2

/-- The relative offset is bounded by half the perimeter excess. -/
theorem offset_bound (a : ↥(layer o n)) :
    let d := (root a).val.2.2.val - o.1.val - 1
    2 * (d + 1) + 2 ≤ (cut a.val).card ∧ d ≤ n / 2 ∧ d < n + 4 := by
  have h : 2 * ((root a).val.2.2.val - o.1.val) + 2 ≤ (cut a.val).card :=
    (first_east (encloses a)).choose_spec.2.2.2
  have := root_east a
  have hp := (mem_layer.mp a.property).1
  dsimp only
  omega

/-- Relative root column and non-backtracking step word. -/
def encoding (a : ↥(layer o n)) : Fin (n + 4) × (Fin (n + 4) → Fin 3) :=
  (⟨(root a).val.2.2.val - o.1.val - 1, (offset_bound a).2.2⟩,
    fun i => turn a.val (walk (root a) i.val) (walk (root a) (i.val + 1)))

private theorem coverage (a : ↥(layer o n)) :
    (range (n + 4)).image (walk (root a)) = cut a.val := by
  suffices ∀ e : ↥(cut a.val), (range (n + 4)).image (walk e) = cut a.val from this _
  obtain ⟨A, hA⟩ := a
  obtain ⟨hp, s, hs, rfl⟩ := mem_layer.mp hA
  intro e
  rw [← hp]
  exact (walk_cycle hs e).2.2

/-- Equal codes force the same oriented walk and hence the same interior. -/
theorem encoding_injective (o : Site L) (n : ℕ) :
    Function.Injective (encoding (o := o) (n := n)) := by
  intro a b he
  have eq (k : ℕ) (hk : k ≤ n + 4) :
      walk (root a) k = walk (root b) k ∧
      startSide a.val (walk (root a) k) = startSide b.val (walk (root b) k) := by
    induction k with
    | zero =>
      have hr := congrArg (fun p : Fin (n + 4) × (Fin (n + 4) → Fin 3) => p.1.val) he
      change (root a).val.2.2.val - o.1.val - 1 =
        (root b).val.2.2.val - o.1.val - 1 at hr
      have ha := root_east a
      have hb := root_east b
      have hi : (root a).val.2.2 = (root b).val.2.2 := Fin.ext (by omega)
      exact ⟨congrArg (fun i => (false, o.2, i)) hi, (root_side a).trans (root_side b).symm⟩
    | succ k ih =>
      obtain ⟨h, hs⟩ := ih (by omega)
      have ht : turn a.val (walk (root a) k) (walk (root a) (k + 1)) =
          turn b.val (walk (root b) k) (walk (root b) (k + 1)) :=
        congrFun (congrArg Prod.snd he) ⟨k, hk⟩
      have hf := walk_step (root a) k
      rw [h] at ht hf hs
      exact decode hs hf (walk_step (root b) k) ht
  apply Subtype.ext
  apply cut_injective
  rw [← coverage a, ← coverage b]
  exact image_congr fun i hi => (eq i (mem_range.mp hi).le).1

/-- Rooted contour count, uniform in the box. -/
theorem layer_count (o : Site L) (n : ℕ) :
    (layer o n).card ≤ (n + 4) * 3 ^ (n + 4) :=
  count_of_encoding _ _ encoding (encoding_injective o n)

end Peierls

open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- The filled minus clusters supply the ensemble for every finite square. -/
theorem arbitrary_box_ensemble {L : ℕ} (o : Peierls.Site L) : Nonempty (Peierls.Ensemble o) := by
  open Peierls in
    refine ⟨⟨Finset.range (Fintype.card (Bond L) + 1), layer o,
      fun _ _ A ha => encloses ⟨A, ha⟩, fun _ _ _ ha => (mem_layer.mp ha).1,
      fun n _ => layer_count o n, ?_⟩⟩
  intro s hs
  let A := Peierls.filled s o
  have h₄ : 4 ≤ (Peierls.cut A).card := Peierls.four_le ⟨o, Peierls.marked hs⟩
  have hmax := Finset.card_le_univ (Peierls.cut A)
  exact ⟨(Peierls.cut A).card - 4, Finset.mem_range.mpr (by omega), A,
    Peierls.mem_layer.mpr ⟨by omega, s, hs, rfl⟩, Peierls.occurs_filled hs⟩

/-- Uniform positive magnetization in every plus-boundary square at low temperature. -/
theorem peierls_long_range_order {L : ℕ} (o : Peierls.Site L) (β J : ℝ)
    (hc : Peierls.Cold (β * J)) :
    0 < 1 - 2 * ∑' n, Peierls.term (β * J) n ∧
    1 - 2 * ∑' n, Peierls.term (β * J) n ≤ Peierls.magnetization β J o := by
  obtain ⟨C⟩ := arbitrary_box_ensemble o
  exact Peierls.uniform_order C β J hc

/-- The sufficient exchange threshold in any coherent unit system. -/
theorem peierls_long_range_order_units {L : ℕ} (o : Peierls.Site L)
    (J : Quantity Energy) (k : BoltzmannConstant) (t : PositiveTemperature) (u : UnitScale)
    (h : Real.log 12 / 2 < toUnits u J /
      (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t))) :
    0 < Peierls.magnetization (k.kB * t.T)⁻¹ J.value o := by
  rw [molecular_ratio_unit_invariant] at h
  have hscale : (k.kB * t.T)⁻¹ * J.value = J.value / (k.kB * t.T) := by
    field_simp (disch := chemlib_pos)
  rw [← hscale] at h
  have hm := peierls_long_range_order o _ _ (Peierls.cold_of_log h)
  exact hm.1.trans_le hm.2

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.StatisticalMechanics.IsingPhaseTransition
