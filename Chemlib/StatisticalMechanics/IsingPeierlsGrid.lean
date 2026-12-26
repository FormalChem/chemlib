/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.FinsetEnsemble
public import Chemlib.StatisticalMechanics.IsingPhaseTransition
public import Mathlib.Data.ZMod.Basic

/-!
# Filled minus clusters and square-grid duality

The first coordinate increases eastward, the second northward. A bond with flag
`false` crosses a vertical dual edge. Summing a gradient along each line gives
discrete integration by parts, including both exterior bonds.
-/

@[expose] public section

noncomputable section

namespace Chemlib.StatisticalMechanics.IsingPhaseTransition.Peierls

open Finset

variable {L : ℕ}

/-- The plus boundary is a single exterior vertex. -/
abbrev ExtSite (L : ℕ) := Option (Site L)

/-- Dual lattice corners. -/
abbrev Corner (L : ℕ) := Fin (L + 1) × Fin (L + 1)

/-- Insert the varying coordinate into a row or column. -/
def along {α : Type} (d : Bool) (j i : α) := if d then (j, i) else (i, j)

/-- Lower or upper end of the dual edge, ordered along its varying coordinate. -/
def corner (e : Bond L) (b : Bool) : Corner L :=
  along e.1 (if b then e.2.1.succ else e.2.1.castSucc) e.2.2

/-- Membership in a bond cut. -/
theorem mem_cut {A : Finset (Site L)} {e : Bond L} :
    e ∈ cut A ↔ inside A (endpoint e false) ≠ inside A (endpoint e true) := by
  simp [cut]

private theorem left (d : Bool) (j i : Fin L) :
    endpoint (d, j, i.succ) false = some (along d j i) := by
  simp [endpoint, along, i.isLt]

private theorem right (d : Bool) (j i : Fin L) :
    endpoint (d, j, i.castSucc) true = some (along d j i) := by
  simp [endpoint, along, i.isLt]

private def bit {R : Type} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

private theorem parts {R : Type} [CommRing R] (A : Finset (Site L))
    (d : Bool) (j : Fin L) (f : Fin (L + 1) → R) :
    (∑ i : Fin (L + 1), (bit (inside A (endpoint (d, j, i) false)) -
      bit (inside A (endpoint (d, j, i) true))) * f i) =
    ∑ i : Fin L, if along d j i ∈ A then f i.succ - f i.castSucc else 0 := by
  simp only [sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc
    (fun i => bit (inside A (endpoint (d, j, i) true)) * f i)]
  have h₀ : endpoint (d, j, 0) false = none := by simp [endpoint]
  have hL : endpoint (d, j, Fin.last L) true = none := by simp [endpoint]
  simp only [left, right, h₀, hL, inside, bit, Bool.false_eq_true, ↓reduceIte,
    zero_mul, zero_add, add_zero, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : along d j i ∈ A <;> simp [h]

local notation "F" => ZMod 2

private theorem twice (x : F) : x + x = 0 := by
  simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using sub_self x

/-- Modulo two, the signed gradient is the indicator of the cut. -/
theorem cut_sum (A : Finset (Site L)) (f : Bond L → ZMod 2) :
    ∑ e ∈ cut A, f e = ∑ d : Bool, ∑ j : Fin L, ∑ i : Fin L,
      if along d j i ∈ A then f (d, j, i.succ) - f (d, j, i.castSucc) else 0 := by
  unfold cut
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← parts A d j (fun i => f (d, j, i))]
  refine sum_congr rfl fun i _ => ?_
  cases inside A (endpoint (d, j, i) false) <;> cases inside A (endpoint (d, j, i) true) <;>
    simp [bit, ZMod.neg_eq_self_mod_two]

/-- A ray starts at bond index k, inclusive. -/
def ray (B : Finset (Bond L)) (d : Bool) (j : Fin L) (k : ℕ) :=
  B.filter fun e => e.1 = d ∧ e.2.1 = j ∧ k ≤ e.2.2.val

/-- Crossing count modulo two. -/
def parity (B : Finset (Bond L)) (d : Bool) (j : Fin L) (k : ℕ) : F :=
  (ray B d j k).card

private theorem ray_sum (B : Finset (Bond L)) (d : Bool) (j : Fin L) (k : ℕ) :
    parity B d j k = ∑ e ∈ B, if e.1 = d ∧ e.2.1 = j ∧ k ≤ e.2.2.val then 1 else 0 := by
  simp [parity, ray, sum_boole]

private theorem step (i : Fin L) (k : ℕ) :
    (if k ≤ i.succ.val then (1 : F) else 0) - (if k ≤ i.castSucc.val then 1 else 0) =
      if i.val + 1 = k then 1 else 0 := by
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | simp

private theorem ray_cut (A : Finset (Site L)) (d : Bool) (j : Fin L) (k : ℕ) :
    parity (cut A) d j k =
      ∑ i : Fin L, if i.val + 1 = k ∧ along d j i ∈ A then 1 else 0 := by
  rw [ray_sum, cut_sum]
  rw [sum_eq_single d]
  · rw [sum_eq_single j]
    · refine sum_congr rfl fun i _ => ?_
      simp only [true_and, step]
      split_ifs <;> simp_all
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    simp [ha]
  · simp

private theorem ray_site (A : Finset (Site L)) (d : Bool) (j i : Fin L) :
    parity (cut A) d j (i.val + 1) = if along d j i ∈ A then 1 else 0 := by
  rw [ray_cut, sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Fin.val_ne_of_ne hb]
  · simp

/-- Horizontal cut bonds strictly east of a site. -/
def eastCutBonds (A : Finset (Site L)) (v : Site L) :=
  ray (cut A) false v.2 (v.1.val + 1)

/-- The exterior is empty, so each crossing toggles membership. -/
theorem east_odd (A : Finset (Site L)) (v : Site L) :
    v ∈ A ↔ Odd (eastCutBonds A v).card := by
  rw [← ZMod.natCast_eq_one_iff_odd]
  change _ ↔ parity (cut A) false v.2 (v.1.val + 1) = 1
  simp [ray_site, along]

/-- The cut determines the entire interior. -/
theorem cut_injective : Function.Injective (cut (L := L)) := by
  intro A B h
  ext v
  rw [east_odd, east_odd B]
  simp [eastCutBonds, h]

/-- Number of occupied columns. -/
def occupiedCols (A : Finset (Site L)) := (A.image Prod.fst).card

/-- Number of occupied rows. -/
def occupiedRows (A : Finset (Site L)) := (A.image Prod.snd).card

private theorem line_even (A : Finset (Site L)) (d : Bool) (j : Fin L) :
    Even (ray (cut A) d j 0).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  change parity (cut A) d j 0 = 0
  simp [ray_cut]

private theorem split_lines (A : Finset (Site L)) :
    (cut A).card = ∑ d : Bool, ∑ j : Fin L, (ray (cut A) d j 0).card := by
  rw [card_eq_sum_card_fiberwise (f := fun e : Bond L => (e.1, e.2.1))
    (t := univ) (fun _ _ => mem_univ _), Fintype.sum_prod_type]
  simp [ray, Prod.mk.injEq]

/-- Each full line has even parity. -/
theorem perimeter_even (A : Finset (Site L)) : Even (cut A).card := by
  rw [split_lines, ← ZMod.natCast_eq_zero_iff_even]
  simp [Nat.cast_sum, (line_even A _ _).natCast_zmod_two]

private theorem line_bound (A : Finset (Site L)) (d : Bool) :
    2 * (A.image (fun v => if d then v.1 else v.2)).card ≤
      ∑ j : Fin L, (ray (cut A) d j 0).card := by
  let S := A.image (fun v => if d then v.1 else v.2)
  rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  refine le_trans (b := ∑ j ∈ S, (ray (cut A) d j 0).card) (sum_le_sum ?_)
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  intro j hj
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hj
  let i := if d then y else x
  let a := if d then x else y
  have ha : along d a i ∈ A := by cases d <;> exact h
  have hp := ray_site A d a i
  rw [ite_eq_left ha] at hp
  have hn : (ray (cut A) d a (i.val + 1)).Nonempty := by
    by_contra! hem
    simp [parity, hem] at hp
  have hl := card_pos.mpr (hn.mono (show ray (cut A) d a (i.val + 1) ⊆
      ray (cut A) d a 0 from fun e he => by
    simp only [ray, mem_filter] at he ⊢
    exact ⟨he.1, he.2.1, he.2.2.1, Nat.zero_le _⟩))
  obtain ⟨m, hm⟩ := line_even A d a
  change 2 ≤ (ray (cut A) d a 0).card
  omega

/-- Each occupied line contributes at least two bonds. -/
theorem perimeter_bound (A : Finset (Site L)) :
    2 * occupiedCols A + 2 * occupiedRows A ≤ (cut A).card := by
  rw [split_lines, Fintype.sum_bool]
  exact Nat.add_le_add (line_bound A true) (line_bound A false)

/-- A nonempty interior has at least four boundary bonds. -/
theorem four_le {A : Finset (Site L)} (h : A.Nonempty) : 4 ≤ (cut A).card := by
  have hc : 0 < occupiedCols A := card_pos.mpr (h.image _)
  have hr : 0 < occupiedRows A := card_pos.mpr (h.image _)
  have := perimeter_bound A
  omega

/-- Adjacency includes every bond to the common exterior. -/
def Adj (x y : ExtSite L) : Prop :=
  ∃ (e : Bond L) (b : Bool), endpoint e b = x ∧ endpoint e (!b) = y

private theorem rev {x y : ExtSite L} (h : Adj x y) : Adj y x := by
  obtain ⟨e, b, rfl, rfl⟩ := h
  exact ⟨e, !b, rfl, by simp⟩

/-- Reachability within a predicate, expressed by induction over closed sets. -/
def Reach (P : ExtSite L → Prop) (x y : ExtSite L) : Prop :=
  ∀ Q : ExtSite L → Prop, Q x → (∀ a b, Q a → P a → Adj a b → P b → Q b) → Q y

private theorem stays {P : ExtSite L → Prop} {x y : ExtSite L}
    (h : Reach P x y) (hx : P x) : P y := h P hx fun _ _ _ _ _ hb => hb

private theorem extend {P : ExtSite L → Prop} {x y z : ExtSite L}
    (h : Reach P x y) (hx : P x) (e : Adj y z) (hz : P z) : Reach P x z :=
  fun Q hQ hs => hs y z (h Q hQ hs) (stays h hx) e hz

private theorem base (P : ExtSite L → Prop) (x : ExtSite L) : Reach P x x :=
  fun _ h _ => h

/-- The minus component of the marked site. -/
def minus (s : SpinConfig L) (o : Site L) := Reach (fun x => spin s x = false) (some o)

/-- Exterior component after removing the marked minus component. -/
def exterior (s : SpinConfig L) (o : Site L) := Reach (fun x => ¬minus s o x) none

/-- Fill all holes in the marked minus cluster. -/
def filled (s : SpinConfig L) (o : Site L) : Finset (Site L) := by
  classical
  exact univ.filter fun v => ¬exterior s o (some v)

private theorem outside {s : SpinConfig L} {o : Site L} (hs : s o = false) :
    ¬minus s o none := fun h => by exact absurd (stays h hs) (by decide : true ≠ false)

private theorem fill_eq (s : SpinConfig L) (o : Site L) (x : ExtSite L) :
    inside (filled s o) x = false ↔ exterior s o x := by
  have h : exterior s o none := base _ _
  cases x with
  | none => simp [inside, h]
  | some v =>
    rw [inside, decide_eq_false_iff_not]
    simp [filled]

/-- The marked minus site survives filling. -/
theorem marked {s : SpinConfig L} {o : Site L} (hs : s o = false) : o ∈ filled s o := by
  simp only [filled, mem_filter, mem_univ, true_and]
  exact fun h => stays h (outside hs) (base _ _)

/-- Every crossing separates a minus site from a plus site. -/
theorem occurs_filled {s : SpinConfig L} {o : Site L} (hs : s o = false) :
    Occurs (filled s o) s := by
  have aux (x y : ExtSite L) (h : Adj x y) (hx : exterior s o x)
      (hy : ¬exterior s o y) (he : spin s x = spin s y) : False := by
    have hm : minus s o y := by
      by_contra hn
      exact hy (extend hx (outside hs) h hn)
    exact stays hx (outside hs) (extend hm hs (rev h) (he.trans (stays hm hs)))
  intro e he
  have h : Adj (endpoint e false) (endpoint e true) := ⟨e, false, rfl, rfl⟩
  rw [mem_cut] at he
  intro eq
  by_cases hx : exterior s o (endpoint e false)
  · exact aux _ _ h hx (fun hy => he (((fill_eq ..).mpr hx).trans
      ((fill_eq ..).mpr hy).symm)) eq
  apply aux _ _ (rev h) _ hx eq.symm
  rw [← fill_eq] at hx ⊢
  grind

private theorem full (x : ExtSite L) : Reach (fun _ => True) none x := by
  intro Q hq hs
  classical
  let A := univ.filter fun v : Site L => ¬Q (some v)
  have eq (a : ExtSite L) : inside A a = false ↔ Q a := by
    cases a with
    | none => simp [inside, hq]
    | some v =>
      rw [inside, decide_eq_false_iff_not]
      simp [A]
  rw [← eq]
  have he : cut A = cut ∅ := by
    ext e
    have h : Adj (endpoint e false) (endpoint e true) := ⟨e, false, rfl, rfl⟩
    have iffQ : Q (endpoint e false) ↔ Q (endpoint e true) :=
      ⟨fun hq => hs _ _ hq trivial h trivial, fun hq => hs _ _ hq trivial (rev h) trivial⟩
    have hem (a : ExtSite L) : inside ∅ a = false := by cases a <;> simp [inside]
    rw [mem_cut, mem_cut, hem, hem, ← eq, ← eq] at *; grind
  rw [cut_injective he]
  cases x <;> simp [inside]

/-- Filling the holes preserves connectivity to the marked site. -/
theorem connected_filled {s : SpinConfig L} {o : Site L} (hs : s o = false)
    {x : ExtSite L} (hx : ¬exterior s o x) :
    Reach (fun a => ¬exterior s o a) (some o) x := by
  intro Q hq hstep
  have hin (a) (ha : minus s o a) : ¬exterior s o a :=
    fun h => stays h (outside hs) ha
  have hm (a) (ha : minus s o a) : Q a := by
    apply (ha (fun b => minus s o b ∧ Q b) ⟨base _ _, hq⟩ ?_).2
    intro b c hb _ e hc
    have h := extend hb.1 hs e hc
    exact ⟨h, hstep _ _ hb.2 (hin _ hb.1) e (hin _ h)⟩
  refine full x (fun b => ¬exterior s o b → Q b) (fun h => (h (base _ _)).elim) ?_ hx
  intro a b ha _ e _ hb
  by_cases h : exterior s o a
  · apply hm
    by_contra hn
    exact hb (extend h (outside hs) e hn)
  exact hstep _ _ (ha h) h e hb

/-- A cut inside the filled boundary is empty or the entire boundary. -/
theorem minimal_cut {s : SpinConfig L} {o : Site L} (hs : s o = false)
    {B : Finset (Site L)} (hb : cut B ⊆ cut (filled s o)) (hne : (cut B).Nonempty) :
    cut B = cut (filled s o) := by
  have same (x y : ExtSite L) (e : Adj x y) (he : exterior s o x ↔ exterior s o y) :
      inside B x = inside B y := by
    rw [← fill_eq, ← fill_eq] at he
    obtain ⟨f, b, rfl, rfl⟩ := e
    have h := mem_cut.mp ∘ @hb f ∘ mem_cut.mpr
    cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;> grind
  have out (a) (h : exterior s o a) : inside B a = false :=
    (h (fun b => exterior s o b ∧ inside B b = false) ⟨base _ _, rfl⟩ fun x y hx _ e hn => by
      have hy := extend hx.1 (outside hs) e hn
      exact ⟨hy, (same x y e (iff_of_true hx.1 hy)).symm.trans hx.2⟩).2
  have inn (a) (h : ¬exterior s o a) : inside B a = inside B (some o) :=
    connected_filled hs h (fun b => inside B b = inside B (some o)) rfl
      fun x y hx h₁ e h₂ => (same x y e (iff_of_false h₁ h₂)).symm.trans hx
  have all (x) : inside B x = if inside (filled s o) x then inside B (some o) else false := by
    by_cases h : exterior s o x
    · rw [out x h, (fill_eq ..).mpr h]; rfl
    rw [inn x h, Bool.eq_true_of_not_eq_false (mt (fill_eq ..).mp h)]; rfl
  obtain ⟨e, he⟩ := hne
  rw [mem_cut, all, all (endpoint e true)] at he
  ext f
  rw [mem_cut, mem_cut, all, all (endpoint f true)]
  split_ifs at * <;> grind

/-- Start of an oriented dual edge with the occupied cell on the left. -/
def startSide (A : Finset (Site L)) (e : Bond L) : Bool :=
  e.1 == inside A (endpoint e false)

/-- Tail of a boundary edge. -/
def tail (A : Finset (Site L)) (e : Bond L) := corner e (startSide A e)

/-- Head of a boundary edge. -/
def head (A : Finset (Site L)) (e : Bond L) := corner e (!startSide A e)

private theorem flux (A : Finset (Site L)) (f : Corner L → ℤ) :
    ∑ e ∈ cut A, (f (head A e) - f (tail A e)) = 0 := by
  let g (e : Bond L) := (if e.1 then (-1 : ℤ) else 1) *
    (f (corner e true) - f (corner e false))
  have eq (e : Bond L) :
      (if inside A (endpoint e false) ≠ inside A (endpoint e true) then
        f (head A e) - f (tail A e) else 0) =
      (bit (inside A (endpoint e false)) - bit (inside A (endpoint e true))) * g e := by
    simp only [head, tail, startSide, g, bit]
    cases e.1 <;> cases inside A (endpoint e false) <;> cases inside A (endpoint e true) <;>
      simp
  unfold cut
  rw [sum_filter]
  simp only [eq, Fintype.sum_prod_type, parts, Fintype.sum_bool]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_eq_zero fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun y _ => ?_
  simp only [g, along, corner, Bool.false_eq_true, ↓reduceIte]
  split <;> ring

/-- Signed boundary cancellation at each corner. -/
theorem balanced (A : Finset (Site L)) (v : Corner L) :
    ((cut A).filter fun e => head A e = v).card =
      ((cut A).filter fun e => tail A e = v).card := by
  have h := flux A (fun w => if w = v then 1 else 0)
  rw [sum_sub_distrib, sum_boole, sum_boole, sub_eq_zero] at h
  exact_mod_cast h

/-- Mod-two boundary vanishes against every vertex test function. -/
def Eulerian (B : Finset (Bond L)) : Prop :=
  ∀ f : Corner L → ZMod 2, ∑ e ∈ B, (f (corner e true) - f (corner e false)) = 0

/-- Every cut is Eulerian. -/
theorem cut_eulerian (A : Finset (Site L)) : Eulerian (cut A) := by
  intro f
  rw [cut_sum, Fintype.sum_bool, sum_comm, ← sum_add_distrib]
  refine sum_eq_zero fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun y _ => ?_
  simp only [along, corner, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    abel_nf
    simp [two_smul, twice]
  simp

private def slice (B : Finset (Bond L)) (d : Bool) (a k : ℕ) : F :=
  ∑ e ∈ B, if e.1 = d ∧ e.2.1.val + 1 = a ∧ k ≤ e.2.2.val then 1 else 0

private theorem slice_site (B : Finset (Bond L)) (d : Bool) (j : Fin L) (k : ℕ) :
    slice B d (j.val + 1) k = parity B d j k := by
  rw [ray_sum]
  simp [slice, Fin.ext_iff]

private theorem quadrant {B : Finset (Bond L)} (h : Eulerian B) (x y : ℕ) :
    slice B false y x = slice B true x y := by
  have ht := h fun v => if x ≤ v.1.val ∧ y ≤ v.2.val then 1 else 0
  rw [← sub_eq_zero, slice, slice, ← sum_sub_distrib]
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun ⟨d, j, i⟩ _ => ?_
  cases d <;> simp only [corner, along, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte, true_and,
    false_and, Fin.val_castSucc, Fin.val_succ] <;>
    split_ifs <;> first | omega | simp [ZMod.neg_eq_self_mod_two]

/-- Recover cells by integrating the mod-two edge indicator from the east. -/
def restore (B : Finset (Bond L)) : Finset (Site L) :=
  univ.filter fun v => parity B false v.2 (v.1.val + 1) = 1

private theorem restored_ray {B : Finset (Bond L)} (h : Eulerian B)
    (d : Bool) (j : Fin L) (k : ℕ) :
    parity (cut (restore B)) d j k = parity B d j k := by
  by_cases hk : k = 0
  · subst k
    rw [ray_cut, ← slice_site]
    cases d
    · rw [quadrant h]
      simp [slice]
    rw [← quadrant h]
    simp [slice]
  by_cases hl : L < k
  · have hem (S : Finset (Bond L)) : ray S d j k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have := (mem_filter.mp he).2.2.2
      omega
    simp [parity, hem]
  let i : Fin L := ⟨k - 1, by omega⟩
  have hi : k = i.val + 1 := by dsimp [i]; omega
  rw [hi, ray_site]
  have eq : parity B false (along d j i).2 ((along d j i).1.val + 1) =
      parity B d j (i.val + 1) := by
    cases d
    · rfl
    simpa only [slice_site, along, ↓reduceIte] using quadrant h (j.val + 1) (i.val + 1)
  simp only [restore, mem_filter, mem_univ, true_and, eq]
  generalize parity B d j (i.val + 1) = a
  revert a
  decide

private theorem jump_ray (B : Finset (Bond L)) (d : Bool) (j : Fin L) (i : Fin (L + 1)) :
    parity B d j i.val - parity B d j (i.val + 1) = if (d, j, i) ∈ B then 1 else 0 := by
  rw [ray_sum, ray_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_ite_eq' B (d, j, i) fun _ => (1 : F))
  refine sum_congr rfl fun ⟨a, b, c⟩ _ => ?_
  simp only [Prod.mk.injEq]
  by_cases ha : a = d <;> by_cases hb : b = j <;>
    simp only [ha, hb, true_and, false_and, ↓reduceIte, sub_self]
  split_ifs <;> first | omega | simp

/-- Integration recovers every even boundary, including exterior edges. -/
theorem cut_restore {B : Finset (Bond L)} (h : Eulerian B) : cut (restore B) = B := by
  ext ⟨d, j, i⟩
  have he := jump_ray (cut (restore B)) d j i
  rw [restored_ray h, restored_ray h, jump_ray] at he
  split_ifs at he <;> simp_all

/-- Filled clusters have no nonempty proper Eulerian subcontour. -/
theorem minimal_eulerian {s : SpinConfig L} {o : Site L} (hs : s o = false)
    {B : Finset (Bond L)} (hb : B ⊆ cut (filled s o)) (hne : B.Nonempty)
    (h : Eulerian B) : B = cut (filled s o) := by
  rw [← cut_restore h] at hb hne ⊢
  exact minimal_cut hs hb hne

/-- The ends of a dual edge are distinct. -/
theorem corner_ne (e : Bond L) : corner e false ≠ corner e true := by
  obtain ⟨d, j, i⟩ := e
  cases d <;> simp [corner, along, Fin.ext_iff]

/-- A fixed corner and one of four incident directions determine the edge. -/
theorem corner_inj {e f : Bond L} (hd : e.1 = f.1) {b : Bool}
    (h : corner e b = corner f b) : e = f := by
  obtain ⟨d, j, i⟩ := e
  obtain ⟨a, k, l⟩ := f
  change d = a at hd
  subst a
  cases d <;> cases b <;> simp [corner, along, Fin.ext_iff] at h ⊢ <;> grind

/-- Boundary edges incident to a dual vertex. -/
def incident (B : Finset (Bond L)) (v : Corner L) :=
  B.filter fun e => corner e false = v ∨ corner e true = v

private theorem degree_sum (B : Finset (Bond L)) (v : Corner L) :
    ((incident B v).card : F) = ∑ e ∈ B,
      ((if corner e true = v then 1 else 0) - (if corner e false = v then 1 else 0)) := by
  unfold incident
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  have := corner_ne e
  split_ifs <;> first | (solve | simp [ZMod.neg_eq_self_mod_two]) | grind

/-- Test-function and local degree formulations agree. -/
theorem eulerian_iff (B : Finset (Bond L)) :
    Eulerian B ↔ ∀ v, Even (incident B v).card := by
  constructor
  · intro h v
    rw [← ZMod.natCast_eq_zero_iff_even, degree_sum]
    exact h (fun w => if w = v then 1 else 0)
  intro h f
  have hz (v : Corner L) := (h v).natCast_zmod_two
  have eq := sum_congr (s₁ := univ) (s₂ := univ) (ι := Corner L) rfl
    (fun v _ => congrArg (fun x : F => x * f v) (hz v))
  simp only [degree_sum, sum_mul, sub_mul, ite_mul, one_mul, zero_mul, sum_const_zero] at eq
  rw [sum_comm] at eq
  simpa [sum_sub_distrib] using eq

/-- No dual vertex has more than four incident edges. -/
theorem degree_le (B : Finset (Bond L)) (v : Corner L) : (incident B v).card ≤ 4 := by
  let tag (e : Bond L) := (e.1, decide (corner e true = v))
  have hi : Set.InjOn tag ↑(incident B v) := by
    intro e he f hf h
    have hd := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    simp only [tag, decide_eq_decide] at ht
    have he' := (mem_filter.mp he).2
    have hf' := (mem_filter.mp hf).2
    by_cases hc : corner e true = v
    · exact corner_inj hd (hc.trans (ht.mp hc).symm)
    exact corner_inj hd ((he'.resolve_right hc).trans
      (hf'.resolve_right (mt ht.mpr hc)).symm)
  simpa using card_le_card_of_injOn tag (t := univ) (fun _ _ => mem_univ _) hi

/-- All dual degrees of a cut are zero, two or four. -/
theorem cut_degree (A : Finset (Site L)) (v : Corner L) :
    (incident (cut A) v).card ∈ ({0, 2, 4} : Finset ℕ) := by
  obtain ⟨k, hk⟩ := (eulerian_iff _).mp (cut_eulerian A) v
  have := degree_le (cut A) v
  simp only [mem_insert, mem_singleton]
  omega

/-- Edge connectivity in induction form. A nonempty family closed under sharing
a vertex with another boundary edge contains the entire boundary. -/
theorem dual_connected {s : SpinConfig L} {o : Site L} (hs : s o = false)
    {B : Finset (Bond L)} (hb : B ⊆ cut (filled s o)) (hne : B.Nonempty)
    (hc : ∀ v, (incident B v).Nonempty → incident (cut (filled s o)) v ⊆ B) :
    B = cut (filled s o) := by
  apply minimal_eulerian hs hb hne
  rw [eulerian_iff]
  intro v
  by_cases h : (incident B v).Nonempty
  · have eq : incident B v = incident (cut (filled s o)) v :=
      Subset.antisymm (filter_subset_filter _ hb)
        (fun e he => mem_filter.mpr ⟨hc v h he, (mem_filter.mp he).2⟩)
    rw [eq]
    exact (eulerian_iff _).mp (cut_eulerian _) v
  simp [not_nonempty_iff_eq_empty.mp h]

/-- The first eastward crossing and the bound from the occupied columns.
The last cell before the crossing lies to the left of the upward dual edge. -/
theorem first_east {A : Finset (Site L)} {o : Site L} (ho : o ∈ A) :
    ∃ i : Fin (L + 1), (false, o.2, i) ∈ eastCutBonds A o ∧
      (∀ e ∈ eastCutBonds A o, i.val ≤ e.2.2.val) ∧
      startSide A (false, o.2, i) = false ∧
      2 * (i.val - o.1.val) + 2 ≤ (cut A).card := by
  have hn : (eastCutBonds A o).Nonempty := by
    obtain ⟨k, hk⟩ := (east_odd A o).mp ho
    exact card_pos.mp (by omega)
  obtain ⟨⟨d, j, i⟩, he, hm⟩ := exists_min_image _ (fun e => e.2.2.val) hn
  obtain ⟨hd, hj, hi⟩ := (mem_filter.mp he).2
  change d = false at hd
  change j = o.2 at hj
  change o.1.val + 1 ≤ i.val at hi
  subst d j
  have cells (x : Fin L) (hx : o.1.val ≤ x.val) (hx' : x.val < i.val) : (x, o.2) ∈ A := by
    have eq : eastCutBonds A (x, o.2) = eastCutBonds A o := by
      ext e
      simp only [eastCutBonds, ray, mem_filter]
      constructor
      · rintro ⟨h, a, b, c⟩
        exact ⟨h, a, b, by omega⟩
      intro h
      have := hm e (mem_filter.mpr h)
      exact ⟨h.1, h.2.1, h.2.2.1, by dsimp at this; omega⟩
    rw [east_odd, eq]
    exact (east_odd ..).mp ho
  refine ⟨i, he, hm, ?_, ?_⟩
  · let x : Fin L := ⟨i.val - 1, by omega⟩
    have hi' : i = x.succ := Fin.ext (by simp only [Fin.val_succ, x]; omega)
    have h := cells x (by dsimp [x]; omega) (by dsimp [x]; omega)
    simp [startSide, hi', left, along, inside, h]
  have sub : Ico o.1.val i.val ⊆ (A.image Prod.fst).image Fin.val := by
    intro k hk
    obtain ⟨h, h'⟩ := mem_Ico.mp hk
    let x : Fin L := ⟨k, by omega⟩
    exact mem_image.mpr ⟨x, mem_image.mpr ⟨(x, o.2), cells x h h', rfl⟩, rfl⟩
  have hc : i.val - o.1.val ≤ occupiedCols A := by
    simpa only [Nat.card_Ico, occupiedCols] using (card_le_card sub).trans card_image_le
  have hr : 0 < occupiedRows A := card_pos.mpr ((show A.Nonempty from ⟨o, ho⟩).image _)
  have := perimeter_bound A
  omega

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.StatisticalMechanics.IsingPhaseTransition.Peierls

noncomputable section

namespace Chemlib.StatisticalMechanics.IsingPhaseTransition.Peierls

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- Finite square with fixed plus boundary. -/
structure PlusBox (L : ℕ) where
  /-- Coupling per nearest-neighbor bond. -/
  J : Quantity Energy
  /-- Inverse thermal energy. -/
  β : ℝ

/-- Canonical law on all spin assignments of a finite plus box. -/
instance {L : ℕ} : CanonicalEnsemble (PlusBox L) :=
  FinsetEnsemble.ofSpectrum (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
    PlusBox.β (fun m => energy (L := L) m.J.value)

/-- Thermal cost of a contour flip relative to the bath energy. -/
def flipCost {L : ℕ} (J b : Quantity Energy) (A : Finset (Site L)) (s : SpinConfig L) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((⟨energy J.value s - energy J.value (flip A s)⟩ : Quantity Energy) / b)

/-- Each cut bond releases twice the coupling when the contour is removed. -/
@[chemlib_simp] theorem flipCost_value {L : ℕ} (J b : Quantity Energy) {A : Finset (Site L)}
    {s : SpinConfig L} (hs : Occurs A s) :
    (flipCost J b A s).value = 2 * J.value * (cut A).card / b.value := by
  unfold flipCost
  rw [energy_drop _ hs]
  chemlib_units

/-- The reduced cost is independent of the laboratory energy unit. -/
@[chemlib_simp] theorem flipCost_reading {L : ℕ} (u : UnitScale) (J b : Quantity Energy)
    {A : Finset (Site L)} {s : SpinConfig L} (hs : Occurs A s) :
    toUnits u (flipCost J b A s) = 2 * (toUnits u J / toUnits u b) * (cut A).card := by
  rw [flipCost, toUnits_cast, toUnits_div, dimensionless_ratio_unit_invariant,
    dimensionless_ratio_unit_invariant]
  change (energy J.value s - energy J.value (flip A s)) / b.value = _
  rw [energy_drop _ hs]
  ring


/-- The canonical normalization agrees with the weights used in the contour argument. -/
@[chemlib_simp] theorem PlusBox.mass {L : ℕ} (m : PlusBox L) :
    (∑ s : SpinConfig L, weight m.β m.J.value s / CanonicalEnsemble.partitionZ m) = 1 :=
  FinsetEnsemble.weight_sum Finset.univ_nonempty m.β (energy (L := L) m.J.value)

end Chemlib.StatisticalMechanics.IsingPhaseTransition.Peierls

end
