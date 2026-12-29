/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Basic
public import Chemlib.Composition.SignalFlowGraphs.Basic

/-!
# Signal flow graphs and the categories-in-control framework

Arrows relate entire banks of signals. Composition hides a common bank and trace
hides a bank subject to equality of its input and output. The wire order is the
order of `Fin.append`, including when one of the banks is empty.

## Mathematical scope

- **Objects and morphisms**: Linear relations `LinRel K m n` between finite banks of `m`
  input and `n` output signals over a field `K`, with composition, tensor product, braiding
  and feedback; `SFG` gives finite abstract signal-flow diagrams evaluated by `eval`.
- **Validity regime**: Finite arities with empty banks allowed; `eval_elimination` applies to
  every diagram, while transfer extraction requires the internal block `1 - D` to be
  invertible (`IsUnit (1 - D).det`).
- **Guarantees**: `comp_assoc`, `tensor_comp`, `feedback_tightening`, `eval_elimination`,
  `eval_transfer`, `rewrite_sound`, `arity_strict` and the strict symmetric monoidal
  categorical structure on `Arity K`; `semanticsFunctor` sends diagram rewrites to equal
  linear relations.

Reference: J. C. Baez and J. Erbele, Categories in control, Theory and
Applications of Categories 30 (2015), 836–881.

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

public section

namespace Chemlib.Composition.SignalFlowGraphs

noncomputable section

variable {K : Type*} {m n p q r s k l : ℕ}

private theorem splitSignal (x : Signal K (m + n)) :
    ∃ a b, x = Fin.append (m := m) (n := n) a b :=
  ⟨x ∘ Fin.castAdd n, x ∘ Fin.natAdd m, Fin.append_castAdd_natAdd.symm⟩

variable [Field K]

/-- Arity objects are natural numbers. The field parameter keeps the category
instance local to the chosen signal space. -/
@[expose] def Arity (_K : Type*) := ℕ

open CategoryTheory

/-- Linear relations compose by hiding the intermediate signal bank. -/
instance : Category (Arity K) where
  Hom m n := LinRel K m n
  id m := identity K m
  comp f g := comp f g
  id_comp := identity_comp
  comp_id := comp_identity
  assoc := comp_assoc

private def transport (K : Type*) [Field K] {m n : ℕ} (h : m = n) : LinRel K m n :=
  castRel rfl h (identity K m)

private theorem transport_natural {a b c d : ℕ} (h : a = c) (j : b = d)
    (R : LinRel K a b) (S : LinRel K c d)
    (agree : ∀ x y, (x, y) ∈ R ↔ (x ∘ Fin.cast h.symm, y ∘ Fin.cast j.symm) ∈ S) :
    comp R (transport K j) = comp (transport K h) S := by
  subst c d
  change comp R (identity K b) = comp (identity K a) S
  rw [comp_identity, identity_comp]
  ext ⟨x, y⟩
  exact agree x y

omit [Field K] in
private theorem cast_assoc (a : Signal K m) (b : Signal K n) (c : Signal K k) :
    Fin.append (Fin.append a b) c ∘ Fin.cast (Nat.add_assoc m n k).symm =
      Fin.append a (Fin.append b c) := by
  rw [Fin.append_assoc]
  rfl

private theorem assoc_natural (R : LinRel K m n) (S : LinRel K p q) (T : LinRel K r s) :
    comp (tensor (tensor R S) T) (transport K (Nat.add_assoc n q s)) =
      comp (transport K (Nat.add_assoc m p r)) (tensor R (tensor S T)) := by
  apply transport_natural
  intro x y
  obtain ⟨x, c, rfl⟩ := splitSignal x
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨y, f, rfl⟩ := splitSignal y
  obtain ⟨d, e, rfl⟩ := splitSignal y
  simp [cast_assoc, and_assoc]

private theorem left_natural (R : LinRel K m n) :
    comp (tensor (identity K 0) R) (transport K (Nat.zero_add n)) =
      comp (transport K (Nat.zero_add m)) R := by
  apply transport_natural
  intro x y
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨c, d, rfl⟩ := splitSignal y
  rw [mem_tensor, mem_identity]
  rw [Fin.append_left_nil a b rfl, Fin.append_left_nil c d rfl]
  exact and_iff_right (Subsingleton.elim c a)

private theorem right_natural (R : LinRel K m n) :
    comp (tensor R (identity K 0)) (transport K (Nat.add_zero n)) =
      comp (transport K (Nat.add_zero m)) R := by
  apply transport_natural
  intro x y
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨c, d, rfl⟩ := splitSignal y
  rw [mem_tensor, mem_identity]
  rw [Fin.append_right_nil a b rfl, Fin.append_right_nil c d rfl]
  exact and_iff_left (Subsingleton.elim d b)

private theorem tensor_transport {a b c d : ℕ} (h : a = c) (j : b = d) :
    tensor (transport K h) (transport K j) = transport K (congrArg₂ Nat.add h j) := by
  subst c d
  exact tensor_identity

private theorem comp_transport {a b c : ℕ} (h : a = b) (j : b = c) :
    comp (transport K h) (transport K j) = transport K (h.trans j) := by
  subst b c
  exact identity_comp _

/-- Relabel equal port counts by transporting each signal. -/
def transportIso {a b : Arity K} (h : a = b) : a ≅ b where
  hom := transport K h
  inv := transport K h.symm
  hom_inv_id := comp_transport h h.symm
  inv_hom_id := comp_transport h.symm h

/-- The tensor on signal banks concatenates their ports. -/
instance : MonoidalCategoryStruct (Arity K) where
  tensorObj m n := Nat.add m n
  tensorUnit := (0 : ℕ)
  tensorHom {_ _ _ _} f g := tensor f g
  whiskerLeft x {_ _} f := tensor (identity K x) f
  whiskerRight f x := tensor f (identity K x)
  associator x y z := transportIso (Nat.add_assoc x y z)
  leftUnitor x := transportIso (Nat.zero_add x)
  rightUnitor x := transportIso (Nat.add_zero x)

/-- Parallel composition of linear relations satisfies the monoidal laws. -/
@[no_expose] instance : MonoidalCategory (Arity K) := MonoidalCategory.ofTensorHom
  (fun _ _ => tensor_identity) (by intros; rfl) (by intros; rfl)
  (fun f g h i => (tensor_comp f h g i).symm)
  (fun f g h => assoc_natural f g h)
  (fun f => left_natural f) (fun f => right_natural f)
  (by
    intro a b c d
    change ℕ at a b c d
    change comp (tensor (transport K (Nat.add_assoc a b c)) (transport K (rfl : d = d)))
      (comp (transport K (Nat.add_assoc a (Nat.add b c) d))
        (tensor (transport K (rfl : a = a)) (transport K (Nat.add_assoc b c d)))) =
      comp (transport K (Nat.add_assoc (Nat.add a b) c d))
        (transport K (Nat.add_assoc a b (Nat.add c d)))
    rw [tensor_transport, tensor_transport, comp_transport, comp_transport, comp_transport])
  (by
    intro a b
    change ℕ at a b
    change comp (transport K (Nat.add_assoc a 0 b))
      (tensor (transport K (rfl : a = a)) (transport K (Nat.zero_add b))) =
      tensor (transport K (Nat.add_zero a)) (transport K (rfl : b = b))
    rw [tensor_transport, tensor_transport, comp_transport])

/-- The coherence isomorphisms are equality transports in the additive monoid
of arities. In particular the monoidal structure is strict. -/
theorem arity_strict (a b c : Arity K) :
    MonoidalCategory.associator a b c = eqToIso (C := Arity K) (Nat.add_assoc a b c) ∧
    MonoidalCategory.leftUnitor a = eqToIso (C := Arity K) (Nat.zero_add a) ∧
    MonoidalCategory.rightUnitor a = eqToIso (C := Arity K) (Nat.add_zero a) := by
  have ht {i j : Arity K} (h : i = j) : transportIso h = eqToIso h := by
    subst j
    rfl
  exact ⟨ht _, ht _, ht _⟩

private def Produces (R : LinRel K m n) (x : Signal K m) (y : Signal K n) :=
  ∀ v, (x, v) ∈ R ↔ v = y

private theorem produces_comp {R : LinRel K m n} {S : LinRel K n p}
    {x : Signal K m} {u : Signal K n} {y : Signal K p} (h : Produces R x u)
    (j : Produces S u y) : Produces (comp R S) x y := by
  intro v
  unfold Produces at h j
  simp [mem_comp, h, j]

private theorem produces_tensor {R : LinRel K m n} {S : LinRel K p q}
    {x : Signal K m} {y : Signal K n} {u : Signal K p} {v : Signal K q}
    (h : Produces R x y) (j : Produces S u v) :
    Produces (tensor R S) (Fin.append x u) (Fin.append y v) := by
  intro w
  obtain ⟨a, b, rfl⟩ := splitSignal w
  unfold Produces at h j
  rw [mem_tensor, h, j, ← mem_identity (Fin.append y v), ← tensor_identity, mem_tensor,
    mem_identity, mem_identity]

private theorem produces_id (x : Signal K m) : Produces (identity K m) x x := mem_identity x
private theorem produces_swap (x : Signal K m) (y : Signal K n) :
    Produces (braiding K m n) (Fin.append x y) (Fin.append y x) := mem_braiding x y

private theorem produces_transport {a b : ℕ} (h : a = b) (x : Signal K a) :
    Produces (transport K h) x (x ∘ Fin.cast h.symm) := by
  subst b
  exact produces_id x

private theorem produces_assoc (x : Signal K m) (y : Signal K n) (z : Signal K k) :
    Produces (transport K (Nat.add_assoc m n k)) (Fin.append (Fin.append x y) z)
      (Fin.append x (Fin.append y z)) :=
  cast_assoc x y z ▸ produces_transport _ _

private theorem produces_unassoc (x : Signal K m) (y : Signal K n) (z : Signal K k) :
    Produces (transport K (Nat.add_assoc m n k).symm) (Fin.append x (Fin.append y z))
      (Fin.append (Fin.append x y) z) := by
  rw [Fin.append_assoc]
  exact produces_transport _ _

private theorem rel_ext {R S : LinRel K m n} (h : ∀ x y, (x, y) ∈ R ↔ (x, y) ∈ S) : R = S :=
  SetLike.ext fun ⟨x, y⟩ => h x y

/-- Exchanging signal banks gives a symmetric braiding. -/
@[no_expose] instance : SymmetricCategory (Arity K) where
  braiding x y := {
    hom := braiding K x y
    inv := braiding K y x
    hom_inv_id := braiding_involution
    inv_hom_id := braiding_involution }
  braiding_naturality_right x _ _ f := braiding_naturality (identity K x) f
  braiding_naturality_left f z := braiding_naturality f (identity K z)
  symmetry _ _ := braiding_involution
  hexagon_forward a b c := by
    apply rel_ext (K := K)
    intro x y
    obtain ⟨v, z, rfl⟩ := splitSignal x
    obtain ⟨u, w, rfl⟩ := splitSignal v
    exact ((produces_comp (produces_assoc u w z)
      (produces_comp (produces_swap u (Fin.append w z)) (produces_assoc w z u))) y).trans
      (((produces_comp (produces_tensor (produces_swap u w) (produces_id z))
        (produces_comp (produces_assoc w u z)
          (produces_tensor (produces_id w) (produces_swap u z)))) y).symm)
  hexagon_reverse a b c := by
    apply rel_ext (K := K)
    intro x y
    obtain ⟨u, v, rfl⟩ := splitSignal x
    obtain ⟨w, z, rfl⟩ := splitSignal v
    exact ((produces_comp (produces_unassoc u w z)
      (produces_comp (produces_swap (Fin.append u w) z) (produces_unassoc z u w))) y).trans
      (((produces_comp (produces_tensor (produces_id u) (produces_swap w z))
        (produces_comp (produces_unassoc u z w)
          (produces_tensor (produces_swap u z) (produces_id w)))) y).symm)

namespace SFG

/-- Categorical equations on syntax, closed under diagram contexts.
The quotient supplies reflexivity, symmetry and transitivity. -/
inductive Rewrite : {m n : ℕ} → SFG K m n → SFG K m n → Prop where
  | id_seq {m n : ℕ} (f : SFG K m n) : Rewrite ((id m).seq f) f
  | seq_id {m n : ℕ} (f : SFG K m n) : Rewrite (f.seq (id n)) f
  | assoc {m n p q : ℕ} (f : SFG K m n) (g : SFG K n p) (h : SFG K p q) :
      Rewrite ((f.seq g).seq h) (f.seq (g.seq h))
  | seq_left {m n p : ℕ} (f : SFG K m n) {g h : SFG K n p} :
      Rewrite g h → Rewrite (f.seq g) (f.seq h)
  | seq_right {m n p : ℕ} {f g : SFG K m n} (h : SFG K n p) :
      Rewrite f g → Rewrite (f.seq h) (g.seq h)
  | par_left {m n p q : ℕ} (f : SFG K m n) {g h : SFG K p q} :
      Rewrite g h → Rewrite (f.par g) (f.par h)
  | par_right {m n p q : ℕ} {f g : SFG K m n} (h : SFG K p q) :
      Rewrite f g → Rewrite (f.par h) (g.par h)
  | trace {m n k : ℕ} {f g : SFG K (m + k) (n + k)} :
      Rewrite f g → Rewrite (f.trace (k := k)) g.trace

/-- Every contextual rewrite preserves the evaluated linear relation. -/
theorem rewrite_sound {f g : SFG K m n} (h : Rewrite f g) : eval f = eval g := by
  induction h with
  | id_seq f => exact identity_comp _
  | seq_id f => exact comp_identity _
  | assoc f g h => exact comp_assoc _ _ _
  | seq_left f _ ih => exact congrArg (comp (eval f)) ih
  | seq_right h _ ih => exact congrArg (fun r => comp r (eval h)) ih
  | par_left f _ ih => exact congrArg (tensor (eval f)) ih
  | par_right h _ ih => exact congrArg (fun r => tensor r (eval h)) ih
  | trace _ ih => exact congrArg feedback ih

/-- Diagrams modulo the equivalence generated by contextual rewrites. -/
abbrev Arrow (K : Type*) (m n : ℕ) := Quot (@Rewrite K m n)

/-- Port counts as objects of the category of diagrams over a fixed field. -/
@[expose] def Object (_K : Type*) := ℕ

/-- Diagram classes compose by serial connection. -/
instance : Category (Object K) where
  Hom m n := Arrow K m n
  id m := Quot.mk _ (.id m)
  comp f g := Quot.liftOn f (fun a => Quot.liftOn g (fun b => Quot.mk _ (a.seq b))
    (fun _ _ h => Quot.sound (.seq_left a h))) (fun _ _ h =>
      Quot.inductionOn g fun b => Quot.sound (.seq_right b h))
  id_comp f := Quot.inductionOn f fun a => Quot.sound (.id_seq a)
  comp_id f := Quot.inductionOn f fun a => Quot.sound (.seq_id a)
  assoc f g h := Quot.inductionOn f fun a => Quot.inductionOn g fun b =>
    Quot.inductionOn h fun c => Quot.sound (.assoc a b c)

/-- Relational evaluation descends to the category of diagrams. -/
@[expose] def semanticsFunctor (K : Type*) [Field K] : Object K ⥤ Arity K where
  obj m := m
  map f := Quot.liftOn f eval (fun _ _ => rewrite_sound)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

/-- The semantics functor evaluates any representative of a diagram class. -/
theorem semanticsFunctor_eval (f : SFG K m n) :
    (semanticsFunctor K).map (X := (m : Object K)) (Y := (n : Object K)) (Quot.mk _ f) = eval f :=
  rfl

end SFG

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Concentration change at one output of a constant flux signal. -/
@[expose] def integratedSignal (y : Signal ℝ n) (j : Fin n) (dt : Quantity (base .time)) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq) ((⟨y j⟩ : Quantity ReactionRate) * dt)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem integratedSignal_value
    (y : Signal ℝ n) (j : Fin n) (dt : Quantity (base .time)) :
    (integratedSignal y j dt).value = y j * dt.value := by
  unfold integratedSignal
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_integratedSignal (u : UnitScale)
    (y : Signal ℝ n) (j : Fin n) (dt : Quantity (base .time)) :
    toUnits u (integratedSignal y j dt) =
      toUnits u (⟨y j⟩ : Quantity ReactionRate) * toUnits u dt := by
  rw [integratedSignal, toUnits_cast, toUnits_mul]

/-- Diagram rewriting preserves attainable integrated outputs. -/
theorem integratedSignal_rewrite {f g : SFG ℝ m n} (h : SFG.Rewrite f g)
    (x : Signal ℝ m) (j : Fin n) (dt : Quantity (base .time)) (c : Quantity Concentration) :
    (∃ y, (x, y) ∈ eval f ∧ integratedSignal y j dt = c) ↔
      ∃ y, (x, y) ∈ eval g ∧ integratedSignal y j dt = c := by
  rw [SFG.rewrite_sound h]

end

end

end Chemlib.Composition.SignalFlowGraphs
