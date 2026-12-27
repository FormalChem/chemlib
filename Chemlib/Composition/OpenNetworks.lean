/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Composition.StoichiometricMonoid
public import Mathlib.Logic.Equiv.Sum

/-!
# Finite open reaction networks with injective boundary maps

Each network is a cospan of finite sets with embeddings X ↪ Place and
Y ↪ Place. Distinct ports on the same side have distinct images. An inlet
and an outlet may share a place. Arbitrary boundary functions are treated
in `SymmetricMonoidalNetworks.Cospan`.

The places of a serial composite are the quotient of a disjoint union by the
shared boundary. Each transition retains both of its stoichiometric multisets,
pushed forward to the new places. Parallel composition takes disjoint unions.

Reference: J. C. Baez and J. Master, Open Petri nets, MSCS 30 (2020), 314-341.

## Physical scope

- **Premise structure**: `Network` (7 local fields — `Place`, `Transition`, `finitePlace`,
  `finiteTransition`, `stoich`, `inlet`, `outlet`; no parent). `Iso` (5 local fields — `place`,
  `transition`, `map_stoich`, `map_inlet`, `map_outlet`; no parent).
- **Physical idealizations**: Serial wiring identifies shared places while retaining distinct
  transitions.
- **Validity regime**: Finite places and transitions carry discrete multiplicities. No rate or
  time scale enters.
- **Failure modes**: Conflicting labels on a common port cannot descend to one label on the
  quotient.
- **Regime-independent results**: Boundary identification follows from the quotient relation
  alone.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Composition.OpenNetworks

open Chemlib.Composition.StoichiometricMonoid (Complex netOfComplex netOfComplex_add)

noncomputable section

universe u v

/-- The two multisets incident with a Petri net transition. -/
inductive Side
  | input
  | output

/-- Boundaries are finite as well, by their embeddings into the finite place set. -/
structure Network (X Y : Type u) where
  /-- Type of places in the open network. -/
  Place : Type u
  /-- Type of transitions in the open network. -/
  Transition : Type u
  [finitePlace : Finite Place]
  [finiteTransition : Finite Transition]
  /-- Input and output multisets of each transition. -/
  stoich : Side → Transition → Complex Place
  /-- Embedding of the input boundary into the places. -/
  inlet : X ↪ Place
  /-- Embedding of the output boundary into the places. -/
  outlet : Y ↪ Place

attribute [local instance] Network.finitePlace Network.finiteTransition

variable {X Y Z W X' Y' Z' : Type u}

/-- The boundary equivalences are explicit so that tensor laws can reindex their feet. -/
structure Iso {A B C D : Type u} (e : A ≃ C) (f : B ≃ D)
    (N : Network A B) (M : Network C D) where
  /-- Bijection of places. -/
  place : N.Place ≃ M.Place
  /-- Bijection of transitions. -/
  transition : N.Transition ≃ M.Transition
  map_stoich : ∀ s t, Finsupp.mapDomain place (N.stoich s t) = M.stoich s (transition t)
  map_inlet : ∀ x, place (N.inlet x) = M.inlet (e x)
  map_outlet : ∀ y, place (N.outlet y) = M.outlet (f y)

section Pushout

variable {B P Q : Type u} (f : B ↪ P) (g : B ↪ Q)

/-- One generating identification for each shared boundary port. -/
inductive Seam : P ⊕ Q → P ⊕ Q → Prop
  | port (b : B) : Seam (Sum.inl (f b)) (Sum.inr (g b))

/-- The quotient freely imposes the seam identifications. -/
def Glue := Quot (Seam f g)

/-- Class of a place from the first network in the glued space. -/
def Glue.left (p : P) : Glue f g := Quot.mk _ (Sum.inl p)

/-- Class of a place from the second network in the glued space. -/
def Glue.right (q : Q) : Glue f g := Quot.mk _ (Sum.inr q)

/-- The two images of a shared boundary port agree in the glued place set. -/
theorem glue_boundary (b : B) : Glue.left f g (f b) = Glue.right f g (g b) :=
  Quot.sound (Seam.port b)

/-- Eliminate a glued place using functions agreeing at the seam. -/
def Glue.desc {R : Sort v} (l : P → R) (r : Q → R) (h : ∀ b, l (f b) = r (g b)) :
    Glue f g → R :=
  Quot.lift (Sum.elim l r) (by rintro _ _ ⟨b⟩; exact h b)

/-- Maps agreeing on the boundary descend uniquely through the gluing. -/
theorem glue_universal {R : Sort v} (l : P → R) (r : Q → R)
    (h : ∀ b, l (f b) = r (g b)) :
    ∃! k : Glue f g → R, (∀ p, k (Glue.left f g p) = l p) ∧
      (∀ q, k (Glue.right f g q) = r q) := by
  refine ⟨Glue.desc f g l r h, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro k ⟨hl, hr⟩
  funext x
  induction x using Quot.inductionOn with
  | _ a => cases a with
    | inl p => exact hl p
    | inr q => exact hr q

/-- Gluing along embeddings preserves distinct places on the left. -/
theorem glue_left_injective : Function.Injective (Glue.left f g) := by
  intro p p' heq
  let k := Glue.desc f g (fun a => p = a) (fun a => ∃ b, p = f b ∧ g b = a)
    (fun b => propext ⟨fun h => ⟨b, h, rfl⟩, by
      rintro ⟨c, h, eq⟩
      exact (g.injective eq) ▸ h⟩)
  exact (congrArg k heq).mp rfl

/-- Gluing along embeddings preserves distinct places on the right. -/
theorem glue_right_injective : Function.Injective (Glue.right f g) := by
  intro q q' heq
  let k := Glue.desc f g (fun a => ∃ b, q = g b ∧ f b = a) (fun a => q = a)
    (fun b => propext ⟨by
      rintro ⟨c, h, eq⟩
      exact (f.injective eq) ▸ h, fun h => ⟨b, h, rfl⟩⟩)
  exact (congrArg k heq).mp rfl

end Pushout

/-- Serial composite obtained by identifying the common boundary. -/
abbrev compose (N : Network X Y) (M : Network Y Z) : Network X Z where
  Place := Glue N.outlet M.inlet
  Transition := N.Transition ⊕ M.Transition
  finitePlace := Finite.of_surjective (Quot.mk (Seam N.outlet M.inlet)) Quot.mk_surjective
  stoich s := Sum.elim
    (fun t => Finsupp.mapDomain (Glue.left N.outlet M.inlet) (N.stoich s t))
    (fun t => Finsupp.mapDomain (Glue.right N.outlet M.inlet) (M.stoich s t))
  inlet := N.inlet.trans ⟨_, glue_left_injective N.outlet M.inlet⟩
  outlet := M.outlet.trans ⟨_, glue_right_injective N.outlet M.inlet⟩

/-- Transition-free network with both boundaries equal to its places. -/
abbrev identity (X : Type u) [Finite X] : Network X X where
  Place := X
  Transition := PEmpty
  stoich _ := PEmpty.elim
  inlet := Function.Embedding.refl _
  outlet := Function.Embedding.refl _

/-- Parallel composite on disjoint places and transitions. -/
abbrev tensor (N : Network X Y) (M : Network X' Y') : Network (X ⊕ X') (Y ⊕ Y') where
  Place := N.Place ⊕ M.Place
  Transition := N.Transition ⊕ M.Transition
  stoich s := Sum.elim
    (fun t => Finsupp.mapDomain Sum.inl (N.stoich s t))
    (fun t => Finsupp.mapDomain Sum.inr (M.stoich s t))
  inlet := N.inlet.sumMap M.inlet
  outlet := N.outlet.sumMap M.outlet

/-- Include a place of the first component in a serial composite. -/
abbrev leftPlace (N : Network X Y) (M : Network Y Z) : N.Place → (compose N M).Place :=
  Glue.left N.outlet M.inlet

/-- Include a place of the second component in a serial composite. -/
abbrev rightPlace (N : Network X Y) (M : Network Y Z) : M.Place → (compose N M).Place :=
  Glue.right N.outlet M.inlet

/-- The quotient preserves every input and output multiplicity within each component. -/
theorem compose_stoich (N : Network X Y) (M : Network Y Z) (s : Side) :
    (∀ t p, (compose N M).stoich s (Sum.inl t) (leftPlace N M p) = N.stoich s t p) ∧
    (∀ t p, (compose N M).stoich s (Sum.inr t) (rightPlace N M p) = M.stoich s t p) := by
  exact ⟨fun t p => Finsupp.mapDomain_apply_of_injective (glue_left_injective _ _) (N.stoich s t) p,
    fun t p => Finsupp.mapDomain_apply_of_injective (glue_right_injective _ _) (M.stoich s t) p⟩

/-- Parallel composition transports stoichiometry into the disjoint union of places. -/
theorem tensor_stoich (N : Network X Y) (M : Network X' Y') (s : Side) :
    (∀ t p, (tensor N M).stoich s (Sum.inl t) (Sum.inl p) = N.stoich s t p) ∧
    (∀ t p, (tensor N M).stoich s (Sum.inr t) (Sum.inr p) = M.stoich s t p) := by
  exact ⟨fun t p => Finsupp.mapDomain_apply_of_injective Sum.inl_injective (N.stoich s t) p,
    fun t p => Finsupp.mapDomain_apply_of_injective Sum.inr_injective (M.stoich s t) p⟩

/-- Rebracket glued places. Each direction descends through both of the seams. -/
def composeAssocPlaces (N : Network X Y) (M : Network Y Z) (K : Network Z W) :
    (compose (compose N M) K).Place ≃ (compose N (compose M K)).Place := by
  let nm := compose N M
  let mk := compose M K
  let forwardNM := Glue.desc N.outlet M.inlet (leftPlace N mk) (rightPlace N mk ∘ leftPlace M K)
    (glue_boundary N.outlet mk.inlet)
  let forward := Glue.desc nm.outlet K.inlet forwardNM (rightPlace N mk ∘ rightPlace M K)
    (fun z => congrArg (rightPlace N mk) (glue_boundary M.outlet K.inlet z))
  let backMK := Glue.desc M.outlet K.inlet (leftPlace nm K ∘ rightPlace N M) (rightPlace nm K)
    (glue_boundary nm.outlet K.inlet)
  let back := Glue.desc N.outlet mk.inlet (leftPlace nm K ∘ leftPlace N M) backMK
    (fun y => congrArg (leftPlace nm K) (glue_boundary N.outlet M.inlet y))
  refine ⟨forward, back, ?_, ?_⟩
  · rintro ⟨(⟨a⟩ | p)⟩
    · rcases a with ⟨p | p⟩ <;> rfl
    · rfl
  · rintro ⟨(p | ⟨a⟩)⟩
    · rfl
    · rcases a with ⟨p | p⟩ <;> rfl

/-- Serial associativity, including the canonical actions on places and transitions. -/
theorem compose_assoc (N : Network X Y) (M : Network Y Z) (K : Network Z W) :
    ∃ i : Iso (Equiv.refl X) (Equiv.refl W) (compose (compose N M) K)
        (compose N (compose M K)),
      i.place = composeAssocPlaces N M K ∧ i.transition = Equiv.sumAssoc _ _ _ := by
  refine ⟨⟨composeAssocPlaces N M K, Equiv.sumAssoc _ _ _, ?_, fun _ => rfl, fun _ => rfl⟩,
    rfl, rfl⟩
  rintro s ((t | t) | t) <;>
    simp only [Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
        Equiv.sumAssoc_apply_inr, compose, Sum.elim_inl, Sum.elim_inr,
        ← Finsupp.mapDomain_comp] <;> rfl

/-- An identity network on the inlet side leaves the network unchanged up to isomorphism. -/
theorem compose_left_unit [Finite X] (N : Network X Y) :
    ∃ i : Iso (Equiv.refl X) (Equiv.refl Y) (compose (identity X) N) N,
      (∀ p, i.place (rightPlace (identity X) N p) = p) ∧ i.transition = Equiv.emptySum _ _ := by
  let e : (compose (identity X) N).Place ≃ N.Place := {
    toFun := Glue.desc (identity X).outlet N.inlet N.inlet id (fun _ => rfl)
    invFun := rightPlace (identity X) N
    left_inv := by
      rintro ⟨(x | p)⟩
      · exact (glue_boundary (identity X).outlet N.inlet x).symm
      · rfl
    right_inv := fun _ => rfl }
  refine ⟨⟨e, Equiv.emptySum _ _, ?_, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, rfl⟩
  rintro s (t | t)
  · exact t.elim
  · change Finsupp.mapDomain e (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id

/-- An identity network on the outlet side leaves the network unchanged up to isomorphism. -/
theorem compose_right_unit [Finite Y] (N : Network X Y) :
    ∃ i : Iso (Equiv.refl X) (Equiv.refl Y) (compose N (identity Y)) N,
      (∀ p, i.place (leftPlace N (identity Y) p) = p) ∧ i.transition = Equiv.sumEmpty _ _ := by
  let e : (compose N (identity Y)).Place ≃ N.Place := {
    toFun := Glue.desc N.outlet (identity Y).inlet id N.outlet (fun _ => rfl)
    invFun := leftPlace N (identity Y)
    left_inv := by
      rintro ⟨(p | y)⟩
      · rfl
      · exact glue_boundary N.outlet (identity Y).inlet y
    right_inv := fun _ => rfl }
  refine ⟨⟨e, Equiv.sumEmpty _ _, ?_, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, rfl⟩
  rintro s (t | t)
  · change Finsupp.mapDomain e (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  · exact t.elim

/-- Reassociating three parallel networks preserves their port and reaction data. -/
theorem tensor_assoc {A B : Type u} (N : Network X Y) (M : Network X' Y') (K : Network A B) :
    ∃ i : Iso (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (tensor (tensor N M) K)
        (tensor N (tensor M K)),
      i.place = Equiv.sumAssoc _ _ _ ∧ i.transition = Equiv.sumAssoc _ _ _ := by
  refine ⟨⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s ((t | t) | t) <;>
      simp only [Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr,
        Equiv.sumAssoc_apply_inr, tensor, Sum.elim_inl, Sum.elim_inr,
        ← Finsupp.mapDomain_comp] <;> rfl
  · rintro ((x | x) | x) <;> rfl
  · rintro ((y | y) | y) <;> rfl

/-- The empty network serves as the parallel unit. -/
abbrev emptyNetwork : Network PEmpty.{u+1} PEmpty := identity _

/-- The empty network is a left unit for parallel composition. -/
theorem tensor_left_unit (N : Network X Y) :
    ∃ i : Iso (Equiv.emptySum PEmpty.{u+1} X) (Equiv.emptySum PEmpty.{u+1} Y)
        (tensor emptyNetwork.{u} N) N,
      i.place = Equiv.emptySum _ _ ∧ i.transition = Equiv.emptySum _ _ := by
  refine ⟨⟨Equiv.emptySum _ _, Equiv.emptySum _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s (t | t)
    · exact t.elim
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
      rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
  · rintro (x | x)
    · exact x.elim
    · rfl
  · rintro (y | y)
    · exact y.elim
    · rfl

/-- The empty network is a right unit for parallel composition. -/
theorem tensor_right_unit (N : Network X Y) :
    ∃ i : Iso (Equiv.sumEmpty X PEmpty.{u+1}) (Equiv.sumEmpty Y PEmpty.{u+1})
        (tensor N emptyNetwork.{u}) N,
      i.place = Equiv.sumEmpty _ _ ∧ i.transition = Equiv.sumEmpty _ _ := by
  refine ⟨⟨Equiv.sumEmpty _ _, Equiv.sumEmpty _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s (t | t)
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ (N.stoich s t)) = N.stoich s t
      rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
    · exact t.elim
  · rintro (x | x)
    · rfl
    · exact x.elim
  · rintro (y | y)
    · rfl
    · exact y.elim

/-- Swap both summands, including their boundaries and stoichiometric data. -/
def braiding (N : Network X Y) (M : Network X' Y') :
    Iso (Equiv.sumComm _ _) (Equiv.sumComm _ _) (tensor N M) (tensor M N) where
  place := Equiv.sumComm _ _
  transition := Equiv.sumComm _ _
  map_stoich := by
    rintro s (t | t) <;>
      dsimp only [tensor, Equiv.sumComm, Sum.elim_inl, Sum.elim_inr] <;>
      simp only [← Finsupp.mapDomain_comp] <;> rfl
  map_inlet := by rintro (x | x) <;> rfl
  map_outlet := by rintro (y | y) <;> rfl

/-- Swapping parallel networks exchanges their boundary summands. -/
theorem tensor_braiding (N : Network X Y) (M : Network X' Y') :
    ∃! i : Iso (Equiv.sumComm _ _) (Equiv.sumComm _ _) (tensor N M) (tensor M N),
      i.place = Equiv.sumComm _ _ ∧ i.transition = Equiv.sumComm _ _ := by
  refine ⟨braiding N M, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨p, t, hs, hi, ho⟩ ⟨rfl, rfl⟩
  rfl

/-- Swapping the two summands twice restores their original order. -/
theorem braiding_involutive (N : Network X Y) (M : Network X' Y') :
    (∀ p, (braiding M N).place ((braiding N M).place p) = p) ∧
    (∀ t, (braiding M N).transition ((braiding N M).transition t) = t) := by
  constructor <;> rintro (_ | _) <;> rfl

section Interchange

variable (N : Network X Y) (K : Network Y Z) (M : Network X' Y') (L : Network Y' Z')

/-- Distribute the quotient over the two parallel components. -/
def interchangePlaces :
    (tensor (compose N K) (compose M L)).Place ≃ (compose (tensor N M) (tensor K L)).Place := by
  let left := tensor N M
  let right := tensor K L
  let fromNK := Glue.desc N.outlet K.inlet
    (leftPlace left right ∘ Sum.inl) (rightPlace left right ∘ Sum.inl)
    (fun y => glue_boundary left.outlet right.inlet (Sum.inl y))
  let fromML := Glue.desc M.outlet L.inlet
    (leftPlace left right ∘ Sum.inr) (rightPlace left right ∘ Sum.inr)
    (fun y => glue_boundary left.outlet right.inlet (Sum.inr y))
  let back := Glue.desc left.outlet right.inlet (Sum.map (leftPlace N K) (leftPlace M L))
    (Sum.map (rightPlace N K) (rightPlace M L)) (by
      rintro (y | y)
      · exact congrArg Sum.inl (glue_boundary N.outlet K.inlet y)
      · exact congrArg Sum.inr (glue_boundary M.outlet L.inlet y))
  refine ⟨Sum.elim fromNK fromML, back, ?_, ?_⟩
  · rintro (p | q)
    · rcases p with ⟨a | b⟩ <;> rfl
    · rcases q with ⟨a | b⟩ <;> rfl
  · rintro ⟨(p | q)⟩
    · cases p <;> rfl
    · cases q <;> rfl

/-- Serial composition distributes over matching parallel branches up to isomorphism. -/
theorem interchange :
    ∃ i : Iso (Equiv.refl _) (Equiv.refl _) (tensor (compose N K) (compose M L))
        (compose (tensor N M) (tensor K L)),
      i.place = interchangePlaces N K M L ∧ i.transition = Equiv.sumSumSumComm _ _ _ _ := by
  refine ⟨⟨interchangePlaces N K M L, Equiv.sumSumSumComm _ _ _ _, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro s ((t | t) | (t | t)) <;>
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.mapDomain _ _)) =
        Finsupp.mapDomain _ (Finsupp.mapDomain _ _) <;>
      simp only [← Finsupp.mapDomain_comp] <;> rfl
  · rintro (x | x) <;> rfl
  · rintro (z | z) <;> rfl

end Interchange

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Amount present at an outlet of an open network. -/
def outletAmount (N : Network X Y) (c : N.Place → Quantity Concentration)
    (y : Y) (v : Quantity Volume) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (c (N.outlet y) * v)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem outletAmount_value (N : Network X Y) (c : N.Place → Quantity Concentration)
    (y : Y) (v : Quantity Volume) :
    (outletAmount N c y v).value =
      (c (N.outlet y)).value * v.value := by
  unfold outletAmount
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_outletAmount (u : UnitScale)
    (N : Network X Y) (c : N.Place → Quantity Concentration)
    (y : Y) (v : Quantity Volume) :
    toUnits u (outletAmount N c y v) =
      toUnits u (c (N.outlet y)) * toUnits u v := by
  rw [outletAmount, toUnits_cast, toUnits_mul]

/-- Both networks read the same concentration at a glued port. -/
theorem outletAmount_compose (N : Network X Y) (M : Network Y Z)
    (c : (compose N M).Place → Quantity Concentration) (y : Y) (v : Quantity Volume) :
    (outletAmount N (c ∘ leftPlace N M) y v).value =
      (c (rightPlace N M (M.inlet y))).value * v.value := by
  rw [outletAmount_value, Function.comp_apply]
  exact congrArg (fun p => (c p).value * v.value) (glue_boundary N.outlet M.inlet y)

end

end

/-- Combining input multisets commutes with passage to signed stoichiometry. -/
theorem combined_input {X Y : Type} (N : Network X Y) (r s : N.Transition) :
    netOfComplex (N.stoich .input r + N.stoich .input s) =
      netOfComplex (N.stoich .input r) + netOfComplex (N.stoich .input s) :=
  netOfComplex_add _ _

end Chemlib.Composition.OpenNetworks
