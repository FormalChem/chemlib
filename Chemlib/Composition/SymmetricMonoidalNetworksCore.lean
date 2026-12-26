/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.StoichTactics
public import Chemlib.Composition.OpenNetworks

/-!
# Symmetric monoidal category of open reaction networks

J. C. Baez and B. S. Pollard, *A compositional framework for reaction networks*,
Reviews in Mathematical Physics **29** (2017), 1750028.
https://doi.org/10.1142/S0129055X17500283
The legs of a decorated cospan may identify ports. We therefore keep the finite
network of `OpenNetworks` as decoration and attach arbitrary boundary functions.
When the legs are embeddings the construction agrees with the original gluing.

## ModelAssumptions

- **Premise structure**: `OpenNetCat` (2 local fields — `carrier`, `finite`; no parent). `Cospan`
  (2 local fields — `input`, `output`; extends `Network Empty Empty` with 7 inherited fields —
  `Place`, `Transition`, `finitePlace`, `finiteTransition`, `stoich`, `inlet`, `outlet`).
  `Relabel` (5 local fields — `p`, `t`, `st`, `inp`, `out`; no parent).
- **Physical idealizations**: Ports may coincide at the apex and relabelings identify equivalent
  networks.
- **Validity regime**: Finite boundaries and finite networks carry exact multisets with no kinetic
  parameters.
- **Failure modes**: A map that merges distinct places is not a relabeling and need not preserve
  the arrow.
- **Regime-independent results**: The fold and empty maps define multiplication and unit
  independently of reaction rates.

`OpenNetCat` requires finite port sets. The decoration in `Cospan` requires finite
place and transition sets and a natural-number multiset on each side of each
transition. Isomorphisms preserve both multisets and both port maps.
-/

@[expose] public section

namespace Chemlib.Composition.SymmetricMonoidalNetworks

open Chemlib.Composition.OpenNetworks (Network)

noncomputable section

/-- An object is a finite type of boundary ports. -/
structure OpenNetCat where
  /-- Underlying type of boundary ports. -/
  carrier : Type
  [finite : Finite carrier]

attribute [instance] OpenNetCat.finite
instance : CoeSort OpenNetCat Type := ⟨OpenNetCat.carrier⟩

/-- A finite reaction network with two labeling functions for its ports. -/
structure Cospan (X Y : Type) extends Network Empty Empty where
  /-- Assignment of input ports to places. -/
  input : X → Place
  /-- Assignment of output ports to places. -/
  output : Y → Place

attribute [local instance] Network.finitePlace Network.finiteTransition

variable {A B C D : Type}

/-- Regard a network with embedded ports as a decorated cospan. -/
def ofNetwork (N : Network A B) : Cospan A B :=
  ⟨⟨N.Place, N.Transition, N.stoich,
    Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty⟩, N.inlet, N.outlet⟩

/-- Isomorphisms relabel places and transitions and commute with both port maps. -/
structure Relabel (N : Cospan A B) (M : Cospan C D) (i : A → C) (o : B → D) where
  /-- Bijection of apex places. -/
  p : N.Place ≃ M.Place
  /-- Bijection of transitions. -/
  t : N.Transition ≃ M.Transition
  st : ∀ s a, Finsupp.mapDomain p (N.stoich s a) = M.stoich s (t a)
  inp : ∀ a, p (N.input a) = M.input (i a)
  out : ∀ a, p (N.output a) = M.output (o a)

private abbrev Fixed (N M : Cospan A B) := Relabel N M id id

private def reflIso (N : Cospan A B) : Fixed N N :=
  ⟨.refl _, .refl _, fun _ _ => Finsupp.mapDomain_id, fun _ => rfl, fun _ => rfl⟩

private def symIso {N M : Cospan A B} (e : Fixed N M) : Fixed M N where
  p := e.p.symm
  t := e.t.symm
  st s a := by
    rw [← e.t.apply_symm_apply a, ← e.st, ← Finsupp.mapDomain_comp]
    simp
  inp x := e.p.symm_apply_eq.mpr (e.inp x).symm
  out x := e.p.symm_apply_eq.mpr (e.out x).symm

private def transIso {N M K : Cospan A B} (e : Fixed N M) (f : Fixed M K) : Fixed N K where
  p := e.p.trans f.p
  t := e.t.trans f.t
  st s a := by rw [Equiv.coe_trans, Finsupp.mapDomain_comp, e.st, f.st]; rfl
  inp x := (congrArg f.p (e.inp x)).trans (f.inp x)
  out x := (congrArg f.p (e.out x)).trans (f.out x)

/-- Equivalence relation given by relabeling the decorated apex. -/
def networkSetoid (A B : Type) : Setoid (Cospan A B) where
  r N M := Nonempty (Relabel N M id id)
  iseqv := by
    exact ⟨fun N => ⟨reflIso N⟩, fun h => h.map symIso,
      fun ⟨e⟩ ⟨f⟩ => ⟨transIso e f⟩⟩

/-- Decorated cospans modulo relabeling. -/
abbrev Arrow (A B : Type) := Quotient (networkSetoid A B)

/-- Arrow represented by the given decorated cospan. -/
def arrow (N : Cospan A B) : Arrow A B := Quotient.mk _ N

private theorem sound {N M : Cospan A B} (e : Fixed N M) : arrow N = arrow M :=
  Quotient.sound ⟨e⟩

/-- The original boundary-preserving isomorphisms descend to equality of arrows. -/
theorem ofNetwork_iso {N M : Network A B}
    (e : OpenNetworks.Iso (.refl A) (.refl B) N M) :
    arrow (ofNetwork N) = arrow (ofNetwork M) :=
  sound ⟨e.place, e.transition, e.map_stoich, e.map_inlet, e.map_outlet⟩

/-- Equality in the category is exactly boundary-preserving network isomorphism. -/
theorem arrow_eq_iff {N M : Cospan A B} :
    arrow N = arrow M ↔ Nonempty (Relabel N M id id) :=
  ⟨Quotient.exact, fun ⟨e⟩ => sound e⟩

private theorem openNetCat_nonempty : Nonempty OpenNetCat := ⟨⟨Empty⟩⟩

private theorem cospan_nonempty (X : OpenNetCat) : Nonempty (Cospan X X) :=
  ⟨ofNetwork (OpenNetworks.identity X)⟩

private theorem relabel_nonempty (N : Cospan A B) : Nonempty (Relabel N N id id) :=
  ⟨reflIso N⟩

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Amount sampled at an input of a decorated cospan. -/
def inputAmount (N : Cospan A B) (c : N.Place → Quantity Concentration)
    (a : A) (v : Quantity Volume) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (c (N.input a) * v)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem inputAmount_value (N : Cospan A B) (c : N.Place → Quantity Concentration)
    (a : A) (v : Quantity Volume) :
    (inputAmount N c a v).value =
      (c (N.input a)).value * v.value := by
  unfold inputAmount
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_inputAmount (u : UnitScale)
    (N : Cospan A B) (c : N.Place → Quantity Concentration)
    (a : A) (v : Quantity Volume) :
    toUnits u (inputAmount N c a v) =
      toUnits u (c (N.input a)) * toUnits u v := by
  rw [inputAmount, toUnits_cast, toUnits_mul]

/-- Pulling a concentration field back along a relabeling preserves input amounts. -/
theorem inputAmount_relabel {N : Cospan A B} {M : Cospan C D} {i : A → C} {o : B → D}
    (e : Relabel N M i o) (c : M.Place → Quantity Concentration) (a : A) (v : Quantity Volume) :
    inputAmount N (c ∘ e.p) a v = inputAmount M c (i a) v := by
  unfold inputAmount
  rw [Function.comp_apply, e.inp]

end

end
end Chemlib.Composition.SymmetricMonoidalNetworks

namespace Chemlib.Composition.SymmetricMonoidalNetworks

open Chemlib.Foundations StoichiometricSystem

/-- A change of transition coordinates preserves the response at each input port. -/
theorem input_change_relabel {X Y : Type} (N : Cospan X Y) {M R T : Type*}
    [Fintype R] [Fintype T] [StoichiometricSystem M N.Place R]
    (m : M) (e : T ≃ R) (v : R → ℝ) (x : X) :
    (Stoichiometry.castReal ((ν m).submatrix id e)).mulVec (v ∘ e) (N.input x) =
      change m v (N.input x) :=
  congrFun (change_relabel m e v) _

end Chemlib.Composition.SymmetricMonoidalNetworks
