/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.MolecularGraph
public import Chemlib.Structure.BurnsideOrbits
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

/-!
# Automorphism groups, orbit-stabilizer and molecular orbits

Graph automorphisms act on vertices and edges. Orbit-stabilizer relates orbit sizes to
the group order, and a stabilizer chain computes that order from successive indices.
Burnside counting links transitivity to the number of vertex orbits. For the six-membered
ring, the group has order twelve and the base edge has an orbit of size six.

## Physical scope

- **Dimensions and positivity**: Orbit sizes and group orders are dimensionless counts.
- **Model choices**: A simple graph represents the hydrogen-suppressed molecular skeleton.
  Each refined label records the vertex label and the set of neighbouring labels.
- **Validity window**: All graph automorphisms must preserve the labels for refined labels
  to agree along each orbit. The stabilizer product formula requires a trivial final stabilizer.
- **Failure modes**: A permutation that exchanges distinct labels can change the refined label.
  A graph symmetry need not preserve the spatial geometry of a molecule.
-/

@[expose] public section

namespace Chemlib.Structure.AutomorphismActions

open MulAction
open scoped Sym2

attribute [local instance] Classical.propDecidable

noncomputable section

/-- A vertex permutation preserves the adjacency relation when it carries adjacent vertices to
adjacent vertices and conversely. -/
def IsGraphAutomorphism {V : Type*} (Gr : SimpleGraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ i j, Gr.Adj (σ i) (σ j) ↔ Gr.Adj i j

/-- The automorphism group of a graph: the subgroup of vertex permutations that preserve
adjacency. -/
def graphAut {V : Type*} (Gr : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | IsGraphAutomorphism Gr σ}
  mul_mem' := by
    intro σ τ hσ hτ i j
    change Gr.Adj (σ (τ i)) (σ (τ j)) ↔ Gr.Adj i j
    rw [hσ, hτ]
  one_mem' := by
    intro i j
    change Gr.Adj i j ↔ Gr.Adj i j
    exact Iff.rfl
  inv_mem' := by
    intro σ h i j
    simpa using (h (σ⁻¹ i) (σ⁻¹ j)).symm

/-- Action of a vertex permutation on unordered pairs of vertices. Declared as a `local instance` so
that it is visible only inside this file. -/
local instance instPermSym2MulAction {V : Type*} : MulAction (Equiv.Perm V) (Sym2 V) where
  smul σ := Sym2.map σ
  one_smul := by
    intro x
    change Sym2.map (id : V → V) x = x
    rw [Sym2.map_id]
    rfl
  mul_smul := by
    intro σ τ x
    change Sym2.map (⇑(σ * τ)) x = Sym2.map (⇑σ) (Sym2.map (⇑τ) x)
    rw [show Sym2.map (⇑(σ * τ)) = Sym2.map (⇑σ) ∘ Sym2.map (⇑τ) by
      simp only [Equiv.Perm.coe_mul]
      exact Sym2.map_comp]
    rfl

/-- A labelling is invariant under the automorphism group when every automorphism preserves every
label. -/
def InvariantLabelling {V L : Type*} (Gr : SimpleGraph V) (lab : V → L) : Prop :=
  ∀ σ : Equiv.Perm V, IsGraphAutomorphism Gr σ → ∀ w, lab (σ w) = lab w

/-- One-step refinement of a vertex labelling: the label of the vertex together with the set of
labels carried by its neighbours. -/
def refinedLabel {V L : Type*} (Gr : SimpleGraph V) (lab : V → L) (v : V) : L × Set L :=
  (lab v, lab '' Gr.neighborSet v)

/-- Iterated point stabilizer of the first `i` points of a base sequence. -/
def pointStabilizer (H X : Type*) [Group H] [MulAction H X] (x : ℕ → X) (i : ℕ) : Subgroup H :=
  ⨅ j : Fin i, stabilizer H (x j)

/-- Relative index of a subgroup inside a larger one along a stabilizer chain, the quotient of the
two subgroup orders. -/
def relativeIndex {H : Type*} [Group H] [Fintype H] (L K : Subgroup H) : ℕ :=
  Fintype.card L / Fintype.card K

/-- The product of two graph automorphisms preserves adjacency. -/
theorem graphAut_mul {V : Type*} {Gr : SimpleGraph V} {σ τ : Equiv.Perm V}
    (hσ : IsGraphAutomorphism Gr σ) (hτ : IsGraphAutomorphism Gr τ) :
    IsGraphAutomorphism Gr (σ * τ) := by
  exact (graphAut Gr).mul_mem hσ hτ

/-- A graph automorphism carries the edge set onto itself. -/
theorem mem_edgeSet_map_iff {V : Type*} {Gr : SimpleGraph V} {σ : Equiv.Perm V}
    (h : IsGraphAutomorphism Gr σ) (e : Sym2 V) :
    Sym2.map σ e ∈ Gr.edgeSet ↔ e ∈ Gr.edgeSet := by
  induction e using Sym2.ind with
  | h a b => exact h a b

/-- Action of a graph automorphism on the edge set, induced by the action on unordered pairs.
Declared as a `local instance` so that it is visible only inside this file. -/
local instance instEdgeSetMulAction {V : Type*} [_finiteV : Fintype V] [_decEqV : DecidableEq V]
    (Gr : SimpleGraph V) : MulAction (graphAut Gr) Gr.edgeSet where
  smul σ e :=
    ⟨Sym2.map ((σ : graphAut Gr) : Equiv.Perm V) e.val,
      (mem_edgeSet_map_iff σ.property e.val).mpr e.property⟩
  one_smul := by
    intro e
    apply Subtype.ext
    change Sym2.map (((1 : graphAut Gr) : Equiv.Perm V)) e.val = e.val
    rw [show ((1 : graphAut Gr) : Equiv.Perm V) = (1 : Equiv.Perm V) from rfl,
      show (⇑(1 : Equiv.Perm V)) = (id : V → V) from rfl, Sym2.map_id]
    rfl
  mul_smul := by
    intro σ τ e
    apply Subtype.ext
    change Sym2.map (((σ * τ : graphAut Gr) : Equiv.Perm V)) e.val =
      Sym2.map ((σ : Equiv.Perm V)) (Sym2.map ((τ : Equiv.Perm V)) e.val)
    rw [show ((σ * τ : graphAut Gr) : Equiv.Perm V) = (σ : Equiv.Perm V) * (τ : Equiv.Perm V)
      from rfl]
    rw [show Sym2.map (⇑((σ : Equiv.Perm V) * (τ : Equiv.Perm V))) =
        Sym2.map (⇑(σ : Equiv.Perm V)) ∘ Sym2.map (⇑(τ : Equiv.Perm V)) by
      simp only [Equiv.Perm.coe_mul]
      exact Sym2.map_comp]
    rfl

/-- The size of a finite group orbit divides the group order. -/
theorem orbit_card_dvd_group {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (x : X) :
    Fintype.card (orbit G x) ∣ Fintype.card G := by
  exact ⟨Fintype.card (stabilizer G x), (card_orbit_mul_card_stabilizer_eq_card_group G x).symm⟩

/-- Orbits partition the vertices: a vertex in the orbit of another has the same orbit. -/
theorem orbit_eq_of_mem {V : Type*} {Gr : SimpleGraph V} {x y : V}
    (h : x ∈ orbit (graphAut Gr) y) : orbit (graphAut Gr) x = orbit (graphAut Gr) y := by
  exact orbit_eq_iff.mpr h

private theorem C6_adj_iff (u v : Fin 6) :
    Chemlib.Structure.MolecularGraph.C6.Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  revert u v
  simp only [Chemlib.Structure.MolecularGraph.C6, SimpleGraph.fromRel_adj]
  decide

private theorem C6_rotation_pow_apply (k i : Fin 6) :
    ((finRotate 6) ^ k.val) i = i + k := by
  revert i
  fin_cases k <;> decide

/-- Cyclic rotation of the six-membered ring is an automorphism of the ring graph, and the ring is
vertex transitive: the automorphism group carries any vertex to any other vertex. -/
theorem finRotate_isAut_C6_and_vertexTransitive :
    IsGraphAutomorphism Chemlib.Structure.MolecularGraph.C6 (finRotate 6) ∧
      ∀ u v : Fin 6, ∃ σ : graphAut Chemlib.Structure.MolecularGraph.C6, σ • u = v := by
  have hrot : IsGraphAutomorphism Chemlib.Structure.MolecularGraph.C6 (finRotate 6) := by
    intro i j
    rw [C6_adj_iff, C6_adj_iff, finRotate_apply, finRotate_apply]
    revert i j
    decide
  refine ⟨hrot, fun u v =>
    ⟨(⟨finRotate 6, hrot⟩ : graphAut Chemlib.Structure.MolecularGraph.C6) ^ (v - u).val, ?_⟩⟩
  change ((finRotate 6) ^ (v - u).val) u = v
  rw [C6_rotation_pow_apply]
  abel

/-- Vertices in one automorphism orbit carry equal refined labels, where the refined label records
the vertex label and the set of neighbour labels. -/
theorem refinedLabel_eq_of_mem_orbit {V L : Type*} {Gr : SimpleGraph V} {lab : V → L}
    (hlab : InvariantLabelling Gr lab) (σ : graphAut Gr) (v : V) :
    refinedLabel Gr lab (σ • v) = refinedLabel Gr lab v := by
  refine Prod.ext (hlab σ σ.property v) ?_
  ext label
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, rfl⟩ := (σ : Equiv.Perm V).surjective w
    exact ⟨u, (σ.property v u).mp hw, (hlab σ σ.property u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(σ : Equiv.Perm V) u, (σ.property v u).mpr hu, hlab σ σ.property u⟩

/-- Schreier stabilizer chain: the order of a finite group is the product of the successive
relative indices of the point stabilizers along a base sequence whose last stabilizer is
trivial. -/
theorem stabilizerChain_index_product {H X : Type*} [Group H] [MulAction H X] [Fintype H]
    (x : ℕ → X) {m : ℕ} (htriv : pointStabilizer H X x m = ⊥) :
    Fintype.card H = ∏ i : Fin m,
      relativeIndex (pointStabilizer H X x (i : ℕ)) (pointStabilizer H X x ((i : ℕ) + 1)) := by
  let K := pointStabilizer H X x
  have chain (i : ℕ) : K (i + 1) ≤ K i := by
    exact le_iInf fun j => iInf_le_of_le j.castSucc le_rfl
  have product (n : ℕ) :
      (∏ i : Fin n, relativeIndex (K i) (K (i.val + 1))) * Fintype.card (K n) =
        Fintype.card H := by
    induction n with
    | zero =>
      simp [K, pointStabilizer, ← Nat.card_eq_fintype_card]
    | succ n ih =>
      have hdiv : Fintype.card (K (n + 1)) ∣ Fintype.card (K n) := by
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le (chain n)
      rw [Fin.prod_univ_castSucc, mul_assoc]
      simpa only [Fin.val_castSucc, Fin.val_last, relativeIndex, Nat.div_mul_cancel hdiv] using ih
  have hlast : Fintype.card (K m) = 1 := by
    rw [← Nat.card_eq_fintype_card, show K m = ⊥ from htriv, Subgroup.card_bot]
  simpa only [hlast, mul_one] using (product m).symm

/-- The automorphism group has a single vertex orbit exactly when it is transitive on the
vertices. -/
theorem vertexOrbitCount_eq_one_iff_vertexTransitive {V : Type*} [Fintype V] [Nonempty V]
    (Gr : SimpleGraph V) :
    Chemlib.Structure.BurnsideOrbits.orbitCount (graphAut Gr) V = 1 ↔
      ∀ u v : V, ∃ σ : graphAut Gr, σ • u = v := by
  unfold Chemlib.Structure.BurnsideOrbits.orbitCount
  rw [Fintype.card_eq_one_iff_nonempty_unique,
    ← pretransitive_iff_unique_quotient_of_nonempty]
  exact ⟨fun h => h.exists_smul_eq, fun h => ⟨h⟩⟩

/-- Edge orbits of a graph with at least one edge: the automorphism group has a positive number of
orbits on the edge set. -/
theorem edgeOrbitCount_pos {V : Type*} [Fintype V] [DecidableEq V] (Gr : SimpleGraph V)
    (h : Gr.edgeSet.Nonempty) :
    0 < Chemlib.Structure.BurnsideOrbits.orbitCount (graphAut Gr) Gr.edgeSet := by
  exact Chemlib.Structure.BurnsideOrbits.orbitCount_pos h.to_subtype

/-- The stabilizer chain of a base sequence is linked to Burnside counting: the number of orbits
times the relative-index product of the chain equals the total number of fixed sites. -/
theorem orbitCount_mul_stabilizerChain_index_product {H X : Type*} [Group H] [MulAction H X]
    [Fintype H] [Fintype X] (x : ℕ → X) {m : ℕ} (htriv : pointStabilizer H X x m = ⊥) :
    Chemlib.Structure.BurnsideOrbits.orbitCount H X *
        (∏ i : Fin m, relativeIndex (pointStabilizer H X x (i : ℕ))
          (pointStabilizer H X x ((i : ℕ) + 1))) =
      Chemlib.Structure.BurnsideOrbits.fixedPointSum H X := by
  rw [← stabilizerChain_index_product x htriv]
  exact (sum_card_fixedBy_eq_card_orbits_mul_card_group H X).symm

private theorem C6_vertexOrbit_card :
    Fintype.card (orbit (graphAut Chemlib.Structure.MolecularGraph.C6) (0 : Fin 6)) = 6 := by
  have h : orbit (graphAut Chemlib.Structure.MolecularGraph.C6) (0 : Fin 6) = Set.univ :=
    Set.eq_univ_of_forall (finRotate_isAut_C6_and_vertexTransitive.2 0)
  rw [h]
  simp

/-- The automorphism group of the six-membered ring has order at least six. -/
theorem C6_automorphism_card_ge_six :
    6 ≤ Fintype.card (graphAut Chemlib.Structure.MolecularGraph.C6) := by
  have h := orbit_card_dvd_group (G := graphAut Chemlib.Structure.MolecularGraph.C6) (0 : Fin 6)
  rw [C6_vertexOrbit_card] at h
  exact Nat.le_of_dvd Fintype.card_pos h

/-- Order formula for the ring: the group order is six times the order of a vertex stabilizer. -/
theorem C6_vertexStabilizer_card_mul :
    Fintype.card (graphAut Chemlib.Structure.MolecularGraph.C6) =
      6 * Fintype.card (stabilizer (graphAut Chemlib.Structure.MolecularGraph.C6) (0 : Fin 6)) := by
  simpa only [C6_vertexOrbit_card] using
    (card_orbit_mul_card_stabilizer_eq_card_group
      (graphAut Chemlib.Structure.MolecularGraph.C6) (0 : Fin 6)).symm

/-- The edge of the six-membered ring joining the vertices `0` and `1`. -/
def C6baseEdge : Chemlib.Structure.MolecularGraph.C6.edgeSet :=
  ⟨s(0, 1), by
    rw [SimpleGraph.mem_edgeSet]
    simp [Chemlib.Structure.MolecularGraph.C6, SimpleGraph.fromRel_adj]⟩

private theorem C6_step_determines (σ τ : graphAut Chemlib.Structure.MolecularGraph.C6) (i : Fin 6)
    (hi : σ.val (i - 1) = τ.val (i - 1)) (hj : σ.val i = τ.val i) :
    σ.val (i + 1) = τ.val (i + 1) := by
  have forward (ρ : graphAut Chemlib.Structure.MolecularGraph.C6) :=
    (C6_adj_iff _ _).mp ((ρ.property i (i + 1)).mpr ((C6_adj_iff _ _).mpr (Or.inl rfl)))
  have back := (C6_adj_iff _ _).mp ((σ.property i (i - 1)).mpr ((C6_adj_iff _ _).mpr (Or.inr rfl)))
  have distinct (ρ : graphAut Chemlib.Structure.MolecularGraph.C6) :
      ρ.val (i + 1) ≠ ρ.val (i - 1) :=
    ρ.val.injective.ne ((by decide : ∀ j : Fin 6, j + 1 ≠ j - 1) i)
  have hs := forward σ
  have ht := forward τ
  have hsn := distinct σ
  have htn := distinct τ
  rw [← hj] at ht
  rw [← hi] at htn
  rcases back with h | h <;> rcases hs with h' | h' <;> rcases ht with h'' | h'' <;> grind

/-- A graph automorphism of the six-membered ring is determined by the images of the vertices `0`
and `1`. -/
private theorem C6_aut_determined (σ τ : graphAut Chemlib.Structure.MolecularGraph.C6)
    (h0 : (σ : Equiv.Perm (Fin 6)) 0 = (τ : Equiv.Perm (Fin 6)) 0)
    (h1 : (σ : Equiv.Perm (Fin 6)) 1 = (τ : Equiv.Perm (Fin 6)) 1) : σ = τ := by
  have h2 : (σ : Equiv.Perm (Fin 6)) 2 = (τ : Equiv.Perm (Fin 6)) 2 :=
    C6_step_determines σ τ 1 (by simpa using h0) h1
  have h3 : (σ : Equiv.Perm (Fin 6)) 3 = (τ : Equiv.Perm (Fin 6)) 3 :=
    C6_step_determines σ τ 2 (by simpa using h1) h2
  have h4 : (σ : Equiv.Perm (Fin 6)) 4 = (τ : Equiv.Perm (Fin 6)) 4 :=
    C6_step_determines σ τ 3 (by simpa using h2) h3
  have h5 : (σ : Equiv.Perm (Fin 6)) 5 = (τ : Equiv.Perm (Fin 6)) 5 :=
    C6_step_determines σ τ 4 (by simpa using h3) h4
  refine Subtype.ext (Equiv.ext ?_)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The automorphism group of the six-membered ring has exactly twelve elements, the order of the
dihedral group of the hexagon. Every automorphism is determined by the images of the vertices `0`
and `1`, which are an adjacent pair, so the group injects into the twelve ordered adjacent pairs,
and the six rotations together with the six reflections realize all twelve. -/
theorem C6_automorphism_card_eq_twelve :
    Fintype.card (graphAut Chemlib.Structure.MolecularGraph.C6) = 12 := by
  let S := stabilizer (graphAut Chemlib.Structure.MolecularGraph.C6) (0 : Fin 6)
  let neg : Equiv.Perm (Fin 6) := Equiv.swap 1 5 * Equiv.swap 2 4
  have hneg : IsGraphAutomorphism Chemlib.Structure.MolecularGraph.C6 neg := by
    intro i j
    rw [C6_adj_iff, C6_adj_iff]
    revert i j
    decide
  let reflection : S := ⟨⟨neg, hneg⟩, by change neg 0 = 0; decide⟩
  have distinct : (1 : S) ≠ reflection := by
    intro h
    exact (by decide : (1 : Fin 6) ≠ neg 1) (congrArg (fun g : S => g.val.val 1) h)
  have cover : (Finset.univ : Finset S) = {1, reflection} := by
    ext g
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have h0 : g.val.val 0 = 0 := g.property
    have h1 := (C6_adj_iff _ _).mp ((g.val.property 0 1).mpr C6baseEdge.property)
    rw [h0] at h1
    rcases h1 with h | h
    · exact Or.inl (Subtype.ext (C6_aut_determined _ _ h0 h))
    · exact Or.inr (Subtype.ext (C6_aut_determined _ _ h0 h))
  have hcard : Fintype.card S = 2 := by
    rw [Fintype.card, cover, Finset.card_pair distinct]
  rw [C6_vertexStabilizer_card_mul, hcard]

/-- The base edge of the six-membered ring has an automorphism orbit of exactly six edges, the
number of edges of the ring: the six rotations already carry the base edge onto the six successive
edges, and the reflection swapping its endpoints is a nonidentity automorphism fixing it, so the
edge stabilizer has order two and orbit-stabilizer gives orbit length twelve over two. -/
theorem C6_edgeOrbit_card_eq_six :
    Fintype.card (orbit (graphAut Chemlib.Structure.MolecularGraph.C6) C6baseEdge) = 6 := by
  let G := graphAut Chemlib.Structure.MolecularGraph.C6
  let rotation : G := ⟨finRotate 6, finRotate_isAut_C6_and_vertexTransitive.1⟩
  have image (k : Fin 6) : ((rotation ^ k.val) • C6baseEdge).val = s(k, k + 1) := by
    change s(((finRotate 6) ^ k.val) 0, ((finRotate 6) ^ k.val) 1) = _
    simp only [C6_rotation_pow_apply, zero_add, add_comm 1 k]
  have lower : 6 ≤ Fintype.card (orbit G C6baseEdge) := by
    refine Fintype.card_le_of_injective (fun k : Fin 6 =>
      (⟨(rotation ^ k.val) • C6baseEdge, ⟨rotation ^ k.val, rfl⟩⟩ : orbit G C6baseEdge)) ?_
    intro k j h
    have hp := congrArg (fun e : orbit G C6baseEdge => e.val.val) h
    change ((rotation ^ k.val) • C6baseEdge).val = ((rotation ^ j.val) • C6baseEdge).val at hp
    rw [image, image] at hp
    exact (by decide : ∀ a b : Fin 6, s(a, a + 1) = s(b, b + 1) → a = b) k j hp
  let flip : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4
  have hflip : IsGraphAutomorphism Chemlib.Structure.MolecularGraph.C6 flip := by
    intro i j
    rw [C6_adj_iff, C6_adj_iff]
    revert i j
    decide
  let reflection : stabilizer G C6baseEdge := ⟨⟨flip, hflip⟩, by
    apply Subtype.ext
    change s(flip 0, flip 1) = s(0, 1)
    decide⟩
  have two : 2 ≤ Fintype.card (stabilizer G C6baseEdge) := by
    refine Fintype.one_lt_card_iff.mpr ⟨1, reflection, fun h => ?_⟩
    exact (by decide : (0 : Fin 6) ≠ flip 0)
      (congrArg (fun g : stabilizer G C6baseEdge => g.val.val 0) h)
  have bound := Nat.mul_le_mul_left (Fintype.card (orbit G C6baseEdge)) two
  rw [card_orbit_mul_card_stabilizer_eq_card_group, show Fintype.card G = 12 from
    C6_automorphism_card_eq_twelve] at bound
  change Fintype.card (orbit G C6baseEdge) = 6
  omega

/-- Edge orbits of the induced action on the edge set: the orbit of an edge is a subgroup-index
divisor of the group order and is bounded by the number of edges. -/
theorem edgeOrbit_card_dvd_group_and_le {V : Type*} [Fintype V] [DecidableEq V]
    (Gr : SimpleGraph V) (e : Gr.edgeSet) :
    Fintype.card (orbit (graphAut Gr) e) ∣ Fintype.card (graphAut Gr) ∧
      Fintype.card (orbit (graphAut Gr) e) ≤ Fintype.card Gr.edgeSet := by
  exact ⟨orbit_card_dvd_group e, Fintype.card_subtype_le _⟩

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Mass on a symmetry orbit with equal atomic mass at equivalent sites. -/
def orbitMass {X : Type*} (g : SimpleGraph X) (x : X)
    (mass : Quantity (base .mass)) :
    Quantity (base .mass) :=
  Quantity.cast (by dim_eq)
    ((⟨(Nat.card (MulAction.orbit (graphAut g) x) : ℝ)⟩ : Quantity Dimensionless) * mass)

@[chemlib_simp] theorem orbitMass_value
    {X : Type*} (g : SimpleGraph X) (x : X)
    (mass : Quantity (base .mass)) :
    (orbitMass g x mass).value =
      (Nat.card (MulAction.orbit (graphAut g) x) : ℝ) * mass.value := by
  unfold orbitMass
  chemlib_units

@[chemlib_simp] theorem orbitMass_toUnits
    (u : UnitScale) {X : Type*} (g : SimpleGraph X) (x : X)
    (mass : Quantity (base .mass)) :
    toUnits u (orbitMass g x mass) =
      (Nat.card (MulAction.orbit (graphAut g) x) : ℝ) * toUnits u mass := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [orbitMass_value, Quantity.smul_value]

end

end Chemlib.Structure.AutomorphismActions

namespace Chemlib.Structure.AutomorphismActions

open MolecularStructureSystem

variable {M V Γ : Type*} [MolecularStructureSystem M V Γ] (m : M)

/-- The structure action factors through the full graph automorphism group. -/
theorem perm_mem_graphAut (g : Γ) : perm m g ∈ graphAut (graph m) :=
  fun u v => adjacency_perm m g u v

end Chemlib.Structure.AutomorphismActions
