/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.DimensionalChemistry
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Finite molecular sites with model-dependent symmetry actions

Adjacency records an undirected bond without multiplicity. Each model chooses an action
of the same group on the sites. The action need not be faithful or transitive.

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

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Structure

/-- A family of simple molecular graphs equipped with bond-preserving symmetries. -/
structure MolecularStructure (M : Type*) (Site Symmetry : Type*) where
  /-- Enumeration of sites. -/
  fintypeSite : Fintype Site
  /-- Equality test on sites. -/
  decEqSite : DecidableEq Site
  /-- Group law shared by the models. -/
  groupSym : Group Symmetry
  /-- Action on sites chosen by each model. -/
  action : M → MulAction Symmetry Site
  /-- Bond relation. -/
  adjacency : M → Site → Site → Prop
  /-- Decision procedure for the bond relation. -/
  decAdj : ∀ m, DecidableRel (adjacency m)
  /-- Reversing a bond preserves adjacency. -/
  adj_symm : ∀ m ⦃u v⦄, adjacency m u v → adjacency m v u
  /-- No site is bonded to itself. -/
  adj_irrefl : ∀ m u, ¬ adjacency m u u
  /-- Simultaneous symmetry transformations preserve and reflect bonds. -/
  adj_equivariant : ∀ m (g : Symmetry) u v, letI := action m
    adjacency m (g • u) (g • v) ↔ adjacency m u v

namespace MolecularStructure

variable {M Site Symmetry : Type*} (sys : MolecularStructure M Site Symmetry) (m : M)

/-- The underlying simple graph on molecular sites. -/
def graph : SimpleGraph Site where
  Adj := adjacency sys m
  symm := ⟨fun _ _ h ↦ adj_symm sys m h⟩
  loopless := ⟨adj_irrefl sys m⟩

/-- Number of bonded neighbors of a site. -/
def degree (u : Site) : ℕ := ((graph sys m).neighborSet u).ncard

/-- The site permutation induced by a symmetry in the chosen model. -/
def perm (g : Symmetry) : Equiv.Perm Site :=
  letI := sys.groupSym
  letI := action sys m
  MulAction.toPerm g

/-- A symmetry preserves adjacency in both directions. -/
theorem adjacency_perm (g : Symmetry) (u v : Site) :
    adjacency sys m (perm sys m g u) (perm sys m g v) ↔ adjacency sys m u v :=
  adj_equivariant sys m g u v

/-- Applying the inverse symmetry to both endpoints also preserves bonds. -/
theorem adjacency_inv (g : Symmetry) (u v : Site) :
    letI := sys.groupSym
    adjacency sys m (perm sys m g⁻¹ u) (perm sys m g⁻¹ v) ↔ adjacency sys m u v :=
  letI := sys.groupSym
  adjacency_perm sys m g⁻¹ u v

/-- A symmetry transports the full neighbor set onto that of the transformed site. -/
theorem neighborSet_image (g : Symmetry) (u : Site) :
    perm sys m g '' (graph sys m).neighborSet u = (graph sys m).neighborSet (perm sys m g u) := by
  ext v
  obtain ⟨w, rfl⟩ := (perm sys m g).surjective v
  rw [(perm sys m g).injective.mem_set_image]
  exact (adjacency_perm sys m g u w).symm

/-- Symmetry-related sites have equal coordination numbers. -/
theorem degree_invariant (g : Symmetry) (u : Site) :
    degree sys m (perm sys m g u) = degree sys m u := by
  unfold degree
  rw [← neighborSet_image, Set.ncard_image_of_injective _ (perm sys m g).injective]

/-- Sites reachable from a given site by a symmetry. -/
def orbit (u : Site) : Set Site :=
  letI := sys.groupSym
  letI := action sys m
  MulAction.orbit Symmetry u

/-- A site observable preserved by each symmetry is constant on every orbit. -/
theorem constant_on_orbit {α : Type*} (f : Site → α)
    (hf : ∀ g u, f (perm sys m g u) = f u) {u v : Site} (hv : v ∈ orbit sys m u) :
    f v = f u := by
  obtain ⟨g, rfl⟩ := hv
  exact hf g u

/-- Every member of a site orbit has the same degree. -/
theorem degree_eq_of_mem_orbit {u v : Site} (hv : v ∈ orbit sys m u) :
    degree sys m v = degree sys m u :=
  constant_on_orbit sys m (degree sys m) (degree_invariant sys m) hv

/-- Symmetries fixing a specified site. -/
def stabilizer (u : Site) : Set Symmetry := {g | perm sys m g u = u}

/-- Orbit size times stabilizer size gives the full finite group order. -/
theorem orbit_stabilizer [Fintype Symmetry] (u : Site) :
    (orbit sys m u).ncard * (stabilizer sys m u).ncard = Fintype.card Symmetry := by
  classical
  let := sys.groupSym
  let := sys.fintypeSite
  let := action sys m
  change (MulAction.orbit Symmetry u).ncard *
    (MulAction.stabilizer Symmetry u : Set Symmetry).ncard = _
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group Symmetry u

/-- Each orbit size divides the order of a finite symmetry group. -/
theorem orbit_card_dvd [Fintype Symmetry] (u : Site) :
    (orbit sys m u).ncard ∣ Fintype.card Symmetry :=
  ⟨(stabilizer sys m u).ncard, (orbit_stabilizer sys m u).symm⟩

/-- The neighbor count agrees with the finite graph degree. -/
theorem degree_eq_graph_degree (u : Site) :
    letI := sys.fintypeSite
    letI : DecidableRel (graph sys m).Adj := decAdj sys m
    degree sys m u = (graph sys m).degree u := by
  let := sys.fintypeSite
  let : DecidableRel (graph sys m).Adj := decAdj sys m
  exact (graph sys m).ncard_neighborSet u

/-- Counting directed bonds by their starting site gives the sum of degrees. -/
theorem directed_bond_count :
    letI := sys.fintypeSite
    letI : DecidableRel (graph sys m).Adj := decAdj sys m
    Fintype.card (graph sys m).Dart = ∑ u, degree sys m u := by
  let := sys.fintypeSite
  let : DecidableRel (graph sys m).Adj := decAdj sys m
  simp_rw [degree_eq_graph_degree sys m]
  exact (graph sys m).dart_card_eq_sum_degrees

/-- Each undirected bond contributes twice to the total degree. -/
theorem sum_degrees :
    letI := sys.fintypeSite
    letI := sys.decEqSite
    letI : DecidableRel (graph sys m).Adj := decAdj sys m
    ∑ u, degree sys m u = 2 * (graph sys m).edgeFinset.card := by
  let := sys.fintypeSite
  let := sys.decEqSite
  let : DecidableRel (graph sys m).Adj := decAdj sys m
  simp_rw [degree_eq_graph_degree sys m]
  exact (graph sys m).sum_degrees_eq_twice_card_edges

/-- An even number of sites have odd coordination number. -/
theorem even_odd_degree_count :
    letI := sys.fintypeSite
    Even (Finset.univ.filter fun u ↦ Odd (degree sys m u)).card := by
  let := sys.fintypeSite
  let : DecidableRel (graph sys m).Adj := decAdj sys m
  simp_rw [degree_eq_graph_degree sys m]
  exact (graph sys m).even_card_odd_degree_vertices

open Chemlib.Foundations.Units

/-- Energy assigned to the bonds incident on a site at uniform energy per bond. -/
def incidentEnergy (u : Site) (bond : Quantity Energy) : Quantity Energy :=
  (degree sys m u : ℝ) • bond

/-- Symmetry-equivalent sites have equal incident bond energies. -/
theorem incidentEnergy_orbit {u v : Site} (hv : v ∈ orbit sys m u) (bond : Quantity Energy) :
    incidentEnergy sys m v bond = incidentEnergy sys m u bond := by
  unfold incidentEnergy
  rw [degree_eq_of_mem_orbit sys m hv]

end MolecularStructure

end Chemlib.Structure
