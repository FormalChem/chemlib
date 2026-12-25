/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.StoichiometricSystemClass

public import Chemlib.Foundations.ChemicalSystemClass

public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Structure.ChemicalGraph
public import Chemlib.Structure.MolecularGraph
public import Chemlib.Structure.TetrahedralChirality

/-!
# Bond multiplicity, composition and ordered tetrahedral sites on one graph

## Physical scope

- **Physical idealizations**: Finite labeled molecular graph with element labels, bond
  orders, formal charges and optional four-coordinate tetrahedral stereocentre geometry;
  connected organic skeletons with bond orders bounded by neutral valence, and tetrahedral
  carbon with four monatomic substituents.
- **Validity regime**: Finite vertex and edge sets with decidable adjacency; connected graph
  for unsaturation and balance statements; bonded neighbor counts within neutral valence;
  four-centre ligand injection enumerating all neighbors; nondegenerate tetrahedral
  orientation for chirality statements.
- **Failure modes**: Disconnected graphs, hypervalent or radical species outside the
  neutral-valence bounds, missing stereocentre annotations (`none` does not assert
  achirality), and planar or other coordination geometries lie outside the model.
- **Regime-independent results**: `unsaturation`, `organicBalance`, `carbonHydrogens`,
  `chargeConservation`, `duplicateLigands`, `oddRelabel`, `evenRelabel`, `methane` and
  `bromochlorofluoromethane`.
-/

@[expose] public section

namespace Chemlib.Structure.MolecularCore

open ChemicalGraph MolecularGraph TetrahedralChirality Foundations Kinetics

noncomputable section

variable {E V : Type*}

/-- The four slots enumerate exactly the neighbors of the site. -/
structure Centre (G : SimpleGraph V) (v : V) where
  /-- Injection enumerating the four bonded neighbors of site `v`. -/
  ligand : Fin 4 ↪ V
  neighbors : ∀ w, G.Adj v w ↔ w ∈ Set.range ligand
  /-- Three-dimensional Cartesian coordinates of the four ligands. -/
  position : Fin 4 → Fin 3 → ℝ

/-- Absence of a site annotation does not assert achirality. -/
structure MolecularRecord (E V : Type*) where
  /-- Underlying labeled molecular graph. -/
  mol : LabeledMolecularGraph E V
  /-- Optional four-coordinate geometric site annotation at each vertex. -/
  centres : ∀ v, Option (Centre mol.graph v) := fun _ => none

section Skeleton

variable [Fintype V] [DecidableEq V] (A : MolecularRecord OrganicElement V)
  [DecidableRel A.mol.graph.Adj]

theorem unsaturation (hc : A.mol.graph.Connected) :
    (degreeOfUnsaturation A.mol : ℤ) =
      totalIHD A.mol.graph (excessBondOrder A.mol) ∧
    (totalBondSum A.mol : ℤ) + 1 =
      Fintype.card V + totalIHD A.mol.graph (excessBondOrder A.mol) := by
  have h := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc
  rw [Nat.card_eq_fintype_card] at h
  have hr := cycleRank_nonneg A.mol.graph
  have hb := totalBondSum_eq_card_add_excess A.mol
  unfold totalIHD degreeOfUnsaturation
  unfold cycleRank at *
  omega

theorem organicBalance (hc : A.mol.graph.Connected) (hh : ∀ v, A.mol.elem v ≠ .H)
    (hv : ∀ v, totalBondOrder A.mol v ≤ (A.mol.elem v).neutralValence) :
    2 * totalIHD A.mol.graph (excessBondOrder A.mol) + implicitHydrogens A.mol +
      composition A.mol .halogen = 2 * composition A.mol .C + (composition A.mol .N : ℤ) + 2 := by
  rw [← (unsaturation A hc).1]
  exact_mod_cast twice_dbe_labeled A.mol hc hh hv

omit [DecidableEq V] in
theorem carbonHydrogens (hc : ∀ v, A.mol.elem v = .C)
    (hv : ∀ v, totalBondOrder A.mol v ≤ 4) :
    (implicitHydrogens A.mol : ℤ) + 2 * excessBondOrder A.mol = hydrogenCount A.mol.graph := by
  classical
  have hb := bondOrder_handshaking A.mol
  have he := totalBondSum_eq_card_add_excess A.mol
  have hd := A.mol.graph.sum_degrees_eq_twice_card_edges
  unfold implicitHydrogens hydrogenCount
  rw [Nat.cast_sum]
  simp only [hc, OrganicElement.neutralValence, Nat.cast_sub (hv _), Nat.cast_ofNat,
    Finset.sum_sub_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, hb, he, hd]
  omega

end Skeleton

theorem chargeConservation {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {W : S → Type*} [∀ s, Fintype (W s)]
    (A : ∀ s, MolecularRecord E (W s)) (N : ReactionNetwork S C R) {x c : S → ℝ}
    (h : ∀ r, ∑ s, totalFormalCharge (A s).mol * StoichCore.intStoich N s r = 0)
    (hx : x - c ∈ N.stoichSubspace) :
    dotProduct (fun s => (totalFormalCharge (A s).mol : ℝ)) x =
      dotProduct (fun s => (totalFormalCharge (A s).mol : ℝ)) c :=
  charge_conservation_on_compatClass (fun s => (A s).mol) N h hx

variable (A : MolecularRecord E V) {v : V}

/-- Labels must distinguish whole substituents when the attached elements alone do not. -/
def AchiralLabels (L : Fin 4 → E) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = -1 ∧
    (∀ i, L (σ i) = L i) ∧ ∀ p, orient (p ∘ σ) = -orient p

theorem duplicateLigands (c : Centre A.mol.graph v) {i j : Fin 4} (h : i ≠ j)
    (he : A.mol.elem (c.ligand i) = A.mol.elem (c.ligand j)) :
    AchiralLabels (A.mol.elem ∘ c.ligand) :=
  achiral_of_duplicate_ligand_label _ h he

theorem oddRelabel (c : Centre A.mol.graph v) (hn : orient c.position ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hs : σ.sign = -1) :
    chiralSign (c.position ∘ σ) ↔ ¬ chiralSign c.position := by
  have h := (chiralSign_wellDefined c.position hn σ).not.mpr (by rw [hs]; decide)
  tauto

theorem evenRelabel [Fintype V] [DecidableEq E] (c : Centre A.mol.graph v)
    (hn : orient c.position ≠ 0) (σ : Equiv.Perm (Fin 4)) (hs : σ.sign = 1)
    (sites : ∀ w, Option (Centre A.mol.graph w)) :
    composition ({ A with centres := sites }).mol = composition A.mol ∧
    totalFormalCharge ({ A with centres := sites }).mol = totalFormalCharge A.mol ∧
    (chiralSign (c.position ∘ σ) ↔ chiralSign c.position) :=
  ⟨rfl, rfl, (chiralSign_wellDefined c.position hn σ).mpr hs⟩

/-- Atomic numbers on a tetrahedral carbon with four monatomic substituents. -/
def carbonStar (z : Fin 4 → ℕ) : LabeledMolecularGraph ℕ (Option (Fin 4)) where
  graph := SimpleGraph.starGraph none
  elem := fun w => w.elim 6 z
  bondOrder e := if e ∈ (SimpleGraph.starGraph (none : Option (Fin 4))).edgeSet then 1 else 0
  formalCharge _ := 0
  bondOrder_eq_zero_of_not_mem _ h := ite_eq_right h
  bondOrder_pos_of_mem _ h := by simp [h]

/-- Regular tetrahedral geometric site on the central carbon of `carbonStar z`. -/
def carbonCentre (z : Fin 4 → ℕ) : Centre (carbonStar z).graph none where
  ligand := ⟨some, Option.some_injective _⟩
  neighbors w := by cases w <;> simp [carbonStar, Set.mem_range]
  position := regularTetrahedron

/-- Molecular record for a single tetrahedral carbon bearing substituents `z`. -/
def tetrahedralCarbon (z : Fin 4 → ℕ) : MolecularRecord ℕ (Option (Fin 4)) where
  mol := carbonStar z
  centres
    | none => some (carbonCentre z)
    | some _ => none

theorem methane :
    let A := tetrahedralCarbon (fun _ => 1)
    A.centres none = some (carbonCentre (fun _ => 1)) ∧ composition A.mol 1 = 4 ∧
      composition A.mol 6 = 1 ∧ AchiralLabels (A.mol.elem ∘ (carbonCentre (fun _ => 1)).ligand) :=
  ⟨rfl, by decide, by decide, duplicateLigands _ _ (i := 0) (j := 1) (by decide) rfl⟩

theorem bromochlorofluoromethane :
    let z : Fin 4 → ℕ := ![1, 9, 17, 35]
    let A := tetrahedralCarbon z
    A.centres none = some (carbonCentre z) ∧ orient (carbonCentre z).position ≠ 0 ∧
      ¬ AchiralLabels (A.mol.elem ∘ (carbonCentre z).ligand) := by
  intro z A
  refine ⟨rfl, regularTetrahedron_orient_ne_zero, ?_⟩
  rintro ⟨σ, hs, hl, _⟩
  have hi : ∀ i j, z i = z j → i = j := by unfold z; decide
  have hid : σ = 1 := Equiv.ext fun i => hi _ _ (hl i)
  rw [hid, map_one] at hs
  exact (by decide : (1 : ℤˣ) ≠ -1) hs

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Mass of one molecular species from mixture amounts in moles and molar mass. -/
def speciesMass {A S : Type*} [Fintype S] [ChemicalMixture A S]
    (a : A) (i : S) (M : Quantity MolarMass) :
    Quantity (base .mass) :=
  Quantity.cast (by dim_eq)
    ((⟨ChemicalMixture.moles a i⟩ : Quantity (base .amount)) * M)

@[chemlib_simp] theorem speciesMass_value
    {A S : Type*} [Fintype S] [ChemicalMixture A S]
    (a : A) (i : S) (M : Quantity MolarMass) :
    (speciesMass a i M).value =
      ChemicalMixture.moles a i * M.value := by
  unfold speciesMass
  chemlib_units

@[chemlib_simp] theorem speciesMass_toUnits
    (u : UnitScale) {A S : Type*} [Fintype S] [ChemicalMixture A S]
    (a : A) (i : S) (M : Quantity MolarMass) :
    toUnits u (speciesMass a i M) =
      toUnits u (⟨ChemicalMixture.moles a i⟩ : Quantity (base .amount)) * toUnits u M := by
  simp only [speciesMass, toUnits_cast, toUnits_mul]

/-- Species mass change for extents supplied in moles. -/
def speciesMassChange {A S R : Type*} [Fintype R] [StoichiometricSystem A S R]
    (a : A) (v : R → ℝ) (i : S) (M : Quantity MolarMass) : Quantity (base .mass) :=
  Quantity.cast (by dim_eq)
    ((⟨StoichiometricSystem.change a v i⟩ : Quantity (base .amount)) * M)

end

end Chemlib.Structure.MolecularCore
