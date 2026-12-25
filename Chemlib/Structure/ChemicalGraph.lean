/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.MolecularGraph
public import Chemlib.Structure.DegreeSequences
public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Kinetics.Network
public import Chemlib.Kinetics.StoichCore
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! # Element labels and bond orders in molecular graphs

## ModelAssumptions

- **Premise structure** Each vertex represents one atom with an element and formal charge.
  Positive integer bond orders are supported exactly on the edges of a simple graph.
- **Physical idealizations** Neutral valences are fixed and all halogens share one label.
- **Validity regime** Hydrogen completion assumes a connected heavy-atom skeleton with
  bond sums bounded by neutral valences. The parity rule assumes exact saturation.
- **Failure modes** Fractional bond orders and variable valences require other models.
  Formal charges are independent data and do not adjust neutral valences.
- **Regime-independent results** Weighted degree counting requires no valence assumptions.
  Reaction balance implies conservation throughout each stoichiometric compatibility class.
-/
@[expose] public section
namespace Chemlib.Structure.ChemicalGraph

open Finset Foundations Kinetics
open scoped Matrix

/-- A simple molecular graph with atom labels, bond multiplicities and formal charges. -/
structure LabeledMolecularGraph (E V : Type*) where
  /-- Bonded pairs of distinct atoms. -/
  graph : SimpleGraph V
  /-- Element at each atom. -/
  elem : V → E
  /-- Multiplicity on unordered pairs. -/
  bondOrder : Sym2 V → ℕ
  /-- Signed charge assigned to each atom. -/
  formalCharge : V → ℤ
  /-- Nonbonded pairs have zero multiplicity. -/
  bondOrder_eq_zero_of_not_mem : ∀ e, e ∉ graph.edgeSet → bondOrder e = 0
  /-- Every bond has positive multiplicity. -/
  bondOrder_pos_of_mem : ∀ e, e ∈ graph.edgeSet → 0 < bondOrder e

/-- Element classes in the neutral organic valence model. -/
inductive OrganicElement
  /-- Carbon. -/
  | C
  /-- Hydrogen. -/
  | H
  /-- Nitrogen. -/
  | N
  /-- Oxygen. -/
  | O
  /-- A monovalent halogen. -/
  | halogen
  deriving DecidableEq

/-- Ordinary valence in the neutral model. -/
def OrganicElement.neutralValence : OrganicElement → ℕ
  | .C => 4
  | .H | .halogen => 1
  | .N => 3
  | .O => 2

variable {E V : Type*}

/-- Number of atoms of a specified element. -/
def composition [Fintype V] [DecidableEq E] (M : LabeledMolecularGraph E V) (e : E) : ℕ :=
  #{v | M.elem v = e}

/-- Net formal charge of the molecule. -/
def totalFormalCharge [Fintype V] (M : LabeledMolecularGraph E V) : ℤ :=
  ∑ v, M.formalCharge v

/-- Each vertex contributes to precisely one element count. -/
theorem sum_composition_eq_card [Fintype E] [DecidableEq E] [Fintype V]
    (M : LabeledMolecularGraph E V) : ∑ e, composition M e = Fintype.card V :=
  (card_eq_sum_card_fiberwise (f := M.elem) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm.trans card_univ

section Bonds

/-- Bond multiplicity summed over all neighbors of an atom. -/
def totalBondOrder [Fintype V] (M : LabeledMolecularGraph E V)
    [DecidableRel M.graph.Adj] (v : V) : ℕ :=
  ∑ u ∈ M.graph.neighborFinset v, M.bondOrder s(v, u)

/-- Bond multiplicity summed once per edge. -/
def totalBondSum [Fintype V] (M : LabeledMolecularGraph E V)
    [DecidableRel M.graph.Adj] : ℕ := ∑ e ∈ M.graph.edgeFinset, M.bondOrder e

/-- Multiplicity beyond the first bond on each edge. -/
def excessBondOrder [Fintype V] (M : LabeledMolecularGraph E V)
    [DecidableRel M.graph.Adj] : ℕ := ∑ e ∈ M.graph.edgeFinset, (M.bondOrder e - 1)

variable [Fintype V] (M : LabeledMolecularGraph E V)
  [DecidableRel M.graph.Adj]

/-- Every neighbor contributes at least one unit of bond order. -/
theorem totalBondOrder_ge_degree (v : V) : M.graph.degree v ≤ totalBondOrder M v := by
  rw [← M.graph.card_neighborFinset_eq_degree, card_eq_sum_ones]
  exact sum_le_sum fun u hu => M.bondOrder_pos_of_mem _ ((M.graph.mem_neighborFinset _ _).mp hu)

/-- Counting oriented bonds by their source and then by their underlying edge. -/
theorem bondOrder_handshaking : ∑ v, totalBondOrder M v = 2 * totalBondSum M := by
  classical
  let w := fun d : M.graph.Dart => M.bondOrder d.edge
  calc
    _ = ∑ d, w d := by
      rw [← sum_fiberwise univ (fun d : M.graph.Dart => d.fst) w]
      refine sum_congr rfl fun v _ => ?_
      symm
      refine sum_bij (fun d _ => d.snd) ?_ ?_ ?_ ?_
      · intro d hd
        rw [← (mem_filter.mp hd).2]
        exact (M.graph.mem_neighborFinset _ _).mpr d.adj
      · intro a ha b hb heq
        ext
        · exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        · exact heq
      · intro u hu
        exact ⟨⟨(v, u), (M.graph.mem_neighborFinset _ _).mp hu⟩,
          mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · intro d hd
        rw [← (mem_filter.mp hd).2]
        rfl
    _ = ∑ e ∈ M.graph.edgeFinset, ∑ d with d.edge = e, w d :=
      (sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
        (fun d _ => M.graph.mem_edgeFinset.mpr d.edge_mem) w).symm
    _ = _ := by
      rw [totalBondSum, mul_sum]
      refine sum_congr rfl fun e he => ?_
      rw [sum_congr rfl (g := fun _ => M.bondOrder e)
        (fun d hd => congrArg M.bondOrder (mem_filter.mp hd).2), sum_const,
        M.graph.dart_edge_fiber_card e (M.graph.mem_edgeFinset.mp he), smul_eq_mul]

/-- The sum of the local bond orders is even. -/
theorem sum_totalBondOrder_even : Even (∑ v, totalBondOrder M v) :=
  ⟨totalBondSum M, by rw [bondOrder_handshaking, two_mul]⟩

/-- Splitting off the single bond shared by all edges leaves the excess. -/
theorem totalBondSum_eq_card_add_excess :
    totalBondSum M = M.graph.edgeFinset.card + excessBondOrder M := by
  calc
    _ = ∑ e ∈ M.graph.edgeFinset, (1 + (M.bondOrder e - 1)) :=
      sum_congr rfl fun e he =>
        (Nat.add_sub_of_le (M.bondOrder_pos_of_mem e (M.graph.mem_edgeFinset.mp he))).symm
    _ = _ := by simp [sum_add_distrib, excessBondOrder]

end Bonds

section Valence

/-- Number of single-bonded hydrogens needed to fill all neutral valences. -/
def implicitHydrogens [Fintype V]
    (M : LabeledMolecularGraph OrganicElement V)
    [DecidableRel M.graph.Adj] : ℕ :=
  ∑ v, ((M.elem v).neutralValence - totalBondOrder M v)

/-- Cycle rank of a connected skeleton plus the excess bond order. -/
def degreeOfUnsaturation [Fintype V]
    (M : LabeledMolecularGraph OrganicElement V)
    [DecidableRel M.graph.Adj] : ℕ :=
  (M.graph.edgeFinset.card + 1 - Fintype.card V) + excessBondOrder M

variable [Fintype V] (M : LabeledMolecularGraph OrganicElement V)
  [DecidableRel M.graph.Adj]

omit [DecidableRel M.graph.Adj] in
private theorem valence_count :
    (∑ v, (M.elem v).neutralValence) + composition M .H + composition M .halogen =
      2 * Fintype.card V + 2 * composition M .C + composition M .N := by
  rw [← card_univ]
  simp only [composition, card_eq_sum_ones, sum_filter]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  cases M.elem v <;> decide

/-- Saturation forces an even combined count of hydrogen, halogen and nitrogen atoms. -/
theorem nitrogen_rule_labeled (hval : ∀ v, totalBondOrder M v = (M.elem v).neutralValence) :
    Even (composition M .H + composition M .halogen + composition M .N) := by
  have h := valence_count M
  simp_rw [← hval] at h
  rw [bondOrder_handshaking] at h
  exact ⟨Fintype.card V + composition M .C + composition M .N - totalBondSum M, by omega⟩

/-- Hydrogen deficiency from a connected heavy-atom skeleton with bounded valences. -/
theorem twice_dbe_labeled (hconn : M.graph.Connected) (hnoH : ∀ v, M.elem v ≠ .H)
    (hbound : ∀ v, totalBondOrder M v ≤ (M.elem v).neutralValence) :
    2 * degreeOfUnsaturation M + implicitHydrogens M + composition M .halogen =
      2 * composition M .C + composition M .N + 2 := by
  have hc := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← M.graph.edgeFinset_card] at hc
  have hh : composition M .H = 0 := by simp [composition, hnoH]
  have hv := valence_count M
  have ht := sum_le_sum (s := univ) (fun v _ => hbound v)
  rw [degreeOfUnsaturation, implicitHydrogens, sum_tsub_distrib _ (fun v _ => hbound v)]
  rw [bondOrder_handshaking, totalBondSum_eq_card_add_excess] at ht ⊢
  omega

end Valence

section Species

variable {S C R : Type*} {W : S → Type*} [∀ s, Fintype (W s)]
  (mol : ∀ s, LabeledMolecularGraph E (W s))

/-- Element counts with one column per molecular species. -/
def elementMatrixOfSpecies [DecidableEq E] : Stoichiometry.ElementMatrix E S :=
  Matrix.of fun e s => (composition (mol s) e : ℤ)

/-- Integer charge of each species. -/
def chargeVectorOfSpecies : S → ℤ := fun s => totalFormalCharge (mol s)

noncomputable section

variable [Fintype S] [Fintype C] [Fintype R] [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R)

/-- The reaction vectors span the real range of the integer stoichiometric matrix. -/
theorem stoichSubspace_eq_castReal_intStoich :
    N.stoichSubspace = Stoichiometry.stoichSubspace
      (Stoichiometry.castReal (StoichCore.intStoich N)) := by
  rw [Stoichiometry.stoichSubspace_eq_span_cols, ReactionNetwork.stoichSubspace]
  have heq : (Stoichiometry.castReal (StoichCore.intStoich N)).col = N.rxnVec :=
    funext fun r => funext fun s => StoichCore.rxnVec_eq_intStoich N s r
  rw [heq]

/-- Element balance compares the product and reactant counts for each reaction. -/
theorem elementBalanced_of_species_iff [DecidableEq E] :
    Stoichiometry.ElementBalanced (elementMatrixOfSpecies mol) (StoichCore.intStoich N) ↔
      ∀ e r, ∑ s, (composition (mol s) e : ℤ) * (N.complexVec (N.target r) s : ℤ) =
        ∑ s, (composition (mol s) e : ℤ) * (N.complexVec (N.source r) s : ℤ) := by
  simp only [Stoichiometry.ElementBalanced, elementMatrixOfSpecies, Matrix.of_apply,
    StoichCore.intStoich, mul_sub, sum_sub_distrib, sub_eq_zero]

/-- Balanced reactions preserve element totals on a stoichiometric compatibility class. -/
theorem element_conservation_on_stoichCore [DecidableEq E] {x c : S → ℝ}
    (h : ∀ e r, ∑ s, (composition (mol s) e : ℤ) * (N.complexVec (N.target r) s : ℤ) =
      ∑ s, (composition (mol s) e : ℤ) * (N.complexVec (N.source r) s : ℤ))
    (hx : x - c ∈ N.stoichSubspace) :
    Stoichiometry.castReal (elementMatrixOfSpecies mol) *ᵥ x =
      Stoichiometry.castReal (elementMatrixOfSpecies mol) *ᵥ c := by
  rw [stoichSubspace_eq_castReal_intStoich] at hx
  exact Stoichiometry.element_conservation_on_compatClass
    ((elementBalanced_of_species_iff mol N).mpr h) hx

/-- Charge balance in every reaction preserves total charge throughout the class. -/
theorem charge_conservation_on_compatClass {x c : S → ℝ}
    (h : ∀ r, ∑ s, chargeVectorOfSpecies mol s * StoichCore.intStoich N s r = 0)
    (hx : x - c ∈ N.stoichSubspace) :
    dotProduct (fun s => (chargeVectorOfSpecies mol s : ℝ)) x =
      dotProduct (fun s => (chargeVectorOfSpecies mol s : ℝ)) c := by
  rw [stoichSubspace_eq_castReal_intStoich] at hx
  apply Stoichiometry.conservation_on_compatClass hx
  rw [Stoichiometry.mem_conservationSubspace_iff]
  intro r
  change ∑ s, (chargeVectorOfSpecies mol s : ℝ) * (StoichCore.intStoich N s r : ℝ) = 0
  exact_mod_cast h r

end

end Species

/-- Water with oxygen at site zero and two singly bonded hydrogens. -/
def waterGraph : LabeledMolecularGraph OrganicElement (Fin 3) where
  graph := SimpleGraph.starGraph 0
  elem i := if i = 0 then .O else .H
  bondOrder e := if e ∈ (SimpleGraph.starGraph (0 : Fin 3)).edgeSet then 1 else 0
  formalCharge _ := 0
  bondOrder_eq_zero_of_not_mem _ h := ite_eq_right h
  bondOrder_pos_of_mem _ h := by simp [h]

/-- Adjacency is decidable by comparison with the oxygen site. -/
instance : DecidableRel waterGraph.graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.starGraph (0 : Fin 3)).Adj)

/-- Water has two hydrogen atoms and one oxygen atom. -/
theorem waterGraph_composition : composition waterGraph .H = 2 ∧ composition waterGraph .O = 1 :=
  by decide

/-- Both oxygen and hydrogen attain their neutral valences in water. -/
theorem waterGraph_valence_exact :
    ∀ v, totalBondOrder waterGraph v = (waterGraph.elem v).neutralValence := by decide

/-- Water witnesses the existence of a labeled molecular graph on three sites. -/
theorem labeledMolecularGraph_nonempty :
    Nonempty (LabeledMolecularGraph OrganicElement (Fin 3)) := ⟨waterGraph⟩

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Contribution of a single element to the molecular mass. -/
def elementMass {A X : Type*} [Fintype X] [DecidableEq A]
    (g : LabeledMolecularGraph A X) (a : A)
    (mass : Quantity (base .mass)) :
    Quantity (base .mass) :=
  Quantity.cast (by dim_eq)
    ((⟨(composition g a : ℝ)⟩ : Quantity Dimensionless) * mass)

@[chemlib_simp] theorem elementMass_value
    {A X : Type*} [Fintype X] [DecidableEq A]
    (g : LabeledMolecularGraph A X) (a : A)
    (mass : Quantity (base .mass)) :
    (elementMass g a mass).value =
      (composition g a : ℝ) * mass.value := by
  unfold elementMass
  chemlib_units

@[chemlib_simp] theorem elementMass_toUnits
    (u : UnitScale) {A X : Type*} [Fintype X] [DecidableEq A]
    (g : LabeledMolecularGraph A X) (a : A)
    (mass : Quantity (base .mass)) :
    toUnits u (elementMass g a mass) =
      (composition g a : ℝ) * toUnits u mass := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [elementMass_value, Quantity.smul_value]

end

end Chemlib.Structure.ChemicalGraph
