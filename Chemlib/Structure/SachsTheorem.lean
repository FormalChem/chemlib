/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.SachsTheoremCore
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # The Sachs coefficient theorem and half filling in molecular graphs

For the adjacency polynomial `det(XI − A)`, `sachs_coeff` expresses the coefficient of
`X^(n-k)` as the sum of `(-1)^p * 2^c` over elementary figures on all k-vertex subsets.
Here `p` counts components and `c` counts polygon components of length at least three.

A cyclic permutation describes a polygon up to cyclic rotation. The set `{c, c⁻¹}` also
forgets its orientation. For a two-vertex component both directions give the same transposition.
`mem_sachsFigures_iff` characterizes the figures by disjoint supports, coverage and adjacency.
`orientationEquiv` reconstructs every supported Leibniz permutation from the independent
direction choices. Its fiber cardinality and the permutation sign give the coefficient formula.

The first four coefficients count empty figures, loops, edges and triangles. On bipartite
skeletons every supported permutation exchanges the two color classes. In a forest all
components of a figure are edges, and the coefficients count matchings. The constant term
on an even-order graph separates the contribution of perfect matchings (Kekulé structures)
from figures containing cycles. The examples compute the polynomials of the triangle,
butadiene, cyclobutadiene and benzene, and enumerate benzene's two perfect matchings.

The paired adjacency spectrum determines the neutral occupation and binding energy.
The integral representations of this energy are proved in `Chemlib.Structure.CoulsonFormula`.

Reference: H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964), 119–134; C. A. Coulson,
*On the calculation of the energy in unsaturated hydrocarbon molecules*, Proc. Cambridge Philos.
Soc. 36 (1940), 201–203.

## ModelAssumptions

- **Premise structure**: A finite simple graph has decidable adjacency and vertex equality.
  `CoulsonFormula.ModelAssumptions` supplies a uniform site energy, negative hopping,
  the affine orbital levels and a spectrum symmetric about zero.
- **Physical idealizations**: Each site contributes one orbital. Bonding levels hold two
  electrons and zero modes hold one at half filling.
- **Validity regime**: The coefficient identities use unit bond weights. Bipartite graphs
  have the spectral symmetry needed for the half-filling formula.
- **Failure modes**: Nonuniform site energies or bond weights can invalidate the orbital
  model. An odd cycle need not have a symmetric adjacency spectrum.
- **Regime-independent results**: The Sachs coefficient formula and graph energy definition
  apply to every finite simple graph.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Structure.SachsTheorem

open Finset Matrix SimpleGraph
open Chemlib.Structure.AdjacencySpectrum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Low-order coefficients and chemical corollaries -/

/-- `a₀ = 1`: the leading coefficient of `χ_G` is `1` (there is a unique empty Sachs subgraph). -/
theorem coeff_leading_eq_one : (charPoly G).coeff (Fintype.card V) = 1 := by
  have h := sachs_coeff G 0 (Nat.zero_le _)
  simpa [← signed_det_eq_figures] using h

/-- `a₁ = 0`: the `λ^(n−1)` coefficient vanishes because a simple graph has no loops, so the
adjacency matrix has zero trace and there is no Sachs subgraph on one vertex. -/
theorem coeff_sub_one_eq_zero [Nonempty V] : (charPoly G).coeff (Fintype.card V - 1) = 0 := by
  rw [sachs_coeff G 1 Fintype.card_pos]
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro F hF
  obtain ⟨p, hp, _⟩ := mem_image.mp hF
  have hc : Fintype.card s = 1 := (Fintype.card_coe _).trans (mem_powersetCard.mp hs).2
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hc ▸ Nat.zero_lt_one)
  have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp hc.le
  exact False.elim (((mem_filter.mp hp).2 x).ne (Subsingleton.elim _ _))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem clique_on_indices {n : ℕ} (s : Finset V) (hs : s.card = n)
    (e : Fin n ≃ s) : G.IsNClique n s ↔
      ∀ i j, i ≠ j → G.Adj (e i).val (e j).val := by
  constructor
  · intro h i j hij
    exact h.isClique (e i).prop (e j).prop (fun he => hij (e.injective (Subtype.ext he)))
  · intro h
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
    have hh := h i j (fun hij => hxy (congrArg Subtype.val (hi.symm.trans (hij ▸ hj))))
    simpa [hi, hj] using hh

omit [Fintype V] in
private theorem small_minor_2 (s : Finset V) (hs : s.card = 2) :
    ((G.induce (s : Set V)).adjMatrix ℝ).det = if G.IsNClique 2 s then -1 else 0 := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have he : G.IsNClique 2 s ↔ G.Adj (e 0).val (e 1).val := by
    rw [clique_on_indices G s hs e]
    constructor
    · intro h
      exact h 0 1 (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp_all [adj_comm]
  rw [← det_submatrix_equiv_self e, det_fin_two, if_congr he rfl rfl]
  simp only [submatrix_apply, adjMatrix_apply, induce_adj, SimpleGraph.irrefl, ite_false]
  by_cases h01 : G.Adj (e 0).val (e 1).val <;> simp_all [adj_comm]

omit [Fintype V] in
private theorem small_minor_3 (s : Finset V) (hs : s.card = 3) :
    ((G.induce (s : Set V)).adjMatrix ℝ).det = if G.IsNClique 3 s then 2 else 0 := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have he : G.IsNClique 3 s ↔ G.Adj (e 0).val (e 1).val ∧
      G.Adj (e 0).val (e 2).val ∧ G.Adj (e 1).val (e 2).val := by
    rw [clique_on_indices G s hs e]
    constructor
    · intro h
      exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
    · intro h i j hij
      obtain ⟨h01, h02, h12⟩ := h
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm, adj_comm]
  rw [← det_submatrix_equiv_self e, det_fin_three, if_congr he rfl rfl]
  simp only [submatrix_apply, adjMatrix_apply, induce_adj, SimpleGraph.irrefl, ite_false]
  by_cases h01 : G.Adj (e 0).val (e 1).val <;>
    by_cases h02 : G.Adj (e 0).val (e 2).val <;>
    by_cases h12 : G.Adj (e 1).val (e 2).val <;> simp_all [adj_comm]
  norm_num

private theorem clique_indicator_sum (k : ℕ) (a : ℝ) :
    (∑ s ∈ (univ : Finset V).powersetCard k, if G.IsNClique k s then a else 0) =
      (G.cliqueFinset k).card * a := by
  rw [← sum_filter]
  have he : ((univ : Finset V).powersetCard k).filter (G.IsNClique k) = G.cliqueFinset k := by
    ext s
    simp only [mem_filter, mem_powersetCard_univ, mem_cliqueFinset_iff]
    exact ⟨And.right, fun h => ⟨h.card_eq, h⟩⟩
  simp [he]

private theorem card_two_cliques :
    (G.cliqueFinset 2).card = G.edgeFinset.card := by
  have he : G.edgeFinset.image Sym2.toFinset = G.cliqueFinset 2 := by
    ext s
    rw [mem_image, mem_cliqueFinset_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Sym2.ind with
      | _ x y =>
        have ha : G.Adj x y := by simpa using hz
        simp [Sym2.toFinset_mk_eq, isNClique_iff, ha.ne, ha]
    · intro h
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h.card_eq
      have ha : G.Adj x y := (G.isClique_pair.mp (by simpa using h.isClique)) hxy
      exact ⟨s(x,y), by simpa using ha, Sym2.toFinset_mk_eq⟩
  rw [← he]
  apply card_image_of_injective
  intro a b hab
  exact Sym2.ext fun x => by simp only [← Sym2.mem_toFinset, hab]

theorem coeff_sub_two_eq_neg_card_edges (hn : 2 ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - 2) = -(G.edgeFinset.card : ℝ) := by
  rw [sachs_coeff G 2 hn]
  calc
    _ = ∑ s ∈ (univ : Finset V).powersetCard 2, if G.IsNClique 2 s then -1 else (0 : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      have hc := (mem_powersetCard.mp hs).2
      rw [← signed_det_eq_figures,
          show Fintype.card ↥(s : Set V) = 2 from (Fintype.card_coe _).trans hc,
        small_minor_2 G s hc]
      split <;> norm_num
    _ = _ := by rw [clique_indicator_sum, card_two_cliques]; ring

theorem coeff_sub_three_eq_neg_twice_triangles (hn : 3 ≤ Fintype.card V) :
    (charPoly G).coeff (Fintype.card V - 3) = -2 * (G.cliqueFinset 3).card := by
  rw [sachs_coeff G 3 hn]
  calc
    _ = ∑ s ∈ (univ : Finset V).powersetCard 3, if G.IsNClique 3 s then -2 else (0 : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      have hc := (mem_powersetCard.mp hs).2
      rw [← signed_det_eq_figures,
          show Fintype.card ↥(s : Set V) = 3 from (Fintype.card_coe _).trans hc,
        small_minor_3 G s hc]
      split <;> norm_num
    _ = _ := by rw [clique_indicator_sum]; ring

/-! ## Bipartite graphs and spectral pairing

An alternant hydrocarbon has a bipartite molecular skeleton. Such a graph has no odd cycles, so
every Sachs subgraph on an odd number of vertices would need an odd cycle and therefore does not
exist. The proof counts the two color classes exchanged by an oriented figure. The sign
conjugation `D A(G) D = −A(G)` from `AdjacencySpectrum` gives the companion spectral identity. -/

/-- The sign-conjugation of a bipartite graph makes the adjacency matrix similar to its negative,
hence their characteristic polynomials agree. -/
theorem charpoly_neg_eq (hb : G.IsBipartite) :
    (-(G.adjMatrix ℝ)).charpoly = (G.adjMatrix ℝ).charpoly := by
  obtain ⟨d, hd, hc⟩ := exists_sign_conjugation G hb
  rw [← hc, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hd, one_mul]

/-- **Odd coefficients vanish for bipartite (alternant) graphs.** For bipartite `G` and odd `k`,
`aₖ = 0`: there is no Sachs subgraph with an odd total vertex count. -/
theorem bipartite_coeff_odd_eq_zero (hb : G.IsBipartite) {k : ℕ} (hk : k ≤ Fintype.card V)
    (hodd : Odd k) : (charPoly G).coeff (Fintype.card V - k) = 0 := by
  classical
  rw [sachs_coeff G _ hk]
  obtain ⟨c⟩ := hb
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro F hF
  obtain ⟨p, hp, _⟩ := mem_image.mp hF
  let red (x : s) := c x.val = 0
  have he (x : s) : red x ↔ ¬red (p x) := by
    have hc : c (p x).val ≠ c x.val := c.valid ((mem_filter.mp hp).2 x)
    dsimp [red]
    omega
  have hh := Fintype.card_congr (p.subtypeEquiv (p := red) (q := fun x => ¬red x) he)
  rw [Fintype.card_subtype, Fintype.card_subtype] at hh
  have hsum := (univ : Finset s).card_filter_add_card_filter_not red
  rw [card_univ, Fintype.card_coe, (mem_powersetCard.mp hs).2] at hsum
  rw [← hh] at hsum
  change (univ.filter red).card + (univ.filter red).card = k at hsum
  obtain ⟨j, hj⟩ := hodd
  omega

/-- The spectral pairing symmetry of a bipartite (alternant) graph: the multiset of adjacency
eigenvalues is symmetric under negation. This is `AdjacencySpectrum.roots_symmetric_of_bipartite`,
re-exported here as the companion of `bipartite_coeff_odd_eq_zero`. -/
theorem bipartite_roots_symmetric (hb : G.IsBipartite) :
    (G.adjMatrix ℝ).charpoly.roots.map Neg.neg = (G.adjMatrix ℝ).charpoly.roots :=
  roots_symmetric_of_bipartite G hb

open Polynomial in
/-- The three-membered ring has one triangle and three edges. -/
theorem triangle_charPoly : charPoly (cycleGraph 3) = X ^ 3 - 3 * X - 2 := by
  rw [charPoly, Matrix.charpoly, det_fin_three]
  simp [adjMatrix_apply, cycleGraph_three_eq_top]
  ring

open Polynomial in
/-- Butadiene's four-vertex path has three edges and one perfect matching. -/
theorem butadiene_charPoly : charPoly (pathGraph 4) = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply, charmatrix_apply,
    adjMatrix_apply, pathGraph_adj]
  norm_num [Fin.succAbove]
  ring

open Polynomial in
/-- The four-cycle adds one long cycle to the two perfect matchings on four vertices. -/
theorem cyclobutadiene_charPoly : charPoly (cycleGraph 4) = X ^ 4 - 4 * X ^ 2 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, submatrix_apply, charmatrix_apply,
    adjMatrix_apply, cycleGraph_adj']
  norm_num [Fin.succAbove]
  simp (config := { decide := true })
  ring

open Polynomial in
/-- The benzene ring has coefficients 1, 0, -6, 0, 9, 0, -4 in descending order. -/
theorem benzene_charPoly : charPoly (cycleGraph 6) = X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 4 := by
  rw [charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  simp (config := {decide := true}) only [charmatrix_apply, diagonal_apply, adjMatrix_apply,
    ite_true, ite_false, map_zero, map_one, sub_zero, zero_sub, zero_mul, mul_zero, zero_add]
  simp only [Matrix.det_succ_row_zero (n := 4), Fin.sum_univ_succ, submatrix_apply]
  simp (config := {decide := true}) only [charmatrix_apply, diagonal_apply, adjMatrix_apply,
    ite_true, ite_false, map_zero, map_one, sub_zero, zero_sub, zero_mul, mul_zero, zero_add]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ,
      submatrix_apply, Matrix.det_fin_three]
  norm_num (config := {decide := true})
    [charmatrix_apply, diagonal_apply, adjMatrix_apply, Fin.succAbove, submatrix_apply]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
-- Enumerating all partner involutions on six vertices by reduction needs extra resources.
/-- The two alternating sets of three benzene bonds are its two Kekulé structures.
The kernel enumerates the partner involutions on the six carbon atoms. -/
theorem benzene_perfect_matchings : Nat.card {M :
    (cycleGraph 6).Subgraph // M.IsPerfectMatching} = 2 := by
  rw [perfect_matching_count]
  decide

/-! ## Half-filled π-electron energy

In the half-filled alternant Hückel model the sum of absolute adjacency eigenvalues
gives the magnitude of the π-electron energy relative to the on-site term, in units
of the hopping magnitude. -/

/-- The adjacency eigenvalues of the molecular graph in reduced Hückel units. -/
def eigenvalue : V → ℝ := (adjacency_hermitian G).eigenvalues

/-- Reduced graph energy in the Hückel convention, `E(G) = ∑ᵢ |λᵢ|`. -/
def piEnergy : ℝ := ∑ i, |eigenvalue G i|

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Half-filled π stabilization in units of the hopping magnitude. -/
def huckelStabilization {X : Type*} [Fintype X] [DecidableEq X]
    (g : SimpleGraph X) [DecidableRel g.Adj]
    (β : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((⟨(piEnergy g)⟩ : Quantity Dimensionless) * β)

@[chemlib_simp] theorem huckelStabilization_value
    {X : Type*} [Fintype X] [DecidableEq X]
    (g : SimpleGraph X) [DecidableRel g.Adj]
    (β : Quantity Energy) :
    (huckelStabilization g β).value =
      (piEnergy g) * β.value := by
  unfold huckelStabilization
  chemlib_units

@[chemlib_simp] theorem huckelStabilization_toUnits
    (u : UnitScale) {X : Type*} [Fintype X] [DecidableEq X]
    (g : SimpleGraph X) [DecidableRel g.Adj]
    (β : Quantity Energy) :
    toUnits u (huckelStabilization g β) =
      (piEnergy g) * toUnits u β := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [huckelStabilization_value, Quantity.smul_value]

end

end Chemlib.Structure.SachsTheorem

namespace Chemlib.Structure.CoulsonFormula

open Finset Matrix SimpleGraph
open Chemlib.Structure.AdjacencySpectrum Chemlib.Structure.SachsTheorem

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A half-filled configuration with one electron in each zero mode. -/
def occupation (x : ℝ) : ℕ := if 0 < x then 2 else if x = 0 then 1 else 0

theorem occupation_at_half_filling
    (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots) :
    (∑ j, occupation (eigenvalue G j)) = Fintype.card V := by
  have he := congrArg (fun s : Multiset ℝ => (s.map occupation).sum) hs
  simp only [charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def] at he
  change ∑ j, occupation (-eigenvalue G j) = ∑ j, occupation (eigenvalue G j) at he
  have hpair (x : ℝ) : occupation x + occupation (-x) = 2 := by
    rcases lt_trichotomy x 0 with h | h | h
    · simp [occupation, h, h.ne, h.not_gt]
    · simp [occupation, h]
    · simp [occupation, h, h.ne', h.not_gt]
  have hp := congrArg (fun f : V → ℕ => ∑ i, f i) (funext fun i => hpair (eigenvalue G i))
  simp only [sum_add_distrib, he, sum_const, card_univ, smul_eq_mul] at hp
  omega

theorem half_filling_of_symmetric
    (hs : (charPoly G).roots.map Neg.neg = (charPoly G).roots) :
    piEnergy G = 2 * ∑ j ∈ univ.filter (fun i => 0 < eigenvalue G i), eigenvalue G j := by
  let p (x : ℝ) := if 0 < x then x else 0
  have he := congrArg (fun s : Multiset ℝ => (s.map p).sum) hs
  simp only [charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def] at he
  change ∑ j, p (-eigenvalue G j) = ∑ j, p (eigenvalue G j) at he
  rw [piEnergy, Finset.sum_filter]
  calc
    _ = ∑ j, (p (eigenvalue G j) + p (-eigenvalue G j)) := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy (eigenvalue G j) 0 with hj | hj | hj
      · simp [p, abs_of_neg hj, hj.not_gt, hj]
      · simp [p, hj]
      · simp [p, abs_of_pos hj, hj, hj.not_gt]
    _ = _ := by rw [sum_add_distrib, he, two_mul]

/-- Uniform Hückel site energy and negative hopping determine every orbital level.
Spectral symmetry provides the neutral half-filled occupation. -/
structure ModelAssumptions where
  /-- Common energy of an isolated site. -/
  siteEnergy : ℝ
  /-- Resonance integral between adjacent sites. -/
  hopping : ℝ
  /-- Positive adjacency eigenvalues lower the orbital energy. -/
  hopping_neg : hopping < 0
  /-- Orbital energies indexed by the adjacency spectrum. -/
  level : V → ℝ
  /-- Affine relation between orbital energies and adjacency eigenvalues. -/
  level_eq : ∀ j, level j = siteEnergy + hopping * eigenvalue G j
  /-- Spectral symmetry about zero, counting multiplicities. -/
  symmetricSpectrum : (charPoly G).roots.map Neg.neg = (charPoly G).roots

theorem half_filling_of_bipartite (hb : G.IsBipartite) :
    piEnergy G = 2 * ∑ j ∈ univ.filter (fun i => 0 < eigenvalue G i), eigenvalue G j :=
  half_filling_of_symmetric G (roots_symmetric_of_bipartite G hb)

open Polynomial in
theorem ethylene_roots : (charPoly (pathGraph 2)).roots = ({1, -1} : Multiset ℝ) := by
  rw [← roots_multiset_prod_X_sub_C ({1, -1} : Multiset ℝ)]
  congr 1
  rw [charPoly, Matrix.charpoly, Matrix.det_fin_two]
  norm_num [charmatrix_apply, adjMatrix_apply, pathGraph_adj]
  ring

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions (pathGraph 2)) := by
  refine ⟨⟨0, -1, by norm_num, fun j => -eigenvalue (pathGraph 2) j,
    fun _ => by simp, ?_⟩⟩
  rw [ethylene_roots]
  simpa using Multiset.pair_comm (-1 : ℝ) 1


end

end Chemlib.Structure.CoulsonFormula
