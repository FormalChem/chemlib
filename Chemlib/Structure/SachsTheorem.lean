/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.SachsTheoremCore
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # The Sachs coefficient theorem and the Coulson integral for molecular graphs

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

`coulson_integral_sachsPolynomial` computes graph energy from the logarithmic derivative
of the Sachs polynomial on the imaginary axis. The real spectral factorization and bipartite
pairing use `Chemlib.Structure.AdjacencySpectrum`.

Reference: H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964), 119–134; C. A. Coulson,
*On the calculation of the energy in unsaturated hydrocarbon molecules*, Proc. Cambridge Philos.
Soc. 36 (1940), 201–203.

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; a finite simple graph `G` with decidable
  adjacency and equality, together with the coefficient index `k ≤ Fintype.card V`.
- **Physical idealizations**: The adjacency polynomial `det(XI − A)` is the secular determinant of
  the π skeleton; elementary figures are disjoint unions of edges and cycles, and the constant
  term separates perfect matchings from figures containing cycles.
- **Validity regime**: Finite vertex type, unit edge weights and an undirected simple skeleton;
  bipartite and forest hypotheses are added only in the specialization theorems.
- **Failure modes**: Bond-order weights and heteroatom parameters take the polynomial outside this
  unweighted model, and on an odd cycle the constant term does not split into perfect matchings.
- **Regime-independent results**: `sachs_coeff` holds for every finite graph, and
  `coulson_integral_sachsPolynomial` computes the graph energy from the logarithmic derivative on
  the imaginary axis.
-/

@[expose] public section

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

/-! ## Total `π`-electron energy and the Coulson integral

The dimensionless graph energy is the sum of the absolute adjacency eigenvalues. In the
half-filled alternant Hückel model it gives the magnitude of the π-electron energy relative
to the on-site term, in units of the resonance integral. Coulson's integral recovers this
quantity because each eigenvalue contributes a real integral of value `π |λ|`. -/

open MeasureTheory

/-- The adjacency eigenvalues of the molecular graph in reduced Hückel units. -/
def eigenvalue : V → ℝ := (adjacency_hermitian G).eigenvalues

/-- Reduced graph energy in the Hückel convention, `E(G) = ∑ᵢ |λᵢ|`. -/
def piEnergy : ℝ := ∑ i, |eigenvalue G i|

/-- Each Coulson summand integrates to `π |λ|`: `∫_{-∞}^{∞} λ² / (y² + λ²) dy = π |λ|`. For `λ = 0`
the integrand vanishes; for `λ ≠ 0` the substitution `y ↦ y/λ` turns it into the standard Cauchy
integrand `(1 + (y/λ)²)⁻¹` with integral `π`. -/
theorem integral_sq_div_sq_add_sq (a : ℝ) :
    ∫ y : ℝ, a ^ 2 / (y ^ 2 + a ^ 2) = Real.pi * |a| := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hfun : (fun y : ℝ => a ^ 2 / (y ^ 2 + a ^ 2))
        = fun y : ℝ => (1 + (a⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have hy : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
      have hden : (0 : ℝ) < 1 + (a⁻¹ * y) ^ 2 := by positivity
      rw [inv_eq_one_div, div_eq_div_iff hy.ne' hden.ne']
      field_simp
      ring
    rw [hfun, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) a⁻¹,
      integral_univ_inv_one_add_sq, inv_inv, smul_eq_mul, mul_comm]

/-- Each Coulson summand `y ↦ λ² / (y² + λ²)` is integrable over `ℝ`. -/
theorem integrable_sq_div_sq_add_sq (a : ℝ) :
    Integrable (fun y : ℝ => a ^ 2 / (y ^ 2 + a ^ 2)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hfun : (fun y : ℝ => a ^ 2 / (y ^ 2 + a ^ 2))
        = fun y : ℝ => (1 + (a⁻¹ * y) ^ 2)⁻¹ := by
      funext y
      have hy : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
      have hden : (0 : ℝ) < 1 + (a⁻¹ * y) ^ 2 := by positivity
      rw [inv_eq_one_div, div_eq_div_iff hy.ne' hden.ne']
      field_simp
      ring
    rw [hfun]
    exact integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha)

/-- **Coulson integral formula.** The total `π`-electron energy is recovered from the spectrum by
`E_π(G) = (1/π) ∫_{-∞}^{∞} ∑ⱼ λⱼ² / (y² + λⱼ²) dy`. -/
theorem coulson_integral_identity :
    piEnergy G = (1 / Real.pi) *
      ∫ y : ℝ, ∑ i, (eigenvalue G i) ^ 2 / (y ^ 2 + (eigenvalue G i) ^ 2) := by
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_sq_div_sq_add_sq (eigenvalue G i))]
  simp_rw [integral_sq_div_sq_add_sq]
  rw [← Finset.mul_sum, piEnergy, one_div, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- Real-part / logarithmic-derivative form of a single Coulson summand. Writing
`χ'/χ = ∑ⱼ 1/(z−λⱼ)`
for the characteristic polynomial, the term `1 − (iy)/(iy − λ)` has real part `λ²/(y² + λ²)`, so
the Coulson integrand `∑ⱼ λⱼ²/(y² + λⱼ²)` equals `Re(n − iy·χ'(iy)/χ(iy))`. -/
theorem coulson_summand_re {a y : ℝ} (hy : y ≠ 0) :
    (1 - Complex.I * (y : ℂ) / (Complex.I * y - a)).re = a ^ 2 / (y ^ 2 + a ^ 2) := by
  have hsq : Complex.normSq (Complex.I * (y : ℂ) - a) = y ^ 2 + a ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hne : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
  rw [Complex.sub_re, Complex.one_re, Complex.div_re, hsq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hne.ne']
  ring

/-- **Resolvent (logarithmic-derivative) form of the Coulson integrand.** For `y ≠ 0` the Coulson
integrand equals the real part of `n − ∑ⱼ iy/(iy − λⱼ) = n − iy · χ_G'(iy)/χ_G(iy)`. -/
theorem coulson_logDeriv_re {y : ℝ} (hy : y ≠ 0) :
    ((Fintype.card V : ℂ) -
        ∑ i, Complex.I * (y : ℂ) / (Complex.I * y - (eigenvalue G i))).re
      = ∑ i, (eigenvalue G i) ^ 2 / (y ^ 2 + (eigenvalue G i) ^ 2) := by
  rw [Complex.sub_re, Complex.natCast_re, Complex.re_sum,
    show (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := coulson_summand_re (a := eigenvalue G i) hy
  rw [Complex.sub_re, Complex.one_re] at h
  simpa using h

/-- Coulson's characteristic-polynomial integral with coefficients evaluated by Sachs's sum. -/
theorem coulson_integral_sachsPolynomial :
    let P := (sachsPolynomial G).map Complex.ofRealHom
    piEnergy G = (1 / Real.pi) * ∫ y : ℝ,
      ((Fintype.card V : ℂ) - (Complex.I * y) *
        (P.derivative.eval (Complex.I * y) / P.eval (Complex.I * y))).re := by
  rw [sachsPolynomial_eq_charPoly G]
  dsimp only
  rw [coulson_integral_identity]
  congr 1
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with y hy
  rw [← coulson_logDeriv_re G hy]
  let z := Complex.I * (y : ℂ)
  let P := (charPoly G).map Complex.ofRealHom
  have hs : (charPoly G).Splits := (adjacency_hermitian G).splits_charpoly
  have hroots : P.roots = univ.val.map (fun i => (eigenvalue G i : ℂ)) := by
    rw [hs.roots_map]
    simp [charPoly, (adjacency_hermitian G).roots_charpoly_eq_eigenvalues,
      Multiset.map_map, eigenvalue]
  have hn : P.eval z ≠ 0 := by
    intro hz
    have hm := (Polynomial.mem_roots (show P ≠ 0 from ((charPoly_monic G).map _).ne_zero)).mpr hz
    rw [hroots, Multiset.mem_map] at hm
    obtain ⟨i, _, hi⟩ := hm
    exact hy (by simpa [z] using (congrArg Complex.im hi).symm)
  change ((Fintype.card V : ℂ) - ∑ i, z / (z - eigenvalue G i)).re =
    ((Fintype.card V : ℂ) - z * (P.derivative.eval z / P.eval z)).re
  rw [(hs.map Complex.ofRealHom).eval_derivative_div_eval_of_ne_zero hn, hroots]
  apply congrArg (fun w : ℂ => ((Fintype.card V : ℂ) - w).re)
  simp [Multiset.map_map, Finset.mul_sum, div_eq_mul_inv]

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

namespace Chemlib.Structure.SachsTheorem

open MolecularStructureSystem

variable {M V Γ : Type*} [MolecularStructureSystem M V Γ] (m : M)

variable [Fintype V] [DecidableEq V] [DecidableRel (graph m).Adj]

/-- The second subleading Sachs coefficient counts bonds with negative sign. -/
theorem structure_bond_coeff (hn : 2 ≤ Fintype.card V) :
    (sachsPolynomial (graph m)).coeff (Fintype.card V - 2) =
      -((graph m).edgeFinset.card : ℝ) := by
  rw [structure_sachs, coeff_sub_two_eq_neg_card_edges _ hn]

end Chemlib.Structure.SachsTheorem
