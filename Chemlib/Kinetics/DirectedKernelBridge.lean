module

public import Chemlib.Foundations.DirectedMatrixTree
public import Chemlib.Kinetics.DeficiencyZeroKernel

/-!
# Kirchhoff weights by linkage class

The generator acts on columns of complex masses. Each linkage class has its own
spanning-tree polynomial, including the empty tree at an isolated vertex.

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

noncomputable section

namespace Chemlib.Kinetics.ReactionNetwork

open Finset Matrix Chemlib.Foundations.DirectedMatrixTree Chemlib.Foundations.Units

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Keep all complex labels and distinguish parallel reactions. -/
def directedGraph (k : Rates R) : DirectedGraph C R := ⟨N.source, N.target, k⟩

/-- The CRN Laplacian already uses the column convention. -/
theorem directedGraph_mulVec (k : Rates R) (x : C → ℝ) :
    (N.directedGraph k).directedLaplacian *ᵥ x = N.laplacian k x := by
  ext i
  rw [DirectedGraph.directedLaplacian_mulVec]
  change _ = (∑ r, (k r * x (N.source r)) • N.incidenceColumn r) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidenceColumn, Pi.sub_apply]
  rfl

/-- A row law instead acts on the transpose of this matrix. -/
theorem directedGraph_vecMul_transpose (k : Rates R) (x : C → ℝ) :
    x ᵥ* (N.directedGraph k).directedLaplacianᵀ = N.laplacian k x := by
  rw [vecMul_transpose, N.directedGraph_mulVec]

/-- Complexes belonging to one undirected component. -/
abbrev ClassVertex (L : N.LinkageClass) := {x : C // N.linkageClassOf x = L}

/-- Restrict both ends of each channel to its linkage class. -/
def classGraph (k : Rates R) (L : N.LinkageClass) :
    DirectedGraph (N.ClassVertex L) (N.ClassReaction L) where
  source r := ⟨N.source r, r.property⟩
  target r := ⟨N.target r, Eq.trans (Quotient.sound
    (Relation.EqvGen.rel _ _ (show N.HasEdge _ _ from ⟨r.val, rfl, rfl⟩))).symm r.property⟩
  weight r := k r

/-- Restriction of the vertex type removes precisely the out-of-class labels. -/
theorem classTree_iff (k : Rates R) (L : N.LinkageClass)
    (a : N.ClassVertex L) (T : Finset (N.ClassReaction L)) :
    (N.classGraph k L).IsRootedInTree a T ↔
      N.IsInTree a.val (T.map (Function.Embedding.subtype _)) := by
  constructor
  · intro h
    constructor
    · intro e he
      obtain ⟨r, _, rfl⟩ := mem_map.mp he
      exact r.property.trans a.property.symm
    · intro e he
      obtain ⟨r, hr, rfl⟩ := mem_map.mp he
      exact fun eq => h.sink r hr (Subtype.ext eq)
    · intro i hi j hj eq
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hi
      obtain ⟨s, hs, rfl⟩ := mem_map.mp hj
      exact congrArg Subtype.val (h.det hr hs (Subtype.ext eq))
    · intro x hx P start step
      exact h.span ⟨x, hx.trans a.property⟩ (fun y => P y.val) start
        (fun r hr => step r.val (mem_map.mpr ⟨r, hr, rfl⟩))
  · intro h
    have mem (r : N.ClassReaction L) (hr : r ∈ T) :
        r.val ∈ T.map (Function.Embedding.subtype _) := mem_map.mpr ⟨r, hr, rfl⟩
    constructor
    · exact fun e he eq => h.sink _ (mem e he) (congrArg Subtype.val eq)
    · exact fun _ hi _ hj eq =>
        Subtype.ext (h.det (mem _ hi) (mem _ hj) (congrArg Subtype.val eq))
    · intro x P start step
      refine h.span x.val (x.property.trans a.property.symm)
        (fun y => ∀ hy : N.linkageClassOf y = L, P ⟨y, hy⟩) (fun _ => start) ?_ a.property
      intro e he hp _
      obtain ⟨r, hr, rfl⟩ := mem_map.mp he
      exact step r hr (hp r.property)

/-- Forgetting the subtype proof preserves every tree and its product of rates. -/
theorem classGraph_treeWeightVec (k : Rates R) (L : N.LinkageClass)
    [Fintype (N.ClassReaction L)] (a : N.ClassVertex L) :
    (N.classGraph k L).treeWeightVec a = N.treeWeight k a.val := by
  classical
  have mem (T : Finset (N.ClassReaction L)) :
      T ∈ (N.classGraph k L).inTrees a ↔
        T.map (Function.Embedding.subtype _) ∈ N.inTrees a.val := by
    rw [DirectedGraph.mem_tree, N.classTree_iff, inTrees, mem_filter]
    simp
  unfold DirectedGraph.treeWeightVec treeWeight
  refine sum_bij (fun T _ => T.map (Function.Embedding.subtype _))
    (fun T h => (mem T).mp h) (fun _ _ _ _ eq => map_injective _ eq) ?_ ?_
  · intro U hu
    have ht : N.IsInTree a.val U := (mem_filter.mp hu).2
    let p := fun r => N.linkageClassOf (N.source r) = L
    have eq := subtype_map_of_mem (p := p) (s := U)
      (fun r hr => (ht.linked r hr).trans a.property)
    exact ⟨U.subtype p, (mem _).mpr (eq.symm ▸ hu), eq⟩
  · intro T _
    rw [prod_map]
    rfl

/-- The original linkage weights solve each directed block separately. -/
theorem classGraph_kernel (k : Rates R) (L : N.LinkageClass)
    [Fintype (N.ClassVertex L)] [Fintype (N.ClassReaction L)] :
    (N.classGraph k L).directedLaplacian *ᵥ (fun a => N.treeWeight k a.val) = 0 := by
  rw [← funext (N.classGraph_treeWeightVec k L)]
  exact DirectedGraph.directedLaplacian_treeWeightVec _

/-- Assemble the independently computed tree polynomials, one component at a time. -/
def linkageWeights (k : Rates R) (a : C) : ℝ := by
  classical
  exact (N.classGraph k (N.linkageClassOf a)).treeWeightVec ⟨a, rfl⟩

/-- Equality with the vector used in the deficiency-zero existence proof. -/
theorem linkageWeights_eq (k : Rates R) : N.linkageWeights k = N.treeWeight k := by
  classical
  exact funext fun a => N.classGraph_treeWeightVec k _ ⟨a, rfl⟩

/-- The assembled vector lies in the global kernel even for disconnected networks. -/
theorem linkageWeights_kernel (k : Rates R) :
    (N.directedGraph k).directedLaplacian *ᵥ N.linkageWeights k = 0 := by
  rw [N.directedGraph_mulVec, N.linkageWeights_eq, N.laplacian_treeWeight]

/-- Positive transition rates in a weakly reversible network give positive weights. -/
theorem linkageWeights_pos (k : R → Quantity Frequency) (hk : ∀ r, 0 < k r)
    (hw : N.IsWeaklyReversible) (a : C) :
    0 < N.linkageWeights (fun r => (k r).value) a := by
  rw [N.linkageWeights_eq]
  exact N.treeWeight_pos (fun r => hk r) hw a

end Chemlib.Kinetics.ReactionNetwork

end

set_option linter.hashCommand false in
#lint only docBlame
