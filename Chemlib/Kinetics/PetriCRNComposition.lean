module

public import Chemlib.Composition.PlaceInvariants
public import Chemlib.Composition.TInvariants
public import Chemlib.Composition.SignalFlowGraphs
public import Chemlib.Composition.SymmetricMonoidalNetworks
public import Chemlib.Kinetics.Network

/-!
# Conservation and steady flux under composition

Rational place weights and integer firing counts enter different real kernels.
Open networks are tested against arbitrary place weights so that identifying
ports adds their net production. Equal interface currents cancel in serial composition.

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

namespace Chemlib.Kinetics

open Matrix Finset Chemlib.Composition Chemlib.Composition.PetriNet
open Chemlib.Foundations.Units

namespace ReactionNetwork

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Net species production under arbitrary real channel fluxes. -/
def speciesProduction (v : R → ℝ) : S → ℝ := ∑ r, v r • N.rxnVec r

/-- Nonnegative steady-state fluxes, without imposing a rate law. -/
def steadyFluxCone : Set (R → ℝ) := {v | 0 ≤ v ∧ N.speciesProduction v = 0}

/-- Scalar extension of incidence columns gives the signed reaction vectors. -/
theorem cast_incidence (i : S) (r : R) :
    (incidence (ofReactionNetwork N) i r : ℝ) = N.rxnVec r i := by
  rw [reaction_incidence_column, N.complexMap_incidenceColumn]

/-- Rational P-invariants are precisely rational annihilators of all real columns. -/
theorem placeInvariant_iff (c : S → ℚ) :
    PlaceInvariants.IsLeftKernel (ofReactionNetwork N) c ↔
      ∀ r, (fun i => (c i : ℝ)) ⬝ᵥ N.rxnVec r = 0 := by
  rw [PlaceInvariants.IsLeftKernel, funext_iff]
  refine forall_congr' fun r => ?_
  rw [Pi.zero_apply, ← Rat.cast_eq_zero (α := ℝ)]
  simp [PlaceInvariants.rationalIncidence, vecMul, dotProduct, N.cast_incidence]

/-- Equivalently the rational weights annihilate the entire real stoichiometric space. -/
theorem placeInvariant_iff_orthogonal (c : S → ℚ) :
    PlaceInvariants.IsLeftKernel (ofReactionNetwork N) c ↔
      ∀ z ∈ N.stoichSubspace, (fun i => (c i : ℝ)) ⬝ᵥ z = 0 := by
  rw [N.placeInvariant_iff]
  constructor
  · intro h z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact h r
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  exact fun h r => h _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Integer cycle counts embed in the kernel of the real production map. -/
theorem tInvariant_iff (v : R → ℤ) :
    IsTInvariant (ofReactionNetwork N) v ↔ N.speciesProduction (fun r => (v r : ℝ)) = 0 := by
  rw [IsTInvariant, funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, ← Int.cast_eq_zero (α := ℝ)]
  simp [mulVec, dotProduct, N.cast_incidence, speciesProduction, Finset.sum_apply, mul_comm]

/-- The integral points of the nonnegative cone include the zero flux. -/
theorem mem_steadyFluxCone_intCast (v : R → ℤ) :
    (fun r => (v r : ℝ)) ∈ N.steadyFluxCone ↔
      0 ≤ v ∧ v ∈ TInvariants.integerKernel (ofReactionNetwork N) := by
  rw [TInvariants.mem_integerKernel_iff, N.tInvariant_iff]
  simp [steadyFluxCone, Pi.le_def]

/-- Nonzero T-semiflows give nonzero nonnegative steady fluxes. -/
theorem tSemiflow_iff (v : R → ℤ) :
    TInvariants.IsTSemiflow (ofReactionNetwork N) v ↔
      (fun r => (v r : ℝ)) ∈ N.steadyFluxCone ∧ (fun r => (v r : ℝ)) ≠ 0 := by
  rw [N.mem_steadyFluxCone_intCast, TInvariants.mem_integerKernel_iff]
  simp [TInvariants.IsTSemiflow, funext_iff, and_assoc, and_comm, and_left_comm]

/-- A steady flux gives zero concentration change over any common time interval. -/
theorem steadyFlux_change (v : R → Quantity ReactionRate)
    (hv : (fun r => (v r).value) ∈ N.steadyFluxCone) (i : S) (dt : Quantity (base .time)) :
    (∑ r, N.rxnVec r i * (v r * dt).value) = 0 := by
  have h := congrFun hv.2 i
  simp only [speciesProduction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  simp only [Quantity.mul_value, ← mul_assoc, ← sum_mul]
  simpa only [mul_comm, zero_mul, mul_zero] using congrArg (· * dt.value) h

end ReactionNetwork

namespace PetriCRNComposition

open SymmetricMonoidalNetworks
open Chemlib.Composition.StoichiometricMonoid (Complex)

variable {A B D P Q : Type}

/-- Total value of a complex under a place weighting. -/
def pool (c : P → ℝ) (y : Complex P) : ℝ := y.sum fun i n => c i * n

/-- Pool evaluation commutes with place identification, even for noninjective maps. -/
theorem pool_mapDomain (f : P → Q) (c : Q → ℝ) (y : Complex P) :
    pool c (Finsupp.mapDomain f y) = pool (c ∘ f) y :=
  Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add])

/-- Net change of a weighted pool in one transition. -/
def change (N : Cospan A B) (c : N.Place → ℝ) (r : N.Transition) : ℝ :=
  pool c (N.stoich .output r) - pool c (N.stoich .input r)

/-- Conservation of a place weighting for every transition. -/
def Conserved (N : Cospan A B) (c : N.Place → ℝ) := ∀ r, change N c r = 0

/-- Steady balance with an external input and output at each port.
Testing all weights includes testing each individual place. -/
def Balanced (N : Cospan A B) [Fintype N.Transition] [Fintype A] [Fintype B]
    (v : N.Transition → ℝ) (x : A → ℝ) (y : B → ℝ) : Prop :=
  ∀ c, (∑ r, v r * change N c r) =
    (∑ b, y b * c (N.output b)) - ∑ a, x a * c (N.input a)

variable (N : Cospan A B) (M : Cospan B D)

/-- A transition of the first network evaluates against the pulled-back weights. -/
theorem change_left (c : (serial N M).Place → ℝ) (r : N.Transition) :
    change (serial N M) c (.inl r) = change N (c ∘ left N.output M.input) r := by
  simp only [change, serial, core, merge, Sum.elim_inl, pool_mapDomain]

/-- A transition of the second network evaluates against the pulled-back weights. -/
theorem change_right (c : (serial N M).Place → ℝ) (r : M.Transition) :
    change (serial N M) c (.inr r) = change M (c ∘ right N.output M.input) r := by
  simp only [change, serial, core, merge, Sum.elim_inr, pool_mapDomain]

/-- Agreeing place invariants descend to a conserved pool on the pushout. -/
theorem serial_conserved {c : N.Place → ℝ} {d : M.Place → ℝ}
    (hc : Conserved N c) (hd : Conserved M d) (agree : ∀ b, c (N.output b) = d (M.input b)) :
    ∃ w : (serial N M).Place → ℝ, Conserved (serial N M) w ∧
      w ∘ left N.output M.input = c ∧ w ∘ right N.output M.input = d := by
  let w : (serial N M).Place → ℝ :=
    Quot.lift (Sum.elim c d) (by rintro _ _ ⟨b⟩; exact agree b)
  refine ⟨w, ?_, rfl, rfl⟩
  rintro (r | r)
  · rw [change_left]
    exact hc r
  rw [change_right]
  exact hd r

/-- Equal interface currents cancel exactly, leaving the composite at steady balance. -/
theorem serial_balanced [Fintype A] [Fintype B] [Fintype D]
    [Fintype N.Transition] [Fintype M.Transition]
    {v : N.Transition → ℝ} {u : M.Transition → ℝ} {x : A → ℝ} {y : B → ℝ} {z : D → ℝ}
    (hv : Balanced N v x y) (hu : Balanced M u y z) :
    Balanced (serial N M) (Sum.elim v u) x z := by
  intro c
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, change_left, change_right]
  rw [hv _, hu _]
  have seam (b : B) : left N.output M.input (N.output b) = right N.output M.input (M.input b) :=
    Quot.sound (.port b)
  simp only [Function.comp_apply, seam]
  exact sub_add_sub_cancel' _ _ _

section Networks

variable {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (K : ReactionNetwork S C R)

/-- View a reaction network with designated input and output species as a cospan. -/
abbrev ports (i : A → S) (o : B → S) : Cospan A B :=
  ⟨core S R (fun side r => Finsupp.equivFunOnFinite.symm (K.complexVec
    (match side with
    | .input => K.source r
    | .output => K.target r))), i, o⟩

private theorem pool_complex (c : S → ℝ) (a : C) :
    pool c (Finsupp.equivFunOnFinite.symm (K.complexVec a)) =
      c ⬝ᵥ (fun j => (K.complexVec a j : ℝ)) := by
  rw [pool, Finsupp.sum_fintype _ _ (by simp), dotProduct]
  apply sum_congr rfl
  intro j _
  have h := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (K.complexVec a)) j
  exact congrArg (fun n : ℕ => c j * n) h

/-- Cospan pool changes are exactly the dot products against reaction columns. -/
theorem ports_change (i : A → S) (o : B → S) (c : S → ℝ) (r : R) :
    change (ports K i o) c r = c ⬝ᵥ K.rxnVec r := by
  change pool c (Finsupp.equivFunOnFinite.symm (K.complexVec (K.target r))) -
    pool c (Finsupp.equivFunOnFinite.symm (K.complexVec (K.source r))) = _
  rw [pool_complex, pool_complex, ← dotProduct_sub]
  rfl

/-- A rational place invariant supplies a conserved weighting for any choice of ports. -/
theorem ports_conserved_iff (i : A → S) (o : B → S) (c : S → ℚ) :
    Conserved (ports K i o) (fun j => (c j : ℝ)) ↔
      PlaceInvariants.IsLeftKernel (ofReactionNetwork K) c := by
  rw [K.placeInvariant_iff]
  exact forall_congr' fun r => by rw [ports_change]

/-- With no external ports, balance tested against all weights means zero production. -/
theorem closed_balanced_iff (v : R → ℝ) :
    Balanced (ports K (Empty.elim : Empty → S) (Empty.elim : Empty → S)) v 0 0 ↔
      K.speciesProduction v = 0 := by
  have pair (c : S → ℝ) :
      (∑ r, v r * change (ports K (Empty.elim : Empty → S) (Empty.elim : Empty → S)) c r) =
        c ⬝ᵥ K.speciesProduction v := by
    simp only [ports_change, ReactionNetwork.speciesProduction, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    rw [pair, single_dotProduct] at hi
    simpa using hi
  intro h c
  rw [pair, h, dotProduct_zero]
  simp

end Networks

/-- Conservation of an internal pool forces equality of the weighted boundary currents. -/
theorem Balanced.boundary [Fintype A] [Fintype B] [Fintype N.Transition]
    {v : N.Transition → ℝ} {x : A → ℝ} {y : B → ℝ} (h : Balanced N v x y)
    {c : N.Place → ℝ} (hc : Conserved N c) :
    (∑ b, y b * c (N.output b)) = ∑ a, x a * c (N.input a) := by
  apply sub_eq_zero.mp
  rw [← h c]
  exact sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hc r)

open SignalFlowGraphs

variable {m n p : ℕ}

/-- Every signal pair admitted by the diagram has a steady internal flux witness.
Fluxes here are signed, as the signal semantics is a linear relation. -/
def RealizesBalance (L : Cospan (Fin m) (Fin n)) [Fintype L.Transition]
    (f : SFG ℝ m n) : Prop :=
  ∀ x y, (x, y) ∈ eval f → ∃ v, Balanced L v x y

/-- The intermediate signal in a serial diagram is exactly the common current
needed to balance the pushout. -/
theorem realizesBalance_seq {L : Cospan (Fin m) (Fin n)} {H : Cospan (Fin n) (Fin p)}
    [Fintype L.Transition] [Fintype H.Transition] {f : SFG ℝ m n} {g : SFG ℝ n p}
    (hf : RealizesBalance L f) (hg : RealizesBalance H g) :
    RealizesBalance (serial L H) (.seq f g) := by
  intro x z hx
  rw [eval, mem_comp] at hx
  obtain ⟨y, hxy, hyz⟩ := hx
  obtain ⟨v, hv⟩ := hf x y hxy
  obtain ⟨u, hu⟩ := hg y z hyz
  exact ⟨Sum.elim v u, serial_balanced L H hv hu⟩

/-- Nonnegative witnesses for matching signals give a nonnegative composite flux,
even though the underlying signal relations allow signed values. -/
theorem nonnegative_seq {L : Cospan (Fin m) (Fin n)} {H : Cospan (Fin n) (Fin p)}
    [Fintype L.Transition] [Fintype H.Transition] {f : SFG ℝ m n} {g : SFG ℝ n p}
    {x : Signal ℝ m} {y : Signal ℝ n} {z : Signal ℝ p}
    (hf : (x, y) ∈ eval f) (hg : (y, z) ∈ eval g)
    {v : L.Transition → ℝ} {u : H.Transition → ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hl : Balanced L v x y) (hh : Balanced H u y z) :
    (x, z) ∈ eval (.seq f g) ∧ 0 ≤ Sum.elim v u ∧
      Balanced (serial L H) (Sum.elim v u) x z := by
  refine ⟨?_, ?_, serial_balanced L H hl hh⟩
  · rw [eval, mem_comp]
    exact ⟨y, hf, hg⟩
  rintro (r | r)
  · exact hv r
  exact hu r

/-- Diagram rewrites preserve the balance witnesses and hence every pool law. -/
theorem balance_rewrite {L : Cospan (Fin m) (Fin n)} [Fintype L.Transition]
    {f g : SFG ℝ m n} (h : SFG.Rewrite f g) (hf : RealizesBalance L f) :
    RealizesBalance L g ∧ ∀ c, Conserved L c → ∀ x y, (x, y) ∈ eval g →
      (∑ b, y b * c (L.output b)) = ∑ a, x a * c (L.input a) := by
  have hg : RealizesBalance L g := by
    unfold RealizesBalance
    rw [← SFG.rewrite_sound h]
    exact hf
  refine ⟨hg, fun c hc x y hxy => ?_⟩
  obtain ⟨v, hv⟩ := hg x y hxy
  exact Balanced.boundary L hv hc

end PetriCRNComposition
end Chemlib.Kinetics

end

noncomputable section

namespace Chemlib.Kinetics.ReactionNetwork

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics.ReactionNetworkSystem

variable {M S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem M S] (m : M)

/-- A balanced mass-action system gives a nonnegative steady Petri flux. -/
theorem system_steadyFlux {x : S → ℝ} (h : ReactionNetworkSystem.IsComplexBalanced m x) :
    massActionFlux m x ∈ (toNetwork m).steadyFluxCone := by
  refine ⟨fun r : ReactionLabel m => (massActionFlux_pos m h.1 r).le, ?_⟩
  exact (netFlux_eq_sum m x).symm.trans (steady_of_complexBalanced m h)

/-- Reaction extent recovered from a volumetric rate over a fixed interval. -/
def firingAmount
    (v : Quantity ReactionRate) (V : Quantity Volume) (dt : Quantity (base .time)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((v * V) * dt)

/-- SI value of the reaction extent recovered from a volumetric rate over a fixed interval. -/
@[chemlib_simp] theorem firingAmount_value
    (v : Quantity ReactionRate) (V : Quantity Volume) (dt : Quantity (base .time)) :
    (firingAmount v V dt).value =
      v.value * V.value * dt.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_firingAmount (u : UnitScale)
    (v : Quantity ReactionRate) (V : Quantity Volume) (dt : Quantity (base .time)) :
    toUnits u (firingAmount v V dt) =
      toUnits u v * toUnits u V * toUnits u dt := by
  unfold firingAmount
  chemlib_units

end Chemlib.Kinetics.ReactionNetwork

end

set_option linter.hashCommand false in
#lint only docBlame
