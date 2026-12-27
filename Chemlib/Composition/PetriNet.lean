/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Kinetics.Network
public import Mathlib.Data.Matrix.Mul

/-!
# Finite Petri nets for reaction networks

A firing consumes its input multiset and produces its output multiset while
preserving the remaining tokens. The signed state equation is derived from
this rule along executable lists of transitions. It is necessary for reachability.
The transition consuming one token and producing two satisfies the equation
from zero to one with count one, but cannot start from zero. The cycle
criterion concerns the counts of an executed sequence.

## Physical scope

- **Premise structure**: `Net` (2 local fields — `input`, `output`; no parent).
- **Physical idealizations**: A firing consumes and produces exact token multisets.
- **Validity regime**: Finite places and transitions use natural token counts and integer changes.
- **Failure modes**: A transition demanding more tokens than available cannot fire, even if a
  formal state equation has a solution.
- **Regime-independent results**: The incidence matrix is the signed output minus input
  independently of reachability.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

namespace Chemlib.Composition.PetriNet

open Matrix
open Chemlib.Kinetics

/-- Token count at each place. -/
abbrev Marking (P : Type*) := P → ℕ

/-- Finite net specified by its consumption and production matrices. -/
structure Net (P T : Type*) [Fintype P] [Fintype T] where
  /-- Tokens consumed at each place by each transition. -/
  input : Matrix P T ℕ
  /-- Tokens produced at each place by each transition. -/
  output : Matrix P T ℕ

variable {P T : Type*} [Fintype P] [Fintype T]

/-- The same residual marking survives consumption and production. -/
def Fire (N : Net P T) (m : Marking P) (t : T) (n : Marking P) : Prop :=
  ∃ rest : Marking P, m = N.input.col t + rest ∧ n = N.output.col t + rest

/-- Existence of a successor marking under one firing. -/
def Enabled (N : Net P T) (m : Marking P) (t : T) : Prop := ∃ n, Fire N m t n

/-- Signed production minus consumption matrix. -/
def incidence (N : Net P T) : Matrix P T ℤ :=
  fun p t => (N.output p t : ℤ) - N.input p t

/-- Token counts cast to integers. -/
def signedMarking (m : Marking P) : P → ℤ := fun p => m p

/-- Execution of a list of transitions between two markings. -/
inductive Fires (N : Net P T) : Marking P → List T → Marking P → Prop where
  | nil (m : Marking P) : Fires N m [] m
  | cons {m k n : Marking P} {t : T} {ts : List T} :
      Fire N m t k → Fires N k ts n → Fires N m (t :: ts) n

/-- Existence of an executable list connecting two markings. -/
def Reachable (N : Net P T) (m n : Marking P) : Prop := ∃ ts, Fires N m ts n

variable {N : Net P T} {m k n : Marking P} {t : T} {ts us : List T}

/-- A transition is enabled exactly when the marking covers its input multiset. -/
theorem enabled_iff_input_le : Enabled N m t ↔ N.input.col t ≤ m := by
  constructor
  · rintro ⟨_, rest, rfl, _⟩ p
    exact Nat.le_add_right _ _
  · intro h
    let rest := m - N.input.col t
    refine ⟨N.output.col t + rest, rest, ?_, rfl⟩
    funext p
    exact (Nat.add_sub_of_le (h p)).symm

/-- One firing replaces the input tokens by the output tokens. -/
theorem fire_state (h : Fire N m t n) :
    signedMarking n = signedMarking m + (incidence N).col t := by
  obtain ⟨rest, rfl, rfl⟩ := h
  funext p
  simp only [signedMarking, Pi.add_apply, Matrix.col_apply, Nat.cast_add, incidence]
  ring

/-- A transition has a unique result whenever it fires from a given marking. -/
theorem fire_deterministic (hk : Fire N m t k) (hn : Fire N m t n) : k = n := by
  have h := (fire_state hk).trans (fire_state hn).symm
  funext p
  exact Int.ofNat.inj (congrFun h p)

/-- Extra tokens remain untouched by a firing. -/
theorem fire_add (h : Fire N m t n) (d : Marking P) : Fire N (m + d) t (n + d) := by
  obtain ⟨rest, rfl, rfl⟩ := h
  exact ⟨rest + d, add_assoc _ _ _, add_assoc _ _ _⟩

/-- Consecutive executions realize the concatenated transition list. -/
theorem fires_append (h : Fires N m ts k) (g : Fires N k us n) : Fires N m (ts ++ us) n := by
  induction h with
  | nil => exact g
  | cons step _ ih => exact .cons step (ih g)

/-- Reachability is transitive. -/
theorem reachable_trans (h : Reachable N m k) (g : Reachable N k n) : Reachable N m n := by
  obtain ⟨xs, hx⟩ := h
  obtain ⟨ys, hy⟩ := g
  exact ⟨xs ++ ys, fires_append hx hy⟩

/-- An execution remains possible with the same extra tokens throughout. -/
theorem fires_add (h : Fires N m ts n) (d : Marking P) : Fires N (m + d) ts (n + d) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (fire_add step d) ih

/-- Adding a common marking preserves reachability. -/
theorem reachable_add (h : Reachable N m n) (d : Marking P) : Reachable N (m + d) (n + d) := by
  obtain ⟨xs, hx⟩ := h
  exact ⟨xs, fires_add hx d⟩

/-- Place weights annihilating the incidence matrix on the left. -/
def IsPInvariant (N : Net P T) (w : P → ℤ) : Prop := vecMul w (incidence N) = 0

/-- Transition vector annihilated by the incidence matrix. -/
def IsTInvariant (N : Net P T) (v : T → ℤ) : Prop := (incidence N).mulVec v = 0

section Counts

variable [DecidableEq T]

/-- The nonnegative multiplicities of a word, embedded in the integer lattice. -/
def firingCount (xs : List T) : T → ℤ := fun u => xs.count u

omit [Fintype T] in
private theorem firingCount_cons (t : T) (xs : List T) :
    firingCount (t :: xs) = Pi.single t 1 + firingCount xs := by
  funext u
  by_cases h : t = u
  · subst u
    simp [firingCount, add_comm]
  · simp [firingCount, h, Ne.symm h]

/-- The incidence matrix applied to firing counts gives the signed marking change. -/
theorem fires_stateEquation (h : Fires N m ts n) :
    signedMarking n = signedMarking m + (incidence N).mulVec (firingCount ts) := by
  induction h with
  | nil =>
    have hz : firingCount ([] : List T) = 0 := by funext u; simp [firingCount]
    simp [hz]
  | cons step _ ih =>
    rw [firingCount_cons, Matrix.mulVec_add, Matrix.mulVec_single_one, ih, fire_state step,
      add_assoc]

omit [DecidableEq T] in
/-- Displacement belongs to the integer image of the stoichiometric matrix. -/
theorem reachable_mem_stoichCoset (h : Reachable N m n) :
    signedMarking n - signedMarking m ∈ Set.range (incidence N).mulVec := by
  classical
  obtain ⟨xs, hx⟩ := h
  exact ⟨firingCount xs, by rw [fires_stateEquation hx, add_sub_cancel_left]⟩

omit [DecidableEq T] in
/-- A place invariant has equal values at the ends of any execution. -/
theorem pInvariant_conserved {w : P → ℤ} (hw : IsPInvariant N w) (h : Reachable N m n) :
    dotProduct w (signedMarking n) = dotProduct w (signedMarking m) := by
  classical
  obtain ⟨xs, hx⟩ := h
  rw [fires_stateEquation hx, dotProduct_add, Matrix.dotProduct_mulVec, hw, zero_dotProduct,
    add_zero]

/-- An execution returns to its initial marking exactly when its counts form a T-invariant. -/
theorem fires_cycle_iff_tInvariant (h : Fires N m ts n) :
    n = m ↔ IsTInvariant N (firingCount ts) := by
  have heq := fires_stateEquation h
  constructor
  · rintro rfl
    exact (add_eq_left.mp heq.symm)
  · intro hz
    rw [show (incidence N).mulVec (firingCount ts) = 0 from hz, add_zero] at heq
    funext p
    exact Int.ofNat.inj (congrFun heq p)

end Counts

/-- With no token to start the transition 1 → 2, even count one solves the
state equation from zero to one without giving a reachable marking. -/
theorem stateEquation_not_sufficient_for_reachability :
    let N : Net Unit Unit := ⟨fun _ _ => 1, fun _ _ => 2⟩
    firingCount [()] () = 1 ∧
      signedMarking (1 : Marking Unit) =
        signedMarking (0 : Marking Unit) + (incidence N).mulVec (firingCount [()]) ∧
      ¬ Enabled N 0 () ∧ ¬ Reachable N 0 1 := by
  intro N
  have disabled : ¬ Enabled N 0 () := by
    intro h
    exact Nat.not_succ_le_zero 0 (enabled_iff_input_le.mp h ())
  refine ⟨by simp [firingCount], ?_, disabled, ?_⟩
  · funext p
    norm_num [signedMarking, mulVec, dotProduct, incidence, N, firingCount]
  · have stuck (n : Marking Unit) (h : Reachable N 0 n) : n = 0 := by
      obtain ⟨ts, steps⟩ := h
      cases steps with
      | nil => rfl
      | cons step _ => exact (disabled ⟨_, step⟩).elim
    exact fun h => one_ne_zero (congrFun (stuck 1 h) ())

section ReactionNetworks

variable {C : Type*} [Fintype C] [DecidableEq P] [DecidableEq C] [DecidableEq T]

/-- Petri net with the reactant and product multisets of a reaction network. -/
def ofReactionNetwork (R : ReactionNetwork P C T) : Net P T where
  input p t := R.complexVec (R.source t) p
  output p t := R.complexVec (R.target t) p

/-- A reaction is enabled exactly when its source complex is available. -/
theorem reaction_enabled_iff (R : ReactionNetwork P C T) :
    Enabled (ofReactionNetwork R) m t ↔ R.complexVec (R.source t) ≤ m :=
  enabled_iff_input_le

/-- Species stoichiometry factors through the complex incidence column. -/
theorem reaction_incidence_column (R : ReactionNetwork P C T) (t : T) (p : P) :
    ((incidence (ofReactionNetwork R) p t : ℤ) : ℝ) = R.complexMap (R.incidenceColumn t) p := by
  rw [R.complexMap_incidenceColumn]
  simp [ReactionNetwork.rxnVec, incidence, ofReactionNetwork]

/-- Every reachable displacement lies in the reaction network's stoichiometric subspace. -/
theorem reaction_reachable_mem_stoichSubspace (R : ReactionNetwork P C T)
    (h : Reachable (ofReactionNetwork R) m n) :
    (fun p => (n p : ℝ) - m p) ∈ R.stoichSubspace := by
  obtain ⟨xs, hx⟩ := h
  induction hx with
  | nil =>
    simp only [sub_self]
    exact R.stoichSubspace.zero_mem
  | @cons a b c u _ step _ ih =>
    have hstep (p : P) : (b p : ℝ) - a p = R.rxnVec u p := by
      have hInt := congrFun (fire_state step) p
      change (b p : ℤ) = a p + incidence (ofReactionNetwork R) p u at hInt
      rw [← R.complexMap_incidenceColumn u, ← reaction_incidence_column]
      exact_mod_cast (sub_eq_iff_eq_add.mpr (hInt.trans (add_comm _ _)))
    have hsum : (fun p => (c p : ℝ) - a p) = (fun p => (c p : ℝ) - b p) + R.rxnVec u := by
      funext p
      rw [Pi.add_apply, ← hstep]
      ring
    exact hsum ▸ R.stoichSubspace.add_mem ih (Submodule.subset_span ⟨u, rfl⟩)

end ReactionNetworks

/-- The executed transition A → B has count one and realizes the signed state equation. -/
theorem nontrivial_firing_witness :
    ∃ N : Net (Fin 2) Unit,
      N.input.col () = ![1, 0] ∧ N.output.col () = ![0, 1] ∧
      Fires N ![1, 0] [()] ![0, 1] ∧ firingCount [()] () = 1 ∧
      signedMarking ![0, 1] = signedMarking ![1, 0] + (incidence N).mulVec (firingCount [()]) := by
  let N : Net (Fin 2) Unit := ⟨fun p _ => ![1, 0] p, fun p _ => ![0, 1] p⟩
  have step : Fire N ![1, 0] () ![0, 1] := ⟨0, (add_zero _).symm, (add_zero _).symm⟩
  have exec : Fires N ![1, 0] [()] ![0, 1] := .cons step (.nil _)
  exact ⟨N, rfl, rfl, exec, by simp [firingCount], fires_stateEquation exec⟩

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Change at one place when the transition fires with a fixed amount per token. -/
def firingAmount (net : Net P T) (p : P) (tr : T)
    (q : Quantity (base .amount)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((⟨(incidence net p tr : ℝ)⟩ : Quantity Dimensionless) * q)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem firingAmount_value (net : Net P T) (p : P) (tr : T)
    (q : Quantity (base .amount)) :
    (firingAmount net p tr q).value =
      (incidence net p tr : ℝ) * q.value := by
  unfold firingAmount
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_firingAmount (u : UnitScale)
    (net : Net P T) (p : P) (tr : T)
    (q : Quantity (base .amount)) :
    toUnits u (firingAmount net p tr q) =
      (incidence net p tr : ℝ) * toUnits u q := by
  rw [firingAmount, toUnits_cast, toUnits_mul]
  simp only [Chemlib.Foundations.UnitSystems.toUnits, Dimensionless, dimScale_zero, div_one]

open ReactionNetworkSystem

/-- A system reaction contributes its complex incidence column times the extent. -/
theorem firingAmount_network {M : Type*} [DecidableEq P] [ReactionNetworkSystem M P]
    (model : M) (p : P) (r : ReactionLabel model) (q : Quantity (base .amount)) :
    (firingAmount (ofReactionNetwork (toNetwork model)) p r q).value =
      (toNetwork model).complexMap ((toNetwork model).incidenceColumn r) p * q.value := by
  rw [firingAmount_value, reaction_incidence_column]

end

end Chemlib.Composition.PetriNet
