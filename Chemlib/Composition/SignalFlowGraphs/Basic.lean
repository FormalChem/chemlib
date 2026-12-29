/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Basic
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.StoichTactics
public import Chemlib.Composition.WiringDiagrams
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Linear relations and realizations of signal flow graphs

Signal banks compose by identifying shared ports. Feedback identifies an output bank
with an input bank. A realization expresses the resulting relation by homogeneous
wire equations and yields a transfer matrix when the internal block is invertible.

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

public section

namespace Chemlib.Composition.SignalFlowGraphs

noncomputable section

open Matrix
open scoped Matrix

/-- Signals on an ordered bank of ports. -/
abbrev Signal (K : Type*) (m : ℕ) := Fin m → K
/-- A linear subspace of input and output pairs. -/
abbrev LinRel (K : Type*) [Field K] (m n : ℕ) :=
  Submodule K (Signal K m × Signal K n)

variable {K : Type*} {m n p q r s k l : ℕ}

private def left (x : Signal K (m + n)) : Signal K m := x ∘ Fin.castAdd n
private def right (x : Signal K (m + n)) : Signal K n := x ∘ Fin.natAdd m

@[local simp] private theorem left_append (x : Signal K m) (y : Signal K n) :
    left (Fin.append x y) = x := funext (Fin.append_left x y)
@[local simp] private theorem right_append (x : Signal K m) (y : Signal K n) :
    right (Fin.append x y) = y := funext (Fin.append_right x y)
@[local simp] private theorem append_parts (x : Signal K (m + n)) :
    Fin.append (left x) (right x) = x := Fin.append_castAdd_natAdd

private theorem splitSignal (x : Signal K (m + n)) :
    ∃ a b, x = Fin.append (m := m) (n := n) a b :=
  ⟨left x, right x, (append_parts x).symm⟩

private theorem append_eq {x x' : Signal K m} {y y' : Signal K n} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (left (m := m) (n := n)) h,
      by simpa using congrArg (right (m := m) (n := n)) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable [Field K]

/-- Concatenation of port banks as a linear map. -/
def join : (Signal K m × Signal K n) →ₗ[K] Signal K (m + n) where
  toFun t := Fin.append t.1 t.2
  map_add' a b := by ext i; cases i using Fin.addCases <;> simp
  map_smul' c a := by ext i; cases i using Fin.addCases <;> simp

private def firstBank : Signal K (m + n) →ₗ[K] Signal K m where
  toFun := left
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def lastBank : Signal K (m + n) →ₗ[K] Signal K n where
  toFun := right
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The graph of matrix multiplication on column vectors. -/
def ofMatrix (A : Matrix (Fin n) (Fin m) K) : LinRel K m n := A.mulVecLin.graph

/-- Pass each input to the output with the same index. -/
def identity (K : Type*) [Field K] (m : ℕ) : LinRel K m m := LinearMap.id.graph

/-- Connect two relations by existentially quantifying their common signal. -/
def comp (R : LinRel K m n) (S : LinRel K n p) : LinRel K m p where
  carrier := {t | ∃ y, (t.1, y) ∈ R ∧ (y, t.2) ∈ S}
  zero_mem' := ⟨0, R.zero_mem, S.zero_mem⟩
  add_mem' := by
    rintro a b ⟨y, h, h'⟩ ⟨z, g, g'⟩
    exact ⟨y + z, R.add_mem h g, S.add_mem h' g'⟩
  smul_mem' := by
    rintro c a ⟨y, h, h'⟩
    exact ⟨c • y, R.smul_mem c h, S.smul_mem c h'⟩

/-- Run two relations in parallel on consecutive banks. -/
def tensor (R : LinRel K m n) (S : LinRel K p q) : LinRel K (m + p) (n + q) :=
  R.comap (firstBank.prodMap firstBank) ⊓ S.comap (lastBank.prodMap lastBank)

/-- Exchange the two banks without changing the order within either bank. -/
def braiding (K : Type*) [Field K] (m n : ℕ) : LinRel K (m + n) (n + m) :=
  (join.comp (lastBank.prod firstBank)).graph

@[simp] theorem mem_ofMatrix (A : Matrix (Fin n) (Fin m) K) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ ofMatrix A ↔ y = A *ᵥ x := Iff.rfl
@[simp] theorem mem_identity (x y : Signal K m) : (x, y) ∈ identity K m ↔ y = x := Iff.rfl
theorem mem_comp (R : LinRel K m n) (S : LinRel K n p) (x : Signal K m) (z : Signal K p) :
    (x, z) ∈ comp R S ↔ ∃ y, (x, y) ∈ R ∧ (y, z) ∈ S := Iff.rfl
@[simp] theorem mem_tensor (R : LinRel K m n) (S : LinRel K p q)
    (x : Signal K m) (y : Signal K n) (u : Signal K p) (v : Signal K q) :
    (Fin.append x u, Fin.append y v) ∈ tensor R S ↔ (x, y) ∈ R ∧ (u, v) ∈ S := by
  change (left (Fin.append x u), left (Fin.append y v)) ∈ R ∧
    (right (Fin.append x u), right (Fin.append y v)) ∈ S ↔ _
  simp
@[simp] theorem mem_braiding (x : Signal K m) (u : Signal K n) (y : Signal K (n + m)) :
    (Fin.append x u, y) ∈ braiding K m n ↔ y = Fin.append u x := by
  change y = Fin.append (right (Fin.append x u)) (left (Fin.append x u)) ↔ _
  simp

theorem comp_assoc (R : LinRel K m n) (S : LinRel K n p) (T : LinRel K p q) :
    comp (comp R S) T = comp R (comp S T) := by
  ext ⟨x, y⟩
  simp only [mem_comp]
  exact ⟨fun ⟨v, ⟨u, a, b⟩, c⟩ => ⟨u, a, v, b, c⟩, fun ⟨u, a, v, b, c⟩ => ⟨v, ⟨u, a, b⟩, c⟩⟩

@[simp] theorem identity_comp (R : LinRel K m n) : comp (identity K m) R = R := by
  ext ⟨x, y⟩
  simp [mem_comp]
@[simp] theorem comp_identity (R : LinRel K m n) : comp R (identity K n) = R := by
  ext ⟨x, y⟩
  simp [mem_comp]

theorem ofMatrix_mul (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin p) (Fin n) K) :
    ofMatrix (B * A) = comp (ofMatrix A) (ofMatrix B) := by
  ext ⟨x, y⟩
  simp [mem_comp, mulVec_mulVec]

theorem ofMatrix_injective : Function.Injective (ofMatrix (K := K) (m := m) (n := n)) := by
  intro A B h
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : Signal K m := Pi.single j 1
  have mem : (x, A *ᵥ x) ∈ ofMatrix A := rfl
  exact (mem_ofMatrix B x _).mp (h ▸ mem)

@[simp] theorem ofMatrix_one : ofMatrix (1 : Matrix (Fin m) (Fin m) K) = identity K m := by
  ext ⟨x, y⟩
  simp

omit [Field K] in
private theorem exists_banks {P : Signal K (m + n) → Prop} :
    (∃ x, P x) ↔ ∃ a b, P (Fin.append a b) := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨a, b, rfl⟩ := splitSignal x
    exact ⟨a, b, h⟩
  · exact fun ⟨a, b, h⟩ => ⟨_, h⟩

theorem tensor_comp (R : LinRel K m n) (S : LinRel K n p) (T : LinRel K q r)
    (U : LinRel K r s) : tensor (comp R S) (comp T U) = comp (tensor R T) (tensor S U) := by
  ext ⟨x, y⟩
  obtain ⟨x, u, rfl⟩ := splitSignal x
  obtain ⟨y, v, rfl⟩ := splitSignal y
  rw [mem_comp, exists_banks]
  simp only [mem_tensor, mem_comp]
  exact ⟨fun ⟨⟨a, h, g⟩, b, h', g'⟩ => ⟨a, b, ⟨h, h'⟩, g, g'⟩,
    fun ⟨a, b, ⟨h, h'⟩, g, g'⟩ => ⟨⟨a, h, g⟩, b, h', g'⟩⟩

@[simp] theorem tensor_identity : tensor (identity K m) (identity K n) = identity K (m + n) := by
  ext ⟨x, y⟩
  obtain ⟨x, u, rfl⟩ := splitSignal x
  obtain ⟨y, v, rfl⟩ := splitSignal y
  simp [append_eq]

theorem braiding_involution : comp (braiding K m n) (braiding K n m) = identity K (m + n) := by
  ext ⟨x, y⟩
  obtain ⟨a, b, rfl⟩ := splitSignal x
  simp [mem_comp]

theorem braiding_naturality (R : LinRel K m n) (S : LinRel K p q) :
    comp (tensor R S) (braiding K n q) = comp (braiding K m p) (tensor S R) := by
  ext ⟨x, y⟩
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨c, d, rfl⟩ := splitSignal y
  rw [mem_comp, exists_banks]
  simp [mem_comp, append_eq, and_comm]

/-- A closed wire carries the same value at both ends. -/
def feedback (R : LinRel K (m + k) (n + k)) : LinRel K m n where
  carrier := {t | ∃ z : Signal K k, (join (t.1, z), join (t.2, z)) ∈ R}
  zero_mem' := by
    refine ⟨0, ?_⟩
    change (join (0 : Signal K m × Signal K k), join (0 : Signal K n × Signal K k)) ∈ R
    rw [map_zero, map_zero]
    exact R.zero_mem
  add_mem' := by
    rintro a b ⟨z, h⟩ ⟨w, g⟩
    exact ⟨z + w, by
      simpa only [Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, map_add] using R.add_mem h g⟩
  smul_mem' := by
    rintro c a ⟨z, h⟩
    exact ⟨c • z, by
      simpa only [Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, map_smul] using R.smul_mem c h⟩

theorem mem_feedback (R : LinRel K (m + k) (n + k)) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ feedback R ↔ ∃ z, (Fin.append x z, Fin.append y z) ∈ R := Iff.rfl

theorem feedback_yanking : feedback (braiding K k k) = identity K k := by
  ext ⟨x, y⟩
  simp [mem_feedback, append_eq]

theorem feedback_tightening (P : LinRel K p m) (R : LinRel K (m + k) (n + k)) (Q : LinRel K n q) :
    feedback (comp (tensor P (identity K k)) (comp R (tensor Q (identity K k)))) =
      comp P (comp (feedback R) Q) := by
  ext ⟨x, y⟩
  simp only [mem_feedback, mem_comp]
  conv_lhs => enter [1, z]; rw [exists_banks]; enter [1, a, 1, b, 2]; rw [exists_banks]
  simp only [mem_tensor, mem_identity]
  constructor
  · rintro ⟨z, a, _, ⟨h, rfl⟩, b, _, g, h', rfl⟩
    exact ⟨a, h, b, ⟨_, g⟩, h'⟩
  · rintro ⟨a, h, b, ⟨z, g⟩, h'⟩
    exact ⟨z, a, z, ⟨h, rfl⟩, b, z, g, h', rfl⟩

/-- Transport a relation across equal arities, retaining the port order. -/
@[expose] def castRel (hm : m = p) (hn : n = q) (R : LinRel K m n) : LinRel K p q :=
  hm ▸ hn ▸ R

theorem mem_castRel (hm : m = p) (hn : n = q) (R : LinRel K m n)
    (x : Signal K p) (y : Signal K q) :
    (x, y) ∈ castRel hm hn R ↔ (x ∘ Fin.cast hm, y ∘ Fin.cast hn) ∈ R := by
  subst p q
  rfl

theorem feedback_vanishing_zero (R : LinRel K (m + 0) (n + 0)) : feedback R = R := by
  ext ⟨x, y⟩
  simp [mem_feedback, Fin.append_right_nil _ _ rfl]

theorem feedback_vanishing (R : LinRel K ((m + k) + l) ((n + k) + l)) :
    feedback (feedback R) = feedback (castRel (Nat.add_assoc ..) (Nat.add_assoc ..) R :
      LinRel K (m + (k + l)) (n + (k + l))) := by
  ext ⟨x, y⟩
  rw [mem_feedback, mem_feedback, exists_banks (m := k) (n := l)]
  simp only [mem_feedback, mem_castRel, ← Fin.append_assoc]

theorem feedback_superposing (S : LinRel K p q) (R : LinRel K (m + k) (n + k)) :
    tensor S (feedback R) = feedback
      (castRel (Nat.add_assoc ..).symm (Nat.add_assoc ..).symm (tensor S R) :
        LinRel K ((p + m) + k) ((q + n) + k)) := by
  ext ⟨a, b⟩
  obtain ⟨u, x, rfl⟩ := splitSignal a
  obtain ⟨v, y, rfl⟩ := splitSignal b
  simp only [mem_feedback, mem_tensor, mem_castRel, Fin.append_assoc, Function.comp_assoc]
  simp [Function.comp_def, ← exists_and_left]

/-- Sliding a linear relation around a loop can change the loop arity. -/
theorem feedback_sliding (R : LinRel K (m + k) (n + l)) (S : LinRel K l k) :
    feedback (comp R (tensor (identity K n) S)) =
      feedback (comp (tensor (identity K m) S) R) := by
  ext ⟨x, y⟩
  simp only [mem_feedback, mem_comp]
  conv_lhs => enter [1, z]; rw [exists_banks]
  conv_rhs => enter [1, z]; rw [exists_banks]
  simp only [mem_tensor, mem_identity]
  constructor
  · rintro ⟨a, _, b, h, rfl, g⟩
    exact ⟨b, _, a, ⟨rfl, g⟩, h⟩
  · rintro ⟨b, _, a, ⟨rfl, g⟩, h⟩
    exact ⟨a, _, b, h, rfl, g⟩

/-- Sum two inputs. -/
def addition : LinRel K 2 1 := ofMatrix (Matrix.of fun _ _ => 1)
/-- Send one input to two outputs. -/
def copy : LinRel K 1 2 := ofMatrix (Matrix.of fun _ _ => 1)
/-- Generate the zero signal. -/
def zero : LinRel K 0 1 := ofMatrix 0
/-- Accept any input and produce no outputs. -/
def discard : LinRel K 1 0 := ofMatrix 0
/-- Multiply a signal by a fixed scalar. -/
def gain (c : K) : LinRel K 1 1 := ofMatrix (Matrix.of fun _ _ => c)

/-- Coevaluation and evaluation each equate the two halves of a bank. -/
def cap (K : Type*) [Field K] (k : ℕ) : LinRel K 0 (k + k) :=
  LinearMap.ker ((firstBank (K := K) (m := k) (n := k) - lastBank).comp (LinearMap.snd K _ _))
/-- Accept two equal banks and produce no outputs. -/
def cup (K : Type*) [Field K] (k : ℕ) : LinRel K (k + k) 0 :=
  LinearMap.ker ((firstBank (K := K) (m := k) (n := k) - lastBank).comp (LinearMap.fst K _ _))

@[simp] theorem mem_cap (e : Signal K 0) (x y : Signal K k) :
    (e, Fin.append x y) ∈ cap K k ↔ x = y := by
  change left (Fin.append x y) - right (Fin.append x y) = 0 ↔ _
  simp [sub_eq_zero]
@[simp] theorem mem_cup (e : Signal K 0) (x y : Signal K k) :
    (Fin.append x y, e) ∈ cup K k ↔ x = y := by
  change left (Fin.append x y) - right (Fin.append x y) = 0 ↔ _
  simp [sub_eq_zero]

/-- The compact trace written with an explicit cap and cup. The middle copy
of the signal bypasses the box and is identified again at the cup. -/
theorem feedback_cup_cap (R : LinRel K (m + k) (n + k)) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ feedback R ↔ ∃ a b c : Signal K k,
      (0, Fin.append a b) ∈ cap K k ∧ (Fin.append x a, Fin.append y c) ∈ R ∧
      (Fin.append c b, 0) ∈ cup K k := by
  simp [mem_feedback]

/-- Factor trace as coevaluation, the box beside a bypass wire, and evaluation. -/
theorem feedback_as_comp (R : LinRel K (m + k) (n + k)) :
    feedback R = comp (tensor (identity K m) (cap K k))
      (comp (castRel (Nat.add_assoc m k k) (Nat.add_assoc n k k) (tensor R (identity K k)))
        (tensor (identity K n) (cup K k))) := by
  have start (x a : Signal K m) (b c : Signal K k) :
      (x, Fin.append a (Fin.append b c)) ∈ tensor (identity K m) (cap K k) ↔ a = x ∧ b = c := by
    simpa [Fin.append_right_nil _ _ rfl] using
      mem_tensor (identity K m) (cap K k) x a (0 : Signal K 0) (Fin.append b c)
  have finish (a y : Signal K n) (b c : Signal K k) :
      (Fin.append a (Fin.append b c), y) ∈ tensor (identity K n) (cup K k) ↔ y = a ∧ b = c := by
    simpa [Fin.append_right_nil _ _ rfl] using
      mem_tensor (identity K n) (cup K k) a y (Fin.append b c) (0 : Signal K 0)
  ext ⟨x, y⟩
  simp only [mem_feedback, mem_comp]
  constructor
  · rintro ⟨z, h⟩
    refine ⟨_, (start x x z z).mpr ⟨rfl, rfl⟩, _, ?_, (finish y y z z).mpr ⟨rfl, rfl⟩⟩
    simpa only [mem_castRel, ← Fin.append_assoc, mem_tensor, mem_identity, and_true] using h
  · rintro ⟨u, hu, v, h, hv⟩
    obtain ⟨a, bc, rfl⟩ := splitSignal u
    obtain ⟨b, c, rfl⟩ := splitSignal bc
    obtain ⟨d, ef, rfl⟩ := splitSignal v
    obtain ⟨e, f, rfl⟩ := splitSignal ef
    obtain ⟨rfl, rfl⟩ := (start _ _ _ _).mp hu
    obtain ⟨rfl, rfl⟩ := (finish _ _ _ _).mp hv
    simp only [mem_castRel, ← Fin.append_assoc, mem_tensor, mem_identity] at h
    obtain ⟨hr, rfl⟩ := h
    exact ⟨_, hr⟩

/-- The four-block matrix in contiguous Fin port order. -/
def blockMatrix (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin n) (Fin k) K)
    (C : Matrix (Fin l) (Fin m) K) (D : Matrix (Fin l) (Fin k) K) :
    Matrix (Fin (n + l)) (Fin (m + k)) K :=
  LinearMap.toMatrix' (join.comp
    (((A.mulVecLin.comp firstBank) + (B.mulVecLin.comp lastBank)).prod
     ((C.mulVecLin.comp firstBank) + (D.mulVecLin.comp lastBank))))

@[simp] theorem blockMatrix_mulVec (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin n) (Fin k) K)
    (C : Matrix (Fin l) (Fin m) K) (D : Matrix (Fin l) (Fin k) K) (x : Signal K m)
    (z : Signal K k) : blockMatrix A B C D *ᵥ Fin.append x z =
      Fin.append (A *ᵥ x + B *ᵥ z) (C *ᵥ x + D *ᵥ z) := by
  rw [blockMatrix, LinearMap.toMatrix'_mulVec]
  change Fin.append (A *ᵥ left (Fin.append x z) + B *ᵥ right (Fin.append x z))
    (C *ᵥ left (Fin.append x z) + D *ᵥ right (Fin.append x z)) = _
  simp

/-- Solving the internal wire equation gives the closed-loop transfer matrix. -/
theorem feedback_ofMatrix (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin n) (Fin k) K)
    (C : Matrix (Fin k) (Fin m) K) (D : Matrix (Fin k) (Fin k) K)
    (h : IsUnit (1 - D).det) :
    feedback (ofMatrix (blockMatrix A B C D)) = ofMatrix (A + B * (1 - D)⁻¹ * C) := by
  ext ⟨x, y⟩
  simp only [mem_feedback, mem_ofMatrix, blockMatrix_mulVec, append_eq, add_mulVec, ← mulVec_mulVec]
  have loop (z : Signal K k) : z = C *ᵥ x + D *ᵥ z ↔ (1 - D) *ᵥ z = C *ᵥ x := by
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨z, hy, hz⟩
    have sol := congrArg (fun t => (1 - D)⁻¹ *ᵥ t) ((loop z).mp hz)
    rw [mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec] at sol
    rwa [← sol]
  · intro hy
    refine ⟨_, hy, (loop _).mpr ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

/-- A Boolean routing table is used once to specify the support of a linear
map. Each routed input contributes with coefficient one. -/
def incidence (W : Chemlib.Composition.WiringDiagrams.System ⟨m, n⟩) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun j i => @ite K ((i, j) ∈ W.rel) (Classical.propDecidable _) 1 0

/-- Signal flow graphs indexed by their input and output arities. -/
inductive SFG (K : Type*) : ℕ → ℕ → Type _ where
  | id (m : ℕ) : SFG K m m
  | add : SFG K 2 1
  | copy : SFG K 1 2
  | zero : SFG K 0 1
  | discard : SFG K 1 0
  | gain (c : K) : SFG K 1 1
  | cup (k : ℕ) : SFG K (k + k) 0
  | cap (k : ℕ) : SFG K 0 (k + k)
  | swap (m n : ℕ) : SFG K (m + n) (n + m)
  | wires {m n : ℕ} (W : Chemlib.Composition.WiringDiagrams.System ⟨m, n⟩) : SFG K m n
  | seq {m n p : ℕ} : SFG K m n → SFG K n p → SFG K m p
  | par {m n p q : ℕ} : SFG K m n → SFG K p q → SFG K (m + p) (n + q)
  | trace {m n k : ℕ} : SFG K (m + k) (n + k) → SFG K m n

/-- Interpret a diagram as a linear relation on its external signals. -/
@[expose] def eval : {m n : ℕ} → SFG K m n → LinRel K m n
  | _, _, .id m => identity K m
  | _, _, .add => addition
  | _, _, .copy => copy
  | _, _, .zero => zero
  | _, _, .discard => discard
  | _, _, .gain c => gain c
  | _, _, .cup k => cup K k
  | _, _, .cap k => cap K k
  | _, _, .swap m n => braiding K m n
  | _, _, .wires W => ofMatrix (incidence W)
  | _, _, .seq f g => comp (eval f) (eval g)
  | _, _, .par f g => tensor (eval f) (eval g)
  | _, _, .trace f => feedback (eval f)

section Wiring
attribute [local instance 2000] Classical.propDecidable

-- Preserve the finite indexing hypotheses of the public substitution theorem.
set_option linter.unusedFintypeInType false in
/-- Compiling the support of a substituted port diagram gives the same linear
map as computing its inner and outer Boolean routing tables in succession. -/
@[nolint unusedArguments]
theorem eval_wires_substitute {I J : Type} [Fintype I] [Fintype J]
    (D : Chemlib.Composition.WiringDiagrams.Diagram I ⟨m, n⟩) (i : I)
    (E : Chemlib.Composition.WiringDiagrams.Diagram J (D i).box)
    (a : Chemlib.Composition.WiringDiagrams.Assignment D)
    (b : Chemlib.Composition.WiringDiagrams.Assignment E) :
    eval (.wires (K := K) (Chemlib.Composition.WiringDiagrams.eval
      (Chemlib.Composition.WiringDiagrams.substitute D i E)
      (Chemlib.Composition.WiringDiagrams.paste D i E a b))) =
    eval (.wires (K := K) (Chemlib.Composition.WiringDiagrams.eval D
      (@Function.update _ _ (Classical.decEq I) a i
        (Chemlib.Composition.WiringDiagrams.eval E b)))) := by
  rw [Chemlib.Composition.WiringDiagrams.eval_substitute]

end Wiring

/-- Cutting internal wires gives a linear map. Reconnecting a cut imposes a
fixed-point equation on its two ends. -/
structure Realization (R : LinRel K m n) where
  /-- Number of internal wires cut to form the linear map. -/
  wires : ℕ
  /-- Send external inputs and cut wire values to outputs and updated wire values. -/
  step : (Signal K m × Signal K wires) →ₗ[K] (Signal K n × Signal K wires)
  /-- Reconnecting each wire recovers the given relation. -/
  correct : ∀ x y, (x, y) ∈ R ↔ ∃ z, (y, z) = step (x, z)

private abbrev fstL {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] :=
  LinearMap.fst K X Y
private abbrev sndL {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] :=
  LinearMap.snd K X Y

private def functional (f : Signal K m →ₗ[K] Signal K n) : Realization f.graph where
  wires := 0
  step := f.prodMap LinearMap.id
  correct x y := by simp [LinearMap.mem_graph_iff]

private def cupRealization : Realization (cup K k) where
  wires := k
  step := (0 : _ →ₗ[K] Signal K 0).prod
    (sndL + (firstBank - lastBank : Signal K (k + k) →ₗ[K] Signal K k).comp fstL)
  correct x y := by
    obtain ⟨a, b, rfl⟩ := splitSignal x
    rw [mem_cup]
    change a = b ↔ ∃ z : Signal K k,
      (y, z) = (0, z + (left (Fin.append a b) - right (Fin.append a b)))
    simp [Prod.mk.injEq, sub_eq_zero, Subsingleton.elim y 0]

private def capRealization : Realization (cap K k) where
  wires := k
  step := (join.comp (sndL.prod sndL)).prod sndL
  correct x y := by
    obtain ⟨a, b, rfl⟩ := splitSignal y
    rw [mem_cap]
    change a = b ↔ ∃ z, (Fin.append a b, z) = (Fin.append z z, z)
    simp [append_eq, eq_comm]

private theorem pair_eq {α β : Type*} (a : α) (b : β) (v : α × β) :
    (a, b) = v ↔ a = v.1 ∧ b = v.2 := by
  cases v
  exact (Prod.mk.injEq ..).to_iff

@[local simp] private theorem join_apply (x : Signal K m) (y : Signal K n) :
    join (x, y) = Fin.append x y := rfl
@[local simp] private theorem first_apply (v : Signal K (m + n)) :
    (firstBank (K := K) (m := m) (n := n)) v = left v := rfl
@[local simp] private theorem last_apply (v : Signal K (m + n)) :
    (lastBank (K := K) (m := m) (n := n)) v = right v := rfl

/-- Keep the intermediate signal of a serial composite as a separate bank,
followed by the internal banks of its two children. -/
private def seqRealization {R : LinRel K m n} {S : LinRel K n p}
    (F : Realization R) (G : Realization S) : Realization (comp R S) := by
  let W := n + (F.wires + G.wires)
  let mid : (Signal K m × Signal K W) →ₗ[K] Signal K n := firstBank.comp sndL
  let tail : (Signal K m × Signal K W) →ₗ[K] Signal K (F.wires + G.wires) := lastBank.comp sndL
  let f := F.step.comp (fstL.prod (firstBank.comp tail))
  let g := G.step.comp (mid.prod (lastBank.comp tail))
  refine ⟨W, (fstL.comp g).prod (join.comp ((fstL.comp f).prod
    (join.comp ((sndL.comp f).prod (sndL.comp g))))), ?_⟩
  intro x y
  rw [mem_comp, exists_banks]
  simp_rw [F.correct, G.correct]
  conv_rhs => enter [1, u]; rw [exists_banks]
  simp only [f, g, mid, tail, fstL, sndL, LinearMap.comp_apply, LinearMap.prod_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, join_apply, first_apply, last_apply, pair_eq,
    left_append, right_append, Function.prod_apply]
  constructor
  · rintro ⟨u, ⟨z, h, h'⟩, w, g, g'⟩
    exact ⟨u, z, w, g, append_eq.mpr ⟨h, append_eq.mpr ⟨h', g'⟩⟩⟩
  · rintro ⟨u, z, w, g, e⟩
    obtain ⟨h, tailEq⟩ := append_eq.mp e
    obtain ⟨h', g'⟩ := append_eq.mp tailEq
    exact ⟨u, ⟨z, h, h'⟩, w, g, g'⟩

private def parRealization {R : LinRel K m n} {S : LinRel K p q}
    (F : Realization R) (G : Realization S) : Realization (tensor R S) := by
  let f := F.step.comp (firstBank.prodMap firstBank :
    (Signal K (m + p) × Signal K (F.wires + G.wires)) →ₗ[K] _)
  let g := G.step.comp (lastBank.prodMap lastBank :
    (Signal K (m + p) × Signal K (F.wires + G.wires)) →ₗ[K] _)
  refine ⟨F.wires + G.wires, (join.comp ((fstL.comp f).prod (fstL.comp g))).prod
    (join.comp ((sndL.comp f).prod (sndL.comp g))), ?_⟩
  intro x y
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨c, d, rfl⟩ := splitSignal y
  rw [mem_tensor, F.correct, G.correct, exists_banks (m := F.wires) (n := G.wires)]
  simp only [f, g, fstL, sndL, LinearMap.prod_apply, LinearMap.comp_apply, Function.prod_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, join_apply, first_apply, last_apply, left_append,
    right_append, LinearMap.prodMap_apply, pair_eq, append_eq]
  constructor
  · rintro ⟨⟨z, h, h'⟩, w, g, g'⟩
    exact ⟨z, w, ⟨h, g⟩, h', g'⟩
  · rintro ⟨z, w, ⟨h, g⟩, h', g'⟩
    exact ⟨⟨z, h, h'⟩, w, g, g'⟩

private def traceRealization {R : LinRel K (m + k) (n + k)} (F : Realization R) :
    Realization (feedback R) := by
  let pack : (Signal K m × Signal K (k + F.wires)) →ₗ[K] _ :=
    (join.comp (fstL.prod (firstBank.comp sndL))).prod (lastBank.comp sndL)
  let f := F.step.comp pack
  refine ⟨k + F.wires, (firstBank.comp (fstL.comp f)).prod
    (join.comp ((lastBank.comp (fstL.comp f)).prod (sndL.comp f))), ?_⟩
  intro x y
  rw [mem_feedback, exists_banks (m := k) (n := F.wires)]
  simp_rw [F.correct]
  simp only [f, pack, fstL, sndL, LinearMap.prod_apply, LinearMap.comp_apply, Function.prod_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, join_apply, first_apply, last_apply, left_append,
    right_append, pair_eq, append_eq]
  apply exists_congr
  intro z
  apply exists_congr
  intro w
  obtain ⟨a, b, h⟩ := splitSignal (F.step (Fin.append x z, w)).1
  simp [h, append_eq, and_assoc]

/-- Compile an AST by cutting its serial connections and feedback wires. -/
def realize : {m n : ℕ} → (g : SFG K m n) → Realization (eval g)
  | _, _, .id _ | _, _, .add | _, _, .copy | _, _, .zero | _, _, .discard
  | _, _, .gain _ | _, _, .swap _ _ | _, _, .wires _ => functional _
  | _, _, .cup _ => cupRealization
  | _, _, .cap _ => capRealization
  | _, _, .seq f g => seqRealization (realize f) (realize g)
  | _, _, .par f g => parRealization (realize f) (realize g)
  | _, _, .trace f => traceRealization (realize f)

namespace Realization

variable {R : LinRel K m n} (F : Realization R)

/-- Residuals of the output and internal equations, with columns ordered
as external inputs, external outputs, then internal wires. -/
def equations : Matrix (Fin (n + F.wires)) (Fin (m + (n + F.wires))) K :=
  let input := firstBank.prod (lastBank.comp lastBank)
  LinearMap.toMatrix' ((join.comp (F.step.comp input)) - lastBank)

theorem projection (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ R ↔ ∃ w, F.equations *ᵥ Fin.append x (Fin.append y w) = 0 := by
  rw [F.correct]
  apply exists_congr
  intro w
  rw [equations, LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  change (y, w) = F.step (x, w) ↔
    join (F.step (left (Fin.append x (Fin.append y w)),
      right (right (Fin.append x (Fin.append y w))))) =
      right (Fin.append x (Fin.append y w))
  simp only [left_append, right_append]
  obtain ⟨a, b⟩ := F.step (x, w)
  simp [append_eq, eq_comm]

/-- Block from external inputs to external outputs. -/
def A := LinearMap.toMatrix' (fstL.comp (F.step.comp (LinearMap.inl K _ _)))
/-- Block from internal wires to external outputs. -/
def B := LinearMap.toMatrix' (fstL.comp (F.step.comp (LinearMap.inr K _ _)))
/-- Block from external inputs to internal wires. -/
def C := LinearMap.toMatrix' (sndL.comp (F.step.comp (LinearMap.inl K _ _)))
/-- Block from internal wires to internal wires. -/
def D := LinearMap.toMatrix' (sndL.comp (F.step.comp (LinearMap.inr K _ _)))

theorem asFeedback : R = feedback (ofMatrix (blockMatrix F.A F.B F.C F.D)) := by
  ext ⟨x, y⟩
  rw [F.correct, mem_feedback]
  apply exists_congr
  intro z
  have split : F.step (x, z) = F.step (x, 0) + F.step (0, z) := by
    rw [← map_add]; simp
  simp [mem_ofMatrix, blockMatrix_mulVec, append_eq, split, pair_eq, A, B, C, D, fstL, sndL,
    LinearMap.toMatrix'_mulVec]

end Realization

/-- Every finite diagram is the projection of its homogeneous wire equations. -/
theorem eval_elimination (g : SFG K m n) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ eval g ↔ ∃ w, (realize g).equations *ᵥ Fin.append x (Fin.append y w) = 0 :=
  (realize g).projection x y

/-- With an invertible internal pivot the same compiled system has a unique
output for each input, given by its Schur complement. -/
theorem eval_transfer (g : SFG K m n) (h : IsUnit (1 - (realize g).D).det) :
    eval g = ofMatrix ((realize g).A + (realize g).B * (1 - (realize g).D)⁻¹ * (realize g).C) :=
  (realize g).asFeedback.trans (feedback_ofMatrix _ _ _ _ h)

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

open Chemlib.Foundations

/-- Concentration increment of a linear gain driven by a concentration signal. -/
@[expose] def transportStep {M : Type*} [LinearTransportLaw M] (model : M)
    (x : Quantity Concentration) (dt : Quantity (base .time)) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq)
    ((⟨LinearTransportLaw.J model x.value⟩ : Quantity ReactionRate) * dt)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem transportStep_value {M : Type*} [LinearTransportLaw M] (model : M)
    (x : Quantity Concentration) (dt : Quantity (base .time)) :
    (transportStep model x dt).value =
      LinearTransportLaw.J model x.value * dt.value := by
  unfold transportStep
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_transportStep (u : UnitScale)
    {M : Type*} [LinearTransportLaw M] (model : M)
    (x : Quantity Concentration) (dt : Quantity (base .time)) :
    toUnits u (transportStep model x dt) =
      toUnits u (⟨LinearTransportLaw.J model x.value⟩ : Quantity ReactionRate) * toUnits u dt := by
  rw [transportStep, toUnits_cast, toUnits_mul]

/-- The scalar gain in the transport step is the law's linear response coefficient. -/
theorem transportStep_gain {M : Type*} [LinearTransportLaw M] (model : M)
    (x : Quantity Concentration) (dt : Quantity (base .time)) :
    (transportStep model x dt).value = LinearTransportLaw.L model * x.value * dt.value := by
  rw [transportStep_value, LinearTransportLaw.linear]

end

end

end Chemlib.Composition.SignalFlowGraphs
