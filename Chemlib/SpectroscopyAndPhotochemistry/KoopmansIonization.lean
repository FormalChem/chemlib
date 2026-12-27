/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
/-!
# Frozen-orbital Koopmans identities for removal and attachment

For a finite occupied set `S` of spin-orbital labels, the electronic determinant energy is
`E(S) = ∑ i ∈ S, h i + (1/2) ∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)`.
The same core, Coulomb and exchange data are used at fixed nuclear geometry for all
occupations. A constant nuclear repulsion would cancel in energy differences.
The formal Fock diagonal is `eps k = h k + ∑ j ∈ S, (J k j - K k j)`.
In canonical closed-shell restricted Hartree–Fock (RHF) this is an orbital eigenvalue.
Spin pairing, self-consistency and diagonalization are additional physical assumptions.
The finite-sum identities also apply to arbitrary data satisfying their stated hypotheses.

With symmetric `J` and `K` agreeing on the diagonal, the interaction of each pair occurs
once in the determinant energy and twice in the sum of occupied Fock diagonals. Removing
`k ∈ S` deletes its core term and each of its pair terms. The frozen ionization energy
`E(S.erase k) - E(S)` is therefore `-eps k`. The highest occupied diagonal gives a minimum
among these removal costs, allowing ties. For `a ∉ S`, the attachment convention is the
energy released, `E(S) - E(insert a S) = -eps a`. Neither sign is assumed.

Both identities omit orbital relaxation and changes in correlation energy. The separate
variational comparison assumes an admissible frozen cation and an energy no higher than
any admissible trial energy. It bounds the cation energy difference against the same fixed
neutral reference. It gives no bound on an exact many-body ionization energy.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (12 local fields — `h`, `J`, `K`, `J_symm`, `K_symm`,
  `JK_self`, `S`, `homo`, `homo_mem`, `homo_max`, `virtual`, `virtual_not_mem`; no parent).
- **Physical idealizations**: Removing an electron leaves the other orbitals frozen and pair terms
  symmetric with self-interaction cancellation.
- **Validity regime**: The bundled bridge uses both a maximum occupied diagonal and an
  unoccupied label. Removal alone requires only membership, and attachment only nonmembership,
  in addition to pair symmetry and self-cancellation.
- **Failure modes**: Reoptimizing orbitals changes the integrals. Correlation energy differences
  can have either sign.
- **Regime-independent results**: The orbital sum identities follow from the definitions for
  arbitrary real arrays, including nonsymmetric arrays and the empty occupied set.
-/
@[expose] public section
namespace Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization

noncomputable section

open Finset

variable {m : ℕ}

/-- One-electron core energy of the occupied set: kinetic energy plus nuclear attraction. -/
def coreEnergy (h : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∑ i ∈ S, h i

/-- Two-electron repulsion energy of a determinant. The Coulomb matrix `J` and the exchange
matrix `K` are indexed by orbital labels; for symmetric arrays the one-half prefactor
and a zero diagonal of `J - K` count each unordered pair of distinct labels once. -/
def repulsionEnergy (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (1 / 2) * ∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)

/-- Single-determinant energy for occupied spin-orbitals `S`. -/
def determinantEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  coreEnergy h S + repulsionEnergy J K S

/-- Fock diagonal at label `k` for occupation `S`. Interpreting it as an eigenvalue
requires a canonical orbital basis. -/
def orbitalEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  h k + ∑ j ∈ S, (J k j - K k j)

/-- Energy of the cation determinant obtained by removing the electron in orbital `k` while
leaving every other occupied orbital frozen. -/
def cationEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  determinantEnergy h J K (S.erase k)

/-- Frozen-orbital ionization energy of the electron in orbital `k`, the cation minus the neutral
energy. -/
def ionizationEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  cationEnergy h J K S k - determinantEnergy h J K S

/-- Energy of the anion determinant obtained by placing one extra electron in the virtual label
`a`, so that the occupied set becomes `insert a S`. -/
def anionEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (a : Fin m) : ℝ :=
  determinantEnergy h J K (insert a S)

/-- Frozen-orbital electron attachment energy: the neutral energy minus the anion energy. -/
def attachmentEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (a : Fin m) : ℝ :=
  determinantEnergy h J K S - anionEnergy h J K S a

/-- Koopmans ionization energy of an occupied orbital: the negative of its orbital energy. -/
def koopmansIonizationEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m))
    (k : Fin m) : ℝ :=
  -orbitalEnergy h J K S k

/-- Splitting the double sum of the repulsion over `S` at the occupied label `k` isolates the two
cross terms that involve `k`; symmetry and the vanishing diagonal turn them into twice the single
sum over `S.erase k`. -/
private theorem doubleSum_erase_difference (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) {S : Finset (Fin m)} {k : Fin m} (hk : k ∈ S) :
    (∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)) -
        (∑ i ∈ S.erase k, ∑ j ∈ S.erase k, (J i j - K i j)) =
      2 * ∑ j ∈ S.erase k, (J k j - K k j) := by
  have hrow : ∀ i : Fin m, (∑ j ∈ S, (J i j - K i j)) =
      (J i k - K i k) + ∑ j ∈ S.erase k, (J i j - K i j) :=
    fun i => (Finset.add_sum_erase S (fun j => J i j - K i j) hk).symm
  have hD : (∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)) =
      (∑ i ∈ S.erase k, (J i k - K i k)) +
        ((∑ j ∈ S.erase k, (J k j - K k j)) +
          ∑ i ∈ S.erase k, ∑ j ∈ S.erase k, (J i j - K i j)) := by
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib,
      ← Finset.add_sum_erase S (fun i => J i k - K i k) hk, hself k, zero_add,
      ← Finset.add_sum_erase S (fun i => ∑ j ∈ S.erase k, (J i j - K i j)) hk]
  have hsym : (∑ i ∈ S.erase k, (J i k - K i k)) =
      ∑ j ∈ S.erase k, (J k j - K k j) :=
    Finset.sum_congr rfl fun i _ => by rw [hJ i k, hK i k]
  rw [hD, hsym]
  ring

/-- The original determinant minus the frozen cation retains the core term of `k`
and each pair involving `k` once. No sign condition is needed. -/
private theorem determinantEnergy_erase_difference (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) {S : Finset (Fin m)} {k : Fin m} (hk : k ∈ S) :
    determinantEnergy h J K S - determinantEnergy h J K (S.erase k) = orbitalEnergy h J K S k := by
  have hcore : coreEnergy h (S.erase k) + h k = coreEnergy h S := by
    unfold coreEnergy
    rw [Finset.sum_erase_add S (fun i => h i) hk]
  have hV : repulsionEnergy J K S - repulsionEnergy J K (S.erase k) =
      ∑ j ∈ S.erase k, (J k j - K k j) := by
    unfold repulsionEnergy
    rw [← mul_sub, doubleSum_erase_difference J K hJ hK hself hk]
    ring
  unfold determinantEnergy orbitalEnergy
  rw [← Finset.sum_erase (s := S) (f := fun j => J k j - K k j) (a := k) (hself k)]
  linarith

/-- The Fock diagonal separates into the one-electron core integral and the sum of Coulomb minus
exchange interactions with the occupied labels. -/
theorem orbitalEnergy_eq_core_add_coulombSubExchange (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) (k : Fin m) :
    orbitalEnergy h J K S k = h k + (∑ j ∈ S, J k j) - ∑ j ∈ S, K k j := by
  unfold orbitalEnergy
  rw [Finset.sum_sub_distrib]
  ring

/-- Without a self interaction the Fock diagonal may be summed over the occupied labels with the
label `k` itself removed. -/
theorem orbitalEnergy_excluding_self (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    orbitalEnergy h J K S k = h k + ∑ j ∈ S.erase k, (J k j - K k j) := by
  unfold orbitalEnergy
  rw [← Finset.sum_erase_add S (fun j => J k j - K k j) hk, hself k, add_zero]

/-- Summing the occupied Fock diagonals gives the core sum plus the entire ordered
double sum, twice the interaction energy by definition. -/
theorem sum_orbitalEnergy_eq_core_add_two_mul_repulsion (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ k ∈ S, orbitalEnergy h J K S k = coreEnergy h S + 2 * repulsionEnergy J K S := by
  unfold orbitalEnergy coreEnergy repulsionEnergy
  rw [Finset.sum_add_distrib]
  ring

/-- The sum of the occupied Fock diagonals equals the electronic determinant energy
plus one copy of the interaction term, with no positivity hypothesis. -/
theorem sum_orbitalEnergy_eq_determinantEnergy_add_repulsion (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ k ∈ S, orbitalEnergy h J K S k = determinantEnergy h J K S + repulsionEnergy J K S := by
  rw [sum_orbitalEnergy_eq_core_add_two_mul_repulsion]
  unfold determinantEnergy
  ring

/-- The total electronic energy is the sum of the occupied orbital energies with the
electron-electron repulsion removed once, because the orbital energies contain it twice. -/
theorem determinantEnergy_eq_sum_orbitalEnergy_sub_repulsion (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (S : Finset (Fin m)) :
    determinantEnergy h J K S = ∑ k ∈ S, orbitalEnergy h J K S k - repulsionEnergy J K S := by
  rw [sum_orbitalEnergy_eq_determinantEnergy_add_repulsion]
  ring

/-- Koopmans' theorem in the frozen-orbital approximation: the ionization energy of the electron in
an occupied spin orbital is the negative of its original Fock diagonal under symmetric
pair integrals and self-interaction cancellation. -/
theorem ionizationEnergy_eq_neg_orbitalEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    ionizationEnergy h J K S k = -orbitalEnergy h J K S k := by
  have hdiff := determinantEnergy_erase_difference h J K hJ hK hself hk
  unfold ionizationEnergy cationEnergy
  linarith

/-- The Koopmans ionization energy coincides with the registered Koopmans expression for an
occupied orbital. -/
private theorem ionizationEnergy_eq_koopmansIonizationEnergy (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    ionizationEnergy h J K S k = koopmansIonizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  unfold koopmansIonizationEnergy
  ring

/-- Electron attachment in the frozen-orbital approximation: adding an electron to the virtual
label `a` changes the energy by the orbital energy of `a`, so the neutral minus the anion energy
is `-eps a`. -/
theorem attachmentEnergy_eq_neg_orbitalEnergy (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {a : Fin m} (ha : a ∉ S) :
    attachmentEnergy h J K S a = -orbitalEnergy h J K S a := by
  have hrem := determinantEnergy_erase_difference h J K hJ hK hself
    (S := insert a S) (k := a) (Finset.mem_insert_self a S)
  rw [Finset.erase_insert ha] at hrem
  have hshift : orbitalEnergy h J K (insert a S) a = orbitalEnergy h J K S a := by
    unfold orbitalEnergy
    rw [Finset.sum_insert ha, hself a, zero_add]
  rw [hshift] at hrem
  unfold attachmentEnergy anionEnergy
  linarith

/-- Inserting the unoccupied label `k` adds its signed pair contributions once each. -/
theorem repulsionEnergy_insert (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i)
    (hK : ∀ i j, K i j = K j i) (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m))
    {k : Fin m} (hk : k ∉ S) :
    repulsionEnergy J K (insert k S) = repulsionEnergy J K S + ∑ j ∈ S, (J k j - K k j) := by
  have hdiff := doubleSum_erase_difference J K hJ hK hself
    (S := insert k S) (k := k) (Finset.mem_insert_self k S)
  rw [Finset.erase_insert hk] at hdiff
  have hD : (∑ i ∈ insert k S, ∑ j ∈ insert k S, (J i j - K i j)) =
      (∑ i ∈ S, ∑ j ∈ S, (J i j - K i j)) + 2 * ∑ j ∈ S, (J k j - K k j) := by
    linarith
  unfold repulsionEnergy
  rw [hD]
  ring

/-- Weak ordering of occupied Fock diagonals reverses for frozen removal costs. -/
theorem ionizationEnergy_anti (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k k' : Fin m} (hk : k ∈ S)
    (hk' : k' ∈ S) (hε : orbitalEnergy h J K S k ≤ orbitalEnergy h J K S k') :
    ionizationEnergy h J K S k' ≤ ionizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk',
    ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  linarith

/-- The order reversal is strict: a strictly larger orbital energy gives a strictly smaller
frozen-orbital ionization energy. -/
theorem ionizationEnergy_strictAnti (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k k' : Fin m} (hk : k ∈ S)
    (hk' : k' ∈ S) (hε : orbitalEnergy h J K S k < orbitalEnergy h J K S k') :
    ionizationEnergy h J K S k' < ionizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk',
    ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  linarith

/-- Any maximizer of the occupied Fock diagonal minimizes the frozen removal cost. -/
theorem ionizationEnergy_homo_le_occupied (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {homo : Fin m} (hhom : homo ∈ S)
    (hmax : ∀ k ∈ S, orbitalEnergy h J K S k ≤ orbitalEnergy h J K S homo) {k : Fin m}
    (hk : k ∈ S) : ionizationEnergy h J K S homo ≤ ionizationEnergy h J K S k := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hhom,
    ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]
  linarith [hmax k hk]

/-- The frozen cation is admissible and has the specified frozen-orbital energy.
The hypothesis `hmin` bounds `E relaxed` by every admissible trial energy. It does not
require `relaxed ∈ admissible`, which would be needed to identify an admissible minimizer.
Hence the relaxed cation energy is at most the frozen one, and the relaxed-cation ionization
energy, measured against the same neutral energy `E(S)`, is at most the Koopmans value `-eps k`. -/
theorem ionizationEnergy_relaxed_le_koopmans {α : Type*} (h : Fin m → ℝ)
    (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S)
    (admissible : Set α) (E : α → ℝ) (frozen relaxed : α) (hfrozen : frozen ∈ admissible)
    (hfrozen_energy : E frozen = cationEnergy h J K S k)
    (hmin : ∀ ψ ∈ admissible, E relaxed ≤ E ψ) :
    E relaxed - determinantEnergy h J K S ≤ -orbitalEnergy h J K S k := by
  have hle : E relaxed ≤ cationEnergy h J K S k := by
    rw [← hfrozen_energy]
    exact hmin frozen hfrozen
  have hdiff := determinantEnergy_erase_difference h J K hJ hK hself hk
  unfold cationEnergy at hle
  linarith

/-- The empty occupied set carries no electrons and therefore no energy. -/
theorem determinantEnergy_empty (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) :
    determinantEnergy h J K ∅ = 0 := by
  unfold determinantEnergy coreEnergy repulsionEnergy
  simp

/-- A single occupied orbital carries only its core integral: the electron does not repel itself,
so no repulsion term survives. -/
theorem determinantEnergy_singleton (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hself : ∀ i, J i i - K i i = 0) (k : Fin m) :
    determinantEnergy h J K {k} = h k := by
  unfold determinantEnergy coreEnergy repulsionEnergy
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, hself k]
  ring

/-- Two distinct occupied orbitals carry their two core integrals and one Coulomb minus exchange
interaction, the pair contribution being counted once. -/
theorem determinantEnergy_pair (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ)
    (hJ : ∀ i j, J i j = J j i) (hK : ∀ i j, K i j = K j i)
    (hself : ∀ i, J i i - K i i = 0) {i j : Fin m} (hij : i ≠ j) :
    determinantEnergy h J K {i, j} = h i + h j + (J i j - K i j) := by
  unfold determinantEnergy coreEnergy repulsionEnergy
  simp only [Finset.sum_pair hij]
  rw [hself i, hself j, ← hJ i j, ← hK i j]
  ring

/-- Frozen-orbital data with symmetric Coulomb and exchange matrices agreeing on the
diagonal. Their difference cancels self-interaction. The occupied set has a highest-energy
label `homo`. The chosen unoccupied label `virtual` has no energy ordering constraint. -/
structure ModelAssumptions (m : ℕ) where
  /-- One-electron core integrals of the orbital labels. -/
  h : Fin m → ℝ
  /-- Coulomb integrals. -/
  J : Fin m → Fin m → ℝ
  /-- Exchange integrals. -/
  K : Fin m → Fin m → ℝ
  /-- Coulomb integrals are symmetric in the orbital labels. -/
  J_symm : ∀ i j, J i j = J j i
  /-- Exchange integrals are symmetric in the orbital labels. -/
  K_symm : ∀ i j, K i j = K j i
  /-- The Coulomb and exchange matrices agree on the diagonal, so the self-interaction of an
  electron vanishes although `J i i = K i i` need not be zero. -/
  JK_self : ∀ i, J i i = K i i
  /-- Occupied spin-orbital labels. -/
  S : Finset (Fin m)
  /-- The highest occupied orbital label. -/
  homo : Fin m
  /-- The highest occupied label is occupied. -/
  homo_mem : homo ∈ S
  /-- The highest occupied label carries the largest occupied orbital energy. -/
  homo_max : ∀ k ∈ S,
    orbitalEnergy h J K S k ≤ orbitalEnergy h J K S homo
  /-- A chosen unoccupied orbital label. -/
  virtual : Fin m
  /-- The chosen virtual orbital lies outside the occupied set. -/
  virtual_not_mem : virtual ∉ S

/-- The model data reproduce the Koopmans identities: the ionization energy of the highest
occupied orbital and the attachment energy of the chosen unoccupied orbital are the negated
orbital energies, the total energy is the orbital-energy sum minus the repulsion, and the highest
occupied orbital carries the smallest ionization energy. -/
theorem modelAssumptions_bridge (M : ModelAssumptions m) :
    ionizationEnergy M.h M.J M.K M.S M.homo
        = -orbitalEnergy M.h M.J M.K M.S M.homo ∧
      attachmentEnergy M.h M.J M.K M.S M.virtual
        = -orbitalEnergy M.h M.J M.K M.S M.virtual ∧
      determinantEnergy M.h M.J M.K M.S
        = ∑ k ∈ M.S, orbitalEnergy M.h M.J M.K M.S k - repulsionEnergy M.J M.K M.S ∧
      ∀ k ∈ M.S, ionizationEnergy M.h M.J M.K M.S M.homo
        ≤ ionizationEnergy M.h M.J M.K M.S k := by
  have hself : ∀ i, M.J i i - M.K i i = 0 := fun i => by
    rw [M.JK_self i, sub_self]
  exact ⟨ionizationEnergy_eq_neg_orbitalEnergy M.h M.J M.K M.J_symm M.K_symm hself M.S
      M.homo_mem,
    attachmentEnergy_eq_neg_orbitalEnergy M.h M.J M.K M.J_symm M.K_symm hself M.S
      M.virtual_not_mem,
    determinantEnergy_eq_sum_orbitalEnergy_sub_repulsion M.h M.J M.K M.S,
    fun k hk =>
      ionizationEnergy_homo_le_occupied M.h M.J M.K M.J_symm M.K_symm hself M.S M.homo_mem
        M.homo_max hk⟩

/-- Two occupied labels with unequal removal costs and one virtual label. Nonzero
Coulomb and exchange entries cancel on the diagonal and give one unit per pair. -/
theorem interacting_modelAssumptions_witness :
    ∃ M : ModelAssumptions 3, M.S = {0, 1} ∧ M.homo = 1 ∧ M.virtual = 2 ∧
      repulsionEnergy M.J M.K M.S = 1 ∧
      ionizationEnergy M.h M.J M.K M.S 0 = 4 ∧
      ionizationEnergy M.h M.J M.K M.S M.homo = 3 ∧
      attachmentEnergy M.h M.J M.K M.S M.virtual = -1 := by
  let M : ModelAssumptions 3 := {
    h := ![-5, -4, -1]
    J := fun _ _ => 2
    K := fun i j => if i = j then 2 else 1
    J_symm := fun _ _ => rfl
    K_symm := fun i j => by simp [eq_comm]
    JK_self := by simp
    S := {0, 1}
    homo := 1
    homo_mem := by simp
    homo_max := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> norm_num [orbitalEnergy]
    virtual := 2
    virtual_not_mem := by decide }
  obtain ⟨hi, ha, _, _⟩ := modelAssumptions_bridge M
  refine ⟨M, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [M, repulsionEnergy]
  · rw [ionizationEnergy_eq_neg_orbitalEnergy _ _ _ M.J_symm M.K_symm
      (fun i => sub_eq_zero.mpr (M.JK_self i)) _ (by decide : (0 : Fin 3) ∈ M.S)]
    norm_num [M, orbitalEnergy]
  · rw [hi]
    norm_num [M, orbitalEnergy]
  · rw [ha]
    norm_num [M, orbitalEnergy]

open Chemlib.Foundations.Premises

/-- The threshold photon frequency equals the negative occupied orbital energy divided by h. -/
@[chemlib_simp] theorem ionization_threshold_frequency (planck : PlanckConstant)
    (h : Fin m → ℝ) (J K : Fin m → Fin m → ℝ) (hJ : ∀ i j, J i j = J j i)
    (hK : ∀ i j, K i j = K j i) (hself : ∀ i, J i i - K i i = 0)
    (S : Finset (Fin m)) {k : Fin m} (hk : k ∈ S) :
    ionizationEnergy h J K S k / planck.h = -orbitalEnergy h J K S k / planck.h := by
  rw [ionizationEnergy_eq_neg_orbitalEnergy h J K hJ hK hself S hk]

end

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 2) := by
  refine ⟨{
    h := fun _ => 0
    J := fun _ _ => 0
    K := fun _ _ => 0
    J_symm := fun _ _ => rfl
    K_symm := fun _ _ => rfl
    JK_self := fun _ => rfl
    S := {0}
    homo := 0
    homo_mem := by simp
    homo_max := ?_
    virtual := 1
    virtual_not_mem := by decide }⟩
  intro k hk
  exact (Finset.mem_singleton.mp hk) ▸ le_rfl

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Frozen-orbital removal energy for integrals in a common energy unit. -/
def removalEnergy {n : ℕ} (h : Fin n → ℝ) (J K : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (k : Fin n)
    (unit : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((⟨(koopmansIonizationEnergy h J K S k)⟩ : Quantity Dimensionless) * unit)

@[chemlib_simp] theorem removalEnergy_value
    {n : ℕ} (h : Fin n → ℝ) (J K : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (k : Fin n)
    (unit : Quantity Energy) :
    (removalEnergy h J K S k unit).value =
      (koopmansIonizationEnergy h J K S k) * unit.value := by
  unfold removalEnergy
  chemlib_units

@[chemlib_simp] theorem removalEnergy_toUnits
    (u : UnitScale) {n : ℕ} (h : Fin n → ℝ) (J K : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (k : Fin n)
    (unit : Quantity Energy) :
    toUnits u (removalEnergy h J K S k unit) =
      (koopmansIonizationEnergy h J K S k) * toUnits u unit := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [removalEnergy_value, Quantity.smul_value]

open Chemlib.QuantumChemistry.Operators

/-- Difference of the certified lower bounds in a common energy unit. It need not bound
the ionization gap in either direction. That gap uses the two variational infima. -/
def energyLowerBoundDifference {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (cation neutral : Q)
    (unit : Quantity Energy) : Quantity Energy :=
  (QuantumHamiltonianSystem.energyLowerBound cation -
    QuantumHamiltonianSystem.energyLowerBound neutral) • unit

end

end Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization

namespace Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- A pair of minimizing eigenstates identifies the removal threshold with the ground gap. -/
theorem attained_removal_frequency
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) (x : (op q).domain) (y : (op ion).domain)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (ex : (op q).op x = (energyLowerBound q : ℂ) • x.val)
    (ey : (op ion).op y = (energyLowerBound ion : ℂ) • y.val) :
    (thresholdFrequency q ion p).value = (energyLowerBound ion - energyLowerBound q) / p.h :=
  threshold_of_attainment q ion p x y hx hy
    (rayleigh_of_eigen q x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) ex)
    (rayleigh_of_eigen ion y (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) ey)

end Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization
