/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.NormNum
/-! # Finite and continuum representability interfaces
## Physical Scope
This module records Pauli occupations and explicit continuum orbital families.
-/
@[expose] public section
noncomputable section
namespace Chemlib.QuantumChemistry.Continuum
open Finset Set
open MeasureTheory
open scoped Interval ComplexConjugate
/-- Pauli admissibility for a finite occupation vector. -/
def IsPauliOccupancy (M N : ℕ) (n : Fin M → ℝ) : Prop :=
  (∀ k, 0 ≤ n k) ∧ (∀ k, n k ≤ 1) ∧ ∑ k, n k = N
/-- An `N`-element Slater subset of a finite orbital pool. -/
def SlaterSubset (M N : ℕ) := {S : Finset (Fin M) // S.card = N}
instance {M N : ℕ} : Finite (SlaterSubset M N) :=
  Finite.of_injective (fun S : SlaterSubset M N => S.1) Subtype.val_injective
instance {M N : ℕ} : Fintype (SlaterSubset M N) := Fintype.ofFinite _
/-- The occupation vector of a Slater subset. -/
def slaterOccupancy {M N : ℕ} (S : SlaterSubset M N) (k : Fin M) : ℝ :=
  if k ∈ S.1 then 1 else 0
/-- A finite ensemble realizes an occupation vector. -/
def RepresentsOccupancy (M N : ℕ) (n : Fin M → ℝ)
    (w : SlaterSubset M N → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ (∑ S, w S = 1) ∧
    ∀ k, ∑ S, w S * slaterOccupancy S k = n k
private def fractionalCount {M : ℕ} (n : Fin M → ℝ) : ℕ :=
  (Finset.univ.filter (fun k => 0 < n k ∧ n k < 1)).card
private lemma exists_fractional_pair {M N : ℕ} {n : Fin M → ℝ}
    (hn : IsPauliOccupancy M N n) (hq : 0 < fractionalCount n) :
    ∃ i j : Fin M, i ≠ j ∧ 0 < n i ∧ n i < 1 ∧ 0 < n j ∧ n j < 1 := by
  classical
  let F : Finset (Fin M) := Finset.univ.filter (fun k => 0 < n k ∧ n k < 1)
  have hFpos : 0 < F.card := by simpa [F, fractionalCount] using hq
  obtain ⟨i, hiF⟩ := (Finset.card_pos.mp hFpos)
  by_contra hpair
  have hsub : F ⊆ {i} := by
    intro k hk
    by_cases hki : k = i
    · simp [hki]
    · exfalso
      apply hpair
      exact ⟨k, i, hki, (Finset.mem_filter.1 hk).2.1,
        (Finset.mem_filter.1 hk).2.2, (Finset.mem_filter.1 hiF).2.1,
        (Finset.mem_filter.1 hiF).2.2⟩
  have hcardle : F.card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  have hcardF : F.card = 1 := by
    apply Nat.le_antisymm hcardle
    simpa using hFpos
  let G : Finset (Fin M) := (Finset.univ.erase i).filter (fun k => n k = 1)
  have hGsum : (Finset.univ.erase i).sum n = (G.card : ℝ) := by
    have hsubG : G ⊆ Finset.univ.erase i := by simp [G]
    have hbits_erase : ∀ k ∈ Finset.univ.erase i, n k = 0 ∨ n k = 1 := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hnotfrac : ¬ (0 < n k ∧ n k < 1) := by
        intro hfrac
        have hkF : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrac⟩
        have : k = i := by simpa using hsub hkF
        exact hki this
      by_cases hzero : n k = 0
      · exact Or.inl hzero
      · right
        have hnotone : ¬ n k < 1 := by
          intro hlt
          have hpos : 0 < n k := lt_of_le_of_ne (hn.1 k) (Ne.symm hzero)
          exact hnotfrac ⟨hpos, hlt⟩
        exact le_antisymm (hn.2.1 k) (le_of_not_gt hnotone)
    have houtG : ∀ k ∈ Finset.univ.erase i, k ∉ G → n k = 0 := by
      intro k hk hkg
      rcases hbits_erase k hk with h0 | h1
      · exact h0
      · exact False.elim (hkg (Finset.mem_filter.mpr ⟨hk, h1⟩))
    have heq := Finset.sum_subset hsubG houtG
    calc
      (Finset.univ.erase i).sum n = G.sum n := heq.symm
      _ = G.sum (fun _ => (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (Finset.mem_filter.1 hk).2
      _ = (G.card : ℝ) := by simp
  have hsumEq : (G.card : ℝ) + n i = (N : ℝ) := by
    have hsumErase := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) n
      (Finset.mem_univ i)
    rw [hGsum] at hsumErase
    rw [← hn.2.2]
    exact hsumErase
  have hiFbounds := (Finset.mem_filter.1 hiF).2
  have hGN : G.card < N := by
    have : (G.card : ℝ) < (N : ℝ) := by linarith [hsumEq, hiFbounds.1]
    exact_mod_cast this
  have hcontr : (G.card : ℝ) + 1 ≤ (N : ℝ) := by
    have hn' : G.card + 1 ≤ N := Nat.succ_le_iff.mpr hGN
    exact_mod_cast hn'
  linarith [hsumEq, hiFbounds.2, hcontr]
private lemma fractionalCount_update_lt {M : ℕ} {n n' : Fin M → ℝ}
    {i j : Fin M}
    (hEq : ∀ k, k ≠ i → k ≠ j → n' k = n k)
    (hboundary : n' i = 0 ∨ n' i = 1 ∨ n' j = 0 ∨ n' j = 1)
    (hi : 0 < n i ∧ n i < 1) (hj : 0 < n j ∧ n j < 1) :
    fractionalCount n' < fractionalCount n := by
  classical
  let F : Finset (Fin M) := Finset.univ.filter (fun k => 0 < n k ∧ n k < 1)
  let F' : Finset (Fin M) := Finset.univ.filter (fun k => 0 < n' k ∧ n' k < 1)
  have hsub : F' ⊆ F := by
    intro k hk
    by_cases hki : k = i
    · subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    by_cases hkj : k = j
    · subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have heq := hEq k hki hkj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [heq] using (Finset.mem_filter.mp hk).2⟩
  have hne : F' ≠ F := by
    intro hfeq
    rcases hboundary with h0 | hrest
    · have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hiF' : i ∈ F' := hfeq ▸ hiF
      exact (Finset.mem_filter.mp hiF').2.1.ne' h0
    · rcases hrest with h1 | hrest
      · have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hiF' : i ∈ F' := hfeq ▸ hiF
        exact (Finset.mem_filter.mp hiF').2.2.ne h1
      · rcases hrest with h0 | h1
        · have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have hjF' : j ∈ F' := hfeq ▸ hjF
          exact (Finset.mem_filter.mp hjF').2.1.ne' h0
        · have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have hjF' : j ∈ F' := hfeq ▸ hjF
          exact (Finset.mem_filter.mp hjF').2.2.ne h1
  have hs : F' ⊂ F := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨hsub, hne⟩
  have hcard : F'.card < F.card := Finset.card_lt_card hs
  simpa [fractionalCount, F, F'] using hcard
private lemma represents_mix {M N : ℕ} {n₁ n₂ : Fin M → ℝ}
    {w₁ w₂ : SlaterSubset M N → ℝ} (h₁ : RepresentsOccupancy M N n₁ w₁)
    (h₂ : RepresentsOccupancy M N n₂ w₂) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    RepresentsOccupancy M N (fun k => r * n₁ k + (1-r) * n₂ k)
      (fun S => r * w₁ S + (1-r) * w₂ S) := by
  rcases h₁ with ⟨hw₁, hs₁, he₁⟩
  rcases h₂ with ⟨hw₂, hs₂, he₂⟩
  refine ⟨?_, ?_, ?_⟩
  · intro S
    exact add_nonneg (mul_nonneg hr0 (hw₁ S))
      (mul_nonneg (sub_nonneg.mpr hr1) (hw₂ S))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]
    ring
  · intro k
    calc
      ∑ S, (r * w₁ S + (1-r) * w₂ S) * slaterOccupancy S k =
          r * (∑ S, w₁ S * slaterOccupancy S k) +
            (1-r) * (∑ S, w₂ S * slaterOccupancy S k) := by
              simp_rw [add_mul]
              rw [Finset.sum_add_distrib]
              congr 1
              · calc
                  ∑ S, r * w₁ S * slaterOccupancy S k =
                      ∑ S, r * (w₁ S * slaterOccupancy S k) := by
                        apply Finset.sum_congr rfl
                        intro S hS
                        ring
                  _ = r * (∑ S, w₁ S * slaterOccupancy S k) := by
                        rw [Finset.mul_sum]
              · calc
                  ∑ S, (1-r) * w₂ S * slaterOccupancy S k =
                      ∑ S, (1-r) * (w₂ S * slaterOccupancy S k) := by
                        apply Finset.sum_congr rfl
                        intro S hS
                        ring
                  _ = (1-r) * (∑ S, w₂ S * slaterOccupancy S k) := by
                        rw [Finset.mul_sum]
      _ = r * n₁ k + (1-r) * n₂ k := by rw [he₁ k, he₂ k]
private lemma represents_binary {M N : ℕ} {n : Fin M → ℝ}
    (hbits : ∀ k, n k = 0 ∨ n k = 1) (hsum : ∑ k, n k = N) :
    ∃ w : SlaterSubset M N → ℝ, RepresentsOccupancy M N n w := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter (fun k => n k = 1)
  have hsumS : ∑ k : Fin M, n k = (S.card : ℝ) := by
    have hsub : S ⊆ Finset.univ := by simp [S]
    have hout : ∀ k ∈ Finset.univ, k ∉ S → n k = 0 := by
      intro k hk hks
      rcases hbits k with h0 | h1
      · exact h0
      · exact False.elim (hks (Finset.mem_filter.mpr ⟨hk, h1⟩))
    have heq := Finset.sum_subset hsub hout
    calc
      (∑ k : Fin M, n k) = (∑ k : Fin M, n k) := by simp
      _ = S.sum n := heq.symm
      _ = S.sum (fun _ => (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (Finset.mem_filter.1 hk).2
      _ = (S.card : ℝ) := by simp
  have hcard : S.card = N := by
    exact_mod_cast hsumS.symm.trans hsum
  let s : SlaterSubset M N := ⟨S, hcard⟩
  refine ⟨fun T => if T = s then 1 else 0, ?_⟩
  refine ⟨?_, by simp, ?_⟩
  · intro T
    by_cases h : T = s <;> simp [h]
  · intro k
    simp_rw [ite_mul]
    simp only [one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset M N)) s]
    simp only [Finset.mem_univ, if_true]
    by_cases hk : k ∈ S
    · simp [s, slaterOccupancy, hk, (Finset.mem_filter.1 hk).2]
    · have hzero : n k = 0 := by
        rcases hbits k with h0 | h1
        · exact h0
        · exact False.elim (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      simp [s, slaterOccupancy, hk, hzero]
theorem coleman_ensemble_representable {M N : ℕ} (hNM : N ≤ M) {n : Fin M → ℝ}
    (hn : IsPauliOccupancy M N n) :
    ∃ w : SlaterSubset M N → ℝ, RepresentsOccupancy M N n w := by
  classical
  have main : ∀ q : ℕ, ∀ m : Fin M → ℝ, IsPauliOccupancy M N m →
      fractionalCount m = q →
        ∃ w : SlaterSubset M N → ℝ, RepresentsOccupancy M N m w := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro m hm hmq
      by_cases hq0 : q = 0
      · have hbits : ∀ k, m k = 0 ∨ m k = 1 := by
          intro k
          by_cases hfrac : 0 < m k ∧ m k < 1
          · have hk : k ∈ Finset.univ.filter (fun l => 0 < m l ∧ m l < 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrac⟩
            have hcardpos : 0 < fractionalCount m := by
              rw [fractionalCount]
              exact Finset.card_pos.mpr ⟨k, hk⟩
            exact False.elim (by omega)
          · by_cases hz : m k = 0
            · exact Or.inl hz
            · right
              have hnotlt : ¬ m k < 1 := by
                intro hlt
                have hpos : 0 < m k := lt_of_le_of_ne (hm.1 k) (Ne.symm hz)
                exact hfrac ⟨hpos, hlt⟩
              exact le_antisymm (hm.2.1 k) (le_of_not_gt hnotlt)
        by_cases hNle : N ≤ M
        · exact represents_binary hbits hm.2.2
        · exact False.elim (hNle hNM)
      · have hqpos : 0 < fractionalCount m := by
          rw [hmq]
          exact Nat.pos_of_ne_zero hq0
        obtain ⟨i, j, hij, hi0, hi1, hj0, hj1⟩ :=
          exists_fractional_pair hm hqpos
        let δ : ℝ := min (1 - m i) (m j)
        let ε : ℝ := min (m i) (1 - m j)
        have hδ0 : 0 < δ := by
          dsimp [δ]
          exact lt_min (sub_pos.mpr hi1) hj0
        have hε0 : 0 < ε := by
          dsimp [ε]
          exact lt_min hi0 (sub_pos.mpr hj1)
        have hδi : δ ≤ 1 - m i := min_le_left _ _
        have hδj : δ ≤ m j := min_le_right _ _
        have hεi : ε ≤ m i := min_le_left _ _
        have hεj : ε ≤ 1 - m j := min_le_right _ _
        let mp : Fin M → ℝ := fun k =>
          if k = i then m k + δ else if k = j then m k - δ else m k
        let mm : Fin M → ℝ := fun k =>
          if k = i then m k - ε else if k = j then m k + ε else m k
        have hmp : IsPauliOccupancy M N mp := by
          refine ⟨?_, ?_, ?_⟩
          · intro k
            by_cases hki : k = i
            · subst k
              simp [mp, hij, hij.symm]
              linarith [hm.1 i]
            · by_cases hkj : k = j
              · subst k
                simp [mp, hki]
                linarith [hm.1 j, hδj]
              · simp [mp, hki, hkj]
                exact hm.1 k
          · intro k
            by_cases hki : k = i
            · subst k
              simp [mp, hij, hij.symm]
              linarith [hm.2.1 i, hδi]
            · by_cases hkj : k = j
              · subst k
                simp [mp, hki]
                linarith [hm.2.1 j]
              · simp [mp, hki, hkj]
                exact hm.2.1 k
          · have hpoint : ∀ k, mp k = m k + (if k = i then δ else 0) -
                (if k = j then δ else 0) := by
              intro k
              by_cases hki : k = i
              · subst k
                simp [mp, hij, hij.symm]
              · by_cases hkj : k = j
                · subst k
                  simp [mp, hij, hij.symm]
                · simp [mp, hki, hkj]
            calc
            (∑ k, mp k) = ∑ k, (m k + (if k = i then δ else 0) -
                (if k = j then δ else 0)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  exact hpoint k
            _ = (∑ k, m k) + δ - δ := by
                  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                  rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin M)) i,
                    Finset.sum_ite_eq' (Finset.univ : Finset (Fin M)) j]
                  simp only [Finset.mem_univ, if_true]
            _ = (N : ℝ) := by rw [hm.2.2]; ring
        have hmm : IsPauliOccupancy M N mm := by
          refine ⟨?_, ?_, ?_⟩
          · intro k
            by_cases hki : k = i
            · subst k
              simp [mm, hij, hij.symm]
              linarith [hm.1 i, hεi]
            · by_cases hkj : k = j
              · subst k
                simp [mm, hki]
                linarith [hm.1 j]
              · simp [mm, hki, hkj]
                exact hm.1 k
          · intro k
            by_cases hki : k = i
            · subst k
              simp [mm, hij, hij.symm]
              linarith [hm.2.1 i]
            · by_cases hkj : k = j
              · subst k
                simp [mm, hki]
                linarith [hm.2.1 j, hεj]
              · simp [mm, hki, hkj]
                exact hm.2.1 k
          · have hpoint : ∀ k, mm k = m k - (if k = i then ε else 0) +
                (if k = j then ε else 0) := by
              intro k
              by_cases hki : k = i
              · subst k
                simp [mm, hij, hij.symm]
              · by_cases hkj : k = j
                · subst k
                  simp [mm, hij, hij.symm]
                · simp [mm, hki, hkj]
            calc
            (∑ k, mm k) = ∑ k, (m k - (if k = i then ε else 0) +
                (if k = j then ε else 0)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  exact hpoint k
            _ = (∑ k, m k) - ε + ε := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin M)) i,
                    Finset.sum_ite_eq' (Finset.univ : Finset (Fin M)) j]
                  simp only [Finset.mem_univ, if_true]
            _ = (N : ℝ) := by rw [hm.2.2]; ring
        have hmp_lt : fractionalCount mp < fractionalCount m := by
          apply fractionalCount_update_lt (i := i) (j := j)
          · intro k hki hkj
            simp [mp, hki, hkj]
          · by_cases h : 1 - m i ≤ m j
            · right
              left
              have hd : δ = 1 - m i := by
                dsimp [δ]
                exact min_eq_left h
              have hiend : mp i = 1 := by
                dsimp [mp]
                simp [hij]
                rw [hd]
                linarith
              exact hiend
            · right
              right
              left
              have hd : δ = m j := by
                dsimp [δ]
                exact min_eq_right (le_of_not_ge h)
              have hjend : mp j = 0 := by
                dsimp [mp]
                simp [hij, hij.symm]
                rw [hd]
                linarith
              exact hjend
          · exact ⟨hi0, hi1⟩
          · exact ⟨hj0, hj1⟩
        have hmm_lt : fractionalCount mm < fractionalCount m := by
          apply fractionalCount_update_lt (i := i) (j := j)
          · intro k hki hkj
            simp [mm, hki, hkj]
          · by_cases h : m i ≤ 1 - m j
            · left
              have he : ε = m i := by
                dsimp [ε]
                exact min_eq_left h
              have hiend : mm i = 0 := by
                dsimp [mm]
                simp [hij]
                rw [he]
                linarith
              exact hiend
            · right
              right
              right
              have he : ε = 1 - m j := by
                dsimp [ε]
                exact min_eq_right (le_of_not_ge h)
              have hjend : mm j = 1 := by
                dsimp [mm]
                simp [hij, hij.symm]
                rw [he]
                linarith
              exact hjend
          · exact ⟨hi0, hi1⟩
          · exact ⟨hj0, hj1⟩
        have hmp_lt_q : fractionalCount mp < q := by simpa [hmq] using hmp_lt
        have hmm_lt_q : fractionalCount mm < q := by simpa [hmq] using hmm_lt
        obtain ⟨wp, hwp⟩ := ih _ hmp_lt_q mp hmp rfl
        obtain ⟨wm, hwm⟩ := ih _ hmm_lt_q mm hmm rfl
        let r : ℝ := if h : N ≤ M then ε / (δ + ε) else 0
        have hr : r = ε / (δ + ε) := by simp [r, hNM]
        have hden : 0 < δ + ε := add_pos hδ0 hε0
        have hr0 : 0 ≤ r := by
          rw [hr]
          positivity
        have hr1 : r ≤ 1 := by
          rw [hr, div_le_iff₀ hden]
          linarith
        have hrel : r * δ = (1 - r) * ε := by
          rw [hr]
          field_simp
          ring
        have hcomb : ∀ k, m k = r * mp k + (1-r) * mm k := by
          intro k
          by_cases hki : k = i
          · subst k
            simp [mp, mm, hij, hij.symm]
            calc
              m i = m i + (r * δ - (1-r) * ε) := by rw [hrel]; ring
              _ = r * (m i + δ) + (1-r) * (m i - ε) := by ring
          · by_cases hkj : k = j
            · subst k
              simp [mp, mm, hij, hij.symm]
              calc
                m j = m j + ((1-r) * ε - r * δ) := by rw [hrel]; ring
                _ = r * (m j - δ) + (1-r) * (m j + ε) := by ring
            · simp [mp, mm, hki, hkj]
              ring
        have hrep := represents_mix hwp hwm hr0 hr1
        refine ⟨fun S => r * wp S + (1-r) * wm S, ?_⟩
        convert hrep using 1
        · funext k
          exact hcomb k
  exact main (fractionalCount n) n hn rfl
theorem coleman_N2_M3_witness :
    ∃ w : SlaterSubset 3 2 → ℝ,
      RepresentsOccupancy 3 2 (![3 / 4, 3 / 4, 1 / 2]) w := by
  classical
  let s01 : SlaterSubset 3 2 := ⟨{0, 1}, by decide⟩
  let s02 : SlaterSubset 3 2 := ⟨{0, 2}, by decide⟩
  let s12 : SlaterSubset 3 2 := ⟨{1, 2}, by decide⟩
  let w : SlaterSubset 3 2 → ℝ := fun S =>
    (if S = s01 then 1 / 2 else 0) +
      (if S = s02 then 1 / 4 else 0) +
      (if S = s12 then 1 / 4 else 0)
  have h01 : s01 ≠ s02 := by
    intro h
    have hv := congrArg Subtype.val h
    have hm := congrArg (fun t : Finset (Fin 3) => (1 : Fin 3) ∈ t) hv
    simpa [s01, s02] using hm
  have h02 : s01 ≠ s12 := by
    intro h
    have hv := congrArg Subtype.val h
    have hm := congrArg (fun t : Finset (Fin 3) => (0 : Fin 3) ∈ t) hv
    simpa [s01, s12] using hm
  have h12 : s02 ≠ s12 := by
    intro h
    have hv := congrArg Subtype.val h
    have hm := congrArg (fun t : Finset (Fin 3) => (0 : Fin 3) ∈ t) hv
    simpa [s02, s12] using hm
  refine ⟨w, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro S
    simp only [w]
    positivity
  · simp only [w, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset 3 2)) s01,
      Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset 3 2)) s02,
      Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset 3 2)) s12]
    simp
    norm_num
  · intro k
    simp only [w]
    simp_rw [add_mul, ite_mul]
    simp only [one_mul, zero_mul, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset 3 2)) s01,
      Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset 3 2)) s02,
      Finset.sum_ite_eq' (Finset.univ : Finset (SlaterSubset 3 2)) s12]
    simp only [Finset.mem_univ, if_true]
    fin_cases k <;> simp [s01, s02, s12, slaterOccupancy, Finset.mem_univ] <;> norm_num
/-- Harriman orbitals with the density amplitude and phase specified explicitly. -/
def harrimanOrbital (N : ℕ) (ρ θ : ℝ → ℝ) (k : Fin N) (x : ℝ) : ℂ :=
  ((Real.sqrt (ρ x / N) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((k.val : ℝ) * θ x))
theorem harriman_density_reproduction {N : ℕ} (hN : 0 < N) {ρ θ : ℝ → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (x : ℝ) :
    ∑ k : Fin N, ‖harrimanOrbital N ρ θ k x‖ ^ 2 = ρ x := by
  classical
  calc
    ∑ k : Fin N, ‖harrimanOrbital N ρ θ k x‖ ^ 2 =
        ∑ _k : Fin N, ρ x / (N : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [harrimanOrbital, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, sub_zero, zero_add, Real.exp_zero,
        mul_zero, add_zero, Complex.exp_re, Complex.exp_im]
      ring_nf
      have hsqrt : Real.sqrt (ρ x * (N : ℝ)⁻¹) ^ 2 = ρ x * (N : ℝ)⁻¹ :=
        Real.sq_sqrt (mul_nonneg (hρ x) (by positivity))
      rw [hsqrt]
      have htrig := Real.cos_sq_add_sin_sq (((k.val : ℕ) : ℝ) * θ x)
      calc
        _ = ρ x * (N : ℝ)⁻¹ * (Real.cos (((k.val : ℕ) : ℝ) * θ x) ^ 2 +
            Real.sin (((k.val : ℕ) : ℝ) * θ x) ^ 2) := by ring
        _ = ρ x * (N : ℝ)⁻¹ := by rw [htrig, mul_one]
    _ = ρ x := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
private lemma orb_inner {N : ℕ} (hN : 0 < N) {ρ θ : ℝ → ℝ} {x : ℝ}
    (hρ : 0 ≤ ρ x) (j k : Fin N) :
    starRingEnd ℂ (harrimanOrbital N ρ θ j x) * harrimanOrbital N ρ θ k x =
      ((ρ x / N : ℝ) : ℂ) * Complex.exp
        (Complex.I * (((k.val : ℝ) - (j.val : ℝ)) * θ x)) := by
  simp only [harrimanOrbital, map_mul]
  rw [← Complex.exp_conj]
  simp [Complex.star_def]
  calc
    ((↑(Real.sqrt (ρ x)) / ↑(Real.sqrt (N : ℝ)) : ℂ) * Complex.exp
        (-(Complex.I * (↑↑j * ↑(θ x)))) *
        ((↑(Real.sqrt (ρ x)) / ↑(Real.sqrt (N : ℝ))) *
          Complex.exp (Complex.I * (↑↑k * ↑(θ x))))) =
        ((↑(Real.sqrt (ρ x)) / ↑(Real.sqrt (N : ℝ))) ^ 2 : ℂ) *
          (Complex.exp (-(Complex.I * (↑↑j * ↑(θ x)))) *
            Complex.exp (Complex.I * (↑↑k * ↑(θ x)))) := by ring
    _ = (↑(ρ x) / ↑N : ℂ) * Complex.exp
        (Complex.I * (((k.val : ℝ) - (j.val : ℝ)) * θ x)) := by
      rw [← Complex.exp_add]
      congr 1
      · field_simp
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
        norm_num [Real.sq_sqrt hρ, Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ))]
        ring
      · congr 1
        push_cast
        ring
theorem harriman_orthonormal_Icc {N : ℕ} (hN : 0 < N) {a b : ℝ} {ρ θ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.uIcc a b))
    (hρ_nonneg : ∀ x ∈ Set.uIcc a b, 0 ≤ ρ x)
    (hθ_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt θ ((2 * Real.pi / N) * ρ x) x)
    (hθ_a : θ a = 0) (hθ_b : θ b = 2 * Real.pi) (j k : Fin N) :
    ∫ x in a..b, starRingEnd ℂ (harrimanOrbital N ρ θ j x) *
      harrimanOrbital N ρ θ k x = if j = k then 1 else 0 := by
  classical
  have hρC : ContinuousOn (fun x => ((ρ x / N : ℝ) : ℂ)) (Set.uIcc a b) :=
    (hρ_cont.div_const (N : ℝ)).ofReal
  by_cases hjk : j = k
  · subst k
    have hpoint : Set.EqOn
        (fun x => starRingEnd ℂ (harrimanOrbital N ρ θ j x) * harrimanOrbital N ρ θ j x)
        (fun x => ((ρ x / N : ℝ) : ℂ)) (Set.uIcc a b) := by
      intro x hx
      simpa [sub_self] using (orb_inner (θ := θ) hN (hρ_nonneg x hx) j j)
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ => ((θ y / (2 * Real.pi) : ℝ) : ℂ))
          ((ρ x / N : ℝ) : ℂ) x := by
      intro x hx
      have h := (hθ_deriv x hx).div_const (2 * Real.pi)
      have hc := h.ofReal_comp
      convert hc using 1 <;> field_simp
    have hint : IntervalIntegrable (fun x : ℝ => ((ρ x / N : ℝ) : ℂ)) volume a b :=
      hρC.intervalIntegrable
    rw [intervalIntegral.integral_congr hpoint]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [hθ_a, hθ_b]
  · let m : ℤ := (k.val : ℤ) - (j.val : ℤ)
    have hm : m ≠ 0 := by
      intro hm
      apply hjk
      apply Fin.ext
      have : (k.val : ℤ) = (j.val : ℤ) := sub_eq_zero.mp hm
      exact_mod_cast this.symm
    have hpoint : Set.EqOn
        (fun x => starRingEnd ℂ (harrimanOrbital N ρ θ j x) * harrimanOrbital N ρ θ k x)
        (fun x => ((ρ x / N : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ x : ℂ))) (Set.uIcc a b) := by
      intro x hx
      change starRingEnd ℂ (harrimanOrbital N ρ θ j x) * harrimanOrbital N ρ θ k x =
        ((ρ x / N : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ x : ℂ))
      rw [orb_inner (θ := θ) hN (hρ_nonneg x hx)]
      have harg_eq : Complex.I * (((k.val : ℝ) - (j.val : ℝ)) * θ x : ℂ) =
          Complex.I * (m : ℂ) * (θ x : ℂ) := by
        change Complex.I * (((k.val : ℂ) - (j.val : ℂ)) * (θ x : ℂ)) =
          Complex.I * (m : ℂ) * (θ x : ℂ)
        dsimp [m]
        rw [Int.cast_sub]
        norm_num
        ring
      rw [harg_eq]
    let F : ℝ → ℂ := fun x =>
      ((2 * Real.pi * Complex.I * (m : ℂ))⁻¹) *
        Complex.exp (Complex.I * (m : ℂ) * (θ x : ℂ))
    have hFderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F
        (((ρ x / N : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ x : ℂ))) x := by
      intro x hx
      have hθ := (hθ_deriv x hx).ofReal_comp
      have harg := HasDerivAt.const_mul (Complex.I * (m : ℂ)) hθ
      have hexp := (Complex.hasDerivAt_exp _).comp x harg
      have hmul := HasDerivAt.const_mul
        ((2 * Real.pi * Complex.I * (m : ℂ))⁻¹) hexp
      dsimp [F]
      convert hmul using 1
      · funext y
        simp [Function.comp_apply]
      · simp [Function.comp_apply]
        field_simp [hm, Real.pi_ne_zero]
        simp [Complex.I_mul_I]
    have hθ_cont : ContinuousOn θ (Set.uIcc a b) := by
      intro x hx
      exact (hθ_deriv x hx).continuousAt.continuousWithinAt
    have harg_cont : ContinuousOn
        (fun x => Complex.I * (m : ℂ) * (θ x : ℂ)) (Set.uIcc a b) := by
      have hc : ContinuousOn (fun _ : ℝ => Complex.I * (m : ℂ)) (Set.uIcc a b) :=
        continuousOn_const
      exact hc.mul hθ_cont.ofReal
    have hexp_cont : ContinuousOn
        (fun x => Complex.exp (Complex.I * (m : ℂ) * (θ x : ℂ)))
        (Set.uIcc a b) := by
      have hc := Complex.continuous_exp.continuousOn.comp harg_cont
        (fun _ _ => Set.mem_univ _)
      change ContinuousOn (Complex.exp ∘ (fun x =>
        Complex.I * (m : ℂ) * (θ x : ℂ))) (Set.uIcc a b)
      exact hc
    have hint : IntervalIntegrable
        (fun x : ℝ => ((ρ x / N : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (θ x : ℂ))) volume a b :=
      (hρC.mul hexp_cont).intervalIntegrable
    rw [intervalIntegral.integral_congr hpoint]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hint]
    dsimp [F]
    rw [hθ_a, hθ_b]
    have hb : Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * (2 * Real.pi : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hjk, hb]
theorem harriman_two_continuum_witness :
    (∑ k : Fin 2, ‖harrimanOrbital 2 (fun _ => 2)
      (fun x => 2 * Real.pi * x) k 0‖ ^ 2 = 2) ∧
      ∀ j k : Fin 2, ∫ x in (0 : ℝ)..1,
        starRingEnd ℂ (harrimanOrbital 2 (fun _ => 2)
          (fun x => 2 * Real.pi * x) j x) *
          harrimanOrbital 2 (fun _ => 2) (fun x => 2 * Real.pi * x) k x =
          if j = k then 1 else 0 := by
  refine ⟨?_, ?_⟩
  · exact harriman_density_reproduction (by norm_num) (by intro; norm_num) 0
  · intro j k
    apply harriman_orthonormal_Icc (hN := by norm_num)
      (hρ_cont := by fun_prop)
      (hρ_nonneg := by intro x hx; norm_num)
      (hθ_deriv := by
        intro x hx
        simpa [id, mul_assoc, mul_comm, mul_left_comm] using
          (hasDerivAt_id x).const_mul (2 * Real.pi))
      (hθ_a := by norm_num) (hθ_b := by norm_num) j k
end Chemlib.QuantumChemistry.Continuum
