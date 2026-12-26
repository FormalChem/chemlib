/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.TransferMatrix
public import Chemlib.StatisticalMechanics.LatticeThermodynamicLimit

/-!
# Thermodynamic limit by cubical tiling

## Physical scope

The interaction reads a finite window of the integer lattice, with missing
sites marked by `none`. It may include many-body terms. Off-lattice continuous
two-dimensional Lennard-Jones crystallization limits lie outside this model.

The q^d full tiles leave a shell of width less than m. Only the two strips of
width R per coordinate in each tile can change local weights. The shell carries
both a weight error and an entropy term.
-/

@[expose] public section

noncomputable section

namespace Chemlib.StatisticalMechanics.MultiDimLatticeLimit

open Filter Real Finset
open scoped Topology
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Lattice sites with all coordinates between zero and L-1. -/
abbrev Cube (d L : ℕ) := Fin d → Fin L

/-- The finite window of displacements around a lattice site. -/
abbrev Offset (d R : ℕ) := {z : Fin d → ℤ // ∀ i, |z i| ≤ R}

/-- Translation-invariant finite-range interaction and single-site occupations. -/
structure Model (d : ℕ) (Spin : Type*) where
  /-- At least one spatial dimension. -/
  dim_pos : 0 < d
  /-- Occupation observable. -/
  occ : Spin → ℝ
  /-- Increasing chemical potential favors higher occupancy. -/
  nonneg : ∀ s, 0 ≤ occ s
  /-- Range in the maximum norm. -/
  R : ℕ
  /-- Anchored site energy with open boundaries. -/
  Φ : (Offset d R → Option Spin) → ℝ
  /-- Uniform energy bound. -/
  B : ℝ
  /-- Absolute stability, including windows truncated by the boundary. -/
  bounded : ∀ w, |Φ w| ≤ B

variable {d m q L R : ℕ} {Spin : Type*}

/-- Read a translated spin on the integer lattice, detecting missing sites. -/
def readSpin (s : Cube d L → Spin) (x : Cube d L) (z : Offset d R) : Option Spin :=
  if h : ∀ i, 0 ≤ (x i).val + z.val i ∧ (x i).val + z.val i < L then
    some (s fun i => ⟨((x i).val + z.val i).toNat, by have := h i; omega⟩)
  else none

/-- Coordinate embedding of the q^d disjoint tiles of side m. -/
def tile (h : q * m ≤ L) (p : Cube d q × Cube d m) : Cube d L :=
  fun i => ⟨m * (p.1 i).val + (p.2 i).val, by
    have ht := Nat.mul_le_mul_left m (p.1 i).isLt
    rw [Nat.mul_succ, Nat.mul_comm m q] at ht
    omega⟩

private theorem tile_inj (h : q * m ≤ L) : Function.Injective (tile (d := d) h) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ e
  have he (i : Fin d) : m * (a i).val + (x i).val = m * (b i).val + (y i).val :=
    congrArg Fin.val (congrFun e i)
  ext i
  · have hm : 0 < m := (x i).pos
    have eq := congrArg (· / m) (he i)
    simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt (x i).isLt,
      Nat.div_eq_of_lt (y i).isLt] using eq
  have eq := congrArg (· % m) (he i)
  simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (x i).isLt, Nat.mod_eq_of_lt (y i).isLt] using eq

private def core (R : ℕ) (x : Cube d (m - 2 * R)) : Cube d m :=
  fun i => ⟨(x i).val + R, by have := (x i).isLt; omega⟩

private theorem core_inj (d m R : ℕ) :
    Function.Injective (core (d := d) (m := m) R) := by
  intro x y h
  ext i
  exact Nat.add_right_cancel (congrArg Fin.val (congrFun h i))

private theorem read_tile (h : q * m ≤ L) (s : Cube d L → Spin) (a : Cube d q)
    (x : Cube d (m - 2 * R)) (z : Offset d R) :
    readSpin s (tile h (a, core R x)) z =
      readSpin (fun y => s (tile h (a, y))) (core R x) z := by
  have hm (i : Fin d) : 0 ≤ ((core (m := m) R x i).val : ℤ) + z.val i ∧
      ((core (m := m) R x i).val : ℤ) + z.val i < m := by
    have := abs_le.mp (z.property i)
    have := (x i).isLt
    simp only [core]
    omega
  have hL (i : Fin d) : 0 ≤ ((tile h (a, core R x) i).val : ℤ) + z.val i ∧
      ((tile h (a, core R x) i).val : ℤ) + z.val i < L := by
    have ht := Nat.mul_le_mul_left m (a i).isLt
    rw [Nat.mul_succ, Nat.mul_comm m q] at ht
    have := hm i
    simp only [tile, Nat.cast_add]
    omega
  rw [readSpin, readSpin, dite_eq_left hL, dite_eq_left hm]
  apply congrArg (fun y => some (s y))
  ext i
  have := hm i
  simp only [tile, Nat.cast_add]
  omega

private theorem trim {α γ : Type*} [Fintype α] [Fintype γ] (e : α → γ)
    (he : Function.Injective e) (f : γ → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C) :
    |∑ x, f x - ∑ y, f (e y)| ≤ ((Fintype.card γ : ℝ) - Fintype.card α) * C := by
  classical
  have sub := subset_univ (univ.image e)
  rw [← sum_image he.injOn, ← sum_sdiff_eq_sub sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset sub, card_image_of_injective _ he,
    card_univ, card_univ, Nat.cast_sub (Fintype.card_le_of_injective e he)]

private theorem layer {a b r : ℕ} (h : b ≤ a) (hr : a ≤ b + r) (d : ℕ) :
    (a : ℝ) ^ d - (b : ℝ) ^ d ≤ r * (d : ℝ) * (a : ℝ) ^ (d - 1) := by
  have hab : (b : ℝ) ≤ a := by exact_mod_cast h
  have he := abs_pow_sub_pow_le (a : ℝ) b d
  rw [abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b), max_eq_left hab] at he
  refine (le_abs_self _).trans (he.trans ?_)
  have ht : (a : ℝ) - b ≤ r := sub_le_iff_le_add'.mpr (by exact_mod_cast hr)
  gcongr

private theorem log_compare {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ)
    (C : ℝ) (h : ∀ x, |f x - g x| ≤ C) :
    |log (∑ x, exp (f x)) - log (∑ x, exp (g x))| ≤ C := by
  have aux (u v : α → ℝ) (hu : ∀ x, u x - v x ≤ C) :
      log (∑ x, exp (u x)) ≤ C + log (∑ x, exp (v x)) := by
    have hp (w : α → ℝ) : 0 < ∑ x, exp (w x) :=
      sum_pos (fun _ _ => exp_pos _) univ_nonempty
    rw [log_le_iff_le_exp (hp _), exp_add, exp_log (hp _), mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← exp_add]
      exact exp_le_exp.mpr (sub_le_iff_le_add.mp (hu x))
  have hf := aux f g fun x => (abs_le.mp (h x)).2
  have hg := aux g f fun x => by linarith [(abs_le.mp (h x)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩


variable [Fintype Spin] [Nonempty Spin]

private theorem factor (h : q * m ≤ L) (F : (Cube d m → Spin) → ℝ) :
    log (∑ s : Cube d L → Spin, exp (∑ a : Cube d q, F fun x => s (tile h (a, x)))) =
      (q : ℝ) ^ d * log (∑ s, exp (F s)) +
      ((L : ℝ) ^ d - (q * (m : ℝ)) ^ d) * log (Fintype.card Spin) := by
  classical
  let e := Equiv.ofInjective _ (tile_inj (d := d) h)
  let P := fun x => x ∈ Set.range (tile (d := d) h)
  let Y := {x // ¬P x}
  let r : (Cube d L → Spin) ≃ (Cube d q → Cube d m → Spin) × (Y → Spin) :=
    (Equiv.piEquivPiSubtypeProd P fun _ => Spin).trans
      (Equiv.prodCongr ((e.symm.arrowCongr (Equiv.refl Spin)).trans (Equiv.curry ..))
        (Equiv.refl _))
  have eq : (∑ s : Cube d L → Spin, exp (∑ a : Cube d q, F fun x => s (tile h (a, x)))) =
      (∑ s, exp (F s)) ^ Fintype.card (Cube d q) * (Fintype.card (Y → Spin) : ℝ) := by
    let G := fun p : (Cube d q → Cube d m → Spin) × (Y → Spin) =>
      ∏ a, exp (F (p.1 a))
    have hr : (∑ s : Cube d L → Spin, exp (∑ a : Cube d q, F fun x => s (tile h (a, x)))) =
        ∑ p, G p := Fintype.sum_equiv r _ _ fun s => by rw [exp_sum]; rfl
    rw [hr, Fintype.sum_prod_type_right]
    have prod := Fintype.prod_sum (ι := Cube d q) (κ := fun _ => Cube d m → Spin)
      (fun _ s => exp (F s))
    simp only [G, ← prod, prod_const, card_univ, sum_const, nsmul_eq_mul, mul_comm]
  have cnt : Fintype.card Y = L ^ d - q ^ d * m ^ d := by
    have ce : Fintype.card {x // P x} = Fintype.card (Cube d q × Cube d m) :=
      Fintype.card_congr e.symm
    unfold Y
    rw [Fintype.card_subtype_compl, ce]
    simp [Cube]
  have ht : q ^ d * m ^ d ≤ L ^ d := by rw [← mul_pow]; exact Nat.pow_le_pow_left h d
  have hp : 0 < ∑ s, exp (F s) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rw [eq, log_mul (by positivity) (by positivity), log_pow, Fintype.card_fun (α := Y),
    Nat.cast_pow, log_pow, cnt, Nat.cast_sub ht]
  simp [Cube, mul_pow]

namespace Model

variable (v : Model d Spin)

/-- Log Boltzmann weight assigned to one lattice site. -/
def score (β μ : ℝ) (s : Cube d L → Spin) (x : Cube d L) :=
  β * (μ * v.occ (s x) - v.Φ (readSpin s x))

/-- Grand canonical exponent. -/
def exponent (β μ : ℝ) (s : Cube d L → Spin) := ∑ x, v.score β μ s x

/-- Open-cube grand partition function. -/
def Z (L : ℕ) (β μ : ℝ) := ∑ s : Cube d L → Spin, exp (v.exponent β μ s)

/-- Strict positivity for a nonempty alphabet. -/
theorem Z_pos (L : ℕ) (β μ : ℝ) : 0 < v.Z L β μ :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- Reduced pressure per site. -/
def p (L : ℕ) (β μ : ℝ) := log (v.Z L β μ) / (L : ℝ) ^ d

/-- Bound on one log weight. -/
def A (β μ : ℝ) := β * (|μ| * (∑ s, v.occ s) + v.B)

/-- Bound including the entropy of a free site. -/
def C (β μ : ℝ) := v.A β μ + log (Fintype.card Spin)

variable {β : ℝ}

omit [Nonempty Spin] in
private theorem A_nonneg (hβ : 0 < β) (μ : ℝ) : 0 ≤ v.A β μ :=
  mul_nonneg hβ.le (add_nonneg (mul_nonneg (abs_nonneg _) (sum_nonneg fun i _ => v.nonneg i))
    ((abs_nonneg _).trans (v.bounded fun _ => none)))

omit [Nonempty Spin] in
private theorem score_le (hβ : 0 < β) (μ : ℝ) (s : Cube d L → Spin) (x : Cube d L) :
    |v.score β μ s x| ≤ v.A β μ := by
  rw [score, abs_mul, abs_of_pos hβ]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ (v.bounded _))) hβ.le
  rw [abs_mul, abs_of_nonneg (v.nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun i _ => v.nonneg i) (mem_univ _)) (abs_nonneg _)

private theorem log_bound (hβ : 0 < β) (μ : ℝ) (L : ℕ) :
    |log (v.Z L β μ)| ≤ (L : ℝ) ^ d * v.C β μ := by
  have he (s : Cube d L → Spin) : |v.exponent β μ s - 0| ≤ (L : ℝ) ^ d * v.A β μ := by
    rw [sub_zero]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => v.score_le hβ μ s x).trans ?_)
    simp [Cube]
  have ht := log_compare (v.exponent β μ (L := L)) (fun _ => 0) _ he
  have hz : log (∑ _s : Cube d L → Spin, exp 0) =
      (L : ℝ) ^ d * log (Fintype.card Spin) := by
    simp [Cube, log_pow]
  rw [hz] at ht
  unfold C Z
  rw [mul_add]
  have hn := mul_nonneg (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) d)
    (log_natCast_nonneg (Fintype.card Spin))
  rw [abs_le] at ht ⊢
  constructor <;> linarith

/-- Surface coefficient from the two strips in each coordinate and two energy bounds. -/
def cutCost (β : ℝ) := 4 * β * v.B * d * v.R

omit [Fintype Spin] [Nonempty Spin] in
private theorem tile_error (hβ : 0 < β) (μ : ℝ) (h : q * m ≤ L)
    (s : Cube d L → Spin) (a : Cube d q) :
    |(∑ x, v.score β μ s (tile h (a, x))) - v.exponent β μ (fun x => s (tile h (a, x)))| ≤
      v.cutCost β * (m : ℝ) ^ (d - 1) := by
  let u := fun x => s (tile h (a, x))
  let f := fun x => v.score β μ s (tile h (a, x)) - v.score β μ u x
  have hb : 0 ≤ v.B := (abs_nonneg _).trans (v.bounded fun _ => none)
  have hf (x) : |f x| ≤ β * (v.B + v.B) := by
    unfold f score u
    rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (v.bounded _) (v.bounded _))) hβ.le
  have hz (x : Cube d (m - 2 * v.R)) : f (core v.R x) = 0 := by
    have he := funext (read_tile h s a x)
    simp only [f, score, u, he, sub_self]
  have ht := trim _ (core_inj d m v.R) f _ hf
  simp only [hz, sum_const_zero, sub_zero] at ht
  simp only [Cube, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at ht
  rw [exponent, ← sum_sub_distrib]
  refine ht.trans ?_
  have hl := layer (Nat.sub_le m (2 * v.R)) (r := 2 * v.R) (by omega) d
  push_cast at hl
  refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ β * (v.B + v.B))).trans ?_
  unfold cutCost
  exact le_of_eq (by ring)

omit [Nonempty Spin] in
private theorem packing_error (hβ : 0 < β) (μ : ℝ) (h : q * m ≤ L)
    (s : Cube d L → Spin) :
    |v.exponent β μ s - ∑ a : Cube d q, v.exponent β μ (fun x => s (tile h (a, x)))| ≤
      ((L : ℝ) ^ d - (q * (m : ℝ)) ^ d) * v.A β μ +
      (q : ℝ) ^ d * (v.cutCost β * (m : ℝ) ^ (d - 1)) := by
  have ht := trim _ (tile_inj h) _ _ (v.score_le hβ μ s)
  rw [Fintype.sum_prod_type] at ht
  simp only [Cube, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_mul] at ht
  rw [mul_pow]
  refine (abs_sub_le _ (∑ a : Cube d q, ∑ x, v.score β μ s (tile h (a, x))) _).trans
    (add_le_add ht ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun a _ => v.tile_error hβ μ h s a).trans ?_)
  simp [Cube]

/-- Logarithmic comparison with q^d independent subboxes. The uncovered volume
carries a free-spin entropy in addition to its energetic cost. -/
theorem log_tiling (hβ : 0 < β) (μ : ℝ) (h : q * m ≤ L) :
    |log (v.Z L β μ) - (q : ℝ) ^ d * log (v.Z m β μ)| ≤
      (q : ℝ) ^ d * (v.cutCost β * (m : ℝ) ^ (d - 1)) +
      ((L : ℝ) ^ d - (q * (m : ℝ)) ^ d) * v.C β μ := by
  have ht := log_compare _ _ _ (v.packing_error hβ μ h)
  rw [factor h (v.exponent β μ (L := m))] at ht
  have hn : 0 ≤ (L : ℝ) ^ d - (q * (m : ℝ)) ^ d := by
    apply sub_nonneg.mpr
    exact_mod_cast Nat.pow_le_pow_left h d
  have he := mul_nonneg hn (log_natCast_nonneg (Fintype.card Spin))
  unfold Z C
  rw [abs_le] at ht ⊢
  constructor <;> linarith

omit [Nonempty Spin] in
private theorem geometry (hβ : 0 < β) (μ : ℝ) (hm : 0 < m)
    (h : q * m ≤ L) (hr : L ≤ q * m + m) :
    (q : ℝ) ^ d * (v.cutCost β * (m : ℝ) ^ (d - 1)) ≤ v.cutCost β / m * (L : ℝ) ^ d ∧
    ((L : ℝ) ^ d - (q * (m : ℝ)) ^ d) * v.C β μ ≤
      v.C β μ * d * m * (L : ℝ) ^ (d - 1) := by
  have hb : 0 ≤ v.B := (abs_nonneg _).trans (v.bounded fun _ => none)
  have hc : 0 ≤ v.C β μ := add_nonneg (v.A_nonneg hβ _) (log_natCast_nonneg _)
  constructor
  · calc
      _ = v.cutCost β / m * (q * (m : ℝ)) ^ d := by
        have hp : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * m := by
          rw [← pow_succ, Nat.sub_add_cancel v.dim_pos]
        rw [mul_pow, hp]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_left h d)
        (by unfold cutCost; positivity)
  have ht := layer h hr d
  push_cast at ht
  refine (mul_le_mul_of_nonneg_right ht hc).trans ?_
  exact le_of_eq (by ring)

/-- Explicit error for the product bound, with separate internal cuts and outer shell. -/
def error (L m : ℕ) (β μ : ℝ) :=
  v.cutCost β / m * (L : ℝ) ^ d + v.C β μ * d * m * (L : ℝ) ^ (d - 1)

/-- Two-sided partition function estimate for L = q m + r, including q = 0. -/
theorem partition_product (hβ : 0 < β) (μ : ℝ) {r : ℕ} (he : L = q * m + r) (hr : r < m) :
    exp (-v.error L m β μ) * v.Z m β μ ^ (q ^ d) ≤ v.Z L β μ ∧
    v.Z L β μ ≤ exp (v.error L m β μ) * v.Z m β μ ^ (q ^ d) := by
  have h : q * m ≤ L := by omega
  obtain ⟨hu, hw⟩ := v.geometry hβ μ (by omega) h (by omega)
  have ht : |log (v.Z L β μ) - (q : ℝ) ^ d * log (v.Z m β μ)| ≤ v.error L m β μ :=
    (v.log_tiling hβ μ h).trans (add_le_add hu hw)
  have hz := pow_pos (v.Z_pos m β μ) (q ^ d)
  rw [← log_le_log_iff (mul_pos (exp_pos _) hz) (v.Z_pos ..),
    ← log_le_log_iff (v.Z_pos ..) (mul_pos (exp_pos _) hz),
    log_mul (exp_pos _).ne' hz.ne', log_mul (exp_pos _).ne' hz.ne', log_exp, log_exp,
    log_pow, Nat.cast_pow]
  rw [abs_le] at ht
  constructor <;> linarith

/-- Per-site estimate. The volume mismatch contributes a second shell allowance. -/
theorem pressure_error (hβ : 0 < β) (μ : ℝ) (hm : 0 < m) (hL : 0 < L) :
    |v.p L β μ - v.p m β μ| ≤ v.cutCost β / m + (2 * v.C β μ * d) * m / L := by
  let q := L / m
  have he : q * m + L % m = L := by rw [Nat.mul_comm]; exact Nat.div_add_mod L m
  have hr := Nat.mod_lt L hm
  have h : q * m ≤ L := by omega
  obtain ⟨hu, hw⟩ := v.geometry hβ μ hm h (by omega)
  have hz := (v.log_tiling hβ μ h).trans (add_le_add hu hw)
  have hp : |v.p m β μ| ≤ v.C β μ := by
    rw [p, abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) ^ d),
      div_le_iff₀ (by positivity), mul_comm]
    exact v.log_bound hβ μ m
  have hn : 0 ≤ (L : ℝ) ^ d - (q * (m : ℝ)) ^ d :=
    sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left h d)
  have hs := (mul_le_mul_of_nonneg_left hp hn).trans hw
  rw [← abs_of_nonneg hn, ← abs_mul] at hs
  have hpw (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ d * v.p n β μ = log (v.Z n β μ) := by
    rw [p, mul_div_cancel₀ _ (by positivity)]
  have eq : (L : ℝ) ^ d * (v.p L β μ - v.p m β μ) =
      log (v.Z L β μ) - (q : ℝ) ^ d * log (v.Z m β μ) -
        ((L : ℝ) ^ d - (q * (m : ℝ)) ^ d) * v.p m β μ := by
    rw [mul_sub, hpw L hL, sub_mul, mul_pow, mul_assoc ((q : ℝ) ^ d), hpw m hm]
    ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L : ℝ) ^ d)
  rw [← abs_of_pos (by positivity : 0 < (L : ℝ) ^ d), ← abs_mul, eq]
  refine ((abs_sub _ _).trans (add_le_add hz hs)).trans ?_
  have hpow : (L : ℝ) ^ d = (L : ℝ) ^ (d - 1) * L := by
    rw [← pow_succ, Nat.sub_add_cancel v.dim_pos]
  rw [abs_of_pos (by positivity : 0 < (L : ℝ) ^ d), hpow]
  exact le_of_eq (by field_simp; ring)

end Model

/-- Cubical quasi-additivity criterion. First choose a common tile size,
then let the side lengths grow independently so that both shells become negligible. -/
theorem cube_limit (p : ℕ → ℝ) (A D : ℝ)
    (h : ∀ m L : ℕ, 0 < m → 0 < L → |p L - p m| ≤ A / m + D * m / L) :
    Tendsto p atTop (𝓝 (limUnder atTop p)) := by
  have hc : CauchySeq p := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have he : (0 : ℝ) < ε / 4 := by positivity
    obtain ⟨m, hm, ha⟩ := ((eventually_gt_atTop 0).and
      ((tendsto_const_div_atTop_nhds_zero_nat A).eventually (gt_mem_nhds he))).exists
    obtain ⟨N, hn⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
      ((tendsto_const_div_atTop_nhds_zero_nat (D * m)).eventually (gt_mem_nhds he)))
    have near (L : ℕ) (hL : N ≤ L) : dist (p L) (p m) < ε / 2 := by
      rw [Real.dist_eq]
      exact (h m L hm (hn L hL).1).trans_lt (by linarith [(hn L hL).2])
    refine ⟨N, fun i hi j hj => (dist_triangle_right _ _ (p m)).trans_lt ?_⟩
    linarith [near i hi, near j hj]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  rw [hx.limUnder_eq]
  exact hx

namespace Model

variable (v : Model d Spin) {β : ℝ}

/-- Infinite-volume reduced pressure. -/
def pInf (β μ : ℝ) := limUnder atTop fun L => v.p L β μ

/-- Grand potential per site. -/
def ω (β μ : ℝ) := -(v.pInf β μ / β)

/-- Existence of the thermodynamic limit in every positive dimension. -/
theorem pressure_limit (hβ : 0 < β) (μ : ℝ) :
    Tendsto (fun L => v.p L β μ) atTop (𝓝 (v.pInf β μ)) :=
  cube_limit _ (v.cutCost β) (2 * v.C β μ * d) fun _ _ => v.pressure_error hβ μ

/-- Nonnegative occupation implies monotonicity of the limiting pressure. -/
theorem pressure_monotone (hβ : 0 < β) : Monotone (v.pInf β) := by
  intro x y hxy
  apply le_of_tendsto_of_tendsto' (v.pressure_limit hβ x) (v.pressure_limit hβ y)
  intro L
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply log_le_log (v.Z_pos ..)
  refine sum_le_sum fun s _ => exp_le_exp.mpr (sum_le_sum fun i _ => ?_)
  unfold score
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right hxy (v.nonneg _)) le_rfl) hβ.le

private theorem log_convex (L : ℕ) (β x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    log (v.Z L β (a * x + b * y)) ≤ a * log (v.Z L β x) + b * log (v.Z L β y) := by
  let z := a * x + b * y
  let c := a * log (v.Z L β x) + b * log (v.Z L β y)
  have affine (s : Cube d L → Spin) :
      a * v.exponent β x s + b * v.exponent β y s = v.exponent β z s := by
    unfold exponent
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold score z
    linear_combination -β * v.Φ (readSpin s i) * hab
  have ht (s : Cube d L → Spin) : exp (v.exponent β z s) / exp c ≤
      a * (exp (v.exponent β x s) / v.Z L β x) +
      b * (exp (v.exponent β y s) / v.Z L β y) := by
    have e := convexOn_exp.2 (Set.mem_univ (v.exponent β x s - log (v.Z L β x)))
      (Set.mem_univ (v.exponent β y s - log (v.Z L β y))) ha hb hab
    simp only [smul_eq_mul] at e
    rw [show a * (v.exponent β x s - log (v.Z L β x)) +
        b * (v.exponent β y s - log (v.Z L β y)) = v.exponent β z s - c by
          unfold c
          linear_combination affine s,
      exp_sub, exp_sub (v.exponent β x s), exp_sub (v.exponent β y s),
      exp_log (v.Z_pos ..), exp_log (v.Z_pos ..)] at e
    exact e
  have hs := sum_le_sum (s := univ) fun s _ => ht s
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div] at hs
  change v.Z L β z / exp c ≤ a * (v.Z L β x / v.Z L β x) + b * (v.Z L β y / v.Z L β y) at hs
  rw [div_self (v.Z_pos ..).ne', div_self (v.Z_pos ..).ne', mul_one, mul_one, hab,
    div_le_one (exp_pos _), ← log_le_iff_le_exp (v.Z_pos ..)] at hs
  exact hs

/-- The finite log-sum-exp convexity inequality passes to the cube limit. -/
theorem pressure_convex (hβ : 0 < β) : ConvexOn ℝ Set.univ (v.pInf β) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto' (v.pressure_limit hβ _)
    (((v.pressure_limit hβ x).const_mul a).add ((v.pressure_limit hβ y).const_mul b))
  intro L
  simp only [p, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (v.log_convex L β x y a b ha hb hab) (by positivity)

/-- Concavity of the limiting grand potential density. -/
theorem grand_concave (hβ : 0 < β) : ConcaveOn ℝ Set.univ (v.ω β) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht := (v.pressure_convex hβ).2 hx hy ha hb hab
  simp only [ω, smul_eq_mul, mul_neg, ← neg_add, ← mul_div_assoc, ← add_div]
  exact neg_le_neg (div_le_div_of_nonneg_right ht hβ.le)

/-- Grand potential per physical volume with the interaction template measured
in units of kT and one cell of volume V per lattice site. -/
def grandDensity (k : BoltzmannConstant) (t : PositiveTemperature)
    (μ : Quantity Energy) (V : PositiveVolume) : Quantity Pressure :=
  let E := molecularThermalEnergyQuantity k t
  Quantity.cast (by dim_eq) ((-v.pInf 1 (μ.value / E.value) • E) / (⟨V.V⟩ : Quantity Volume))

/-- Converting the energy and volume readings commutes with the limit. -/
theorem grandDensity_units (k : BoltzmannConstant) (t : PositiveTemperature)
    (μ : Quantity Energy) (V : PositiveVolume) (u : UnitScale) :
    let E := molecularThermalEnergyQuantity k t
    Tendsto (fun L => -v.p L 1 (toUnits u μ / toUnits u E) * toUnits u E /
      toUnits u (⟨V.V⟩ : Quantity Volume)) atTop (𝓝 (toUnits u (v.grandDensity k t μ V))) := by
  simp only [grandDensity, toUnits_cast, toUnits_div, toUnits_smul,
    dimensionless_ratio_unit_invariant]
  exact ((v.pressure_limit one_pos _).neg.mul_const _).div_const _

end Model

/-- The displacement window has finitely many entries in every dimension. -/
theorem finite_window (d R : ℕ) : Finite (Offset d R) := by
  let encode := fun z : Offset d R => fun i : Fin d =>
    (⟨(z.val i + R).toNat, by have := abs_le.mp (z.property i); omega⟩ : Fin (2 * R + 1))
  apply Finite.of_injective encode
  intro z w e
  apply Subtype.ext
  funext i
  have he : (z.val i + R).toNat = (w.val i + R).toNat := congrArg Fin.val (congrFun e i)
  have := abs_le.mp (z.property i)
  have := abs_le.mp (w.property i)
  omega

open LatticeThermodynamicLimit

/-- Evaluation in the only coordinate identifies a one-dimensional cube with a chain. -/
def chainEquiv (L : ℕ) : Cube 1 L ≃ Fin L := Equiv.funUnique _ _

/-- Pull binary configurations back from the original chain. -/
def binaryEquiv (L : ℕ) : Config L ≃ (Cube 1 L → Bool) :=
  (chainEquiv L).symm.arrowCongr (Equiv.refl _)

/-- Indicator of an occupied site, with zero assigned to the exterior. -/
def bit (b : Option Bool) : ℝ := if b = some true then 1 else 0

/-- A nonnegative displacement in the one-dimensional interaction window. -/
def forward (n : ℕ) (h : n ≤ R) : Offset 1 R :=
  ⟨fun _ => n, fun _ => by simp [h]⟩

/-- Recover a binary pair gas by anchoring each bond at its left endpoint. -/
def chain (v : Potential) : Model 1 Bool where
  dim_pos := one_pos
  occ s := if s then 1 else 0
  nonneg s := by cases s <;> simp
  R := v.R
  Φ w := ∑ i : Fin v.R, v.φ (i.val + 1) * bit (w (forward 0 (Nat.zero_le _))) *
    bit (w (forward (i.val + 1) i.isLt))
  B := v.B
  bounded w := by
    rw [Potential.B, sum_range]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    unfold bit
    split_ifs <;> simp

private theorem bit_read (s : Config L) (i : Fin L) (n : ℕ) (hn : n ≤ R) :
    bit (readSpin (binaryEquiv L s) ((chainEquiv L).symm i) (forward n hn)) =
      occ s (i.val + n) := by
  have hx (j : Fin 1) : (chainEquiv L).symm i j = i := rfl
  simp only [readSpin, hx, forward, occ]
  by_cases h : i.val + n < L
  · rw [dite_eq_left (by intro _; omega), dite_eq_left h]
    change bit (some (s ⟨((i.val : ℤ) + n).toNat, _⟩)) = _
    have hi : ((i.val : ℤ) + n).toNat = i.val + n := by omega
    simp [bit, hi]
  rw [dite_eq_right (by intro he; have := he 0; omega), dite_eq_right h]
  simp [bit]

/-- Agreement of grand exponents configuration by configuration, including boundary bonds. -/
theorem chain_exponent (v : Potential) (β μ : ℝ) (s : Config L) :
    (chain v).exponent β μ (binaryEquiv L s) = v.exponent β μ s := by
  have h (i : Fin L) :
      (chain v).score β μ (binaryEquiv L s) ((chainEquiv L).symm i) =
        β * (μ * occ s i.val - v.localEnergy s i.val) := by
    have ho : (chain v).occ (binaryEquiv L s ((chainEquiv L).symm i)) = occ s i.val := by
      rw [occ, dite_eq_left i.isLt]
      rfl
    rw [Model.score, ho, Potential.localEnergy, sum_range]
    simp only [chain, bit_read, Nat.add_zero]
  rw [Model.exponent, ← (chainEquiv L).symm.sum_comp, Potential.exponent,
    number, Potential.energy, sum_range, sum_range]
  simp only [h, ← mul_sum, sum_sub_distrib]

/-- Exact agreement of the finite-volume grand partition functions. -/
theorem chain_Z (v : Potential) (L : ℕ) (β μ : ℝ) :
    (chain v).Z L β μ = v.Z β μ L := by
  rw [Model.Z, ← (binaryEquiv L).sum_comp]
  simp only [chain_exponent, Potential.Z]

/-- The multidimensional limit recovers the open-chain pressure. -/
theorem chain_pressure (v : Potential) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (chain v).pInf β μ = v.pressure hβ μ := by
  apply tendsto_nhds_unique ((chain v).pressure_limit hβ μ)
  simpa only [Model.p, chain_Z, pow_one] using v.pressure_limit hβ μ

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.StatisticalMechanics.MultiDimLatticeLimit

noncomputable section

namespace Chemlib.StatisticalMechanics.MultiDimLatticeLimit

open Chemlib.StatisticalMechanics.CanonicalSystem
open LatticeThermodynamicLimit

/-- Periodic nearest-neighbor ring with n + 1 sites and q + 1 spin values. -/
structure RingBath (n q : ℕ) where
  /-- Nearest-neighbor interaction. -/
  E : Fin (q + 1) → Fin (q + 1) → ℝ
  /-- Inverse thermal energy. -/
  β : ℝ

/-- Canonical finite-volume law with the final bond wrapping around the ring. -/
instance {n q : ℕ} : CanonicalEnsemble (RingBath n q) :=
  FinsetEnsemble.ofSpectrum (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
    RingBath.β (fun m (σ : Fin (n + 1) → Fin (q + 1)) => ∑ i, m.E (σ i) (σ (i + 1)))

/-- The canonical ring partition sum is a transfer-matrix trace. -/
@[chemlib_simp] theorem RingBath.partitionZ {n q : ℕ} (m : RingBath n q) :
    CanonicalEnsemble.partitionZ m = ((TransferMatrix.boltzmannTransfer m.β m.E) ^ (n + 1)).trace :=
  TransferMatrix.boltzmann_partition_trace m.β m.E n

/-- Every periodic configuration has positive probability under trace normalization. -/
theorem RingBath.weight_pos {n q : ℕ} (m : RingBath n q) (σ : Fin (n + 1) → Fin (q + 1)) :
    0 < Real.exp (-m.β * ∑ i, m.E (σ i) (σ (i + 1))) /
      ((TransferMatrix.boltzmannTransfer m.β m.E) ^ (n + 1)).trace := by
  rw [← m.partitionZ]
  have := CanonicalEnsemble.partitionZ_pos m
  chemlib_pos

/-- The open chain and its one-dimensional cube realization agree at finite volume. -/
@[chemlib_simp] theorem chain_canonical {n : ℕ} (m : OpenChain n) :
    (chain m.v).Z n m.β m.μ = CanonicalEnsemble.partitionZ m := by
  rw [chain_Z, m.partitionZ]

end Chemlib.StatisticalMechanics.MultiDimLatticeLimit

end
