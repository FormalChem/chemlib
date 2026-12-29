/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.IsingPeierlsContours

/-!
# Centered square Ising volumes

The local specification sums once over every replacement of the spins in Λ,
indexed by the set of spins that change. Its energy counts each incident bond once.
The parameter `Cold` gives a sufficient low-temperature regime.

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

namespace Chemlib.StatisticalMechanics.IsingCenteredBox

open IsingPhaseTransition Peierls Finset Real
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Integer square lattice. -/
abbrev Point := ℤ × ℤ

/-- Spin configurations on the entire plane. -/
abbrev Plane := Point → Bool

/-- Membership in the closed square. -/
def InBox (L : ℕ) (x : Point) := |x.1| ≤ L ∧ |x.2| ≤ L

instance (L : ℕ) (x : Point) : Decidable (InBox L x) := by
  unfold InBox
  infer_instance

/-- Square about the origin with radius L. -/
abbrev Box (L : ℕ) := {x // InBox L x}

/-- Side length of the centered square. -/
abbrev side (L : ℕ) := 2 * L + 1

/-- Translate coordinates to the indexing convention of the contour theorem. -/
def boxEquiv (L : ℕ) : Box L ≃ Site (side L) where
  toFun x :=
    (⟨(x.val.1 + L).toNat, by have := abs_le.mp x.property.1; unfold side; omega⟩,
     ⟨(x.val.2 + L).toNat, by have := abs_le.mp x.property.2; unfold side; omega⟩)
  invFun i := ⟨(i.1.val - (L : ℤ), i.2.val - (L : ℤ)), by
    simp only [InBox, abs_le]
    have hi : i.1.val < 2 * L + 1 := i.1.isLt
    have hj : i.2.val < 2 * L + 1 := i.2.isLt
    omega⟩
  left_inv x := by
    have := abs_le.mp x.property.1
    have := abs_le.mp x.property.2
    ext <;> dsimp <;> omega
  right_inv i := by ext <;> dsimp <;> omega

variable {L : ℕ}

/-- Extend by plus spins, reversing every spin for the minus boundary. -/
def extend (b : Bool) (s : SpinConfig (side L)) (x : Point) : Bool :=
  (if h : InBox L x then s (boxEquiv L ⟨x, h⟩) else true) ^^ b

/-- Reversal of all lattice spins. -/
def spinFlip (σ : Plane) : Plane := fun x => !(σ x)

/-- Global reversal is an involution. -/
theorem spinFlip_involutive : Function.Involutive spinFlip := by
  intro σ
  funext x
  simp [spinFlip]

/-- Finite dependence, closed under linear combinations of observables. -/
def cylinders : Submodule ℝ (Plane → ℝ) where
  carrier := {f | ∃ S : Finset Point, ∀ σ τ : Plane, (∀ x ∈ S, σ x = τ x) → f σ = f τ}
  zero_mem' := ⟨∅, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨S, h⟩ ⟨T, k⟩
    exact ⟨S ∪ T, fun σ τ e => congrArg₂ (· + ·)
      (h σ τ fun x hx => e x (mem_union_left _ hx))
      (k σ τ fun x hx => e x (mem_union_right _ hx))⟩
  smul_mem' := by
    rintro a f ⟨S, h⟩
    exact ⟨S, fun σ τ e => congrArg (a * ·) (h σ τ e)⟩

/-- A real cylinder observable. -/
abbrev CylinderObs := ↥cylinders

/-- The constant unit observable. -/
def unitObs : CylinderObs := ⟨1, ∅, fun _ _ _ => rfl⟩

/-- Signed spin at one lattice point. -/
def spinAt (x : Point) : CylinderObs :=
  ⟨fun σ => if σ x then 1 else -1, {x}, fun σ τ e => by dsimp; rw [e x (mem_singleton_self _)]⟩

/-- Pullback by global reversal. -/
def reversed (f : CylinderObs) : CylinderObs :=
  ⟨f.val ∘ spinFlip, by
    obtain ⟨S, h⟩ := f.property
    exact ⟨S, fun σ τ e => h _ _ fun x hx => congrArg Bool.not (e x hx)⟩⟩

/-- The Gibbs average with exterior spin + for false and − for true. -/
def expect (β J : ℝ) (b : Bool) (L : ℕ) (f : CylinderObs) :=
  (∑ s : SpinConfig (side L), f.val (extend b s) * weight β J s) /
    ∑ s : SpinConfig (side L), weight β J s

/-- Plus-boundary Gibbs expectation. -/
def expectPlus (β J : ℝ) := expect β J false

/-- Minus-boundary Gibbs expectation. -/
def expectMinus (β J : ℝ) := expect β J true

/-- Reversal exchanges the two boundary conditions. -/
theorem expectMinus_eq (β J : ℝ) (L : ℕ) (f : CylinderObs) :
    expectMinus β J L f = expectPlus β J L (reversed f) := by
  have he (s : SpinConfig (side L)) : extend true s = spinFlip (extend false s) := by
    funext x
    simp [extend, spinFlip]
  simp only [expectMinus, expectPlus, expect, he, reversed, Function.comp_apply]

/-- Explicit uniform magnetization gap from the contour sum. -/
def gap (β J : ℝ) := 1 - 2 * ∑' n, term (β * J) n

/-- Opposite magnetizations at the origin, even for the single-site box. -/
theorem separation (β J : ℝ) (hc : Cold (β * J)) (L : ℕ) :
    0 < gap β J ∧ gap β J ≤ expectPlus β J L (spinAt 0) ∧
      expectMinus β J L (spinAt 0) ≤ -gap β J := by
  have h : InBox L 0 := by simp [InBox]
  have hp := peierls_long_range_order (boxEquiv L ⟨0, h⟩) β J hc
  have e : expectPlus β J L (spinAt 0) = magnetization β J (boxEquiv L ⟨0, h⟩) := by
    simp [expectPlus, expect, spinAt, extend, h, magnetization]
  have m : expectMinus β J L (spinAt 0) = -expectPlus β J L (spinAt 0) := by
    rw [expectMinus_eq]
    unfold expectPlus expect
    rw [← neg_div, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    simp only [reversed, Function.comp_apply, spinFlip, spinAt]
    by_cases hs : extend false s 0 = true <;> simp [hs]
  rw [m, e]
  exact ⟨hp.1, hp.2, neg_le_neg hp.2⟩

/-- The Peierls separation in coherent energy and temperature units. -/
theorem separation_units (J : Quantity Energy) (k : BoltzmannConstant)
    (t : PositiveTemperature) (u : UnitScale)
    (hc : Cold (toUnits u J /
      (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t)))) (L : ℕ) :
    0 < expectPlus (k.kB * t.T)⁻¹ J.value L (spinAt 0) ∧
      expectMinus (k.kB * t.T)⁻¹ J.value L (spinAt 0) < 0 := by
  rw [molecular_ratio_unit_invariant, ← inv_mul_eq_div (k.kB * t.T)] at hc
  obtain ⟨h, p, m⟩ := separation _ _ hc L
  exact ⟨h.trans_le p, m.trans_lt (neg_neg_of_pos h)⟩

/-- The direction, transverse coordinate and upper endpoint coordinate of a bond. -/
abbrev Edge := Bool × ℤ × ℤ

/-- Lower endpoint. -/
def lo (e : Edge) : Point := along e.1 e.2.1 (e.2.2 - 1)

/-- Upper endpoint. -/
def hi (e : Edge) : Point := along e.1 e.2.1 e.2.2

/-- The four bonds touching each site, with repetitions removed. -/
def edges (Λ : Finset Point) : Finset Edge :=
  (univ ×ˢ Λ).biUnion fun p : Bool × Point =>
    let j := if p.1 then p.2.1 else p.2.2
    let i := if p.1 then p.2.2 else p.2.1
    {(p.1, j, i), (p.1, j, i + 1)}

private theorem touches (Λ : Finset Point) (e : Edge) (h : lo e ∈ Λ ∨ hi e ∈ Λ) :
    e ∈ edges Λ := by
  obtain ⟨d, j, i⟩ := e
  rcases h with h | h
  · exact mem_biUnion.mpr ⟨(d, lo (d, j, i)), mem_product.mpr ⟨mem_univ _, h⟩, by
      cases d <;> change ( _ , j, i) ∈ {(_, j, i - 1), (_, j, i - 1 + 1)} <;> simp⟩
  exact mem_biUnion.mpr ⟨(d, _), mem_product.mpr ⟨mem_univ _, h⟩, by
    cases d <;> exact mem_insert_self ..⟩

private def translate (L : ℕ) (e : Bond (side L)) : Edge :=
  (e.1, e.2.1.val - (L : ℤ), e.2.2.val - (L : ℤ))

private theorem translate_inj (L : ℕ) : Function.Injective (translate L) := by
  rintro ⟨d, j, i⟩ ⟨d', j', i'⟩ h
  simpa [translate, Fin.ext_iff] using h

/-- Strict inclusion in a centered box. -/
def Interior (Λ : Finset Point) (L : ℕ) :=
  ∀ x ∈ Λ, |x.1| < L ∧ |x.2| < L

variable {Λ : Finset Point}

private theorem covers (h : Interior Λ L) : edges Λ ⊆ univ.image (translate L) := by
  intro e he
  obtain ⟨⟨d, x⟩, hx, he⟩ := mem_biUnion.mp he
  obtain ⟨ha, hb⟩ := h x (mem_product.mp hx).2
  rw [abs_lt] at ha hb
  suffices ∀ j i : ℤ, -↑L ≤ j → j ≤ L → -↑L ≤ i → i ≤ L + 1 →
      (d, j, i) ∈ univ.image (translate L) by
    dsimp only at he
    rcases mem_insert.mp he with rfl | he
    · apply this <;> split <;> omega
    rw [mem_singleton] at he
    subst e
    apply this <;> split <;> omega
  intro j i hj hj' hi hi'
  exact mem_image.mpr ⟨(d, ⟨(j + L).toNat, by unfold side; omega⟩,
    ⟨(i + L).toNat, by unfold side; omega⟩), mem_univ _, by
      simp only [translate, Prod.mk.injEq, true_and]; constructor <;> omega⟩

private theorem at_site (s : SpinConfig (side L)) (b d : Bool) (j i : Fin (side L)) :
    extend b s (along d (j.val - (L : ℤ)) (i.val - (L : ℤ))) = (s (along d j i) ^^ b) := by
  let x := (boxEquiv L).symm (along d j i)
  have ex : along d (j.val - (L : ℤ)) (i.val - (L : ℤ)) = x.val := by
    cases d <;> rfl
  rw [ex, extend, dite_eq_left x.property]
  change (s (boxEquiv L ((boxEquiv L).symm _)) ^^ b) = _
  rw [Equiv.apply_symm_apply]

private theorem endpoints (s : SpinConfig (side L)) (b : Bool) (e : Bond (side L)) :
    extend b s (lo (translate L e)) = (spin s (endpoint e false) ^^ b) ∧
    extend b s (hi (translate L e)) = (spin s (endpoint e true) ^^ b) := by
  obtain ⟨d, j, i⟩ := e
  constructor
  · refine Fin.cases ?_ (fun i => ?_) i
    · have h : ¬InBox L (along d (j.val - (L : ℤ)) (-↑L - 1)) := by
        cases d <;> simp only [InBox, along, abs_le, ↓reduceIte, Bool.false_eq_true] <;> omega
      simp [lo, translate, extend, h, endpoint, spin]
    have he : endpoint (d, j, i.succ) false = some (along d j i) := by
      simp [endpoint, along, i.isLt]
    rw [he, spin]
    simp only [lo, translate, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      show (i.val : ℤ) + 1 - L - 1 = i.val - L by ring]
    exact at_site s b d j i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h : ¬InBox L (along d (j.val - (L : ℤ)) (2 * ↑L + 1 - L)) := by
      cases d <;> simp only [InBox, along, side, abs_le, ↓reduceIte, Bool.false_eq_true] <;>
        omega
    simp [hi, translate, extend, h, endpoint, spin]
  have he : endpoint (d, j, i.castSucc) true = some (along d j i) := by
    simp [endpoint, along, i.isLt]
  rw [he, spin]
  exact at_site s b d j i

/-- Pair interaction in lattice coordinates. -/
def pair (J : ℝ) (σ : Plane) (e : Edge) := if σ (lo e) = σ (hi e) then -J else J

private theorem energy_eq (J : ℝ) (b : Bool) (s : SpinConfig (side L)) :
    energy J s = ∑ e ∈ univ.image (translate L), pair J (extend b s) e := by
  rw [sum_image (translate_inj L).injOn]
  refine sum_congr rfl fun e _ => ?_
  rw [pair, (endpoints s b e).1, (endpoints s b e).2]
  cases b <;> simp [bondEnergy]

/-- A mask specifies which spins to reverse in Λ. -/
abbrev Mask (Λ : Finset Point) := ↥Λ → Bool

/-- Reversal on the mask, leaving the exterior unchanged. -/
def update (a : Mask Λ) (σ : Plane) (x : Point) :=
  σ x ^^ (if h : x ∈ Λ then a ⟨x, h⟩ else false)

/-- Gibbs weight using precisely the bonds incident to Λ. -/
def localWeight (β J : ℝ) (Λ : Finset Point) (σ : Plane) :=
  exp (-β * ∑ e ∈ edges Λ, pair J σ e)

/-- Local partition function with the exterior of σ pinned. -/
def normalizer (β J : ℝ) (Λ : Finset Point) (σ : Plane) :=
  ∑ a : Mask Λ, localWeight β J Λ (update a σ)

/-- The Dobrushin–Lanford–Ruelle kernel preserves finite dependence. -/
def dlrKernel (β J : ℝ) (Λ : Finset Point) (f : CylinderObs) : CylinderObs :=
  ⟨fun σ => ∑ a : Mask Λ, f.val (update a σ) * localWeight β J Λ (update a σ) /
    normalizer β J Λ σ, by
    obtain ⟨S, h⟩ := f.property
    let T := S ∪ ((edges Λ).image lo ∪ (edges Λ).image hi)
    refine ⟨T, fun σ τ he => ?_⟩
    have eq (a : Mask Λ) (x : Point) (hx : x ∈ T) : update a σ x = update a τ x := by
      rw [update, update, he x hx]
    have ew (a : Mask Λ) : localWeight β J Λ (update a σ) = localWeight β J Λ (update a τ) := by
      unfold localWeight
      congr 2
      refine sum_congr rfl fun e he' => ?_
      rw [pair, pair, eq a _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he'))),
        eq a _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he')))]
    dsimp only
    simp only [normalizer, ew]
    refine sum_congr rfl fun a _ => ?_
    rw [h (update a σ) (update a τ) fun x hx => eq a x (mem_union_left _ hx)]⟩

private def toggle (a : Mask Λ) (L : ℕ) : Equiv.Perm (SpinConfig (side L)) :=
  let g := fun (s : SpinConfig (side L)) i =>
    s i ^^ update a (fun _ => false) ((boxEquiv L).symm i).val
  have h : Function.Involutive g := by
    intro s
    funext i
    simp [g]
  ⟨g, g, h, h⟩

private theorem toggle_twice (a : Mask Λ) (s : SpinConfig (side L)) :
    toggle a L (toggle a L s) = s :=
  (toggle a L).symm_apply_apply s

private theorem toggle_extend (h : Interior Λ L) (a : Mask Λ) (s : SpinConfig (side L))
    (b : Bool) : extend b (toggle a L s) = update a (extend b s) := by
  funext x
  by_cases hx : InBox L x
  · simp only [extend, dite_eq_left hx, toggle, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      update, Bool.false_xor]
    exact Bool.xor_right_comm ..
  have hn : x ∉ Λ := fun hx' => hx ⟨(h x hx').1.le, (h x hx').2.le⟩
  simp [extend, hx, update, hn]

private theorem reindex (a : Mask Λ) (σ : Plane) (F : Plane → ℝ) :
    ∑ c : Mask Λ, F (update c (update a σ)) = ∑ c : Mask Λ, F (update c σ) := by
  let g := fun (c : Mask Λ) i => a i ^^ c i
  have hg : Function.Involutive g := by
    intro c
    funext i
    simp [g]
  refine Fintype.sum_equiv (⟨g, g, hg, hg⟩ : Equiv.Perm (Mask Λ)) _ _ fun c => ?_
  apply congrArg F
  funext x
  change update c (update a σ) x = update (g c) σ x
  by_cases hx : x ∈ Λ <;> simp [update, hx, g]

private theorem same_normalizer (β J : ℝ) (a : Mask Λ) (σ : Plane) :
    normalizer β J Λ (update a σ) = normalizer β J Λ σ :=
  reindex a σ (localWeight β J Λ)

/-- Only the exterior configuration matters for the conditional expectation. -/
theorem kernel_exterior (β J : ℝ) (f : CylinderObs) (σ τ : Plane)
    (h : ∀ x ∉ Λ, σ x = τ x) : (dlrKernel β J Λ f).val σ = (dlrKernel β J Λ f).val τ := by
  let a : Mask Λ := fun i => τ i.val ^^ σ i.val
  have he : σ = update a τ := by
    funext x
    by_cases hx : x ∈ Λ
    · simp [update, a, hx]
    simp [update, hx, h x hx]
  rw [he]
  simp only [dlrKernel, same_normalizer]
  exact reindex a τ fun ρ => f.val ρ * localWeight β J Λ ρ / normalizer β J Λ τ

/-- A local Gibbs average preserves constants, including for the empty region. -/
theorem kernel_unit (β J : ℝ) (Λ : Finset Point) : dlrKernel β J Λ unitObs = unitObs := by
  apply Subtype.ext
  funext σ
  have hp : 0 < normalizer β J Λ σ := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  simp only [dlrKernel, unitObs, Pi.one_apply, one_mul, ← sum_div]
  exact div_self hp.ne'

private theorem balance (β J : ℝ) (b : Bool) (h : Interior Λ L)
    (a : Mask Λ) (s : SpinConfig (side L)) :
    localWeight β J Λ (extend b (toggle a L s)) * weight β J s =
      localWeight β J Λ (extend b s) * weight β J (toggle a L s) := by
  let σ := extend b s
  let τ := extend b (toggle a L s)
  have eq (x : Point) (hx : x ∉ Λ) : τ x = σ x := by
    simp [τ, σ, toggle_extend h, update, hx]
  have sub := sum_subset (covers h) (f := fun e => pair J τ e - pair J σ e) (by
    intro e _ he
    have hn := mt (touches Λ e) he
    rw [pair, pair, eq _ (fun h => hn (.inl h)), eq _ (fun h => hn (.inr h)), sub_self])
  rw [sum_sub_distrib, sum_sub_distrib] at sub
  unfold localWeight weight
  rw [energy_eq J b s, energy_eq J b (toggle a L s), ← exp_add, ← exp_add]
  apply congrArg exp
  dsimp only [σ, τ] at sub
  linear_combination -β * sub

/-- Finite-volume DLR for either boundary, for all cylinders including exterior probes. -/
theorem finite_dlr (β J : ℝ) (b : Bool) (h : Interior Λ L) (f : CylinderObs) :
    expect β J b L f = expect β J b L (dlrKernel β J Λ f) := by
  unfold expect
  congr 1
  let F (a : Mask Λ) (s : SpinConfig (side L)) :=
    f.val (extend b s) * localWeight β J Λ (update a (extend b s)) /
      normalizer β J Λ (extend b s) * weight β J s
  have hf (s : SpinConfig (side L)) : f.val (extend b s) * weight β J s = ∑ a, F a s := by
    have hp : 0 < normalizer β J Λ (extend b s) :=
      sum_pos (fun _ _ => exp_pos _) univ_nonempty
    unfold F
    rw [← sum_mul, ← sum_div, ← mul_sum]
    unfold normalizer at *
    rw [mul_div_cancel_right₀ _ hp.ne']
  simp only [hf, dlrKernel, sum_mul]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s (a : Mask Λ) =>
    f.val (update a (extend b s)) * localWeight β J Λ (update a (extend b s)) /
      normalizer β J Λ (extend b s) * weight β J s)]
  refine sum_congr rfl fun a _ => ?_
  symm
  refine Fintype.sum_equiv (toggle a L) _ _ fun s => ?_
  unfold F
  rw [← toggle_extend h a s b, ← toggle_extend h a (toggle a L s) b, toggle_twice]
  have en : normalizer β J Λ (extend b (toggle a L s)) = normalizer β J Λ (extend b s) := by
    rw [toggle_extend h, same_normalizer]
  rw [en, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, balance β J b h, ← mul_assoc]

/-- Conditional resampling preserves the plus state. -/
theorem plus_dlr (β J : ℝ) (h : Interior Λ L) (f : CylinderObs) :
    expectPlus β J L f = expectPlus β J L (dlrKernel β J Λ f) :=
  finite_dlr β J false h f

/-- Conditional resampling preserves the minus state. -/
theorem minus_dlr (β J : ℝ) (h : Interior Λ L) (f : CylinderObs) :
    expectMinus β J L f = expectMinus β J L (dlrKernel β J Λ f) :=
  finite_dlr β J true h f

set_option linter.hashCommand false in
#lint only docBlame


noncomputable section


open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- A finite patch with the exterior spin configuration fixed. -/
structure Patch (Λ : Finset Point) where
  /-- Exterior configuration. -/
  σ : Plane
  /-- Interaction strength. -/
  J : ℝ
  /-- Inverse thermal energy. -/
  β : ℝ

/-- The conditional Gibbs law is canonical on the interior spin mask. -/
instance {Λ : Finset Point} : CanonicalEnsemble (Patch Λ) :=
  FinsetEnsemble.ofSpectrum (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
    Patch.β (fun m (a : Mask Λ) => ∑ e ∈ edges Λ, pair m.J (update a m.σ) e)

/-- Recover the pinned partition function from the conditional Helmholtz potential. -/
@[chemlib_simp] theorem Patch.normalizer_eq {Λ : Finset Point} (m : Patch Λ) (h : 0 < m.β) :
    Real.log (normalizer m.β m.J Λ m.σ) = -m.β * CanonicalEnsemble.freeEnergy m :=
  log_partitionZ_eq m h.ne'

/-- Local free energy divided by thermal energy is minus the log normalizer. -/
def Patch.reducedFreeEnergy {Λ : Finset Point} (m : Patch Λ) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((⟨m.β⟩ : Quantity (-Energy)) *
    (⟨CanonicalEnsemble.freeEnergy m⟩ : Quantity Energy))

/-- The pinned normalizer determines the reduced free energy at positive inverse temperature. -/
@[chemlib_simp] theorem Patch.reduced_value {Λ : Finset Point} (m : Patch Λ) (h : 0 < m.β) :
    m.reducedFreeEnergy.value = -Real.log (normalizer m.β m.J Λ m.σ) := by
  rw [m.normalizer_eq h]
  unfold reducedFreeEnergy
  chemlib_units

end

end Chemlib.StatisticalMechanics.IsingCenteredBox
