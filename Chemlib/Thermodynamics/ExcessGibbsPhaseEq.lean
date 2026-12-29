/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.NonidealOpenThermodynamics
public import Chemlib.Thermodynamics.PhaseCoexistence
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Excess Gibbs models and phase separation

Energies are molar and reduced by RT. Composition derivatives act along the simplex.
A supporting plane gives stability against phase splitting. Global minimization of the
unadjusted energy additionally depends on its first variation. The envelope construction
uses continuous energies on the closed simplex, including pure-component endpoints.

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

namespace Chemlib.Thermodynamics.ExcessGibbsPhaseEq

noncomputable section
open Finset Set Filter
open scoped Topology

/-- Ambient composition coordinates. -/
abbrev Mix (k : ℕ) := Fin k → ℝ

variable {k : ℕ}

/-- Closed mole-fraction simplex, including absent components. -/
def simplex (n : ℕ) : Set (Mix n) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}

theorem simplex_compact (n : ℕ) : IsCompact (simplex n) := by
  have h : IsClosed (simplex n) := by
    unfold simplex
    rw [show {z : Mix n | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1} =
      (⋂ i, {z | 0 ≤ z i}) ∩ {z | ∑ i, z i = 1} by ext; simp]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Mix n)) (b := 1)).of_isClosed_subset h
  intro z hz
  refine ⟨hz.1, fun i => ?_⟩
  change z i ≤ 1
  rw [← hz.2]
  exact single_le_sum (fun j _ => hz.1 j) (mem_univ i)

theorem simplex_convex : Convex ℝ (simplex k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hx.2, hy.2, mul_one] using hab

/-- Symmetric pair Margules energy for symmetric, zero-diagonal interactions. -/
@[nolint defsWithUnderscore]
def gE_margules (A : Fin k → Mix k) (x : Mix k) : ℝ :=
  (∑ i, ∑ j, A i j * x i * x j) / 2

/-- Wilson energy. Centering the interaction matrix at one gives a smooth ideal
extension off the simplex. The physical domain has positive local sums. -/
@[nolint defsWithUnderscore]
def gE_wilson (Λ : Fin k → Mix k) (x : Mix k) : ℝ :=
  -∑ i, x i * Real.log (1 + ∑ j, x j * (Λ i j - 1))

/-- On normalized compositions the Wilson logarithms have the usual row sums. -/
theorem wilson_on_simplex (Λ : Fin k → Mix k) {x : Mix k} (hx : x ∈ simplex k) :
    gE_wilson Λ x = -∑ i, x i * Real.log (∑ j, x j * Λ i j) := by
  simp [gE_wilson, mul_sub, sum_sub_distrib, hx.2]

/-- Non-random two-liquid model with directed interaction and nonrandomness matrices.
Local denominators must be nonzero for physical interpretation. -/
@[nolint defsWithUnderscore]
def gE_nrtl (τ α : Fin k → Mix k) (x : Mix k) : ℝ :=
  ∑ i, x i * ((∑ j, x j * τ j i * Real.exp (-α j i * τ j i)) /
    ∑ j, x j * Real.exp (-α j i * τ j i))

/-- Partial molar excess via the composition change on adding component i. -/
def gamma (g : Mix k → ℝ) (x : Mix k) (i : Fin k) : ℝ :=
  Real.exp (g x + fderiv ℝ g x (Pi.single i 1 - x))

/-- Margules activity coefficients. -/
@[nolint defsWithUnderscore]
def gamma_margules (A : Fin k → Mix k) := gamma (gE_margules A)

/-- Wilson activity coefficients. -/
@[nolint defsWithUnderscore]
def gamma_wilson (Λ : Fin k → Mix k) := gamma (gE_wilson Λ)

/-- NRTL activity coefficients. -/
@[nolint defsWithUnderscore]
def gamma_nrtl (τ α : Fin k → Mix k) := gamma (gE_nrtl τ α)

private theorem ideal_gamma (g : Mix k → ℝ) (h : ∀ y, g y = 0) (x : Mix k) (i : Fin k) :
    gamma g x i = 1 := by
  rw [funext h]
  simp [gamma]

theorem gamma_margules_ideal (x : Mix k) (i : Fin k) : gamma_margules 0 x i = 1 :=
  ideal_gamma _ (by simp [gE_margules]) x i

theorem gamma_wilson_ideal (x : Mix k) (i : Fin k) : gamma_wilson 1 x i = 1 :=
  ideal_gamma _ (by simp [gE_wilson]) x i

theorem gamma_nrtl_ideal (α : Fin k → Mix k) (x : Mix k) (i : Fin k) : gamma_nrtl 0 α x i = 1 :=
  ideal_gamma _ (by simp [gE_nrtl]) x i

private theorem basis_sum (x : Mix k) : ∑ i, x i • (Pi.single i 1 : Mix k) = x := by
  ext j
  simp [Pi.single_apply]

private theorem weighted_zero {x : Mix k} (hx : x ∈ simplex k) (L : Mix k →L[ℝ] ℝ) :
    ∑ i, x i * L (Pi.single i 1 - x) = 0 := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, smul_sub, sum_sub_distrib, basis_sum,
    ← sum_smul, hx.2, one_smul, sub_self, map_zero]

theorem excess_euler (g : Mix k → ℝ) {x : Mix k} (hx : x ∈ simplex k) :
    ∑ i, x i * Real.log (gamma g x i) = g x := by
  simp only [gamma, Real.log_exp, mul_add, sum_add_distrib, ← sum_mul, hx.2, one_mul,
    weighted_zero hx, add_zero]

/-- Gibbs–Duhem for all three models at any twice differentiable composition. -/
theorem gibbsDuhem {g : Mix k → ℝ} {x : Mix k} (hx : x ∈ simplex k) (hd : DifferentiableAt ℝ g x)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ g) x) (v : Mix k) :
    ∑ i, x i * fderiv ℝ (fun z => Real.log (gamma g z i)) x v = 0 := by
  have h (i : Fin k) : fderiv ℝ (fun z => Real.log (gamma g z i)) x v =
      fderiv ℝ (fderiv ℝ g) x v (Pi.single i 1 - x) := by
    simp only [gamma, Real.log_exp]
    have ht := hd.hasFDerivAt.fun_add (h₂.hasFDerivAt.clm_apply
      ((hasFDerivAt_const (Pi.single i 1 : Mix k) x).fun_sub (hasFDerivAt_id x)))
    erw [ht.fderiv]
    simp
  simp only [h, weighted_zero hx]

private theorem weighted_pos {x : Mix k} (hx : x ∈ simplex k)
    {a : Mix k} (ha : ∀ i, 0 < a i) : 0 < ∑ i, x i * a i := by
  have h : ∃ i, 0 < x i := by
    by_contra! hn
    have he := sum_nonpos (s := univ) (fun i _ => hn i)
    rw [hx.2] at he
    exact one_pos.not_ge he
  obtain ⟨i, hi⟩ := h
  exact sum_pos' (fun j _ => mul_nonneg (hx.1 j) (ha j).le)
    ⟨i, mem_univ _, mul_pos hi (ha i)⟩

private theorem gibbsDuhem_smooth {g : Mix k → ℝ} {x : Mix k} (hx : x ∈ simplex k)
    (h : ContDiffAt ℝ 2 g x) (v : Mix k) :
    ∑ i, x i * fderiv ℝ (fun z => Real.log (gamma g z i)) x v = 0 :=
  gibbsDuhem hx (h.differentiableAt (by norm_num))
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) v

theorem margules_gibbsDuhem (A : Fin k → Mix k) {x : Mix k} (hx : x ∈ simplex k) (v : Mix k) :
    ∑ i, x i * fderiv ℝ (fun z => Real.log (gamma_margules A z i)) x v = 0 := by
  apply gibbsDuhem_smooth (g := gE_margules A) hx
  unfold gE_margules
  fun_prop

theorem wilson_gibbsDuhem {Λ : Fin k → Mix k} (hp : ∀ i j, 0 < Λ i j)
    {x : Mix k} (hx : x ∈ simplex k) (v : Mix k) :
    ∑ i, x i * fderiv ℝ (fun z => Real.log (gamma_wilson Λ z i)) x v = 0 := by
  have h (i : Fin k) : 1 + ∑ j, x j * (Λ i j - 1) ≠ 0 := by
    simpa [mul_sub, sum_sub_distrib, hx.2] using (weighted_pos hx (hp i)).ne'
  apply gibbsDuhem_smooth (g := gE_wilson Λ) hx
  unfold gE_wilson
  fun_prop (disch := exact h _)

theorem nrtl_gibbsDuhem (τ α : Fin k → Mix k) {x : Mix k} (hx : x ∈ simplex k) (v : Mix k) :
    ∑ i, x i * fderiv ℝ (fun z => Real.log (gamma_nrtl τ α z i)) x v = 0 := by
  have h (i : Fin k) : ∑ j, x j * Real.exp (-α j i * τ j i) ≠ 0 :=
    (weighted_pos hx (fun j => Real.exp_pos (-α j i * τ j i))).ne'
  apply gibbsDuhem_smooth (g := gE_nrtl τ α) hx
  unfold gE_nrtl
  fun_prop (disch := exact h _)

open Chemlib.Foundations.Units

/-- Restore molar energy units from the reduced excess energy. -/
def excessEnergy (rt : Quantity MolarEnergy) (g : Mix k → ℝ) (x : Mix k) : Quantity MolarEnergy :=
  g x • rt

theorem excessEnergy_euler (rt : Quantity MolarEnergy) (g : Mix k → ℝ) {x : Mix k}
    (hx : x ∈ simplex k) :
    (excessEnergy rt g x).value = (∑ i, x i * Real.log (gamma g x i)) * rt.value := by
  rw [excess_euler g hx]
  rfl

/-- Signed vertical distance above the tangent plane. -/
def tpd (g : Mix k → ℝ) (x z : Mix k) : ℝ := g z - g x - fderiv ℝ g x (z - x)

variable {g : Mix k → ℝ} {x y : Mix k}

/-- Affine tilt alone never drives phase separation, even at a nonminimal composition. -/
theorem tpd_affine (L : Mix k →L[ℝ] ℝ) (c : ℝ) (x z : Mix k) :
    tpd (fun y => L y + c) x z = 0 := by
  unfold tpd
  rw [(L.hasFDerivAt.add_const c).fderiv, map_sub]
  ring

theorem tpd_nonneg_iff :
    (∀ z ∈ simplex k, 0 ≤ tpd g x z) ↔ ∀ z ∈ simplex k, g x + fderiv ℝ g x (z - x) ≤ g z := by
  unfold tpd
  exact forall_congr' fun z => forall_congr' fun _ => by constructor <;> intro h <;> linarith

theorem global_min_of_tpd (hs : ∀ z ∈ simplex k, 0 ≤ fderiv ℝ g x (z - x))
    (h : ∀ z ∈ simplex k, 0 ≤ tpd g x z) : ∀ z ∈ simplex k, g x ≤ g z :=
  fun z hz => (le_add_of_nonneg_right (hs z hz)).trans (tpd_nonneg_iff.mp h z hz)

/-- At a boundary minimum the normal derivative can be strictly positive, in which
case minimality alone does not imply support by the tangent. -/
theorem tpd_iff_global_min (hs : ∀ z ∈ simplex k, fderiv ℝ g x (z - x) = 0) :
    (∀ z ∈ simplex k, 0 ≤ tpd g x z) ↔ ∀ z ∈ simplex k, g x ≤ g z := by
  rw [tpd_nonneg_iff]
  exact forall_congr' fun z => forall_congr' fun hz => by rw [hs z hz, add_zero]

/-- A plane is encoded by its values at the pure vertices. -/
def plane (p z : Mix k) : ℝ := ∑ i, z i * p i

/-- Every affine functional has this form on normalized compositions. -/
theorem plane_affine (L : Mix k →L[ℝ] ℝ) (c : ℝ) (hx : x ∈ simplex k) :
    plane (fun i => L (Pi.single i 1) + c) x = L x + c := by
  simp only [plane, mul_add, sum_add_distrib, ← sum_mul, hx.2, one_mul]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, basis_sum]

/-- All global affine minorants, represented by their vertex values. -/
def minorants (g : Mix k → ℝ) : Set (Mix k) := {p | ∀ z ∈ simplex k, plane p z ≤ g z}

/-- Lower convex envelope on the closed composition simplex. -/
def envelope (g : Mix k → ℝ) (x : Mix k) : ℝ := sSup ((fun p => plane p x) '' minorants g)

private theorem plane_le {p : Mix k} (hp : p ∈ minorants g) (hx : x ∈ simplex k) :
    plane p x ≤ envelope g x :=
  le_csSup ⟨g x, by rintro _ ⟨q, hq, rfl⟩; exact hq _ hx⟩ ⟨p, hp, rfl⟩

private theorem plane_bound (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k) {r : ℝ}
    (h : ∀ p ∈ minorants g, plane p x ≤ r) : envelope g x ≤ r := by
  obtain ⟨y, _, hy⟩ := (simplex_compact k).exists_isMinOn ⟨x, hx⟩ hg
  refine csSup_le ⟨_, fun _ => g y, ?_, rfl⟩ ?_
  · intro z hz
    simpa only [plane, ← sum_mul, hz.2, one_mul] using
      (show (∑ i, z i) * g y ≤ g z by rw [hz.2, one_mul]; exact hy hz)
  · rintro _ ⟨p, hp, rfl⟩
    exact h p hp

theorem envelope_le (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k) : envelope g x ≤ g x :=
  plane_bound hg hx fun _ hp => hp _ hx

theorem envelope_convex (hg : ContinuousOn g (simplex k)) :
    ConvexOn ℝ (simplex k) (envelope g) := by
  refine ⟨simplex_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  apply plane_bound hg (simplex_convex hx hy ha hb hab)
  intro p hp
  have h := add_le_add (mul_le_mul_of_nonneg_left (plane_le hp hx) ha)
    (mul_le_mul_of_nonneg_left (plane_le hp hy) hb)
  simpa only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum] using h

theorem envelope_of_support (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    {p : Mix k} (hp : p ∈ minorants g) (he : plane p x = g x) : envelope g x = g x :=
  le_antisymm (envelope_le hg hx) (he ▸ plane_le hp hx)

theorem envelope_of_tpd (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    (h : ∀ z ∈ simplex k, 0 ≤ tpd g x z) : envelope g x = g x := by
  let L := fderiv ℝ g x
  let p := fun i => L (Pi.single i 1) + (g x - L x)
  apply envelope_of_support hg hx (p := p)
  · intro z hz
    rw [show plane p z = _ from plane_affine L _ hz]
    have ht := tpd_nonneg_iff.mp h z hz
    rw [map_sub] at ht
    unfold L
    linarith
  · rw [show plane p x = _ from plane_affine L _ hx]
    ring

/-- The graph hull is compact. Carathéodory bounds the number of factors in each
product of the graph with a weight simplex. -/
private theorem hull_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let N := Module.finrank ℝ E + 2
  let mix (n : ℕ) (q : Mix n × (Fin n → E)) := ∑ i, q.1 i • q.2 i
  have he : convexHull ℝ s =
      ⋃ n : Fin N, mix n '' (simplex n ×ˢ {z | ∀ i, z i ∈ s}) := by
    ext u
    constructor
    · intro hu
      obtain ⟨ι, _, z, w, hz, hi, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull hu
      have hb := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let n : Fin N := ⟨Fintype.card ι, Nat.lt_succ_of_le hb⟩
      let e : Fin n.val ≃ ι := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨n, (w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · exact (e.sum_comp w).trans hw1
      · exact fun i => hz (mem_range_self (e i))
      · exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hu
      obtain ⟨n, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := mem_iUnion.mp hu
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 hz rfl
  rw [he]
  exact isCompact_iUnion fun n => ((simplex_compact _).prod
    (isCompact_pi_infinite (fun _ => hs))).image (by unfold mix; fun_prop)

/-- All phase mixtures, recorded by overall composition and mean energy. -/
def mixtures (g : Mix k → ℝ) : Set (Mix k × ℝ) :=
  convexHull ℝ ((fun z => (z, g z)) '' simplex k)

private theorem pure_mem (g : Mix k → ℝ) (hx : x ∈ simplex k) : (x, g x) ∈ mixtures g :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

private theorem graph_point {q : Mix k × ℝ}
    (h : q ∈ (fun z => (z, g z)) '' simplex k) : q.1 ∈ simplex k ∧ q.2 = g q.1 := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨hz, rfl⟩

theorem envelope_le_mixture (hg : ContinuousOn g (simplex k)) {t : ℝ}
    (h : (x, t) ∈ mixtures g) : envelope g x ≤ t := by
  obtain ⟨ι, _, w, z, hw, hw1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  have hx := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ht
  rw [← hx, ← ht]
  refine ((envelope_convex hg).map_sum_le (fun i _ => hw i) hw1
    (fun i _ => (graph_point (hz i)).1)).trans (sum_le_sum ?_)
  intro i _
  obtain ⟨hi, hi'⟩ := graph_point (hz i)
  rw [hi']
  exact mul_le_mul_of_nonneg_left (envelope_le hg hi) (hw i)

/-- Separation below the graph hull yields an affine lower bound. -/
theorem envelope_mem_mixtures (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k) :
    (x, envelope g x) ∈ mixtures g := by
  have hc : IsCompact (mixtures g) :=
    hull_compact ((simplex_compact k).image_of_continuousOn (continuousOn_id.prodMk hg))
  by_contra h
  obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) hc.isClosed h
  let a := L (0, 1)
  let F := L.comp (ContinuousLinearMap.inl ℝ (Mix k) ℝ)
  have split (z : Mix k) (t : ℝ) : L (z, t) = F z + t * a := by
    change _ = L (z, 0) + t • L (0, 1)
    rw [← map_smul, ← map_add]
    simp
  rw [split] at hu
  have ha : 0 < a := by
    have ht := hL _ (pure_mem g hx)
    rw [split] at ht
    by_contra! hn
    linarith [mul_le_mul_of_nonpos_right (envelope_le hg hx) hn]
  let B := (-a⁻¹) • F
  let p := fun i => B (Pi.single i 1) + u / a
  have hp (z : Mix k) (hz : z ∈ simplex k) : plane p z = (u - F z) / a := by
    rw [show plane p z = _ from plane_affine B _ hz]
    simp only [B, smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hm : p ∈ minorants g := by
    intro z hz
    have ht := hL _ (pure_mem g hz)
    rw [split] at ht
    rw [hp z hz, div_le_iff₀ ha]
    linarith
  have he := plane_le hm hx
  rw [hp x hx, div_le_iff₀ ha] at he
  linarith

private theorem local_positive {ι : Type} [Finite ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (d : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < w i + t * d i := by
  refine eventually_all.mpr fun i => ?_
  exact (show Continuous (fun t => w i + t * d i) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by simp [hw i]))

/-- A dependence between compositions preserves mass. Perturbing the weights in both
directions must also preserve energy at the minimum, contradicting affine independence
of the lifted points unless the dependence is trivial. -/
private theorem independent_phases (hg : ContinuousOn g (simplex k))
    {ι : Type} [Fintype ι] {z : ι → Mix k × ℝ} {w : ι → ℝ}
    (hz : Set.range z ⊆ (fun y => (y, g y)) '' simplex k)
    (hi : AffineIndependent ℝ z) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (he : ∑ i, w i • z i = (x, envelope g x)) :
    LinearIndependent ℝ (fun i => (z i).1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro d hd
  have hmass : ∑ i, d i = 0 := by
    have h := congrArg (fun v : Mix k => ∑ j, v j) hd
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at h
    rw [sum_comm] at h
    simpa only [← mul_sum, fun i => (graph_point (hz (mem_range_self i))).1.2, mul_one] using h
  let e := ∑ i, d i • z i
  have hfst : e.1 = 0 := by
    simpa only [e, Prod.fst_sum, Prod.smul_fst] using hd
  have hmin : IsLocalMin (fun t : ℝ => envelope g x + t * e.2) 0 := by
    filter_upwards [local_positive hw d] with t ht
    simp only [zero_mul, add_zero]
    apply envelope_le_mixture hg
    refine mem_convexHull_of_exists_fintype (fun i => w i + t * d i) z
      (fun i => (ht i).le) ?_ (fun i => hz (mem_range_self i)) ?_
    · rw [sum_add_distrib, hw1, ← mul_sum, hmass, mul_zero, add_zero]
    · simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, he]
      change (x, envelope g x) + t • e = _
      ext <;> simp [hfst]
  have he' : e.2 = 0 := by
    simpa using hmin.hasDerivAt_eq_zero
      (((hasDerivAt_id' (0 : ℝ)).mul_const e.2).const_add (envelope g x))
  have hzero : e = 0 := Prod.ext hfst he'
  exact fun i => hi.eq_zero_of_sum_eq_zero hmass hzero i (mem_univ i)

/-- An optimal assemblage of at most k phases with strictly positive fractions.
The simplex normalization removes one independent composition coordinate. -/
theorem multiphase (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k) :
    ∃ (n : ℕ) (w : Mix n) (z : Fin n → Mix k), n ≤ k ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, z i ∈ simplex k) ∧
      ∑ i, w i • z i = x ∧ ∑ i, w i * g (z i) = envelope g x := by
  obtain ⟨ι, _, z, w, hz, hi, hw, hw1, he⟩ :=
    eq_pos_convex_span_of_mem_convexHull (envelope_mem_mixtures hg hx)
  have hb := (independent_phases hg hz hi hw hw1 he).fintype_card_le_finrank
  let e := (Fintype.equivFin ι).symm
  have hp (i : ι) := graph_point (hz (mem_range_self i))
  refine ⟨Fintype.card ι, w ∘ e, fun i => (z (e i)).1, ?_, fun i => hw _, (e.sum_comp w).trans hw1,
    fun i => (hp _).1, ?_, ?_⟩
  · simpa [Mix] using hb
  · have h := congrArg Prod.fst ((e.sum_comp (fun i => w i • z i)).trans he)
    simpa only [Function.comp_apply, Prod.fst_sum, Prod.smul_fst] using h
  · have h := congrArg Prod.snd ((e.sum_comp (fun i => w i • z i)).trans he)
    simpa only [Function.comp_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
      fun i => (hp i).2] using h

theorem multiphase_lowering (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    (gap : envelope g x < g x) :
    ∃ (n : ℕ) (w : Mix n) (z : Fin n → Mix k), 2 ≤ n ∧ n ≤ k ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, z i ∈ simplex k) ∧ ∑ i, w i • z i = x ∧
      ∑ i, w i * g (z i) = envelope g x ∧ ∑ i, w i * g (z i) < g x := by
  obtain ⟨n, w, z, hn, hw, hw1, hz, he, ht⟩ := multiphase hg hx
  refine ⟨n, w, z, ?_, hn, hw, hw1, hz, he, ht, ht.trans_lt gap⟩
  by_contra! h
  interval_cases n
  · simp at hw1
  · simp only [Fin.sum_univ_one] at hw1 he ht
    rw [hw1, one_smul] at he
    rw [hw1, one_mul, he] at ht
    exact gap.ne ht.symm

private theorem vertex_mem (i : Fin k) : Pi.single i 1 ∈ simplex k := by
  constructor
  · intro j
    simp [Pi.single_apply]
    split <;> norm_num
  · simp [Pi.single_apply]

/-- The binary energy x₀ x₁ has a global minimum at the second pure vertex, with
nonnegative feasible first variations, yet its tangent lies above the other vertex. -/
theorem boundary_minimum_negative_tpd :
    let g : Mix 2 → ℝ := fun z => z 0 * z 1
    let x : Mix 2 := Pi.single 1 1
    x ∈ simplex 2 ∧ (∀ z ∈ simplex 2, g x ≤ g z) ∧
      (∀ z ∈ simplex 2, 0 ≤ fderiv ℝ g x (z - x)) ∧
      ∃ z ∈ simplex 2, tpd g x z < 0 := by
  intro g x
  let L : Mix 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let M : Mix 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h : fderiv ℝ g x = L := by
    have hd : HasFDerivAt g (L x • M + M x • L) x :=
      L.hasFDerivAt.fun_mul M.hasFDerivAt
    rw [hd.fderiv, show L x = 0 from rfl, show M x = 1 from rfl, zero_smul, one_smul, zero_add]
  refine ⟨vertex_mem _, ?_, ?_, Pi.single 0 1, vertex_mem _, ?_⟩
  · intro z hz
    simpa [x, g] using mul_nonneg (hz.1 0) (hz.1 1)
  · intro z hz
    rw [h, map_sub, show L x = 0 from rfl, sub_zero]
    exact hz.1 0
  · norm_num [tpd, h, L, g, x]

/-- At a relative interior point all vertex deficits of a near-optimal plane are
bounded, so the supremum over affine minorants is attained. -/
theorem supporting_plane (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    (hpos : ∀ i, 0 < x i) : ∃ p ∈ minorants g, plane p x = envelope g x := by
  obtain ⟨z, _, hz⟩ := (simplex_compact k).exists_isMinOn ⟨x, hx⟩ hg
  let u : Mix k := fun i => g (Pi.single i 1)
  let l : Mix k := fun i => u i - (plane u x - g z) / x i
  let s := minorants g ∩ {p | g z ≤ plane p x}
  have hc : IsClosed (minorants g) := by
    have h : minorants g = ⋂ y ∈ simplex k, {p | plane p y ≤ g y} := by
      ext p
      simp [minorants]
    rw [h]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by unfold plane; fun_prop) continuous_const
  have hs : IsCompact s := by
    apply (isCompact_Icc (a := l) (b := u)).of_isClosed_subset
      (hc.inter (isClosed_le continuous_const (by unfold plane; fun_prop)))
    rintro p ⟨hp, hp'⟩
    have hu : p ≤ u := by
      intro i
      simpa [u, plane, Pi.single_apply] using hp _ (vertex_mem i)
    refine ⟨fun i => ?_, hu⟩
    have h := single_le_sum (f := fun j => x j * (u j - p j))
      (fun j _ => mul_nonneg (hx.1 j) (sub_nonneg.mpr (hu j))) (mem_univ i)
    simp only [mul_sub, sum_sub_distrib] at h
    change g z ≤ plane p x at hp'
    apply sub_le_comm.mp
    rw [le_div_iff₀ (hpos i)]
    unfold plane at hp' ⊢
    linarith
  have hn : s.Nonempty := by
    refine ⟨fun _ => g z, ?_, ?_⟩
    · intro y hy
      rw [plane, ← sum_mul, hy.2, one_mul]
      exact hz hy
    · change g z ≤ plane (fun _ => g z) x
      rw [plane, ← sum_mul, hx.2, one_mul]
  obtain ⟨p, hp, hm⟩ := hs.exists_isMaxOn hn
    (show Continuous (fun q => plane q x) by unfold plane; fun_prop).continuousOn
  refine ⟨p, hp.1, le_antisymm (plane_le hp.1 hx) (plane_bound hg hx ?_)⟩
  intro q hq
  rcases le_total (g z) (plane q x) with h | h
  · exact hm (show q ∈ s from ⟨hq, h⟩)
  · exact h.trans hp.2

theorem envelope_eq_iff_support (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    (hpos : ∀ i, 0 < x i) :
    envelope g x = g x ↔ ∃ p ∈ minorants g, plane p x = g x := by
  obtain ⟨p, hp, he⟩ := supporting_plane hg hx hpos
  exact ⟨fun h => ⟨p, hp, he.trans h⟩, fun ⟨_, hq, h⟩ => envelope_of_support hg hx hq h⟩

private theorem feasible_line (hx : x ∈ simplex k) (hpos : ∀ i, 0 < x i) (hy : y ∈ simplex k) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • (y - x) ∈ simplex k := by
  filter_upwards [local_positive hpos (y - x)] with t ht
  refine ⟨fun i => (ht i).le, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, hx.2, hy.2, sub_self, mul_zero, add_zero]

/-- On the relative interior, nonnegative first variation in all feasible directions
already forces it to vanish on the tangent space. -/
theorem tpd_iff_global_min_interior (hx : x ∈ simplex k) (hpos : ∀ i, 0 < x i)
    (hs : ∀ z ∈ simplex k, 0 ≤ fderiv ℝ g x (z - x)) :
    (∀ z ∈ simplex k, 0 ≤ tpd g x z) ↔ ∀ z ∈ simplex k, g x ≤ g z := by
  apply tpd_iff_global_min
  intro z hz
  let a := fderiv ℝ g x (z - x)
  have hm : IsLocalMin (fun t : ℝ => t * a) 0 := by
    filter_upwards [feasible_line hx hpos hz] with t ht
    simpa [a] using hs _ ht
  simpa [a] using hm.hasDerivAt_eq_zero ((hasDerivAt_id' (0 : ℝ)).mul_const a)

private theorem plane_line (p x v : Mix k) (t : ℝ) :
    plane p (x + t • v) = plane p x + t * plane p v := by
  simp only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum]

/-- A touching affine minorant agrees with the derivative on all feasible chords
through a differentiable relative interior contact. -/
theorem tangent_of_support {p : Mix k} (hp : p ∈ minorants g) (he : plane p x = g x)
    (hx : x ∈ simplex k) (hpos : ∀ i, 0 < x i) (hd : DifferentiableAt ℝ g x)
    (hy : y ∈ simplex k) : fderiv ℝ g x (y - x) = plane p y - plane p x := by
  let v := y - x
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hm : IsLocalMin (fun t : ℝ => g (x + t • v) - (plane p x + t * plane p v)) 0 := by
    filter_upwards [feasible_line hx hpos hy] with t ht
    have h := hp _ ht
    rw [plane_line] at h
    simpa [v, he] using (sub_nonneg.mpr h)
  have h := hm.hasDerivAt_eq_zero
    (hh.sub (((hasDerivAt_id' (0 : ℝ)).mul_const (plane p v)).const_add (plane p x)))
  simpa only [v, one_mul, plane, Pi.sub_apply, sub_mul, sum_sub_distrib] using sub_eq_zero.mp h

theorem envelope_eq_iff_tpd (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    (hpos : ∀ i, 0 < x i) (hd : DifferentiableAt ℝ g x) :
    envelope g x = g x ↔ ∀ z ∈ simplex k, 0 ≤ tpd g x z := by
  refine ⟨fun h => tpd_nonneg_iff.mpr ?_, envelope_of_tpd hg hx⟩
  obtain ⟨p, hp, he⟩ := (envelope_eq_iff_support hg hx hpos).mp h
  intro z hz
  rw [tangent_of_support hp he hx hpos hd hz, ← he, add_sub_cancel]
  exact hp _ hz

/-- Every positively represented phase in an optimal mixture is itself stable against
further splitting, including when the overall composition lies on a face. -/
theorem optimal_phases_stable (hg : ContinuousOn g (simplex k)) {n : ℕ} {w : Mix n}
    {z : Fin n → Mix k} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hz : ∀ i, z i ∈ simplex k) (he : ∑ i, w i • z i = x)
    (ht : ∑ i, w i * g (z i) = envelope g x) (i : Fin n) :
    envelope g (z i) = g (z i) := by
  have hl (j : Fin n) (_ : j ∈ Finset.univ) :
      w j * envelope g (z j) ≤ w j * g (z j) :=
    mul_le_mul_of_nonneg_left (envelope_le hg (hz j)) (hw j).le
  have hj := (envelope_convex hg).map_sum_le (fun j _ => (hw j).le) hw1 (fun j _ => hz j)
  simp only [he, ← ht, smul_eq_mul] at hj
  exact mul_left_cancel₀ (hw i).ne'
    ((sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) hj) i (mem_univ i))

/-- A global common supporting plane fixes the equilibrium energy of the entire chord.
At differentiable interior endpoints it is tangent by `tangent_of_support`. -/
theorem common_tangent_chord (hg : ContinuousOn g (simplex k)) (hx : x ∈ simplex k)
    (hy : y ∈ simplex k) {p : Mix k} (hp : p ∈ minorants g)
    (h₁ : plane p x = g x) (h₂ : plane p y = g y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    envelope g (a • x + b • y) = a * g x + b * g y := by
  refine le_antisymm (((envelope_convex hg).2 hx hy ha hb hab).trans ?_) ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (envelope_le hg hx) ha)
      (mul_le_mul_of_nonneg_left (envelope_le hg hy) hb)
  · rw [← h₁, ← h₂]
    simpa only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum] using plane_le hp (simplex_convex hx hy ha hb hab)

private theorem binary_interior {u v : Mix 2} (hu : u ∈ simplex 2) (hv : v ∈ simplex 2)
    (hne : u ≠ v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 2) :
    0 < (a • u + b • v) i := by
  have hs := hu.2
  have ht := hv.2
  rw [Fin.sum_univ_two] at hs ht
  by_contra! h
  change a * u i + b * v i ≤ 0 at h
  have h₁ : u i = 0 := by
    have hle : a * u i ≤ 0 := by linarith [mul_nonneg hb.le (hv.1 i)]
    exact le_antisymm (nonpos_of_mul_nonpos_right hle ha) (hu.1 i)
  have h₂ : v i = 0 := by
    rw [h₁, mul_zero, zero_add] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hb) (hv.1 i)
  apply hne
  ext j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> linarith

/-- Binary demixing always admits two distinct contacts with one global supporting
line, including possible pure endpoints. No chord or differentiability is assumed. -/
theorem binary_common_tangent {g : Mix 2 → ℝ} {x : Mix 2}
    (hg : ContinuousOn g (simplex 2)) (hx : x ∈ simplex 2) (gap : envelope g x < g x) :
    ∃ (u v p : Mix 2) (a b : ℝ), u ∈ simplex 2 ∧ v ∈ simplex 2 ∧ u ≠ v ∧
      0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • u + b • v = x ∧ p ∈ minorants g ∧
      plane p u = g u ∧ plane p v = g v ∧ envelope g x = a * g u + b * g v := by
  obtain ⟨n, w, z, hn, hn', hw, hw1, hz, he, ht, _⟩ := multiphase_lowering hg hx gap
  obtain rfl : n = 2 := le_antisymm hn' hn
  rw [Fin.sum_univ_two] at hw1 he ht
  have hne : z 0 ≠ z 1 := by
    intro h
    rw [h, ← add_smul, hw1, one_smul] at he
    rw [h, ← add_mul, hw1, one_mul, he] at ht
    exact gap.ne ht.symm
  have hpos := binary_interior (hz 0) (hz 1) hne (hw 0) (hw 1)
  rw [he] at hpos
  obtain ⟨p, hp, hpx⟩ := supporting_plane hg hx hpos
  have h : w 0 * plane p (z 0) + w 1 * plane p (z 1) = w 0 * g (z 0) + w 1 * g (z 1) := by
    rw [ht, ← hpx, ← he]
    simp only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (hp _ (hz 0)) (hw 0).le
  have h₂ := mul_le_mul_of_nonneg_left (hp _ (hz 1)) (hw 1).le
  exact ⟨_, _, p, _, _, hz 0, hz 1, hne, hw 0, hw 1, hw1, he, hp,
    mul_left_cancel₀ (hw 0).ne' (by linarith),
    mul_left_cancel₀ (hw 1).ne' (by linarith), ht.symm⟩

end

noncomputable section

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open ChemicalMixture

variable {M : Type*} {k : ℕ} [ChemicalMixture M (Fin k)]

/-- Any mixture composition is admissible for the tangent-plane test. -/
theorem mixture_simplex (m : M) : moleFraction m ∈ simplex k :=
  ⟨moleFraction_nonneg m, sum_moleFraction_eq_one m⟩

/-- An excess energy evaluated at a mixture composition is the average log coefficient. -/
@[chemlib_simp] theorem mixture_excess (m : M) (g : Mix k → ℝ) :
    (∑ i, moleFraction m i * Real.log (gamma g (moleFraction m) i)) = g (moleFraction m) :=
  excess_euler g (mixture_simplex m)

/-- A tangent-plane stable mixture touches the convex envelope. -/
theorem mixture_envelope (m : M) {g : Mix k → ℝ} (hg : ContinuousOn g (simplex k))
    (h : ∀ z ∈ simplex k, 0 ≤ tpd g (moleFraction m) z) :
    envelope g (moleFraction m) = g (moleFraction m) :=
  envelope_of_tpd hg (mixture_simplex m) h

/-- With a fitted amount potential, the ideal Margules limit leaves only the mole fraction
in the activity correction to the open-system chemical potential. -/
@[chemlib_simp] theorem ideal_margules_potential (s : ThermalState) (μ₀ : Mix k)
    {G : Mix k → ℝ} {x : Mix k}
    (h : ActivityCoefficients.FitsExcess G (s.R * s.T) (gamma_margules 0) x) (i : Fin k) :
    NonidealOpenThermodynamics.reducedPotential s.R s.T μ₀ G x i =
      ChemicalPotential.chemicalPotential (μ₀ i) s.R s.T (IdealSolutionMixing.moleFraction x i) /
        (s.R * s.T) := by
  rw [NonidealOpenThermodynamics.reducedPotential_eq_activity h, gamma_margules_ideal, one_mul]

/-- Extensive excess energy for the actual sample size. -/
def sampleExcess (m : M) (g : Mix k → ℝ) : Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨totalMoles m⟩ : Quantity (base .amount)) *
    excessEnergy (molarThermalEnergyQuantity (thermalState m)) g (moleFraction m))

/-- Excess energy per sample factors into amount and the molar contribution. -/
@[chemlib_simp] theorem sampleExcess_value (m : M) (g : Mix k → ℝ) :
    (sampleExcess m g).value =
      totalMoles m * (g (moleFraction m) * ((thermalState m).R * (thermalState m).T)) := by
  unfold sampleExcess excessEnergy molarThermalEnergyQuantity gasConstantQuantity
    temperatureQuantity
  chemlib_units

end

end Chemlib.Thermodynamics.ExcessGibbsPhaseEq

noncomputable section


end
