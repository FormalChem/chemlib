/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.KatoRellich
public import Chemlib.QuantumChemistry.HydrogenSpectrum
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Self-adjoint Hamiltonians and relatively bounded perturbations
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

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace Topology ComplexConjugate
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace DenselyDefinedSymmetricOp

variable (A : DenselyDefinedSymmetricOp H)

/-- Hilbert space adjoint with its maximal domain. -/
def adjoint := A.toPMap.adjoint

/-- Vectors representing bounded functionals on the original domain. -/
def adjointDomain := A.adjoint.domain

/-- Symmetry already gives agreement of the actions, so only domains need comparison. -/
def IsSelfAdjointOp : Prop := A.adjointDomain = A.domain

/-- Symmetry places the original domain inside the adjoint domain. -/
theorem domain_le_adjointDomain : A.domain ≤ A.adjointDomain := fun x hx =>
  LinearPMap.mem_adjoint_domain_of_exists (T := A.toPMap) x
    ⟨A.op ⟨x, hx⟩, A.symmetric ⟨x, hx⟩⟩

/-- The adjoint agrees with the original operator on its domain. -/
theorem adjoint_extends (x : A.domain) :
    A.adjoint (Submodule.inclusion A.domain_le_adjointDomain x) = A.op x :=
  LinearPMap.adjoint_apply_eq (T := A.toPMap) A.dense _ (A.symmetric x)

/-- Domain equality identifies the two partial maps. -/
theorem adjoint_eq (h : A.IsSelfAdjointOp) : A.adjoint = A.toPMap :=
  LinearPMap.ext h fun x _ hx => A.adjoint_extends ⟨x, hx⟩

/-- A self-adjoint operator has closed graph. -/
theorem isSelfAdjointOp_closed (h : A.IsSelfAdjointOp) : A.IsClosedOp := by
  have hc : A.adjoint.IsClosed := LinearPMap.adjoint_isClosed (T := A.toPMap) A.dense
  rw [A.adjoint_eq h] at hc
  have he : Set.range (fun x : A.domain => (x.val, A.op x)) = A.toPMap.graph := by
    ext p
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩,
      fun ⟨x, hx, hy⟩ => ⟨x, Prod.ext hx hy⟩⟩
  rw [IsClosedOp, he]
  exact hc

private theorem shift_surj (h : A.IsSelfAdjointOp) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hb : ∀ x : A.domain, ‖x.val‖ ≤ r * ‖A.shift z x‖)
    (hi : Function.Injective (A.shift (conj z))) : Function.Surjective (A.shift z) := by
  let R := LinearMap.range (A.shift z)
  have hc : IsClosed (R : Set H) := by
    apply IsSeqClosed.isClosed
    intro u y hu hy
    choose v hv using (show ∀ n, ∃ x, A.shift z x = u n from hu)
    have hseq : CauchySeq (fun n => (v n).val) := by
      rw [Metric.cauchySeq_iff]
      intro ε he
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / r) (by positivity)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      refine (hb (v i - v j)).trans_lt ?_
      rw [map_sub, hv, hv, ← dist_eq_norm]
      exact (lt_div_iff₀' hr).mp (hN i hi j hj)
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hseq
    have ht : Tendsto (fun n => A.op (v n)) atTop (𝓝 (y + z • w)) := by
      convert hy.add (hw.const_smul z) using 1
      funext n
      rw [← hv]
      exact (sub_add_cancel _ _).symm
    obtain ⟨x, hx⟩ := (A.isSelfAdjointOp_closed h).mem_of_tendsto (hw.prodMk_nhds ht)
      (Eventually.of_forall fun n => ⟨v n, rfl⟩)
    obtain ⟨e, f⟩ := Prod.mk.inj hx
    exact ⟨x, show A.op x - z • x.val = y by rw [e, f, add_sub_cancel_right]⟩
  have : CompleteSpace R := hc.completeSpace_coe
  apply LinearMap.range_eq_top.mp
  change R = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun y hy => ?_
  have hp (x : A.domain) : ⟪conj z • y, x.val⟫_ℂ = ⟪y, A.op x⟫_ℂ := by
    have he := (R.mem_orthogonal' y).mp hy _ ⟨x, rfl⟩
    change ⟪y, A.op x - z • x.val⟫_ℂ = 0 at he
    rw [inner_sub_right, inner_smul_right] at he
    rw [inner_smul_left, starRingEnd_self_apply]
    exact (sub_eq_zero.mp he).symm
  have hm : y ∈ A.adjointDomain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := A.toPMap) y ⟨_, hp⟩
  let x : A.domain := ⟨y, (show A.adjointDomain = A.domain from h) ▸ hm⟩
  have he : A.op x = conj z • y := (A.adjoint_extends x).symm.trans
    (LinearPMap.adjoint_apply_eq (T := A.toPMap) A.dense _ hp)
  have hx : x = 0 := hi (by rw [map_zero]; exact sub_eq_zero.mpr he)
  exact show y = 0 from congrArg Subtype.val hx

private theorem of_surj (z : ℂ) (hp : Function.Surjective (A.shift z))
    (hm : Function.Surjective (A.shift (conj z))) : A.IsSelfAdjointOp := by
  refine le_antisymm (fun y hy => ?_) A.domain_le_adjointDomain
  let v : A.adjoint.domain := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hp (A.adjoint v - z • y)
  obtain ⟨w, hw⟩ := hm (x.val - y)
  suffices x.val - y = 0 by exact sub_eq_zero.mp this ▸ x.property
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine (congrArg (fun t => ⟪x.val - y, t⟫_ℂ) hw.symm).trans ?_
  have he := congrArg (fun u => ⟪u, w.val⟫_ℂ) hx
  have hv : ⟪A.adjoint v, w.val⟫_ℂ = ⟪y, A.op w⟫_ℂ :=
    LinearPMap.adjoint_isFormalAdjoint (T := A.toPMap) A.dense v w
  change ⟪A.op x - z • x.val, w.val⟫_ℂ = ⟪A.adjoint v - z • y, w.val⟫_ℂ at he
  rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, A.symmetric, hv] at he
  change ⟪x.val - y, A.op w - conj z • w.val⟫_ℂ = 0
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
  exact sub_eq_zero.mpr he

/-- Von Neumann's criterion at any pair of opposite nonzero imaginary shifts. -/
theorem isSelfAdjointOp_iff_surjective_shifts {μ : ℝ} (hμ : μ ≠ 0) :
    A.IsSelfAdjointOp ↔ Function.Surjective (A.shift (μ * Complex.I)) ∧
      Function.Surjective (A.shift (-(μ * Complex.I))) := by
  constructor
  · intro h
    have hs (z : ℂ) (hz : z.im ≠ 0) := A.shift_surj h z (inv_pos.mpr (abs_pos.mpr hz))
      (A.inverse_bound hz) (A.shift_injective (by simpa using hz))
    exact ⟨hs _ (by simpa using hμ), hs _ (by simpa using hμ)⟩
  · exact fun ⟨hp, hm⟩ => A.of_surj _ hp (by simpa using hm)

variable {A} {B : DenselyDefinedSymmetricOp H} {a b c d : ℝ}

/-- Kato–Rellich preserves the full adjoint domain and closedness. -/
theorem kato_rellich_selfAdjoint (hA : A.IsSelfAdjointOp) (h : A.IsRelativelyBounded B a b) :
    (A.perturb B h.dom).IsSelfAdjointOp ∧ (A.perturb B h.dom).adjointDomain = A.domain ∧
      (A.perturb B h.dom).IsClosedOp := by
  obtain ⟨μ, hμ⟩ := exists_gt (b / (1 - a))
  have hn := (div_nonneg h.intercept (sub_pos.mpr h.small).le).trans_lt hμ
  obtain ⟨hp, hm⟩ := (A.isSelfAdjointOp_iff_surjective_shifts hn.ne').mp hA
  have ht := ((A.perturb B h.dom).isSelfAdjointOp_iff_surjective_shifts hn.ne').mpr
    (kato_rellich h hμ hp hm)
  exact ⟨ht, ht, isSelfAdjointOp_closed _ ht⟩

private theorem growth (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ n, u (n + 1) ^ 2 ≤ u n * u (n + 2))
    {C r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, u n ≤ C * r ^ n) : u 1 ≤ r * u 0 := by
  by_contra! h
  have h1 := (mul_nonneg hr (hu 0)).trans_lt h
  have h0 : 0 < u 0 := (hu 0).lt_of_ne' fun he => by
    have hh := hs 0
    rw [he, zero_mul] at hh
    exact (not_lt_of_ge hh) (sq_pos_of_pos h1)
  let q := u 1 / u 0
  have hq : r < q := (lt_div_iff₀ h0).mpr h
  have hp := hr.trans_lt hq
  have step (n : ℕ) : 0 < u n ∧ q * u n ≤ u (n + 1) := by
    induction n with
    | zero => exact ⟨h0, (div_mul_cancel₀ _ h0.ne').le⟩
    | succ n ih =>
      have hn := (mul_pos hp ih.1).trans_le ih.2
      refine ⟨hn, le_of_mul_le_mul_left ?_ ih.1⟩
      calc
        _ = q * u n * u (n + 1) := by ring
        _ ≤ u (n + 1) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih.2 hn.le
        _ ≤ _ := hs n
  have lower (n : ℕ) : u 0 * q ^ n ≤ u n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih hp.le).trans ((mul_comm _ _).le.trans (step n).2)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hp.le)
    ((div_lt_one hp).mpr hq)).const_mul C
  rw [mul_zero] at ht
  apply h0.not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hp n)]
  exact (lower n).trans (hb n)

private theorem sqrt_pair (K : H →L[ℂ] H) (hk : 0 ≤ K) (x y : H) :
    ⟪CFC.sqrt K x, CFC.sqrt K y⟫_ℂ = ⟪K x, y⟫_ℂ := by
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.sqrt_nonneg K)).isSelfAdjoint.isSymmetric
  have he : CFC.sqrt K (CFC.sqrt K x) = K x :=
    DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self K hk) x
  rw [← he]
  exact (hs _ _).symm

/-- Reid's estimate in the seminorm induced by a positive intertwining operator. -/
theorem reid_bound (K F : H →L[ℂ] H) (hk : 0 ≤ K)
    (hf : ∀ y z, ⟪K y, F z⟫_ℂ = ⟪F y, K z⟫_ℂ) (y : H) :
    ‖CFC.sqrt K (F y)‖ ≤ ‖F‖ * ‖CFC.sqrt K y‖ := by
  let S := CFC.sqrt K
  let v (n : ℕ) := F^[n] y
  have hv (n : ℕ) : v (n + 1) = F (v n) := Function.iterate_succ_apply' _ _ _
  have hs (n : ℕ) : ‖S (v (n + 1))‖ ^ 2 ≤ ‖S (v n)‖ * ‖S (v (n + 2))‖ := by
    have he : ⟪S (v n), S (v (n + 2))⟫_ℂ = ⟪S (v (n + 1)), S (v (n + 1))⟫_ℂ := by
      rw [sqrt_pair K hk, sqrt_pair K hk, hv (n + 1), hf, ← hv n]
      exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp hk).isSelfAdjoint.isSymmetric _ _).symm
    have ht := re_inner_le_norm (𝕜 := ℂ) (S (v n)) (S (v (n + 2)))
    rwa [he, inner_self_eq_norm_sq] at ht
  apply growth (fun n => ‖S (v n)‖) (fun _ => norm_nonneg _) hs (norm_nonneg F)
    (C := ‖S‖ * ‖y‖)
  intro n
  have hb : ‖v n‖ ≤ ‖y‖ * ‖F‖ ^ n := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [hv, pow_succ', mul_left_comm]
      exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  rw [mul_assoc]
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- A lower bound for the quadratic form on the operator domain. -/
def LowerBound (A : DenselyDefinedSymmetricOp H) (c : ℝ) : Prop :=
  ∀ x : A.domain, c * ‖x.val‖ ^ 2 ≤ (⟪x.val, A.op x⟫_ℂ).re

private theorem shift_form (A : DenselyDefinedSymmetricOp H) (t : ℝ) (x : A.domain) :
    ⟪x.val, A.shift t x⟫_ℂ = ⟪x.val, A.op x⟫_ℂ - t * (‖x.val‖ : ℂ) ^ 2 := by
  change ⟪x.val, A.op x - (t : ℂ) • x.val⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl

private theorem coercive (hc : A.LowerBound c) (x : A.domain) (d : ℝ) :
    d * ‖x.val‖ ^ 2 ≤ (⟪x.val, A.shift ((c - d : ℝ) : ℂ) x⟫_ℂ).re := by
  rw [shift_form, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  linarith [hc x]

private theorem inverse_est (hc : A.LowerBound c) (hd : 0 < d) (x : A.domain) :
    ‖x.val‖ ≤ d⁻¹ * ‖A.shift ((c - d : ℝ) : ℂ) x‖ := by
  rw [le_inv_mul_iff₀ hd]
  by_cases hx : x.val = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rw [← mul_left_comm, ← sq]
  exact (coercive hc x d).trans (re_inner_le_norm (𝕜 := ℂ) _ _)

/-- Below the lower bound the real shift is bijective. -/
theorem real_shift_bijective (hA : A.IsSelfAdjointOp) (hc : A.LowerBound c) (hd : 0 < d) :
    Function.Bijective (A.shift ((c - d : ℝ) : ℂ)) := by
  have hi : Function.Injective (A.shift ((c - d : ℝ) : ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he := inverse_est hc hd x
    rw [hx, norm_zero, mul_zero] at he
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  exact ⟨hi, A.shift_surj hA _ (inv_pos.mpr hd) (inverse_est hc hd)
    (by rwa [Complex.conj_ofReal])⟩

/-- Relative size of the original operator compared with the real shift. -/
theorem op_le_real_shift (hc : A.LowerBound c) (hd : 0 < d) (x : A.domain) :
    ‖A.op x‖ ≤ max 1 (|c| / d) * ‖A.shift ((c - d : ℝ) : ℂ) x‖ := by
  let T := A.shift ((c - d : ℝ) : ℂ)
  have hx : ‖x.val‖ ≤ d⁻¹ * ‖T x‖ := inverse_est hc hd x
  rcases le_total d c with h | h
  · have he : A.op x = T x + ((c - d : ℝ) : ℂ) • x.val := (sub_add_cancel _ _).symm
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h))).trans ?_
    calc
      _ = c / d * ‖T x‖ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (le_abs_self c) hd.le).trans (le_max_right _ _))
        (norm_nonneg _)
  have hsq : ‖A.op x‖ ^ 2 ≤ ‖T x‖ ^ 2 + (c ^ 2 - d ^ 2) * ‖x.val‖ ^ 2 := by
    change _ ≤ ‖A.op x - ((c - d : ℝ) : ℂ) • x.val‖ ^ 2 + _
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, A.symmetric, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.re_to_complex, Complex.re_ofReal_mul]
    linarith only [mul_le_mul_of_nonneg_left (hc x) (sub_nonneg.mpr h)]
  have h1 : 1 ≤ max 1 (|c| / d) := le_max_left _ _
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans h1) (norm_nonneg _))
  rw [mul_pow]
  refine hsq.trans ?_
  rcases le_total (c ^ 2) (d ^ 2) with he | he
  · refine (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg _))).trans ?_
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
  have hu := pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he))).trans ?_
  calc
    _ = (|c| / d) ^ 2 * ‖T x‖ ^ 2 := by rw [div_pow, sq_abs]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (sq_nonneg _)

private theorem contraction_lt (h : A.IsRelativelyBounded B a b)
    (hd : max (b / (1 - a)) (a * |c| + b) < d) :
    a * max 1 (|c| / d) + b / d < 1 := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hd
  have hp := (div_nonneg h.intercept (sub_pos.mpr h.small).le).trans_lt h₁
  rcases le_total (|c| / d) 1 with he | he
  · rw [max_eq_left he, mul_one, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr h.small)).mp h₁
  rw [max_eq_right he, ← mul_div_assoc, ← add_div, div_lt_one hp]
  exact h₂

/-- Positive inverse and bounded perturbation composed with it, with both norm estimates. -/
theorem real_resolvent (hA : A.IsSelfAdjointOp) (hc : A.LowerBound c)
    (h : A.IsRelativelyBounded B a b) (hd : max (b / (1 - a)) (a * |c| + b) < d) :
    ∃ K F : H →L[ℂ] H, 0 ≤ K ∧ IsSelfAdjoint K ∧ ‖K‖ ≤ d⁻¹ ∧
      ‖F‖ ≤ a * max 1 (|c| / d) + b / d ∧ ‖F‖ < 1 ∧
      (∀ x : A.domain, K (A.shift ((c - d : ℝ) : ℂ) x) = x.val) ∧
      (∀ x : A.domain, F (A.shift ((c - d : ℝ) : ℂ) x) = B.op (Submodule.inclusion h.dom x)) ∧
      ∀ y z, ⟪K y, F z⟫_ℂ = ⟪F y, K z⟫_ℂ := by
  have hp := (div_nonneg h.intercept (sub_pos.mpr h.small).le).trans_lt
    ((le_max_left _ _).trans_lt hd)
  let e := LinearEquiv.ofBijective _ (real_shift_bijective hA hc hp)
  let k := A.domain.subtype.comp e.symm.toLinearMap
  have hk (y : H) : ‖k y‖ ≤ d⁻¹ * ‖y‖ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    change ‖(e.symm (e x)).val‖ ≤ _
    rw [e.symm_apply_apply]
    exact inverse_est hc hp x
  let K := k.mkContinuous _ hk
  have ke (x : A.domain) : K (e x) = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  have kp : 0 ≤ K := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [ke]
    refine ⟨Complex.ext rfl ?_, (mul_nonneg hp.le (sq_nonneg _)).trans (coercive hc x d)⟩
    change 0 = (⟪x.val, A.shift ((c - d : ℝ) : ℂ) x⟫_ℂ).im
    rw [shift_form, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_im,
      Complex.ofReal_im, A.expectation_real, sub_zero]
  let f := (B.op.comp (Submodule.inclusion h.dom)).comp e.symm.toLinearMap
  let r := a * max 1 (|c| / d) + b / d
  have hf (y : H) : ‖f y‖ ≤ r * ‖y‖ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    refine (h.bound x).trans ?_
    unfold r
    rw [add_mul, mul_assoc, div_eq_mul_inv b, mul_assoc b]
    exact add_le_add (mul_le_mul_of_nonneg_left (op_le_real_shift hc hp x) h.nonneg)
      (mul_le_mul_of_nonneg_left (inverse_est hc hp x) h.intercept)
  let F := f.mkContinuous _ hf
  have fe (x : A.domain) : F (e x) = B.op (Submodule.inclusion h.dom x) :=
    congrArg (fun u => B.op (Submodule.inclusion h.dom u)) (e.symm_apply_apply x)
  have hr : 0 ≤ r := add_nonneg
    (mul_nonneg h.nonneg (zero_le_one.trans (le_max_left _ _))) (div_nonneg h.intercept hp.le)
  have hb := F.opNorm_le_bound hr hf
  refine ⟨K, F, kp, (ContinuousLinearMap.nonneg_iff_isPositive.mp kp).isSelfAdjoint,
    K.opNorm_le_bound (by positivity) hk, hb, hb.trans_lt (contraction_lt h hd), ke, fe, ?_⟩
  intro y z
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [ke, ke, fe, fe]
  exact (B.symmetric (Submodule.inclusion h.dom x) (Submodule.inclusion h.dom w)).symm

private theorem reid_form (K F : H →L[ℂ] H) (hk : 0 ≤ K) (hn : ‖F‖ < 1)
    (hf : ∀ y z, ⟪K y, F z⟫_ℂ = ⟪F y, K z⟫_ℂ) (y : H) :
    0 ≤ (⟪K y, y + F y⟫_ℂ).re := by
  let S := CFC.sqrt K
  have hb : -(⟪S y, S (F y)⟫_ℂ).re ≤ ‖S y‖ * (‖F‖ * ‖S y‖) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (reid_bound K F hk hf y) (norm_nonneg _))))
  rw [inner_add_right, ← sqrt_pair K hk, ← sqrt_pair K hk, Complex.add_re]
  change 0 ≤ RCLike.re ⟪S y, S y⟫_ℂ + (⟪S y, S (F y)⟫_ℂ).re
  rw [inner_self_eq_norm_sq]
  refine (mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg ‖S y‖)).trans ?_
  linarith only [hb]

private theorem lower_aux (hA : A.IsSelfAdjointOp) (hc : A.LowerBound c)
    (h : A.IsRelativelyBounded B a b) (hd : max (b / (1 - a)) (a * |c| + b) < d) :
    (A.perturb B h.dom).LowerBound (c - d) := by
  obtain ⟨K, F, hk, _, _, _, hn, ke, fe, hf⟩ := real_resolvent hA hc h hd
  intro x
  have hb := reid_form K F hk hn hf (A.shift ((c - d : ℝ) : ℂ) x)
  rw [ke, fe] at hb
  have he : A.shift ((c - d : ℝ) : ℂ) x + B.op (Submodule.inclusion h.dom x) =
      (A.perturb B h.dom).shift ((c - d : ℝ) : ℂ) x := by
    change A.op x - ((c - d : ℝ) : ℂ) • x.val + B.op (Submodule.inclusion h.dom x) =
      A.op x + B.op (Submodule.inclusion h.dom x) - ((c - d : ℝ) : ℂ) • x.val
    abel
  rw [he, shift_form, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.ofReal_re] at hb
  exact sub_nonneg.mp hb

/-- Kato–Rellich form bound, obtained by approaching the threshold from above. -/
theorem kato_rellich_lower_bound (hA : A.IsSelfAdjointOp) (hc : A.LowerBound c)
    (h : A.IsRelativelyBounded B a b) :
    (A.perturb B h.dom).LowerBound (c - max (b / (1 - a)) (a * |c| + b)) := by
  intro x
  let r := max (b / (1 - a)) (a * |c| + b)
  have ht : Tendsto (fun d : ℝ => (c - d) * ‖x.val‖ ^ 2) (𝓝[>] r)
      (𝓝 ((c - r) * ‖x.val‖ ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _
  exact le_of_tendsto ht (mem_of_superset self_mem_nhdsWithin fun _ hd =>
    lower_aux hA hc h hd x)

/-- Subtract a real scalar without changing the domain. -/
def realShift (A : DenselyDefinedSymmetricOp H) (t : ℝ) : DenselyDefinedSymmetricOp H where
  domain := A.domain
  dense := A.dense
  op := A.shift t
  symmetric x y := by
    change ⟪A.op x - (t : ℂ) • x.val, y.val⟫_ℂ = ⟪x.val, A.op y - (t : ℂ) • y.val⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, A.symmetric]

/-- Real shifts preserve self-adjointness. -/
theorem realShift_selfAdjoint (hA : A.IsSelfAdjointOp) (t : ℝ) :
    (A.realShift t).IsSelfAdjointOp := by
  let T := A.realShift t
  refine le_antisymm (fun y hy => ?_) T.domain_le_adjointDomain
  change y ∈ A.domain
  rw [← show A.adjointDomain = A.domain from hA]
  let v : T.adjoint.domain := ⟨y, hy⟩
  apply LinearPMap.mem_adjoint_domain_of_exists (T := A.toPMap)
  refine ⟨T.adjoint v + (t : ℂ) • y, fun x => ?_⟩
  have he : ⟪T.adjoint v, x.val⟫_ℂ = ⟪y, A.op x - (t : ℂ) • x.val⟫_ℂ :=
    LinearPMap.adjoint_isFormalAdjoint (T := T.toPMap) T.dense v x
  rw [inner_add_left, he, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, sub_add_cancel]
  rfl

/-- Full-domain symmetric operators are self-adjoint. -/
theorem of_domain_top (ht : A.domain = ⊤) : A.IsSelfAdjointOp :=
  le_antisymm (ht.symm ▸ (le_top : A.adjointDomain ≤ ⊤)) A.domain_le_adjointDomain

end DenselyDefinedSymmetricOp

open DenselyDefinedSymmetricOp QuantumHamiltonianSystem

/-- Bounded Hamiltonians have full adjoint domain. -/
theorem boundedSystem_selfAdjoint (T : selfAdjoint (H →L[ℂ] H)) :
    (op (boundedSystem T)).IsSelfAdjointOp := of_domain_top rfl

/-- A Hermitian matrix on the full coordinate space is self-adjoint. -/
theorem MatrixSystem.observable_selfAdjoint {n : ℕ} (M : MatrixSystem n) :
    M.observable.IsSelfAdjointOp := of_domain_top rfl

namespace Diagonal

/-- Testing the adjoint against each coordinate recovers the maximal multiplier domain. -/
theorem observable_selfAdjoint (w : ℕ → ℝ) : (observable w).IsSelfAdjointOp := by
  let A := observable w
  refine le_antisymm (fun y hy => ?_) A.domain_le_adjointDomain
  let v : A.adjoint.domain := ⟨y, hy⟩
  change y ∈ (multiplier w).domain
  rw [mem_domain_iff]
  suffices (fun n => (w n : ℂ) * y n) = ⇑(A.adjoint v) by rw [this]; exact lp.memℓp _
  funext n
  let e : Space := lp.single 2 n (1 : ℂ)
  have he : (fun k => (w k : ℂ) * e k) = ⇑((w n : ℂ) • e) := by
    funext k
    change (w k : ℂ) * e k = (w n : ℂ) * e k
    by_cases hk : k = n
    · rw [hk]
    · rw [show e k = 0 from lp.single_apply_ne 2 n _ hk, mul_zero, mul_zero]
  have hm : e ∈ (multiplier w).domain := by
    rw [mem_domain_iff, he]
    exact lp.memℓp _
  let x : A.domain := ⟨e, hm⟩
  have hx : A.op x = (w n : ℂ) • e := lp.ext he
  have hp : ⟪A.op x, y⟫_ℂ = ⟪e, A.adjoint v⟫_ℂ :=
    (LinearPMap.adjoint_isFormalAdjoint (T := A.toPMap) A.dense).symm x v
  rw [hx, inner_smul_left, Complex.conj_ofReal] at hp
  simpa [e, lp.inner_single_left, RCLike.inner_apply] using hp

/-- The unbounded oscillator is self-adjoint on the maximal domain. -/
theorem oscillatorSystem_selfAdjoint : (op oscillatorSystem).IsSelfAdjointOp :=
  observable_selfAdjoint oscillator

/-- Hydrogen shell energies define a self-adjoint Hamiltonian. -/
theorem shellSystem_selfAdjoint (atom : Hydrogen.Atom) :
    (op (shellSystem atom)).IsSelfAdjointOp := observable_selfAdjoint (shellLevels atom)

end Diagonal

/-- A semibounded self-adjoint Hamiltonian with a relatively small symmetric perturbation. -/
structure PerturbedHamiltonian (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Reference operator. -/
  A : DenselyDefinedSymmetricOp H
  /-- Perturbation. -/
  B : DenselyDefinedSymmetricOp H
  /-- Relative slope. -/
  a : ℝ
  /-- Relative intercept. -/
  b : ℝ
  /-- Lower bound of the reference form. -/
  c : ℝ
  /-- Self-adjointness on the reference domain. -/
  selfAdjoint : A.IsSelfAdjointOp
  /-- Form estimate on the reference domain. -/
  lower : A.LowerBound c
  /-- Relative estimate with slope strictly less than one. -/
  relative : A.IsRelativelyBounded B a b

instance : QuantumHamiltonianSystem (PerturbedHamiltonian H) H where
  op q := q.A.perturb q.B q.relative.dom
  energyLowerBound q := q.c - max (q.b / (1 - q.a)) (q.a * |q.c| + q.b)
  lowerBound q x := by
    rw [(q.A.perturb q.B q.relative.dom).symmetric x x]
    exact kato_rellich_lower_bound q.selfAdjoint q.lower q.relative x

/-- The perturbed system is self-adjoint on the reference domain. -/
theorem PerturbedHamiltonian.op_selfAdjoint (q : PerturbedHamiltonian H) :
    (op q).IsSelfAdjointOp := (kato_rellich_selfAdjoint q.selfAdjoint q.relative).1

namespace QuantumHamiltonianSystem
section

open Chemlib.Foundations.Units

variable {Q : Type*} [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- The system certificate in the quadratic form convention. -/
theorem form_lower_bound : (op q).LowerBound (energyLowerBound q) := by
  intro u
  rw [← (op q).symmetric u u]
  exact lowerBound q u

/-- Below the certified energy, a self-adjoint system has an everywhere defined inverse. -/
theorem bijective_below_energyLowerBound (h : (op q).IsSelfAdjointOp) {t : ℝ}
    (ht : t < energyLowerBound q) :
    Function.Bijective ((op q).shift t) := by
  simpa only [sub_sub_cancel] using
    real_shift_bijective h (form_lower_bound q) (sub_pos.mpr ht)

/-- Changing the reference energy translates the form bound by the same amount. -/
theorem shifted_lower_bound (t : ℝ) :
    ((op q).realShift t).LowerBound (energyLowerBound q - t) := by
  intro (u : (op q).domain)
  change _ ≤ (⟪u.val, (op q).shift t u⟫_ℂ).re
  rw [shift_form, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re,
    Complex.ofReal_re, sub_mul]
  linarith only [form_lower_bound q u]

/-- Trial energy measured relative to a reference energy. -/
def shiftedEnergy (e : Quantity Energy) : Quantity Energy :=
  ⟨(⟪x.val, (op q).shift e.value x⟫_ℂ).re / ‖x.val‖ ^ 2⟩

/-- A uniform energy shift subtracts the reference quantity from each trial energy. -/
theorem shiftedEnergy_eq (hx : x.val ≠ 0) (e : Quantity Energy) :
    shiftedEnergy q x e = (⟨rayleigh q x⟩ : Quantity Energy) - e := by
  apply Quantity.ext
  change (⟪x.val, (op q).shift e.value x⟫_ℂ).re / ‖x.val‖ ^ 2 = rayleigh q x - e.value
  rw [shift_form, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re,
    Complex.ofReal_re, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
  rfl

/-- Transition energies are independent of the chosen reference. -/
theorem shiftedEnergy_sub (hx : x.val ≠ 0) (hy : y.val ≠ 0) (e : Quantity Energy) :
    shiftedEnergy q y e - shiftedEnergy q x e = transitionEnergy q x y := by
  rw [shiftedEnergy_eq q y hy, shiftedEnergy_eq q x hx]
  apply Quantity.ext
  exact sub_sub_sub_cancel_right _ _ _

end

section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- A uniform shift leaves the ordinary frequency of a spectral line unchanged. -/
@[chemlib_simp] theorem shifted_frequency
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x y : (op q).domain) (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (e : Quantity Energy) (p : PlanckConstant) :
    Quantity.cast (by dim_eq : Energy - Chemlib.Foundations.Units.Action = Frequency)
      ((shiftedEnergy q y e - shiftedEnergy q x e) / planckQuantity p) =
        bohrFrequency q x y p := by
  rw [shiftedEnergy_sub q x y hx hy]
  rfl

/-- Reference shifts preserve the coherent Planck relation. -/
theorem shifted_gap_units {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)
    (hx : x.val ≠ 0) (hy : y.val ≠ 0) (e : Quantity Energy) (p : PlanckConstant)
    (s : UnitScale) : toUnits s (shiftedEnergy q y e - shiftedEnergy q x e) =
      toUnits s (planckQuantity p) * toUnits s (bohrFrequency q x y p) := by
  rw [shiftedEnergy_sub q x y hx hy, bohr_relation q x y p]
  chemlib_units

end
end QuantumHamiltonianSystem

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.QuantumChemistry.Operators
