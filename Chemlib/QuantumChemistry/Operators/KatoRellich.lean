module
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass

public import Chemlib.QuantumChemistry.Operators.Unbounded
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Relative perturbations of symmetric operators

For relative bound `a < 1`, `closed_perturb` preserves closedness and `kato_rellich`
preserves surjectivity of both shifts at `±iμ` for `μ > b / (1 - a)`. These results
neither identify adjoint domains nor establish self-adjointness here.

## ModelAssumptions

- **Premise structure** `IsRelativelyBounded` bounds the perturbation on the original domain.
- **Physical idealizations** Symmetric operators act on dense domains in a complex Hilbert space.
- **Validity regime** The relative slope lies in [0, 1), and the intercept is nonnegative.
- **Failure modes** At slope one the reverse graph estimate loses its positive denominator.
- **Regime-independent results** The shift norm identity uses symmetry alone.
-/
@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp

open scoped InnerProductSpace Topology
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A B : DenselyDefinedSymmetricOp H) {a b : ℝ}

/-- Relative bound strictly below one, with nonnegative constant term. -/
structure IsRelativelyBounded (a b : ℝ) : Prop where
  /-- The sum retains the unperturbed domain. -/
  dom : A.domain ≤ B.domain
  /-- Nonnegative slope. -/
  nonneg : 0 ≤ a
  /-- Strict smallness. -/
  small : a < 1
  /-- Nonnegative intercept. -/
  intercept : 0 ≤ b
  /-- Pointwise relative bound. -/
  bound : ∀ x : A.domain,
    ‖B.op (Submodule.inclusion dom x)‖ ≤ a * ‖A.op x‖ + b * ‖(x : H)‖

/-- The zero perturbation on the full complex line has relative bound zero. -/
theorem zero_relative_bound :
    ∃ T : DenselyDefinedSymmetricOp ℂ, T.IsRelativelyBounded T 0 0 := by
  let T : DenselyDefinedSymmetricOp ℂ :=
    ⟨⊤, by simp, 0, by intros; simp⟩
  exact ⟨T, le_rfl, le_rfl, zero_lt_one, le_rfl, fun x => by simp [T]⟩

/-- Symmetric sum on the smaller domain. -/
abbrev perturb (d : A.domain ≤ B.domain) : DenselyDefinedSymmetricOp H where
  domain := A.domain
  dense := A.dense
  op := A.op + B.op.comp (Submodule.inclusion d)
  symmetric x y := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    exact congrArg₂ (· + ·) (A.symmetric x y)
      (B.symmetric (Submodule.inclusion d x) (Submodule.inclusion d y))

/-- The shifted partial map on its original domain. -/
def shift (z : ℂ) : A.domain →ₗ[ℂ] H := A.op - z • A.domain.subtype

/-- Exact Pythagorean resolvent identity. -/
theorem shift_sq (z : ℂ) (x : A.domain) :
    ‖A.shift z x‖ ^ 2 = ‖A.shift z.re x‖ ^ 2 + z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
  have h : (⟪A.op x, (x : H)⟫_ℂ).im = 0 := by
    rw [A.symmetric]
    exact A.expectation_real x
  change ‖A.op x - z • (x : H)‖ ^ 2 =
    ‖A.op x - (z.re : ℂ) • (x : H)‖ ^ 2 + _
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [inner_smul_right, norm_smul, mul_pow, Complex.sq_norm, Complex.normSq_apply,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, RCLike.re_to_complex, h]
  ring

/-- Inverse estimate on the range of any nonreal shift. -/
theorem inverse_bound {z : ℂ} (hz : z.im ≠ 0) (x : A.domain) :
    ‖(x : H)‖ ≤ |z.im|⁻¹ * ‖A.shift z x‖ := by
  rw [le_inv_mul_iff₀ (abs_pos.mpr hz)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, sq_abs, shift_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A nonreal shift is one-to-one. -/
theorem shift_injective {z : ℂ} (hz : z.im ≠ 0) : Function.Injective (A.shift z) := by
  intro x y h
  have g := A.inverse_bound hz (x - y)
  rw [map_sub, h, sub_self, norm_zero, mul_zero] at g
  exact sub_eq_zero.mp (Subtype.ext (norm_le_zero_iff.mp g))

/-- Graph norm dominates the state norm. -/
theorem state_bound (x : A.domain) : ‖(x : H)‖ ≤ A.graphNorm x :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- Comparison with the sum norm. -/
theorem graph_upper (x : A.domain) : A.graphNorm x ≤ ‖(x : H)‖ + ‖A.op x‖ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg (x : H)) (norm_nonneg (A.op x))]⟩

variable {A B}

/-- Forward graph estimate. -/
theorem graph_forward (h : A.IsRelativelyBounded B a b) (x : A.domain) :
    (A.perturb B h.dom).graphNorm x ≤ (2 + a + b) * A.graphNorm x := by
  refine ((A.perturb B h.dom).graph_upper x).trans ?_
  change ‖(x : H)‖ + ‖A.op x + B.op (Submodule.inclusion h.dom x)‖ ≤ _
  have hx := A.state_bound x
  have hy := A.norm_op_le_graphNorm x
  linarith [norm_add_le (A.op x) (B.op (Submodule.inclusion h.dom x)), h.bound x,
    mul_le_mul_of_nonneg_left hx h.intercept, mul_le_mul_of_nonneg_left hy h.nonneg]

/-- Reverse estimate, with strictly positive left coefficient. -/
theorem graph_reverse (h : A.IsRelativelyBounded B a b) (x : A.domain) :
    (1 - a) * A.graphNorm x ≤ (2 + b) * (A.perturb B h.dom).graphNorm x := by
  let T := A.perturb B h.dom
  have hx : ‖(x : H)‖ ≤ T.graphNorm x := T.state_bound x
  have hy : ‖A.op x + B.op (Submodule.inclusion h.dom x)‖ ≤ T.graphNorm x :=
    T.norm_op_le_graphNorm x
  have ht := norm_sub_le (A.op x + B.op (Submodule.inclusion h.dom x))
    (B.op (Submodule.inclusion h.dom x))
  rw [add_sub_cancel_right] at ht
  change _ ≤ (2 + b) * T.graphNorm x
  linarith [h.bound x, mul_le_mul_of_nonneg_left hx h.intercept,
    mul_nonneg h.nonneg (norm_nonneg (x : H)),
    mul_le_mul_of_nonneg_left (A.graph_upper x) (sub_nonneg.mpr h.small.le)]


/-- Stability of graph closedness under a relatively small symmetric perturbation. -/
theorem closed_perturb (h : A.IsRelativelyBounded B a b) (hc : A.IsClosedOp) :
    (A.perturb B h.dom).IsClosedOp := by
  let T := A.perturb B h.dom
  apply IsSeqClosed.isClosed
  intro u y hu hy
  choose v hv using hu
  have hx : Tendsto (fun n => (v n : H)) atTop (𝓝 y.1) := by
    simpa only [← funext hv] using hy.fst_nhds
  have ht : Tendsto (fun n => T.op (v n)) atTop (𝓝 y.2) := by
    simpa only [← funext hv] using hy.snd_nhds
  have ha : 0 < 1 - a := sub_pos.mpr h.small
  have hb : 0 < 2 + b := by linarith [h.intercept]
  have c : CauchySeq (fun n => A.op (v n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    let δ := (1 - a) * ε / (2 + b) / 2
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq δ hd
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hd
    refine ⟨max N M, fun n hn => ?_⟩
    have h₁ := hN n (by omega) (max N M) (by omega)
    have h₂ := hM n (by omega) (max N M) (by omega)
    rw [dist_eq_norm] at h₁ h₂ ⊢
    let w : A.domain := v n - v (max N M)
    have hg : T.graphNorm w < (1 - a) * ε / (2 + b) := by
      apply (T.graph_upper w).trans_lt
      change ‖(v n : H) - (v (max N M) : H)‖ + ‖T.op (v n - v (max N M))‖ < _
      rw [map_sub]
      unfold δ at h₁ h₂
      linarith
    rw [← map_sub]
    apply lt_of_mul_lt_mul_left _ ha.le
    exact (mul_le_mul_of_nonneg_left (A.norm_op_le_graphNorm w) ha.le).trans_lt
      ((graph_reverse h w).trans_lt ((lt_div_iff₀' hb).mp hg))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete c
  obtain ⟨x, he⟩ := hc.mem_of_tendsto (hx.prodMk_nhds hz)
    (Eventually.of_forall fun n => ⟨v n, rfl⟩)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  rw [← h₁] at hx
  rw [← h₂] at hz
  have hs : Tendsto (fun n => T.op (v n)) atTop (𝓝 (T.op x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := (((hx.sub (tendsto_const_nhds (x := (x : H)))).norm.pow 2).add
      ((hz.sub (tendsto_const_nhds (x := A.op x))).norm.pow 2)).sqrt.const_mul (2 + a + b)
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero,
      mul_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    rw [← map_sub]
    refine (T.norm_op_le_graphNorm _).trans ((graph_forward h _).trans ?_)
    simp [graphNorm]
  exact ⟨x, Prod.ext h₁ (tendsto_nhds_unique hs ht)⟩

/-- Neumann inversion in the Banach algebra of bounded endomorphisms. -/
theorem neumann (F : H →L[ℂ] H) (hF : ‖F‖ < 1) :
    Function.Surjective (fun x => x + F x) := by
  let u := Units.oneSub (-F) (by rwa [norm_neg])
  intro y
  refine ⟨u.inv y, ?_⟩
  have e := DFunLike.congr_fun u.val_inv y
  rw [mul_apply_eq_comp] at e
  change ((1 : H →L[ℂ] H) - -F) _ = _ at e
  simpa only [sub_neg_eq_add, add_apply, one_apply_eq_self] using e

/-- On the imaginary axis the relative estimate gives a bounded contraction after
composition with the resolvent. -/
theorem resolvent_contraction (h : A.IsRelativelyBounded B a b) {z : ℂ} (hr : z.re = 0)
    (hi : b / (1 - a) < |z.im|) (hs : Function.Surjective (A.shift z)) :
    ∃ F : H →L[ℂ] H, ‖F‖ < 1 ∧
      ∀ x : A.domain, F (A.shift z x) = B.op (Submodule.inclusion h.dom x) := by
  have ha := sub_pos.mpr h.small
  have hp := lt_of_le_of_lt (div_nonneg h.intercept ha.le) hi
  have hz := abs_pos.mp hp
  let e := LinearEquiv.ofBijective (A.shift z) ⟨A.shift_injective hz, hs⟩
  let f := (B.op.comp (Submodule.inclusion h.dom)).comp e.symm.toLinearMap
  let c := a + b / |z.im|
  have bound (y : H) : ‖f y‖ ≤ c * ‖y‖ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have hx : ‖A.op x‖ ≤ ‖A.shift z x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [shift_sq, hr]
      simp [shift, mul_nonneg, sq_nonneg]
    refine (h.bound x).trans ?_
    change _ ≤ c * ‖A.shift z x‖
    unfold c
    rw [add_mul, div_eq_mul_inv, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hx h.nonneg)
      (mul_le_mul_of_nonneg_left (A.inverse_bound hz x) h.intercept)
  let F := f.mkContinuous c bound
  have hc : 0 ≤ c := add_nonneg h.nonneg (div_nonneg h.intercept hp.le)
  refine ⟨F, (F.opNorm_le_bound hc bound).trans_lt ?_, fun x => ?_⟩
  · unfold c
    rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ ha).mp hi
  · change B.op (Submodule.inclusion h.dom (e.symm (e x))) = _
    rw [e.symm_apply_apply]

/-- Transfer surjectivity across one imaginary shift. -/
theorem perturb_surjective (h : A.IsRelativelyBounded B a b) {z : ℂ} (hr : z.re = 0)
    (hi : b / (1 - a) < |z.im|) (hs : Function.Surjective (A.shift z)) :
    Function.Surjective ((A.perturb B h.dom).shift z) := by
  obtain ⟨F, hf, he⟩ := resolvent_contraction h hr hi hs
  intro y
  obtain ⟨w, rfl⟩ := neumann F hf y
  obtain ⟨x, rfl⟩ := hs w
  refine ⟨x, ?_⟩
  change A.op x + B.op (Submodule.inclusion h.dom x) - z • (x : H) =
    A.op x - z • (x : H) + F (A.shift z x)
  rw [he]
  abel

/-- Kato–Rellich shift criterion. For `μ > b / (1 - a)`, the perturbation preserves
surjectivity at both `±iμ`. See `closed_perturb` for closedness under `a < 1`. -/
theorem kato_rellich (h : A.IsRelativelyBounded B a b) {μ : ℝ}
    (hμ : b / (1 - a) < μ)
    (hp : Function.Surjective (A.shift (μ * Complex.I)))
    (hm : Function.Surjective (A.shift (-(μ * Complex.I)))) :
    Function.Surjective ((A.perturb B h.dom).shift (μ * Complex.I)) ∧
    Function.Surjective ((A.perturb B h.dom).shift (-(μ * Complex.I))) := by
  have hi := hμ.trans_le (le_abs_self μ)
  exact ⟨perturb_surjective h (by simp) (by simpa using hi) hp,
    perturb_surjective h (by simp) (by simpa using hi) hm⟩

/-- The inverse on the range is bounded in the ambient Hilbert norm. -/
theorem range_inverse (A : DenselyDefinedSymmetricOp H) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ R : LinearMap.range (A.shift z) →L[ℂ] H,
      ‖R‖ ≤ |z.im|⁻¹ ∧ ∀ x : A.domain, R ((A.shift z).rangeRestrict x) = (x : H) := by
  let e := LinearEquiv.ofInjective (A.shift z) (A.shift_injective hz)
  let f := A.domain.subtype.comp e.symm.toLinearMap
  have hb (y : LinearMap.range (A.shift z)) : ‖f y‖ ≤ |z.im|⁻¹ * ‖y‖ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    change ‖(e.symm (e x) : H)‖ ≤ _
    rw [e.symm_apply_apply]
    exact A.inverse_bound hz x
  let R := f.mkContinuous _ hb
  refine ⟨R, R.opNorm_le_bound (by positivity) hb, fun x => ?_⟩
  change (e.symm (e x) : H) = _
  rw [e.symm_apply_apply]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Dimensionless majorant for the perturbation of the imaginary resolvent. -/
def resolventRatio (a : ℝ) (b μ : Quantity Energy) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((a • μ + b) / μ)

/-- In any energy unit the same ratio controls the Neumann expansion. -/
@[chemlib_simp] theorem resolventRatio_units (s : UnitScale) (b μ : Quantity Energy) :
    (a * toUnits s μ + toUnits s b) / toUnits s μ = (resolventRatio a b μ).value := by
  unfold resolventRatio
  rw [← toUnits_smul, ← toUnits_add, dimensionless_ratio_unit_invariant]
  chemlib_simp_all

/-- The strict shift threshold is exactly the condition on the dimensionless majorant. -/
@[chemlib_simp] theorem resolventRatio_lt_one (b μ : Quantity Energy) (ha : a < 1)
    (hμ : 0 < μ.value) :
    (resolventRatio a b μ).value < 1 ↔ b.value / (1 - a) < μ.value := by
  change (a * μ.value + b.value) / μ.value < 1 ↔ _
  rw [div_lt_iff₀ hμ, div_lt_iff₀ (sub_pos.mpr ha)]
  constructor <;> intro h <;> linarith

open QuantumHamiltonianSystem

/-- Perturbing a normalized trial state can lower its energy by at most the relative bound. -/
theorem perturbed_trial_bound {Q : Type*} [QuantumHamiltonianSystem Q H] (q : Q)
    (h : (QuantumHamiltonianSystem.op q).IsRelativelyBounded B a b)
    (x : (QuantumHamiltonianSystem.op q).domain) (hx : ‖x.val‖ = 1) :
    energyLowerBound q - (a * ‖(QuantumHamiltonianSystem.op q).op x‖ + b) ≤
      (⟪x.val, ((QuantumHamiltonianSystem.op q).perturb B h.dom).op x⟫_ℂ).re := by
  have hg := QuantumHamiltonianSystem.rayleigh_lower_bound q x
    (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
  rw [rayleigh_of_unit q x hx] at hg
  have hb := (Complex.abs_re_le_norm ⟪x.val, B.op (Submodule.inclusion h.dom x)⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.bound x) (norm_nonneg _)))
  rw [hx, one_mul, mul_one] at hb
  simp only [perturb, LinearMap.add_apply, LinearMap.comp_apply, inner_add_right, Complex.add_re]
  linarith [(abs_le.mp hb).1]

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp
