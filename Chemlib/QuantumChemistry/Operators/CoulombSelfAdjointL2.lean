/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.FreeLaplacianL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The three-dimensional Coulomb Hamiltonian

Weighted Fourier inversion gives a tunable uniform bound on H². Splitting the
potential at unit radius then gives infinitesimal relative boundedness.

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

open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped InnerProductSpace ContDiff Real

/-- Three-dimensional configuration and frequency space. -/
abbrev E3 := E 3

/-- Reciprocal Bessel weight in rescaled coordinates. -/
def coulombWeight (x : E3) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

/-- Square integrability after any positive dilation. -/
theorem coulombWeight_mem {s : ℝ} (hs : 0 < s) :
    MemLp (fun x : E3 => coulombWeight (s • x)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by unfold coulombWeight; fun_prop)]
  apply (integrable_comp_smul_iff volume (fun x : E3 => coulombWeight x ^ 2) hs.ne').mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 4)
    (by norm_num [E3, E])
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show -(4 : ℝ) / 2 = -(↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, coulombWeight, inv_pow]

/-- Dilation of the reciprocal Bessel weight in L². -/
def coulombScaledWeight (s : ℝ) (hs : 0 < s) : Lp (α := E3) ℝ 2 volume :=
  (coulombWeight_mem hs).toLp _

private theorem scaledWeight_norm {s : ℝ} (hs : 0 < s) :
    ‖coulombScaledWeight s hs‖ = s ^ (-(3 : ℝ) / 2) * ‖coulombScaledWeight 1 one_pos‖ := by
  have hi (r : ℝ) (hr : 0 < r) :
      ‖coulombScaledWeight r hr‖ ^ 2 = (r ^ 3)⁻¹ * ∫ x, coulombWeight x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae (g := fun x : E3 => coulombWeight (r • x) ^ 2) ?_).trans ?_
    · filter_upwards [(coulombWeight_mem hr).coeFn_toLp] with x hx
      rw [coulombScaledWeight, hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    · simpa [E3, E] using Measure.integral_comp_smul_of_nonneg volume
        (fun x : E3 => coulombWeight x ^ 2) r (hR := hr.le)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, hi, hi, ← Real.rpow_mul_natCast hs.le,
    show -(3 : ℝ) / 2 * ↑(2 : ℕ) = -(↑(3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hs.le, Real.rpow_natCast, one_pow, inv_one, one_mul]

/-- A strictly positive Fourier embedding constant, with the cycles convention. -/
def coulombSobolevConstant : ℝ :=
  (2 * π) ^ (-(3 : ℝ) / 2) * ‖coulombScaledWeight 1 one_pos‖ + 1

/-- Positivity independent of the state and the dilation. -/
theorem coulombSobolevConstant_pos : 0 < coulombSobolevConstant := by
  unfold coulombSobolevConstant
  positivity

private def weightedState (u : freeLaplacianDom 3) (t : ℝ) : L2Space 3 :=
  𝓕 u.val + (t ^ 2) • 𝓕 (freeLaplacianAction 3 u)

private theorem recover_fourier (u : freeLaplacianDom 3) {t : ℝ} (ht : 0 < t) :
    let w := coulombScaledWeight (2 * π * t) (by positivity)
    ⇑(w • weightedState u t : Lp (α := E3) ℂ 1 volume) =ᵐ[volume] (fun x => 𝓕 u.val x) := by
  intro w
  filter_upwards [Lp.coeFn_lpSMul (r := 1) w (weightedState u t),
    (coulombWeight_mem (show 0 < 2 * π * t by positivity)).coeFn_toLp,
    Lp.coeFn_add (𝓕 u.val) ((t ^ 2) • 𝓕 (freeLaplacianAction 3 u)),
    Lp.coeFn_smul (t ^ 2) (𝓕 (freeLaplacianAction 3 u)), freeLaplacianAction_fourier u]
    with x h hw ha hs hf
  rw [h, Pi.smul_apply', weightedState, ha, Pi.add_apply, hs, Pi.smul_apply, hf]
  unfold w coulombScaledWeight
  rw [hw, coulombWeight, freeWeighted, ← Complex.real_smul, smul_smul]
  nth_rw 1 [← one_smul ℝ (𝓕 u.val x)]
  rw [← add_smul, smul_smul]
  have he : 1 + t ^ 2 * freeSymbol x = 1 + ‖(2 * π * t) • x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold freeSymbol
    ring
  rw [he, inv_mul_cancel₀ (by positivity), one_smul]

/-- The Fourier transform of an H² state is absolutely integrable. -/
theorem coulombFourier_integrable (u : freeLaplacianDom 3) :
    Integrable (fun x => 𝓕 u.val x) :=
  (L1.integrable_coeFn _).congr (recover_fourier u one_pos)

/-- The free graph norm controls the Fourier L¹ norm at every length scale. -/
theorem coulombFourier_bound (u : freeLaplacianDom 3) {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖𝓕 u.val x‖) ≤ coulombSobolevConstant * t ^ (-(3 : ℝ) / 2) * ‖u.val‖ +
      coulombSobolevConstant * t ^ ((1 : ℝ) / 2) * ‖(freeLaplacianL2 3).op u‖ := by
  let w := coulombScaledWeight (2 * π * t) (by positivity)
  have hw : ‖w‖ ≤ coulombSobolevConstant * t ^ (-(3 : ℝ) / 2) := by
    unfold w coulombSobolevConstant
    rw [scaledWeight_norm, Real.mul_rpow (by positivity) ht.le, mul_right_comm]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hv : ‖weightedState u t‖ ≤ ‖u.val‖ + t ^ 2 * ‖(freeLaplacianL2 3).op u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Lp.norm_fourier_eq, Lp.norm_fourier_eq, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact le_rfl
  have he : t ^ ((1 : ℝ) / 2) = t ^ (-(3 : ℝ) / 2) * t ^ 2 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    norm_num
  calc
    _ = ‖(w • weightedState u t : Lp (α := E3) ℂ 1 volume)‖ := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [recover_fourier u ht] with x hx using congrArg norm hx.symm
    _ ≤ ‖w‖ * ‖weightedState u t‖ := Lp.norm_smul_le _ _
    _ ≤ _ := (mul_le_mul hw hv (norm_nonneg _) (norm_nonneg _ |>.trans hw)).trans
      (by rw [he]; exact le_of_eq (by ring))

/-- The continuous inverse Fourier integral represents the original state almost everywhere. -/
theorem coulombFourier_inversion (u : freeLaplacianDom 3) :
    Continuous (𝓕⁻ (fun x => 𝓕 u.val x)) ∧
      ⇑u.val =ᵐ[volume] 𝓕⁻ (fun x => 𝓕 u.val x) := by
  have hi := coulombFourier_integrable u
  have hc : Continuous (𝓕⁻ (fun x => 𝓕 u.val x)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hi)]
    exact BoundedContinuousFunction.continuous _
  refine ⟨hc, ?_⟩
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u.val).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hg'
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hs.toSchwartzMap hd
  have he := congrArg (fun T : TemperedDistribution E3 ℂ => T G)
    (Lp.fourierInv_toTemperedDistribution_eq (𝓕 u.val))
  rw [fourierInv_fourier_eq] at he
  have hflip : (-innerₗ E3).flip = -innerₗ E3 := by
    ext x y
    simp [innerₗ, real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume)
    (L := -innerₗ E3)
    Real.continuous_fourierChar continuous_inner.neg G.integrable hi
  rw [hflip] at h
  change (∫ x, 𝓕⁻ (G : E3 → ℂ) x • 𝓕 u.val x) =
    ∫ x, G x • 𝓕⁻ (fun y => 𝓕 u.val y) x at h
  simp only [fourierInv_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourierInv_coe] at he
  simpa [G, Complex.real_smul] using he.symm.trans h

/-- Scale-dependent H² to essential supremum estimate in dimension three. -/
theorem coulombSobolev_bound (u : freeLaplacianDom 3) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume, ‖u.val x‖ ≤ coulombSobolevConstant * t ^ (-(3 : ℝ) / 2) * ‖u.val‖ +
      coulombSobolevConstant * t ^ ((1 : ℝ) / 2) * ‖(freeLaplacianL2 3).op u‖ := by
  filter_upwards [(coulombFourier_inversion u).2] with x hx
  rw [hx, Real.fourierInv_eq_fourier_neg]
  exact (Real.norm_fourier_le_integral_norm _ _).trans (coulombFourier_bound u ht)

/-- Singular part of the inverse radius on the closed unit ball. -/
def coulombNear (x : E3) : ℝ := if ‖x‖ ≤ 1 then ‖x‖⁻¹ else 0

/-- Exterior part of the inverse radius. -/
def coulombFar (x : E3) : ℝ := if ‖x‖ ≤ 1 then 0 else ‖x‖⁻¹

/-- The exterior multiplier is bounded, including at the origin. -/
theorem coulombFar_bound (x : E3) : ‖coulombFar x‖ ≤ 1 := by
  unfold coulombFar
  split
  · simp
  · rename_i h
    rw [norm_inv, Real.norm_eq_abs, abs_norm]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

/-- Square integrability follows from local integrability of the power −2 in dimension 3. -/
theorem coulombNear_mem : MemLp coulombNear 2 volume := by
  let s := Metric.closedBall (0 : E3) 1
  have he : coulombNear = s.indicator (fun x => ‖x‖⁻¹) := by
    ext x
    simp [s, Set.indicator, coulombNear, Metric.mem_closedBall]
  rw [he]
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h : IntegrableOn (fun x : E3 => (‖x‖⁻¹) ^ 2) (Metric.ball 0 2) volume := by
    apply integrableOn_ball_of_norm_le_rpow (α := 2) (C := 1)
      (by norm_num [E3, E]) (by norm_num [E3, E]) _ (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _),
      Real.rpow_two, inv_pow, one_mul]
  exact h.mono_set (Metric.closedBall_subset_ball (by norm_num))

/-- L² size of the singular part of the unit-charge potential. -/
def coulombNearNorm : ℝ := ‖coulombNear_mem.toLp _‖

/-- Coulomb multiplication on the representative of a wave function. -/
def coulombProduct (Z : ℝ) (u : L2Space 3) (x : E3) : ℂ :=
  ((-Z / ‖x‖ : ℝ) : ℂ) * u x

private theorem product_estimate (Z : ℝ) (u : L2Space 3) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂volume, ‖u x‖ ≤ M) :
    ∃ v : L2Space 3, ⇑v =ᵐ[volume] coulombProduct Z u ∧
      ‖v‖ ≤ |Z| * (M * coulombNearNorm + ‖u‖) := by
  let n := coulombNear_mem.toLp _
  let g := (Lp.memLp u).norm.toLp _
  let b := M • n + g
  have hb : ∀ᵐ x ∂volume, ‖coulombProduct Z u x‖ ≤ |Z| * ‖b x‖ := by
    filter_upwards [hu, Lp.coeFn_add (M • n) g, Lp.coeFn_smul M n,
      coulombNear_mem.coeFn_toLp, (Lp.memLp u).norm.coeFn_toLp] with x hx ha hs hn hg
    change n x = _ at hn
    change g x = ‖u x‖ at hg
    have he : ‖x‖⁻¹ = coulombNear x + coulombFar x := by
      unfold coulombNear coulombFar
      split <;> simp
    rw [coulombProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv,
      abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      mul_assoc, he, add_mul,
      show b x = _ from ha, Pi.add_apply, hs, Pi.smul_apply, hn, hg, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine le_trans ?_ (Real.le_norm_self _)
    apply add_le_add
    · rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left hx (by unfold coulombNear; split <;> positivity)
    · exact mul_le_of_le_one_left (norm_nonneg _)
        ((Real.le_norm_self _).trans (coulombFar_bound x))
  have hm : MemLp (coulombProduct Z u) 2 volume := by
    apply ((Lp.memLp b).norm.const_mul |Z|).mono' _ hb
    exact (show Measurable (fun x : E3 => ((-Z / ‖x‖ : ℝ) : ℂ)) by
      fun_prop).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  have hv : ‖hm.toLp _‖ ≤ |Z| * ‖b‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hm.coeFn_toLp, hb] with x h h' using h ▸ h'
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  have hg : ‖g‖ = ‖u‖ := by
    unfold g
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM, hg]
  exact le_rfl

private theorem potential_estimate (Z : ℝ) (u : freeLaplacianDom 3) {t : ℝ} (ht : 0 < t) :
    ∃ v : L2Space 3, ⇑v =ᵐ[volume] coulombProduct Z u.val ∧
      ‖v‖ ≤ |Z| * ((coulombSobolevConstant * t ^ (-(3 : ℝ) / 2) * ‖u.val‖ +
        coulombSobolevConstant * t ^ ((1 : ℝ) / 2) * ‖(freeLaplacianL2 3).op u‖) *
          coulombNearNorm + ‖u.val‖) := by
  have := coulombSobolevConstant_pos
  exact product_estimate Z u.val (by positivity) (coulombSobolev_bound u ht)

/-- Coulomb multiplication sends every H² state into L². -/
theorem coulombProduct_mem (Z : ℝ) (u : freeLaplacianDom 3) :
    MemLp (coulombProduct Z u.val) 2 volume := by
  obtain ⟨v, hv, _⟩ := potential_estimate Z u one_pos
  exact (Lp.memLp v).ae_eq hv

/-- Linear action of the potential on the free domain. -/
def coulombPotentialAction (Z : ℝ) : freeLaplacianDom 3 →ₗ[ℂ] L2Space 3 where
  toFun u := (coulombProduct_mem Z u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (coulombProduct_mem Z (u + v)).coeFn_toLp.trans
      ((Lp.coeFn_add _ _).trans ?_).symm
    filter_upwards [(coulombProduct_mem Z u).coeFn_toLp, (coulombProduct_mem Z v).coeFn_toLp,
      Lp.coeFn_add u.val v.val] with x hu hv ha
    rw [Pi.add_apply, hu, hv]
    change _ = coulombProduct Z (u.val + v.val) x
    rw [coulombProduct, coulombProduct, coulombProduct, ha, Pi.add_apply, mul_add]
  map_smul' c u := by
    change _ = c • _
    apply Lp.ext
    refine (coulombProduct_mem Z (c • u)).coeFn_toLp.trans
      ((Lp.coeFn_smul _ _).trans ?_).symm
    filter_upwards [(coulombProduct_mem Z u).coeFn_toLp, Lp.coeFn_smul c u.val] with x hu hs
    rw [Pi.smul_apply, hu]
    simp [coulombProduct, hs, mul_left_comm]

/-- The potential is symmetric because its multiplier is real. -/
theorem coulombPotential_symmetric (Z : ℝ) (u v : freeLaplacianDom 3) :
    ⟪coulombPotentialAction Z u, v.val⟫_ℂ = ⟪u.val, coulombPotentialAction Z v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(coulombProduct_mem Z u).coeFn_toLp, (coulombProduct_mem Z v).coeFn_toLp]
    with x hu hv
  change ⟪((coulombProduct_mem Z u).toLp _) x, v.val x⟫_ℂ =
    ⟪u.val x, ((coulombProduct_mem Z v).toLp _) x⟫_ℂ
  rw [hu, hv]
  let c : ℂ := ↑(-Z / ‖x‖ : ℝ)
  change ⟪c • u.val x, v.val x⟫_ℂ = ⟪u.val x, c • v.val x⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- The symmetric Coulomb perturbation restricted to H². -/
def coulombPotentialOp (Z : ℝ) : DenselyDefinedSymmetricOp (L2Space 3) where
  domain := freeLaplacianDom 3
  dense := freeLaplacianDom_dense 3
  op := coulombPotentialAction Z
  symmetric := coulombPotential_symmetric Z

/-- Coefficient of the square root of the dilation in the relative bound. -/
def coulombCoefficient (Z : ℝ) : ℝ :=
  |Z| * coulombNearNorm * coulombSobolevConstant

private theorem coefficient_nonneg (Z : ℝ) : 0 ≤ coulombCoefficient Z := by
  have := coulombSobolevConstant_pos
  unfold coulombCoefficient coulombNearNorm
  positivity

/-- Scale giving slope at most a, also for zero charge. -/
def coulombScale (Z a : ℝ) : ℝ := (a / (coulombCoefficient Z + 1)) ^ 2

/-- Explicit intercept for any prescribed positive relative slope. -/
def coulombIntercept (Z a : ℝ) : ℝ :=
  coulombCoefficient Z * coulombScale Z a ^ (-(3 : ℝ) / 2) + |Z|

/-- The Coulomb potential has arbitrarily small positive relative bound. -/
theorem coulombPotential_relative (Z : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (freeLaplacianL2 3).IsRelativelyBounded (coulombPotentialOp Z) a (coulombIntercept Z a) := by
  have hk := coefficient_nonneg Z
  have ht : 0 < coulombScale Z a := by unfold coulombScale; positivity
  have hs : coulombCoefficient Z * coulombScale Z a ^ ((1 : ℝ) / 2) ≤ a := by
    rw [coulombScale, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity), ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  refine ⟨le_rfl, ha.le, ha', by unfold coulombIntercept; positivity, ?_⟩
  intro u
  obtain ⟨v, hv, hb⟩ := potential_estimate Z u ht
  have he : coulombPotentialAction Z u = v :=
    Lp.ext ((coulombProduct_mem Z u).coeFn_toLp.trans hv.symm)
  change ‖coulombPotentialAction Z u‖ ≤ _
  rw [he]
  refine hb.trans ?_
  apply le_trans _ (add_le_add_left
    (mul_le_mul_of_nonneg_right hs (norm_nonneg ((freeLaplacianL2 3).op u))) _)
  unfold coulombIntercept coulombCoefficient
  exact le_of_eq (by ring)

/-- The Coulomb Hamiltonian −Δ − Z/‖x‖ on the free H² domain. -/
def coulombHamiltonianL2 (Z : ℝ) : DenselyDefinedSymmetricOp (L2Space 3) :=
  (freeLaplacianL2 3).perturb (coulombPotentialOp Z) le_rfl

/-- The abstract perturbation acts as the kinetic energy plus the pointwise potential. -/
theorem coulombHamiltonianL2_apply (Z : ℝ) (u : freeLaplacianDom 3) :
    ⇑((coulombHamiltonianL2 Z).op u) =ᵐ[volume]
      fun x => (freeLaplacianL2 3).op u x + ((-Z / ‖x‖ : ℝ) : ℂ) * u.val x := by
  refine (Lp.coeFn_add ((freeLaplacianL2 3).op u) (coulombPotentialAction Z u)).trans ?_
  have h : ⇑(coulombPotentialAction Z u) =ᵐ[volume] coulombProduct Z u.val :=
    (coulombProduct_mem Z u).coeFn_toLp
  filter_upwards [h] with x hx
  rw [Pi.add_apply, hx]
  rfl

/-- The domain is exactly the inhomogeneous Sobolev space H². -/
theorem coulombHamiltonianL2_domain (Z : ℝ) (u : L2Space 3) :
    u ∈ (coulombHamiltonianL2 Z).domain ↔ MemSobolev 2 2 (Lp.toTemperedDistribution u) :=
  freeLaplacianDom_iff_memSobolev u

/-- Kato's theorem for a single Coulomb centre with arbitrary real charge. -/
theorem coulombHamiltonianL2_selfAdjoint (Z : ℝ) :
    (coulombHamiltonianL2 Z).IsSelfAdjointOp :=
  (DenselyDefinedSymmetricOp.kato_rellich_selfAdjoint (freeLaplacianL2_selfAdjoint 3)
    (coulombPotential_relative Z (a := 1 / 2) (by norm_num) (by norm_num))).1

/-- Explicit lower energy estimate obtained with relative slope one half. -/
def coulombEnergyBound (Z : ℝ) : ℝ := -(2 * coulombIntercept Z (1 / 2))

/-- The quadratic form is bounded below uniformly over the free domain. -/
theorem coulombHamiltonianL2_lowerBound (Z : ℝ) :
    (coulombHamiltonianL2 Z).LowerBound (coulombEnergyBound Z) := by
  have h₀ : (freeLaplacianL2 3).LowerBound 0 := by
    intro u
    rw [zero_mul]
    exact (freeLaplacianL2_nonneg u).1
  have h := coulombPotential_relative Z (a := 1 / 2) (by norm_num) (by norm_num)
  have he := DenselyDefinedSymmetricOp.kato_rellich_lower_bound
    (freeLaplacianL2_selfAdjoint 3) h₀ h
  have hb := h.intercept
  rw [abs_zero, mul_zero, zero_add, max_eq_left (by norm_num; linarith), zero_sub] at he
  have heq : coulombEnergyBound Z = -(coulombIntercept Z (1 / 2) / (1 - 1 / 2)) := by
    unfold coulombEnergyBound
    ring
  rw [heq]
  exact he

/-- Existence of a finite lower bound without any hypotheses on the charge. -/
theorem coulombHamiltonianL2_boundedBelow (Z : ℝ) :
    ∃ E₀ : ℝ, ∀ u : freeLaplacianDom 3,
      E₀ * ‖u.val‖ ^ 2 ≤ (⟪u.val, (coulombHamiltonianL2 Z).op u⟫_ℂ).re :=
  ⟨coulombEnergyBound Z, coulombHamiltonianL2_lowerBound Z⟩

namespace coulombHamiltonianL2

/-- Every nonzero Coulomb trial state satisfies the Kato–Rellich energy estimate. -/
theorem rayleigh_bound (Z : ℝ) (u : freeLaplacianDom 3) (hu : u.val ≠ 0) :
    coulombEnergyBound Z ≤ (⟪u.val, (coulombHamiltonianL2 Z).op u⟫_ℂ).re / ‖u.val‖ ^ 2 :=
  (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hu) 2)).mpr (coulombHamiltonianL2_lowerBound Z u)

open Chemlib.Foundations.Units

/-- The trial bound survives conversion from normalized to physical energy. -/
theorem scaled_bound (Z : ℝ) (u : freeLaplacianDom 3) (hu : u.val ≠ 0)
    (e : Quantity Energy) (he : 0 ≤ e.value) :
    coulombEnergyBound Z • e ≤
      ((⟪u.val, (coulombHamiltonianL2 Z).op u⟫_ℂ).re / ‖u.val‖ ^ 2) • e :=
  mul_le_mul_of_nonneg_right (rayleigh_bound Z u hu) he

end coulombHamiltonianL2

end Chemlib.QuantumChemistry.Operators
