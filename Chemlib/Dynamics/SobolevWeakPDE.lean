/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.DimensionalChemistry
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Whole-space weak reaction–diffusion

We store the weighted Fourier transform of a real field. The inverse weight recovers
its spectrum. All pairings are real, and Plancherel allows testing directly in frequency
space. Coordinates and coefficients are expressed in fixed reference units.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Dynamics.SobolevWeakPDE

open MeasureTheory Filter Real
open scoped InnerProductSpace

/-- Physical and frequency domain in dimension `d`. -/
abbrev D (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Complex square-integrable spectra with Lebesgue measure. -/
abbrev Spectrum (d : ℕ) := Lp (α := D d) ℂ 2 volume

variable {d : ℕ}

/-- Reflection is an isometry of spectra. -/
def reflectFreq : Spectrum d →L[ℝ] Spectrum d :=
  (Lp.compMeasurePreservingₗᵢ ℝ Neg.neg
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

/-- Pointwise complex conjugation on spectra. -/
def conjFreq : Spectrum d →L[ℝ] Spectrum d :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

/-- The real subspace on which reflection agrees with conjugation. -/
def RealFreqL2 (d : ℕ) : Submodule ℝ (Spectrum d) :=
  (reflectFreq - conjFreq : Spectrum d →L[ℝ] Spectrum d).ker

/-- Almost everywhere characterization of real-field spectra. -/
theorem mem_realFreqL2 (g : Spectrum d) :
    g ∈ RealFreqL2 d ↔ ∀ᵐ x, g (-x) = star (g x) := by
  have hr : ⇑(reflectFreq g) =ᵐ[volume] fun x => g (-x) :=
    Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume)
  have hc : ⇑(conjFreq g) =ᵐ[volume] fun x => star (g x) :=
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g
  change reflectFreq g - conjFreq g = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    rw [h] at hr
    exact hr.symm.trans hc
  · intro h
    apply Lp.ext
    filter_upwards [hr, hc, h] with x a b c
    exact a.trans (c.trans b.symm)

/-- Reality is closed in the ambient spectral norm. -/
theorem realFreqL2_closed (d : ℕ) : IsClosed (RealFreqL2 d : Set (Spectrum d)) :=
  (reflectFreq - conjFreq : Spectrum d →L[ℝ] Spectrum d).isClosed_ker

/-- The closed real subspace is complete. -/
instance (d : ℕ) : CompleteSpace (RealFreqL2 d) :=
  (realFreqL2_closed d).completeSpace_coe

/-- Real H¹ in weighted coordinates. Each element stores `w * 𝓕u`, not `𝓕u`. -/
abbrev SobolevH1 (d : ℕ) := ↥(RealFreqL2 d)

/-- Bessel weight for the Fourier convention with phase `-2πi⟪x,ξ⟫`. -/
def weight (x : D d) : ℝ := √(1 + (2 * π) ^ 2 * ‖x‖ ^ 2)

/-- The inhomogeneous weight dominates unity. -/
theorem one_le_weight (x : D d) : 1 ≤ weight x := by
  unfold weight
  exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (by positivity))

/-- Strict positivity permits division by the weight. -/
theorem weight_pos (x : D d) : 0 < weight x :=
  zero_lt_one.trans_le (one_le_weight x)

/-- Contractive symbols preserve square integrability. -/
theorem multiplier_mem (m : D d → ℂ) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ 1)
    (g : Spectrum d) : MemLp (fun x => m x * g x) 2 volume := by
  refine (Lp.memLp g).mono
    (hm.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- The bounded Fourier multiplier of a continuous contractive symbol. -/
def multiplier (m : D d → ℂ) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ 1) :
    Spectrum d →L[ℝ] Spectrum d := by
  let T (g : Spectrum d) := (multiplier_mem m hm hb g).toLp _
  have ht (g : Spectrum d) : ∀ᵐ x, T g x = m x * g x :=
    (multiplier_mem m hm hb g).coeFn_toLp
  let A : Spectrum d →ₗ[ℝ] Spectrum d :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [ht (f + g), ht f, ht g, Lp.coeFn_add f g,
          Lp.coeFn_add (T f) (T g)] with x h hf hg ha ha'
        simp only [h, ha', ha, Pi.add_apply, hf, hg, mul_add]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [ht (c • g), ht g, Lp.coeFn_smul c g,
          Lp.coeFn_smul c (T g)] with x h hg hs hs'
        simp only [RingHom.id_apply, h, hs', hs, Pi.smul_apply, hg, mul_smul_comm] }
  refine A.mkContinuous 1 fun g => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ht g] with x hx
  change ‖T g x‖ ≤ _
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- Almost everywhere action of a multiplier. -/
theorem multiplier_ae (m : D d → ℂ) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ 1)
    (g : Spectrum d) : ∀ᵐ x, multiplier m hm hb g x = m x * g x :=
  (multiplier_mem m hm hb g).coeFn_toLp

/-- Remove the weight on the ambient space. -/
def unweight : Spectrum d →L[ℝ] Spectrum d :=
  multiplier (fun x => ((weight x : ℂ))⁻¹)
    (by
      apply Continuous.inv₀
      · unfold weight
        fun_prop
      · exact fun x => Complex.ofReal_ne_zero.mpr (weight_pos x).ne')
    (by
      intro x
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos x)]
      exact inv_le_one_of_one_le₀ (one_le_weight x))

/-- Pointwise removal of the weight. -/
theorem unweight_ae (g : Spectrum d) : ∀ᵐ x, unweight g x = (weight x : ℂ)⁻¹ * g x := by
  unfold unweight
  exact multiplier_ae _ _ _ _

/-- The even real weight preserves the reality constraint. -/
theorem unweight_real (u : SobolevH1 d) : unweight u.val ∈ RealFreqL2 d := by
  rw [mem_realFreqL2]
  have h := unweight_ae u.val
  have hn := (Measure.measurePreserving_neg (volume : Measure (D d))).quasiMeasurePreserving
  filter_upwards [h, hn.ae h, (mem_realFreqL2 _).mp u.property] with x a b c
  rw [a, b, c]
  simp [weight]

/-- Continuous H¹ embedding, returning the unweighted Fourier spectrum. -/
def toL2 : SobolevH1 d →L[ℝ] RealFreqL2 d :=
  (unweight.comp (RealFreqL2 d).subtypeL).codRestrict _ unweight_real

/-- Original physical field obtained by inverse Plancherel transform. -/
def physicalField (u : SobolevH1 d) : Spectrum d :=
  (Lp.fourierTransformₗᵢ (D d) ℂ).symm (toL2 u).val

/-- Weighted spectrum of the physical field. -/
theorem weighted_fourier (u : SobolevH1 d) :
    ∀ᵐ x, (weight x : ℂ) * Lp.fourierTransformₗᵢ (D d) ℂ (physicalField u) x = u.val x := by
  rw [physicalField, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [unweight_ae u.val] with x hx
  change (weight x : ℂ) * unweight u.val x = _
  rw [hx, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (weight_pos x).ne')]

open scoped SchwartzMap
open FourierTransform TemperedDistribution

/-- The reconstructed field belongs to Mathlib's distributional Sobolev space.
Its Bessel weight uses unit frequency and is bounded by our derivative weight. -/
theorem physicalField_memSobolev (u : SobolevH1 d) :
    MemSobolev 1 2 (physicalField u : 𝓢'(D d, ℂ)) := by
  let m (x : D d) : ℂ := Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ))
  have hm : m.HasTemperateGrowth := by unfold m; fun_prop
  have hb (x : D d) : ‖m x‖ ≤ weight x := by
    unfold m weight
    rw [Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (by positivity)]
    apply Real.sqrt_le_sqrt
    have hp : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
    exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) hp) _
  have hf : 𝓕 (physicalField u) = (toL2 u).val :=
    (Lp.fourierTransformₗᵢ (D d) ℂ).apply_symm_apply _
  have hl : MemLp (fun x => m x * (toL2 u).val x) 2 volume := by
    refine (Lp.memLp u.val).mono
      (hm.1.continuous.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable) ?_
    have h := weighted_fourier u
    rw [physicalField, LinearIsometryEquiv.apply_symm_apply] at h
    filter_upwards [h] with x hx
    rw [← hx, norm_mul, norm_mul, Complex.norm_real (weight x),
      Real.norm_eq_abs, abs_of_pos (weight_pos x)]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  rw [memSobolev_iff_exists_smulLeftCLM_fourier, Lp.fourier_toTemperedDistribution_eq, hf]
  refine ⟨hl.toLp _, ?_⟩
  ext1 φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hl.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply hm]
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

/-- The H¹ embedding is injective. -/
theorem toL2_injective : Function.Injective (toL2 (d := d)) := by
  intro u v h
  have he : physicalField u = physicalField v := by simp [physicalField, h]
  apply Subtype.ext
  apply Lp.ext
  have hu := weighted_fourier u
  rw [he] at hu
  filter_upwards [hu, weighted_fourier v] with x a b
  exact a.symm.trans b

/-- Coordinate differentiation symbol. -/
def symbol (j : Fin d) (x : D d) : ℂ := ↑(2 * π * x j) * Complex.I

/-- The normalized derivative symbol is contractive. -/
theorem symbol_le (j : Fin d) (x : D d) : ‖symbol j x * (weight x : ℂ)⁻¹‖ ≤ 1 := by
  simp only [symbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_inv,
    Real.norm_eq_abs, abs_of_pos (weight_pos x)]
  rw [← div_eq_mul_inv, div_le_iff₀ (weight_pos x), one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [← abs_mul, ← abs_mul, sq_abs, mul_pow]
  refine le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simpa using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x j) 2

/-- Fourier spectrum of the weak partial derivative. -/
def weakGrad (j : Fin d) : SobolevH1 d →L[ℝ] Spectrum d :=
  (multiplier (fun x => symbol j x * (weight x : ℂ)⁻¹)
    (by
      apply Continuous.mul
      · unfold symbol
        fun_prop
      · apply Continuous.inv₀
        · unfold weight
          fun_prop
        · exact fun x => Complex.ofReal_ne_zero.mpr (weight_pos x).ne')
    (symbol_le j)).comp (RealFreqL2 d).subtypeL

/-- The derivative multiplies the unweighted spectrum by `2πiξⱼ`. -/
theorem weakGrad_ae (j : Fin d) (u : SobolevH1 d) :
    ∀ᵐ x, weakGrad j u x = symbol j x * (toL2 u).val x := by
  unfold weakGrad
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  filter_upwards [multiplier_ae _ _ (symbol_le j) u.val, unweight_ae u.val] with x a b
  change _ = symbol j x * unweight u.val x
  rw [a, b, mul_assoc]

private theorem spectrum_sq (g : Spectrum d) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The H¹ norm is precisely the weighted Plancherel integral. -/
theorem weighted_norm_sq (u : SobolevH1 d) :
    ‖u‖ ^ 2 = ∫ x, (1 + (2 * π) ^ 2 * ‖x‖ ^ 2) * ‖(toL2 u).val x‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  rw [spectrum_sq]
  apply integral_congr_ae
  have h := weighted_fourier u
  rw [physicalField, LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with x hx
  rw [← hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, weight,
    Real.sq_sqrt (by positivity)]

private theorem symbol_sq (j : Fin d) (x : D d) :
    ‖symbol j x‖ ^ 2 = (2 * π) ^ 2 * (x j) ^ 2 := by
  rw [symbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow]

/-- Parseval decomposition into the field and all weak partials. -/
theorem parseval (u : SobolevH1 d) :
    ‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ∑ j, ‖weakGrad j u‖ ^ 2 := by
  have hi (g : Spectrum d) : Integrable (fun x => ‖g x‖ ^ 2) :=
    (Lp.memLp g).norm.integrable_sq
  rw [weighted_norm_sq]
  change _ = ‖(toL2 u).val‖ ^ 2 + _
  simp_rw [spectrum_sq]
  have hg (j : Fin d) (_ : j ∈ Finset.univ) := hi (weakGrad j u)
  rw [← integral_finsetSum _ hg, ← integral_add (hi _) (integrable_finsetSum _ hg)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => weakGrad_ae j u)] with x hx
  simp only [hx, norm_mul, mul_pow, symbol_sq, EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_mul, ← Finset.mul_sum, add_mul, one_mul]

/-- Contractivity of the canonical embedding. -/
theorem toL2_le (u : SobolevH1 d) : ‖toL2 u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg u), parseval u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Pull back a real Hilbert pairing along a bounded operator. -/
def pairing {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (show F →L[ℝ] F →L[ℝ] ℝ from innerSL ℝ).bilinearComp T T

/-- Continuous weak form of `-D_diff Δ + lam`. -/
def rdBilin (D_diff lam : ℝ) : SobolevH1 d →L[ℝ] SobolevH1 d →L[ℝ] ℝ :=
  D_diff • (∑ j : Fin d, pairing (weakGrad j)) +
    lam • pairing (toL2 (d := d))

/-- Diffusion and reaction contributions to the weak form. -/
theorem rdBilin_apply (D_diff lam : ℝ) (u v : SobolevH1 d) :
    rdBilin D_diff lam u v =
      D_diff * (∑ j, ⟪weakGrad j u, weakGrad j v⟫_ℝ) + lam * ⟪toL2 u, toL2 v⟫_ℝ := by
  simp [rdBilin, pairing]
  rfl

/-- Symmetry follows from real polarization. -/
theorem rdBilin_symm (D_diff lam : ℝ) (u v : SobolevH1 d) :
    rdBilin D_diff lam u v = rdBilin D_diff lam v u := by
  rw [rdBilin_apply, rdBilin_apply]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  · exact real_inner_comm _ _

/-- Sharp uniform lower estimate from the two diagonal coefficients. -/
theorem rdBilin_lower (D_diff lam : ℝ) (u : SobolevH1 d) :
    min D_diff lam * ‖u‖ * ‖u‖ ≤ rdBilin D_diff lam u u := by
  rw [mul_assoc, ← sq, parseval, mul_add, add_comm, rdBilin_apply]
  simp only [real_inner_self_eq_norm_sq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

variable {D_diff lam dt : ℝ}

/-- Coercivity with the explicit constant `min D_diff lam`. -/
theorem rdBilin_coercive (hD : 0 < D_diff) (hl : 0 < lam) :
    IsCoercive (rdBilin (d := d) D_diff lam) :=
  ⟨min D_diff lam, lt_min hD hl, rdBilin_lower D_diff lam⟩

/-- Stability for every weak solution, obtained by testing against itself. -/
theorem weak_reaction_diffusion_stability (f : RealFreqL2 d) (u : SobolevH1 d)
    (hu : ∀ v, rdBilin D_diff lam u v = ⟪f, toL2 v⟫_ℝ) :
    min D_diff lam * ‖u‖ ≤ ‖f‖ := by
  by_cases h : u = 0
  · simp [h]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp
  calc
    _ ≤ rdBilin D_diff lam u u := rdBilin_lower _ _ _
    _ = ⟪f, toL2 u⟫_ℝ := hu u
    _ ≤ ‖f‖ * ‖toL2 u‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (toL2_le u) (norm_nonneg _)

/-- Riesz representation and Lax–Milgram give a unique solution for every real L² datum. -/
theorem weak_reaction_diffusion_exists_unique (hD : 0 < D_diff) (hl : 0 < lam)
    (f : RealFreqL2 d) :
    ∃! u : SobolevH1 d, ∀ v, rdBilin D_diff lam u v = ⟪f, toL2 v⟫_ℝ := by
  let h := rdBilin_coercive (d := d) hD hl
  let A := h.continuousLinearEquivOfBilin
  let g := (InnerProductSpace.toDual ℝ (SobolevH1 d)).symm ((innerSL ℝ f).comp toL2)
  have hg (v : SobolevH1 d) : ⟪g, v⟫_ℝ = ⟪f, toL2 v⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨A.symm g, fun v => ?_, fun u hu => ?_⟩
  · rw [← h.continuousLinearEquivOfBilin_apply]
    change ⟪A (A.symm g), v⟫_ℝ = _
    rw [A.apply_symm_apply, hg]
  · apply A.injective
    rw [A.apply_symm_apply]
    exact (h.unique_continuousLinearEquivOfBilin fun v => (hg v).trans (hu v).symm).symm

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.DimensionalChemistry

/-- A diffusivity reading in coherent units acts on the gradient drop. -/
@[instance_reducible] def diffusionChannel (k : Quantity Diffusivity) (hk : 0 ≤ k.value) :
    LinearTransportLaw Unit where
  L _ := k.value
  J _ x := k.value * x
  nonneg _ := hk
  linear _ _ := rfl

/-- In coherent units each gradient pairing contributes via the passive diffusion law. -/
theorem rdBilin_transport (k : Quantity Diffusivity) (hk : 0 ≤ k.value)
    (rate : Quantity Frequency) (u v : SobolevH1 d) :
    rdBilin k.value rate.value u v =
      (diffusionChannel k hk).J () (∑ j, ⟪weakGrad j u, weakGrad j v⟫_ℝ) +
        rate.value * ⟪toL2 u, toL2 v⟫_ℝ :=
  rdBilin_apply _ _ _ _

/-- Backward Euler is the elliptic resolvent with unit mass coefficient. -/
theorem implicit_euler_step_wellposed (ht : 0 < dt) (hD : 0 < D_diff)
    (u₀ s : RealFreqL2 d) :
    ∃! u₁ : SobolevH1 d, ∀ v,
      ⟪toL2 u₁, toL2 v⟫_ℝ + dt * D_diff * (∑ j, ⟪weakGrad j u₁, weakGrad j v⟫_ℝ) =
        ⟪u₀ + dt • s, toL2 v⟫_ℝ := by
  have h := weak_reaction_diffusion_exists_unique (mul_pos ht hD) zero_lt_one (u₀ + dt • s)
  simp only [rdBilin_apply, one_mul] at h
  simpa only [add_comm (dt * D_diff * _)] using h

/-- For zero source the decrease controls both gradient energy and the time increment. -/
theorem implicit_euler_energy_dissipation (ht : 0 < dt) (hD : 0 < D_diff)
    (u₀ : RealFreqL2 d) (u₁ : SobolevH1 d)
    (hu : ∀ v, ⟪toL2 u₁, toL2 v⟫_ℝ +
      dt * D_diff * (∑ j, ⟪weakGrad j u₁, weakGrad j v⟫_ℝ) = ⟪u₀, toL2 v⟫_ℝ) :
    ‖toL2 u₁‖ ^ 2 + 2 * dt * D_diff * (∑ j, ‖weakGrad j u₁‖ ^ 2) ≤ ‖u₀‖ ^ 2 ∧
      ‖toL2 u₁‖ ≤ ‖u₀‖ := by
  have h := hu u₁
  simp only [real_inner_self_eq_norm_sq] at h
  have hi := sq_nonneg ‖u₀ - toL2 u₁‖
  rw [norm_sub_sq_real, ← h] at hi
  have he : ‖toL2 u₁‖ ^ 2 + 2 * dt * D_diff * (∑ j, ‖weakGrad j u₁‖ ^ 2) ≤ ‖u₀‖ ^ 2 := by
    linarith only [hi]
  refine ⟨he, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans he

end Chemlib.Dynamics.SobolevWeakPDE
end

namespace Chemlib.Dynamics.SobolevWeakPDE

open Chemlib.Foundations

/-- Diffusion and reaction coefficients for a weak spatial response. -/
structure WeakCoefficients (d : ℕ) where
  /-- Diffusivity. -/
  diffusion : ℝ
  /-- Linear reaction coefficient. -/
  reaction : ℝ

/-- The bilinear weak form as a coupled transport law. -/
noncomputable instance weakLaw {d : ℕ} :
    LinearFluxLaw (WeakCoefficients d) (SobolevH1 d) where
  response p := rdBilin p.diffusion p.reaction

/-- The weak response dissipates for nonnegative coefficients. -/
theorem weak_power_nonneg {d : ℕ} (p : WeakCoefficients d)
    (hd : 0 ≤ p.diffusion) (hr : 0 ≤ p.reaction) (u : SobolevH1 d) :
    0 ≤ LinearFluxLaw.dissipation p u :=
  (mul_nonneg (mul_nonneg (le_min hd hr) (norm_nonneg u)) (norm_nonneg u)).trans
    (rdBilin_lower _ _ u)

end Chemlib.Dynamics.SobolevWeakPDE
