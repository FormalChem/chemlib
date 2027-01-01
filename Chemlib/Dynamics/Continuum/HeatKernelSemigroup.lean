/-
Copyright (c) 2027 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The one-dimensional heat kernel

## Physical Scope

This module gives the normalized Gaussian kernel, its convolution law, and the basic quadratic
estimates for the associated integral operator.
-/

@[expose] public section
noncomputable section

namespace Chemlib.Dynamics.Continuum

open MeasureTheory
open scoped BigOperators Topology

/-- The one-dimensional heat kernel at time `t`. -/
def heatKernel1D (t x : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * t))

/-- Convolution by the one-dimensional heat kernel. -/
def heatOp1D (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, heatKernel1D t (x - y) * f y

theorem heatKernel1D_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < heatKernel1D t x := by
  unfold heatKernel1D
  positivity

theorem heatKernel1D_symm (t x : ℝ) : heatKernel1D t (-x) = heatKernel1D t x := by
  unfold heatKernel1D
  rw [neg_sq]

theorem heatKernel1D_sup_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel1D t x ≤ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
  unfold heatKernel1D
  have he : Real.exp (-(x ^ 2) / (4 * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hden : 0 < 4 * t := by positivity
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) hden.le)
  have hc : 0 ≤ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left he hc]

theorem heatKernel1D_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel1D t) volume := by
  unfold heatKernel1D
  have hb : 0 < (4 * t)⁻¹ := by positivity
  have h := integrable_exp_neg_mul_sq (b := (4 * t)⁻¹) hb
  refine (h.const_mul ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))).congr ?_
  filter_upwards [] with x
  congr 2
  field_simp

theorem heatKernel1D_integral_one {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, heatKernel1D t x = 1 := by
  unfold heatKernel1D
  have hb : 0 < (4 * t)⁻¹ := by positivity
  have hgauss : (∫ x : ℝ, Real.exp (-(4 * t)⁻¹ * x ^ 2)) =
      √(Real.pi / (4 * t)⁻¹) := integral_gaussian _
  have hrewrite : ∀ x : ℝ, -(x ^ 2) / (4 * t) = -(4 * t)⁻¹ * x ^ 2 := by
    intro x
    field_simp
  simp_rw [hrewrite]
  rw [integral_const_mul, hgauss]
  have hc : 0 < 4 * Real.pi * t := by positivity
  rw [show Real.pi / (4 * t)⁻¹ = 4 * Real.pi * t by field_simp]
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_add hc]
  norm_num

theorem heatKernel1D_semigroup_convolution {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, heatKernel1D s (x - y) * heatKernel1D t y =
      heatKernel1D (s + t) x := by
  have hst : 0 < s + t := add_pos hs ht
  have hb : 0 < (s + t) / (4 * s * t) := by positivity
  let hshift : ℝ := t * x / (s + t)
  have hid (y : ℝ) :
      -(x - y) ^ 2 / (4 * s) + -(y ^ 2) / (4 * t) =
        -((s + t) / (4 * s * t) * (y - hshift) ^ 2) -
          x ^ 2 / (4 * (s + t)) := by
    simp only [hshift]
    field_simp [ne_of_gt hs, ne_of_gt ht, ne_of_gt hst]
    ring
  have hpoint (y : ℝ) :
      heatKernel1D s (x - y) * heatKernel1D t y =
        ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
          (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2) / (4 * (s + t)))) *
          Real.exp (-((s + t) / (4 * s * t) * (y - hshift) ^ 2)) := by
    unfold heatKernel1D
    calc
      (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * s)) *
          ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2) / (4 * t))) =
          ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
            (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-(x - y) ^ 2 / (4 * s)) *
              Real.exp (-(y ^ 2) / (4 * t))) := by ring
      _ = ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
            (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) *
            Real.exp (-(x - y) ^ 2 / (4 * s) + -(y ^ 2) / (4 * t)) := by
              rw [← Real.exp_add]
      _ = _ := by
        rw [hid, show -((s + t) / (4 * s * t) * (y - hshift) ^ 2) -
          x ^ 2 / (4 * (s + t)) =
          (-x ^ 2 / (4 * (s + t))) +
            (-((s + t) / (4 * s * t) * (y - hshift) ^ 2)) by ring,
          Real.exp_add]
        ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hshiftInt :
      (∫ y : ℝ, Real.exp (-((s + t) / (4 * s * t) * (y - hshift) ^ 2))) =
        ∫ y : ℝ, Real.exp (-((s + t) / (4 * s * t) * y ^ 2)) := by
    simpa using (integral_sub_right_eq_self
      (fun y : ℝ => Real.exp (-((s + t) / (4 * s * t) * y ^ 2))) hshift)
  rw [hshiftInt]
  have hgauss := integral_gaussian ((s + t) / (4 * s * t))
  have hgauss' :
      (∫ y : ℝ, Real.exp (-((s + t) / (4 * s * t) * y ^ 2))) =
        √(Real.pi / ((s + t) / (4 * s * t))) := by
    convert hgauss using 1; ring_nf
  rw [hgauss']
  unfold heatKernel1D
  have hbase : 0 < 4 * Real.pi * s := by positivity
  have hbaset : 0 < 4 * Real.pi * t := by positivity
  have hbasest : 0 < 4 * Real.pi * (s + t) := by positivity
  have hsqrt : √(Real.pi / ((s + t) / (4 * s * t))) =
      (4 * Real.pi * s * t / (s + t)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    field_simp
  rw [hsqrt]
  have hconst :
      (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
          (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          (4 * Real.pi * s * t / (s + t)) ^ (1 / 2 : ℝ) =
        (4 * Real.pi * (s + t)) ^ (-1 / 2 : ℝ) := by
    have hQ : 4 * Real.pi * s * t / (s + t) =
        ((4 * Real.pi * s) * (4 * Real.pi * t)) /
          (4 * Real.pi * (s + t)) := by
      field_simp
    have hQpow :
        (4 * Real.pi * s * t / (s + t)) ^ (1 / 2 : ℝ) =
          (((4 * Real.pi * s) * (4 * Real.pi * t)) /
            (4 * Real.pi * (s + t))) ^ (1 / 2 : ℝ) := by
      rw [hQ]
    rw [hQpow, Real.div_rpow (mul_nonneg hbase.le hbaset.le) hbasest.le]
    rw [Real.mul_rpow hbase.le hbaset.le]
    ring_nf
    have hA' : 0 < Real.pi * s * 4 := by positivity
    have hB' : 0 < Real.pi * t * 4 := by positivity
    have hC' : 0 < Real.pi * s * 4 + Real.pi * t * 4 := by positivity
    calc
      _ = ((Real.pi * s * 4) ^ (-1 / 2 : ℝ) *
            (Real.pi * s * 4) ^ (1 / 2 : ℝ)) *
          ((Real.pi * t * 4) ^ (-1 / 2 : ℝ) *
            (Real.pi * t * 4) ^ (1 / 2 : ℝ)) *
          ((Real.pi * s * 4 + Real.pi * t * 4) ^ (1 / 2 : ℝ))⁻¹ := by
            ring_nf
      _ = (Real.pi * s * 4 + Real.pi * t * 4) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hA', ← Real.rpow_add hB']
        norm_num
        rw [Real.rpow_neg hC'.le]
  calc
    _ = ((4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
        (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        (4 * Real.pi * s * t / (s + t)) ^ (1 / 2 : ℝ)) *
        Real.exp (-(x ^ 2) / (4 * (s + t))) := by ring
    _ = _ := by
      rw [hconst]
      congr 1
      ring_nf

theorem heatOp1D_pointwise_sq_le {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ)
    (hf1 : Integrable (fun y => heatKernel1D t (x - y) * f y) volume)
    (hf2 : Integrable (fun y => heatKernel1D t (x - y) * f y ^ 2) volume) :
    (heatOp1D t f x) ^ 2 ≤
      ∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2 := by
  let m : ℝ := heatOp1D t f x
  have hK : Integrable (fun y : ℝ => heatKernel1D t (x - y)) volume :=
    (heatKernel1D_integrable ht).comp_sub_left x
  have hKf : Integrable (fun y : ℝ => heatKernel1D t (x - y) * f y) volume := hf1
  have hKf2 : Integrable (fun y : ℝ => heatKernel1D t (x - y) * f y ^ 2) volume := hf2
  have h2 : Integrable (fun y : ℝ => (2 * m) *
      (heatKernel1D t (x - y) * f y)) volume := hKf.const_mul (2 * m)
  have hm2 : Integrable (fun y : ℝ => m ^ 2 * heatKernel1D t (x - y)) volume :=
    hK.const_mul (m ^ 2)
  have hvar : Integrable (fun y : ℝ =>
      heatKernel1D t (x - y) * (f y - m) ^ 2) volume := by
    have hsum : Integrable (fun y : ℝ =>
        heatKernel1D t (x - y) * f y ^ 2 -
          (2 * m) * (heatKernel1D t (x - y) * f y) +
          m ^ 2 * heatKernel1D t (x - y)) volume :=
      (hKf2.sub h2).add hm2
    refine hsum.congr ?_
    filter_upwards [] with y
    ring
  have hnon : 0 ≤ ∫ y : ℝ, heatKernel1D t (x - y) * (f y - m) ^ 2 := by
    apply integral_nonneg
    intro y
    exact mul_nonneg (heatKernel1D_pos ht (x - y)).le (sq_nonneg _)
  have hKint : ∫ y : ℝ, heatKernel1D t (x - y) = 1 := by
    rw [integral_sub_left_eq_self]
    exact heatKernel1D_integral_one ht
  have hexpand :
      (∫ y : ℝ, heatKernel1D t (x - y) * (f y - m) ^ 2) =
        (∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2) -
          (2 * m) * (∫ y : ℝ, heatKernel1D t (x - y) * f y) +
          m ^ 2 * (∫ y : ℝ, heatKernel1D t (x - y)) := by
    calc
      (∫ y : ℝ, heatKernel1D t (x - y) * (f y - m) ^ 2) =
          ∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2 -
            (2 * m) * (heatKernel1D t (x - y) * f y) +
            m ^ 2 * heatKernel1D t (x - y) := by
              apply integral_congr_ae
              filter_upwards [] with y
              ring
      _ = (∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2) -
            (2 * m) * (∫ y : ℝ, heatKernel1D t (x - y) * f y) +
            m ^ 2 * (∫ y : ℝ, heatKernel1D t (x - y)) := by
              rw [show (fun y : ℝ => heatKernel1D t (x - y) * f y ^ 2 -
                  (2 * m) * (heatKernel1D t (x - y) * f y) +
                  m ^ 2 * heatKernel1D t (x - y)) =
                    (fun y => heatKernel1D t (x - y) * f y ^ 2) -
                    (fun y => (2 * m) * (heatKernel1D t (x - y) * f y)) +
                    (fun y => m ^ 2 * heatKernel1D t (x - y)) by
                funext y
                simp only [Pi.sub_apply, Pi.add_apply]]
              calc
                ∫ y : ℝ, ((fun y => heatKernel1D t (x - y) * f y ^ 2) -
                    (fun y => (2 * m) * (heatKernel1D t (x - y) * f y)) +
                    (fun y => m ^ 2 * heatKernel1D t (x - y))) y =
                    (∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2 -
                      (2 * m) * (heatKernel1D t (x - y) * f y)) +
                      ∫ y : ℝ, m ^ 2 * heatKernel1D t (x - y) :=
                    integral_add (hKf2.sub h2) hm2
                _ = _ := by
                  rw [integral_sub hKf2 h2, integral_const_mul, integral_const_mul]
  have hm : (∫ y : ℝ, heatKernel1D t (x - y) * f y) = m := rfl
  rw [hexpand, hm, hKint] at hnon
  change m ^ 2 ≤ ∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2
  nlinarith

theorem heatOp1D_L2_contraction {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ)
    (hf : Integrable (fun p : ℝ × ℝ =>
      heatKernel1D t (p.1 - p.2) * f p.2 ^ 2) (volume.prod volume))
    (h1 : ∀ x, Integrable (fun y => heatKernel1D t (x - y) * f y) volume)
    (h2 : ∀ x, Integrable (fun y => heatKernel1D t (x - y) * f y ^ 2) volume)
    (hsq : Integrable (fun x => (heatOp1D t f x) ^ 2) volume) :
    ∫ x : ℝ, (heatOp1D t f x) ^ 2 ≤ ∫ y : ℝ, (f y) ^ 2 := by
  have hinner : Integrable (fun x : ℝ =>
      ∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2) volume := by
    simpa using hf.integral_prod_left
  have hmono :
      (∫ x : ℝ, (heatOp1D t f x) ^ 2) ≤
        ∫ x : ℝ, ∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2 := by
    apply integral_mono hsq hinner
    intro x
    exact heatOp1D_pointwise_sq_le ht x f (h1 x) (h2 x)
  calc
    (∫ x : ℝ, (heatOp1D t f x) ^ 2) ≤
        ∫ x : ℝ, ∫ y : ℝ, heatKernel1D t (x - y) * f y ^ 2 := hmono
    _ = ∫ y : ℝ, ∫ x : ℝ, heatKernel1D t (x - y) * f y ^ 2 := by
      exact integral_integral_swap hf
    _ = ∫ y : ℝ, (f y) ^ 2 := by
      have hunit : ∀ y : ℝ, ∫ x : ℝ, heatKernel1D t (x - y) = 1 := by
        intro y
        rw [integral_sub_right_eq_self]
        exact heatKernel1D_integral_one ht
      simp_rw [integral_mul_const, hunit]
      simp

end Chemlib.Dynamics.Continuum
