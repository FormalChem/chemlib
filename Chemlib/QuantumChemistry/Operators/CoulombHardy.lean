/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.SelfAdjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial Hardy inequality and Coulomb perturbations

## Physical scope

The real reduced radial amplitude is measured with `dr` on the open half-line.
Integration by parts gives Hardy's inequality and, for twice continuously
differentiable amplitudes with square-integrable second derivative, an estimate
with every positive slope below one. The intercept depends on the slope.

The operator result assumes a symmetric perturbation on a domain containing
the free domain. In a concrete three-dimensional application the maximal
self-adjointness of the free `-Δ` on `H²(ℝ³) ⊆ L²(ℝ³)` must be supplied as `hA`.
This realization lies outside the Mathlib 4.36 results used here. The radial
calculation alone does not identify that domain or all angular momentum sectors.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Reduced radial amplitude with finite mass, kinetic form and Coulomb norm. -/
structure RadialWavefunction where
  /-- Values off the positive half-line play no role. -/
  u : ℝ → ℝ
  /-- Finite mass in the reduced radial measure. -/
  u_memLp : MemLp u 2 (volume.restrict (Ioi 0))
  /-- Continuous differentiability away from the singularity. -/
  regular : ContDiffOn ℝ 1 u (Ioi 0)
  /-- Vanishing boundary term at the singular endpoint. -/
  at_zero : Tendsto (fun r => u r ^ 2 / r) (𝓝[>] 0) (𝓝 0)
  /-- Vanishing boundary term at infinity. -/
  at_infty : Tendsto (fun r => u r ^ 2 / r) atTop (𝓝 0)
  /-- The Coulomb multiplier acts on this amplitude. -/
  div_memLp : MemLp (fun r => u r / r) 2 (volume.restrict (Ioi 0))
  /-- Finite radial kinetic form. -/
  deriv_memLp : MemLp (deriv u) 2 (volume.restrict (Ioi 0))

namespace RadialWavefunction

-- Integrate on [a,b] first, then send b to infinity and a down to zero.
private theorem parts {f g df dg : ℝ → ℝ}
    (hf : ∀ x ∈ Ioi 0, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Ioi 0, HasDerivAt g (dg x) x)
    (cf : ContinuousOn df (Ioi 0)) (cg : ContinuousOn dg (Ioi 0))
    (h₁ : IntegrableOn (fun x => f x * dg x) (Ioi 0))
    (h₂ : IntegrableOn (fun x => df x * g x) (Ioi 0))
    (hz : Tendsto (fun x => f x * g x) (𝓝[>] 0) (𝓝 0))
    (ht : Tendsto (fun x => f x * g x) atTop (𝓝 0)) :
    (∫ x in Ioi 0, f x * dg x) = - ∫ x in Ioi 0, df x * g x := by
  have h₀ := (h₁.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
  have h₃ := (h₂.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
  have hlim := ((hz.const_sub 0).sub h₃)
  rw [sub_zero, zero_sub] at hlim
  apply tendsto_nhds_unique h₀
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hsub := Ioi_subset_Ioi (le_of_lt (mem_Ioi.mp ha))
  have hl := intervalIntegral_tendsto_integral_Ioi a (h₁.mono_set hsub) tendsto_id
  have hr := intervalIntegral_tendsto_integral_Ioi a (h₂.mono_set hsub) tendsto_id
  apply tendsto_nhds_unique ((ht.sub_const (f a * g a)).sub hr)
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  have hi : uIcc a b ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hb]
    exact fun _ hx => lt_of_lt_of_le (mem_Ioi.mp ha) hx.1
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => hf x (hi hx)) (fun x hx => hg x (hi hx))
    (cf.mono hi).intervalIntegrable (cg.mono hi).intervalIntegrable

private theorem pairing {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    (∫ x in Ioi 0, f x * g x) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply]

variable (w : RadialWavefunction)

private theorem hasDeriv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt w.u (deriv w.u x) x :=
  ((w.regular.differentiableOn one_ne_zero x hx).differentiableAt
    (isOpen_Ioi.mem_nhds hx)).hasDerivAt

private theorem hardy_identity :
    (∫ r in Ioi 0, w.u r / r * (w.u r / r)) =
      2 * ∫ r in Ioi 0, w.u r / r * deriv w.u r := by
  let df := fun r => 2 * w.u r * deriv w.u r
  let dg := fun r : ℝ => -(r ^ 2)⁻¹
  have hf (r) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t => w.u t ^ 2) (df r) r := by
    simpa [df, Pi.pow_def] using (w.hasDeriv r hr).pow 2
  have hg (r) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t => t⁻¹) (dg r) r :=
    hasDerivAt_inv (mem_Ioi.mp hr).ne'
  have cf : ContinuousOn df (Ioi 0) :=
    (continuousOn_const.mul w.regular.continuousOn).mul
      (w.regular.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
  have cg : ContinuousOn dg (Ioi 0) :=
    ((continuousOn_id.pow 2).inv₀ fun _ hr => pow_ne_zero _ (mem_Ioi.mp hr).ne').neg
  have e₁ : (fun r => w.u r ^ 2 * dg r) = fun r => -(w.u r / r * (w.u r / r)) := by
    funext r
    simp only [dg, div_eq_mul_inv, ← inv_pow]
    ring
  have e₂ : (fun r => df r * r⁻¹) = fun r => 2 * (w.u r / r * deriv w.u r) := by
    funext r
    unfold df
    rw [div_eq_mul_inv]
    ring
  have h := parts hf hg cf cg
    (by rw [e₁]; exact (w.div_memLp.integrable_mul w.div_memLp).neg)
    (by rw [e₂]; exact (w.div_memLp.integrable_mul w.deriv_memLp).const_mul 2)
    (by simpa only [div_eq_mul_inv] using w.at_zero)
    (by simpa only [div_eq_mul_inv] using w.at_infty)
  rw [e₁, e₂, integral_neg, integral_const_mul, neg_inj] at h
  exact h

/-- Hardy's norm estimate from the boundary identity and Cauchy–Schwarz. -/
theorem hardy_norm :
    ‖w.div_memLp.toLp _‖ ≤ 2 * ‖w.deriv_memLp.toLp _‖ := by
  have h := w.hardy_identity
  rw [pairing w.div_memLp w.div_memLp, pairing w.div_memLp w.deriv_memLp,
    real_inner_self_eq_norm_sq] at h
  have hc := real_inner_le_norm (w.div_memLp.toLp _) (w.deriv_memLp.toLp _)
  nlinarith [norm_nonneg (w.deriv_memLp.toLp _)]

/-- Sharp radial Hardy inequality on the positive half-line. -/
theorem hardy :
    (∫ r in Ioi 0, |w.u r| ^ 2 / r ^ 2) ≤ 4 * ∫ r in Ioi 0, |deriv w.u r| ^ 2 := by
  simp_rw [sq_abs, ← div_pow, sq]
  rw [pairing w.div_memLp w.div_memLp, pairing w.deriv_memLp w.deriv_memLp,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) w.hardy_norm 2]

/-- The boundary condition forces the reduced radial amplitude to vanish at zero. -/
theorem tendsto_zero : Tendsto w.u (𝓝[>] 0) (𝓝 0) := by
  have h := (w.at_zero.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).sqrt
  rw [mul_zero, Real.sqrt_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change Real.sqrt (w.u r ^ 2 / r * r) = |w.u r|
  rw [div_mul_cancel₀ _ (mem_Ioi.mp hr).ne', Real.sqrt_sq_eq_abs]

private theorem deriv_limit {f g : ℝ → ℝ} (hd : ∀ x ∈ Ioi 0, HasDerivAt f (g x) x)
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∃ c, Tendsto f (𝓝[>] 0) (𝓝 c) := by
  have hi : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hg.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable
      (by norm_num)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi right_mem_uIcc
  have ht := hc 0 left_mem_uIcc
  have hm : uIcc (0 : ℝ) 1 ∈ 𝓝[>] 0 := by
    rw [uIcc_of_le zero_le_one]
    exact Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
  refine ⟨_, (ht.tendsto.mono_left (nhdsWithin_le_of_mem hm)).add_const (f 1) |>.congr' ?_⟩
  filter_upwards [hm, self_mem_nhdsWithin] with x hx hp
  have hs : uIcc (1 : ℝ) x ⊆ Ioi 0 := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [uIcc_comm, uIcc_of_le hx.2]
    exact fun _ hy => lt_of_lt_of_le (mem_Ioi.mp hp) hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (hs hy))
    (hi.mono_set (uIcc_subset_uIcc right_mem_uIcc hx)), sub_add_cancel]

variable (h₂ : ContDiffOn ℝ 2 w.u (Ioi 0))
  (hdd : MemLp (deriv (deriv w.u)) 2 (volume.restrict (Ioi 0)))

include h₂ in
/-- Interpolation of the kinetic form between the mass and operator norms. -/
theorem kinetic_interpolation :
    ‖w.deriv_memLp.toLp _‖ ^ 2 ≤ ‖w.u_memLp.toLp _‖ * ‖hdd.toLp _‖ := by
  have hc : ContDiffOn ℝ 1 (deriv w.u) (Ioi 0) := h₂.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd (x) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (deriv w.u) (deriv (deriv w.u) x) x :=
    ((hc.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  obtain ⟨c, hlim⟩ := deriv_limit hd hdd
  have hz := w.tendsto_zero.mul hlim
  rw [zero_mul] at hz
  have hi := w.u_memLp.integrable_mul hdd
  have hj := w.deriv_memLp.integrable_mul w.deriv_memLp
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx => (w.hasDeriv x hx).mul (hd x hx)) (hj.add hi)
    (w.u_memLp.integrable_mul w.deriv_memLp)
  have e := parts w.hasDeriv hd hc.continuousOn
    (hc.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl) hi hj hz ht
  rw [pairing w.u_memLp hdd, pairing w.deriv_memLp w.deriv_memLp,
    real_inner_self_eq_norm_sq] at e
  have hb := norm_inner_le_norm (𝕜 := ℝ) (w.u_memLp.toLp _) (hdd.toLp _)
  rwa [e, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hb

private theorem scaled_div (Z : ℝ) :
    (fun r => Z / r * w.u r) = Z • (fun r => w.u r / r) := by
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The Coulomb potential applied to the wavefunction is square integrable. -/
theorem coulomb_memLp (Z : ℝ) :
    MemLp (fun r => Z / r * w.u r) 2 (volume.restrict (Ioi 0)) := by
  rw [w.scaled_div Z]
  exact w.div_memLp.const_smul Z

private theorem young {d m k ε : ℝ} (Z : ℝ) (he : 0 < ε) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hd : d ^ 2 ≤ m * k) : |Z| * (2 * d) ≤ ε * k + Z ^ 2 / ε * m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  calc
    _ ≤ 4 * Z ^ 2 * (m * k) := by nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg Z)]
    _ ≤ (ε * k - Z ^ 2 / ε * m) ^ 2 + 4 * Z ^ 2 * (m * k) :=
      le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := by field_simp; ring

include h₂ in
/-- Infinitesimal relative estimate with explicit intercept for every positive slope. -/
theorem coulomb_relative_bound (Z : ℝ) {ε : ℝ} (he : 0 < ε) :
    ‖(w.coulomb_memLp Z).toLp _‖ ≤
      ε * ‖hdd.neg.toLp _‖ + Z ^ 2 / ε * ‖w.u_memLp.toLp _‖ := by
  rw [(w.coulomb_memLp Z).toLp_congr (w.div_memLp.const_smul Z)
    (Eventually.of_forall (congrFun (w.scaled_div Z))), w.div_memLp.toLp_const_smul Z,
    norm_smul, Real.norm_eq_abs, hdd.toLp_neg, norm_neg]
  exact (mul_le_mul_of_nonneg_left w.hardy_norm (abs_nonneg Z)).trans
    (young Z he (norm_nonneg _) (norm_nonneg _) (w.kinetic_interpolation h₂ hdd))

end RadialWavefunction

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Dividing the Coulomb coupling by a distance gives an energy. -/
theorem coulomb_energy_dim : Energy + base .length - base .length = Energy := by
  dim_eq

/-- Signed Coulomb potential at a given separation, for use at positive radii. -/
def coulombEnergy (z : Quantity (Energy + base .length)) (r : Quantity (base .length)) :
    Quantity Energy :=
  Quantity.cast coulomb_energy_dim (z / r)

/-- The potential has the same quotient formula in every coherent unit system. -/
@[chemlib_simp] theorem coulombEnergy_units (u : UnitScale)
    (z : Quantity (Energy + base .length)) (r : Quantity (base .length)) :
    toUnits u (coulombEnergy z r) = toUnits u z / toUnits u r := by
  rw [coulombEnergy, toUnits_cast, toUnits_div]

namespace DenselyDefinedSymmetricOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : DenselyDefinedSymmetricOp H} {a b c : ℝ}

/-- Package a Hardy estimate on the full free domain at any chosen slope in `(0,1)`. -/
theorem relative_of_hardy (dom : A.domain ≤ B.domain) {ε C : ℝ} (he : 0 < ε) (hs : ε < 1)
    (hC : 0 ≤ C) (bound : ∀ x : A.domain,
      ‖B.op (Submodule.inclusion dom x)‖ ≤ ε * ‖A.op x‖ + C * ‖x.val‖) :
    A.IsRelativelyBounded B ε C :=
  ⟨dom, he.le, hs, hC, bound⟩

/-- If the three operator norms have radial representatives, the estimate transfers
with the explicit intercept. No identification of the operator domains is inferred. -/
theorem relative_of_radial (dom : A.domain ≤ B.domain) (Z : ℝ)
    (rep : ∀ x : A.domain, ∃ w : RadialWavefunction, ContDiffOn ℝ 2 w.u (Ioi 0) ∧
      ∃ hdd : MemLp (deriv (deriv w.u)) 2 (volume.restrict (Ioi 0)),
        ‖x.val‖ = ‖w.u_memLp.toLp _‖ ∧ ‖A.op x‖ = ‖hdd.neg.toLp _‖ ∧
        ‖B.op (Submodule.inclusion dom x)‖ = ‖(w.coulomb_memLp Z).toLp _‖)
    {ε : ℝ} (he : 0 < ε) (hs : ε < 1) :
    A.IsRelativelyBounded B ε (Z ^ 2 / ε) := by
  refine relative_of_hardy dom he hs (by positivity) fun x => ?_
  obtain ⟨w, hc, hdd, hx, ha, hb⟩ := rep x
  rw [hx, ha, hb]
  exact w.coulomb_relative_bound hc hdd Z he

/-- Energy threshold certified by the Kato–Rellich form estimate. -/
def coulombLowerEnergy (a b c : ℝ) : Quantity Energy :=
  ⟨c - max (b / (1 - a)) (a * |c| + b)⟩

/-- Self-adjointness on the free domain and a lower bound for the perturbed form. -/
theorem coulomb_selfAdjoint_lower_bound (hA : A.IsSelfAdjointOp) (hc : A.LowerBound c)
    (h : A.IsRelativelyBounded B a b) :
    (A.perturb B h.dom).IsSelfAdjointOp ∧
      (A.perturb B h.dom).LowerBound (coulombLowerEnergy a b c).value :=
  ⟨(kato_rellich_selfAdjoint hA h).1, kato_rellich_lower_bound hA hc h⟩

/-- The form comparison is independent of the unit system, including for zero vectors. -/
theorem coulomb_lower_bound_units (hA : A.IsSelfAdjointOp) (hc : A.LowerBound c)
    (h : A.IsRelativelyBounded B a b) (u : UnitScale) (x : (A.perturb B h.dom).domain) :
    toUnits u (coulombLowerEnergy a b c) * ‖x.val‖ ^ 2 ≤
      toUnits u (⟨(⟪x.val, (A.perturb B h.dom).op x⟫_ℂ).re⟩ : Quantity Energy) := by
  rw [mul_comm, ← toUnits_smul]
  apply toUnits_le_toUnits
  change ‖x.val‖ ^ 2 * (coulombLowerEnergy a b c).value ≤ _
  rw [mul_comm]
  exact (coulomb_selfAdjoint_lower_bound hA hc h).2 x

end DenselyDefinedSymmetricOp

end Chemlib.QuantumChemistry.Operators

namespace Chemlib.QuantumChemistry.Operators

open Chemlib.QuantumChemistry.Operators
open QuantumHamiltonianSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises
open DenselyDefinedSymmetricOp

/-- A self-adjoint free Hamiltonian supplies its own form estimate for Coulomb comparison. -/
theorem coulomb_trial_bound
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (B : DenselyDefinedSymmetricOp H) {a b : ℝ} (ha : (op q).IsSelfAdjointOp)
    (hb : (op q).IsRelativelyBounded B a b) (s : UnitScale)
    (x : ((op q).perturb B hb.dom).domain) (hx : ‖x.val‖ = 1) :
    toUnits s (coulombLowerEnergy a b (energyLowerBound q)) ≤
      toUnits s (⟨(inner ℂ x.val (((op q).perturb B hb.dom).op x)).re⟩ : Quantity Energy) := by
  simpa only [hx, one_pow, mul_one] using
    coulomb_lower_bound_units ha (form_lower_bound q) hb s x

/-- The potential of a positive charge product is positive away from the origin. -/
theorem coulombEnergy_pos (z : Quantity (Energy + base .length)) (r : Quantity (base .length))
    (hz : 0 < z.value) (hr : 0 < r.value) : 0 < (coulombEnergy z r).value := by
  change 0 < z.value / r.value
  chemlib_pos

end Chemlib.QuantumChemistry.Operators
