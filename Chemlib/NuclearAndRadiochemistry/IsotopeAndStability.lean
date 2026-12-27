/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.NuclearAndRadiochemistry.ComptonScatteringKinematics
public import Chemlib.NuclearAndRadiochemistry.DeuteronBoundState
public import Chemlib.Meta.UnitConvertTactics
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# Isotopes, stability, and fractionation

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` collects one admissible parameter set for each
  of the three independent models. Each individual law uses only the premises it needs.
- **Physical idealizations**: Bethe–Weizsäcker spherical liquid drop at fixed mass number, retaining
  the atomic hydrogen and neutron mass contributions and the smooth Coulomb and asymmetry terms
  with positive coefficients, and dropping the terms constant along the isobaric chain. Rayleigh
  distillation removes material progressively from an initially closed reservoir held in
  instantaneous equilibrium at a constant positive fractionation factor `α`. The kinetic isotope
  effect uses the full single-mode harmonic partition function `q_vib(ω) = 1 / (2 sinh (c ω / T))`,
  including zero-point energy and thermal excitation, with `c = ħ / (2 k_B) > 0`; the transition
  state loses this reaction-coordinate mode, so `k_H / k_D = q_vib(ω_D) / q_vib(ω_H)`, and isotope
  substitution preserves the positive force constant.
- **Validity regime**: Positive mass number, Coulomb and asymmetry coefficients and force constant,
  `R0 > 0`, a constant positive `α`, `0 < f ≤ 1`, and positive absolute temperature; frequencies are
  positive square roots of the force constant over the reduced mass, so a larger reduced mass gives
  a lower frequency. In common mass-energy units, the sufficient bound
  `0 ≤ mn - mH ≤ 4 * aA` places the vertex in `[0, A]`. Integer charges range from zero
  to `⌊A⌋₊`. For nonintegral `A`, a vertex above that last integer selects the endpoint.
- **Failure modes**: The smooth isobaric model omits pairing, which alternates with charge parity
  at even mass number, and adjacent charges can tie so the integer minimum is not unique; the
  harmonic single-mode treatment ignores anharmonicity and tunnelling.
- **Regime-independent results**: `bwMass_eq_quadratic` rewrites the isobaric mass at every charge,
  and the Rayleigh relations follow from the closed-form ratio independently of the drop
  coefficients.
-/
@[expose] public section
namespace Chemlib.NuclearAndRadiochemistry.IsotopeAndStability
noncomputable section

open Set Filter
open scoped Topology

/-- Joint physical parameters for the isobaric, reservoir and vibrational laws. -/
structure ModelAssumptions where
  /-- Mass number in the continuous approximation. -/
  A : ℝ
  /-- Coulomb coefficient. -/
  aC : ℝ
  /-- Asymmetry coefficient. -/
  aA : ℝ
  /-- Atomic hydrogen mass. -/
  mH : ℝ
  /-- Neutron mass. -/
  mn : ℝ
  /-- Initial isotope ratio. -/
  R0 : ℝ
  /-- Fractionation factor. -/
  α : ℝ
  /-- Remaining fraction. -/
  f : ℝ
  /-- Positive scale in the vibrational partition function. -/
  c : ℝ
  /-- Absolute temperature. -/
  T : ℝ
  /-- Shared force constant. -/
  k : ℝ
  /-- Light reduced mass. -/
  μH : ℝ
  /-- Heavy reduced mass. -/
  μD : ℝ
  /-- Light angular frequency. -/
  ωH : ℝ
  /-- Heavy angular frequency. -/
  ωD : ℝ
  /-- Positive mass number and liquid-drop coefficients. -/
  drop : 0 < A ∧ 0 < aC ∧ 0 < aA
  /-- Positive masses with a bounded neutron excess in mass. -/
  masses : 0 < mH ∧ mn - mH ∈ Icc 0 (4 * aA)
  /-- Admissible Rayleigh parameters. -/
  reservoir : 0 < R0 ∧ 0 < α ∧ f ∈ Ioc 0 1
  /-- Positive thermal and mechanical scales. -/
  thermal : 0 < c ∧ 0 < T ∧ 0 < k
  /-- Ordered reduced masses and positive frequencies. -/
  isotopes : 0 < μH ∧ μH < μD ∧ 0 < ωH ∧ 0 < ωD
  /-- Both isotopes have the same force constant. -/
  modes : k = μH * ωH ^ 2 ∧ k = μD * ωD ^ 2

/-- An illustrative choice in scaled units with a common force constant of four. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  refine ⟨⟨56, 0.7, 23, 939, 940, 0.01, 1.01, 0.5, 1, 300, 4, 1, 4, 2, 1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num [Set.mem_Icc, Set.mem_Ioc]

/-- Smooth charge-dependent mass along an isobaric chain. -/
def bwMass (A aC aA mH mn Z : ℝ) : ℝ :=
  mH * Z + mn * (A - Z) + aC * Z ^ 2 * A ^ (-(1 / 3 : ℝ)) + aA * (A - 2 * Z) ^ 2 / A

/-- Stationary charge, using the neutron minus atomic hydrogen mass difference. -/
def betaStableZ (A aC aA mH mn : ℝ) : ℝ :=
  (4 * aA + (mn - mH)) / (2 * (aC * A ^ (-(1 / 3 : ℝ)) + 4 * aA / A))

section Mass
variable {A aC aA mH mn : ℝ}

private theorem curvature_pos (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) :
    0 < 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ)) :=
  add_pos (div_pos (mul_pos (by norm_num) ha) hA) (mul_pos hC (Real.rpow_pos_of_pos hA _))

/-- The physical mass gap keeps the stationary charge between zero and the mass number. -/
theorem betaStableZ_mem_Icc (p : ModelAssumptions) :
    betaStableZ p.A p.aC p.aA p.mH p.mn ∈ Icc 0 p.A := by
  obtain ⟨hA, hC, ha⟩ := p.drop
  obtain ⟨hlo, hhi⟩ := p.masses.2
  have hc := mul_pos hC (Real.rpow_pos_of_pos hA (-(1 / 3 : ℝ)))
  have hd := mul_pos zero_lt_two (add_pos hc (div_pos (by positivity : 0 < 4 * p.aA) hA))
  unfold betaStableZ
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rw [← mul_assoc, mul_add, mul_right_comm p.A 2 (4 * p.aA / p.A),
    mul_div_cancel₀ _ hA.ne']
  nlinarith [mul_pos hA hc]

/-- At fixed mass number the mass formula is quadratic in proton number. -/
theorem bwMass_eq_quadratic (hA : 0 < A) (Z : ℝ) :
    bwMass A aC aA mH mn Z =
      (4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))) * Z ^ 2 +
      (mH - mn - 4 * aA) * Z + (aA + mn) * A := by
  unfold bwMass
  field_simp [hA.ne']
  ring

/-- The mass parabola is strictly convex in proton number. -/
theorem bwMass_strictConvex (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) :
    StrictConvexOn ℝ univ (bwMass A aC aA mH mn) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy s t hs ht hst
  simp only [smul_eq_mul, bwMass_eq_quadratic hA]
  generalize hq : 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ)) = q
  have hpos := hq ▸ curvature_pos hA hC ha
  have hgap := mul_pos (mul_pos (mul_pos hpos hs) ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  rw [show t = 1 - s by linarith] at hgap ⊢
  linarith only [hgap]

/-- The excess mass is proportional to squared distance from the stable proton number. -/
theorem bwMass_sub_betaStableZ (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) (Z : ℝ) :
    bwMass A aC aA mH mn Z - bwMass A aC aA mH mn (betaStableZ A aC aA mH mn) =
      (4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))) * (Z - betaStableZ A aC aA mH mn) ^ 2 := by
  simp only [bwMass_eq_quadratic hA, betaStableZ, add_comm (aC * _)]
  generalize hq : 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ)) = q
  have hpos := hq ▸ curvature_pos hA hC ha
  field_simp [hpos.ne']
  ring

/-- The beta-stable proton number minimizes the mass parabola. -/
theorem bwMass_ge (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) (Z : ℝ) :
    bwMass A aC aA mH mn (betaStableZ A aC aA mH mn) ≤ bwMass A aC aA mH mn Z := by
  rw [← sub_nonneg, bwMass_sub_betaStableZ hA hC ha]
  exact mul_nonneg (curvature_pos hA hC ha).le (sq_nonneg _)

/-- Only the beta-stable proton number attains the minimum mass. -/
theorem bwMass_eq_iff (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA) (Z : ℝ) :
    bwMass A aC aA mH mn Z = bwMass A aC aA mH mn (betaStableZ A aC aA mH mn) ↔
      Z = betaStableZ A aC aA mH mn := by
  rw [← sub_eq_zero, bwMass_sub_betaStableZ hA hC ha]
  rw [mul_eq_zero, or_iff_right (curvature_pos hA hC ha).ne', pow_eq_zero_iff (by decide : 2 ≠ 0),
    sub_eq_zero]

/-- Both bounding charges are feasible, and their smaller mass attains the integer minimum. -/
theorem bwMass_int_min_le_floor_ceil (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA)
    (h0 : 0 ≤ betaStableZ A aC aA mH mn) (hmax : betaStableZ A aC aA mH mn ≤ ⌊A⌋₊) :
    let z := betaStableZ A aC aA mH mn
    let M := bwMass A aC aA mH mn
    ⌊z⌋₊ ≤ ⌊A⌋₊ ∧ ⌈z⌉₊ ≤ ⌊A⌋₊ ∧ ∀ n : ℕ, n ≤ ⌊A⌋₊ → min (M ⌊z⌋₊) (M ⌈z⌉₊) ≤ M n := by
  intro z M
  refine ⟨Nat.floor_le_of_le hmax, Nat.ceil_le.mpr hmax, ?_⟩
  intro n _
  have compare {x y : ℝ} (h : (x - z) ^ 2 ≤ (y - z) ^ 2) : M x ≤ M y := by
    have hg := mul_le_mul_of_nonneg_left h (curvature_pos hA hC ha).le
    simpa only [← bwMass_sub_betaStableZ hA hC ha, sub_le_sub_iff_right, z] using hg
  rcases le_total (n : ℝ) z with hn | hn
  · apply (min_le_left _ _).trans
    apply compare
    have hfloor : (n : ℝ) ≤ ⌊z⌋₊ := Nat.cast_le.mpr ((Nat.le_floor_iff h0).mpr hn)
    have hbelow := Nat.floor_le h0
    nlinarith [mul_nonneg (sub_nonneg.mpr hfloor)
      (show 0 ≤ (z - n) + (z - ⌊z⌋₊) by linarith)]
  · apply (min_le_right _ _).trans
    apply compare
    have hceil : (⌈z⌉₊ : ℝ) ≤ n := Nat.cast_le.mpr (Nat.ceil_le.mpr hn)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Nat.le_ceil z)) (sub_le_sub_right hceil z) 2

/-- If the continuous optimum is beyond the last feasible integer, that endpoint
has strictly smaller mass than every other feasible charge. -/
theorem bwMass_int_min_at_floor (hA : 0 < A) (hC : 0 < aC) (ha : 0 < aA)
    (hz : (⌊A⌋₊ : ℝ) < betaStableZ A aC aA mH mn) {n : ℕ} (hn : n < ⌊A⌋₊) :
    bwMass A aC aA mH mn ⌊A⌋₊ < bwMass A aC aA mH mn n := by
  let z := betaStableZ A aC aA mH mn
  have hn' : (n : ℝ) < ⌊A⌋₊ := Nat.cast_lt.mpr hn
  have hs : ((⌊A⌋₊ : ℝ) - z) ^ 2 < ((n : ℝ) - z) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hn') (show 0 < (z - n) + (z - ⌊A⌋₊) by dsimp [z]; linarith)]
  have hg := mul_lt_mul_of_pos_left hs (curvature_pos hA hC ha)
  simpa only [z, ← bwMass_sub_betaStableZ hA hC ha, sub_lt_sub_iff_right] using hg

end Mass

/-- Isotope ratio in the remaining reservoir at fraction `f`. -/
def rayleighR (R0 α f : ℝ) : ℝ := R0 * f ^ (α - 1)

section Rayleigh
variable {R0 α f : ℝ}

private theorem power_deriv {p : ℝ} (hf : 0 < f) :
    HasDerivAt (fun x : ℝ => x ^ p) (p * f ^ p / f) f := by
  simpa only [Real.rpow_sub hf, Real.rpow_one, mul_div_assoc] using
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hf.ne'))

/-- The Rayleigh isotope ratio satisfies the fractionation differential equation. -/
theorem rayleighR_hasDerivAt (_hR : 0 < R0) (_hα : 0 < α) (hf : 0 < f) :
    HasDerivAt (rayleighR R0 α) ((α - 1) * rayleighR R0 α f / f) f := by
  unfold rayleighR
  convert (power_deriv (p := α - 1) hf).const_mul R0 using 1
  ring

/-- The initial isotope ratio determines a unique Rayleigh trajectory. -/
theorem rayleighR_unique (_hR : 0 < R0) (_hα : 0 < α) {R : ℝ → ℝ}
    (hODE : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivAt R ((α - 1) * R x / x) x)
    (h1 : R 1 = R0) : ∀ f ∈ Ioc (0 : ℝ) 1, R f = rayleighR R0 α f := by
  let g (x : ℝ) := R x / x ^ (α - 1)
  have hd (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : HasDerivAt g 0 x := by
    have hp := Real.rpow_pos_of_pos hx.1 (α - 1)
    convert (hODE x hx).div (power_deriv (p := α - 1) hx.1) hp.ne' using 1
    ring
  intro f hf
  have he := (convex_Ioc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      apply ContinuousLinearMap.ext_ring
      rw [fderivWithin_derivWithin,
          (hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 x hx)]
      rfl) hf (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)
  have he' : R f / f ^ (α - 1) = R0 := by simpa [g, h1] using he
  exact (div_eq_iff (Real.rpow_pos_of_pos hf.1 _).ne').mp he'

/-- Above unit fractionation the isotope ratio increases with the remaining fraction. -/
theorem rayleighR_strictMono (hR : 0 < R0) (hα : 1 < α) :
    StrictMonoOn (rayleighR R0 α) (Ioc 0 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hα) hx.1.le hy.1.le hxy) hR

/-- Below unit fractionation the isotope ratio decreases with the remaining fraction. -/
theorem rayleighR_strictAnti (hR : 0 < R0) (_hα : 0 < α) (hlt : α < 1) :
    StrictAntiOn (rayleighR R0 α) (Ioc 0 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt) hx.1 hy.1 hxy) hR

/-- Unit fractionation leaves the isotope ratio unchanged. -/
theorem rayleighR_const (R0 f : ℝ) : rayleighR R0 1 f = R0 := by simp [rayleighR]

end Rayleigh

/-- Rate ratio from the reaction-coordinate partition functions in the two reactants. -/
def kieRatio (c ωH ωD T : ℝ) : ℝ :=
  Real.sinh (c * ωH / T) / Real.sinh (c * ωD / T)

section Vibration
variable {c ωH ωD T : ℝ}

/-- A higher light-isotope frequency gives a kinetic isotope ratio above one. -/
theorem kieRatio_gt_one (hc : 0 < c) (hD : 0 < ωD) (hDH : ωD < ωH) (hT : 0 < T) :
    1 < kieRatio c ωH ωD T := by
  apply (one_lt_div (Real.sinh_pos_iff.mpr (div_pos (mul_pos hc hD) hT))).mpr
  exact Real.sinh_lt_sinh.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hDH hc) hT)

/-- Logarithmic response of a mode to inverse temperature, `u coth u`. -/
private def response (u : ℝ) : ℝ := u * Real.cosh u / Real.sinh u

private theorem response_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt response ((Real.sinh u * Real.cosh u - u) / Real.sinh u ^ 2) u := by
  have hs := (Real.sinh_pos_iff.mpr hu).ne'
  convert ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).div (Real.hasDerivAt_sinh u) hs using 1
  · rfl
  · simp only [Pi.mul_apply, id_eq, one_mul]
    congr 1
    linarith only [congrArg (u * ·) (Real.cosh_sq u)]

private theorem response_strictMono : StrictMonoOn response (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx =>
      (response_deriv hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(response_deriv hx').deriv]
  have h := Real.self_lt_sinh_iff.mpr (show 0 < 2 * x by linarith)
  rw [Real.sinh_two_mul] at h
  exact div_pos (by linarith) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hx'))

private theorem log_mode_deriv {a : ℝ} (ha : 0 < a) (hT : 0 < T) :
    HasDerivAt (fun t : ℝ => Real.log (Real.sinh (a / t))) (-response (a / T) / T) T := by
  have hs := (Real.sinh_pos_iff.mpr (div_pos ha hT)).ne'
  have hd := (hasDerivAt_const T a).div (hasDerivAt_id T) hT.ne'
  convert hd.sinh.log hs using 1
  · rfl
  · simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one, response]
    ring

/-- The kinetic isotope ratio decreases strictly with temperature. -/
theorem kieRatio_strictAnti_T (hc : 0 < c) (hD : 0 < ωD) (hDH : ωD < ωH) :
    StrictAntiOn (kieRatio c ωH ωD) (Ioi 0) := by
  let L (t : ℝ) := Real.log (Real.sinh (c * ωH / t)) - Real.log (Real.sinh (c * ωD / t))
  have hH := hD.trans hDH
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt L ((response (c * ωD / t) - response (c * ωH / t)) / t) t := by
    convert (log_mode_deriv (mul_pos hc hH) ht).sub (log_mode_deriv (mul_pos hc hD) ht) using 1
    ring
  have hL : StrictAntiOn L (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (f := L) (convex_Ioi (0 : ℝ))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    apply div_neg_of_neg_of_pos (sub_neg.mpr ?_) ht'
    exact response_strictMono (div_pos (mul_pos hc hD) ht') (div_pos (mul_pos hc hH) ht')
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hDH hc) ht')
  have hlog (t : ℝ) (ht : 0 < t) : Real.log (kieRatio c ωH ωD t) = L t :=
    Real.log_div (Real.sinh_pos_iff.mpr (div_pos (mul_pos hc hH) ht)).ne'
      (Real.sinh_pos_iff.mpr (div_pos (mul_pos hc hD) ht)).ne'
  intro x hx y hy hxy
  apply (Real.log_lt_log_iff (zero_lt_one.trans (kieRatio_gt_one hc hD hDH hy))
    (zero_lt_one.trans (kieRatio_gt_one hc hD hDH hx))).mp
  rw [hlog x hx, hlog y hy]
  exact hL hx hy hxy

/-- The hyperbolic addition formula bounds the ratio below by the difference
of its two arguments, which diverges as the temperature tends to zero from above. -/
theorem tendsto_kieRatio_atZero (hc : 0 < c) (hD : 0 < ωD) (hDH : ωD < ωH) :
    Tendsto (kieRatio c ωH ωD) (𝓝[>] 0) atTop := by
  have hgap : Tendsto (fun t : ℝ => c * (ωH - ωD) / t) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hc (sub_pos.mpr hDH))
  refine tendsto_atTop_mono' _ ?_ hgap
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let d := c * (ωH - ωD) / t
  let u := c * ωD / t
  have hd : 0 < d := div_pos (mul_pos hc (sub_pos.mpr hDH)) ht'
  have hu : 0 < u := div_pos (mul_pos hc hD) ht'
  change d ≤ Real.sinh (c * ωH / t) / Real.sinh u
  apply (le_div_iff₀ (Real.sinh_pos_iff.mpr hu)).mpr
  rw [show c * ωH / t = u + d by dsimp [u, d]; ring, Real.sinh_add]
  have hdc := (Real.self_lt_sinh_iff.mpr hd).trans (Real.sinh_lt_cosh d)
  nlinarith [mul_lt_mul_of_pos_right hdc (Real.sinh_pos_iff.mpr hu),
    mul_pos (Real.cosh_pos u) (Real.sinh_pos_iff.mpr hd)]

/-- At high temperature the kinetic isotope ratio approaches the frequency ratio. -/
theorem tendsto_kieRatio_atTop (hc : 0 < c) (hD : 0 < ωD) (_hDH : ωD < ωH) :
    Tendsto (kieRatio c ωH ωD) atTop (𝓝 (ωH / ωD)) := by
  have small (ω : ℝ) : Tendsto (fun t : ℝ => c * ω / t) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have he := (Real.isEquivalent_sinh.comp_tendsto (small ωH)).div
    (Real.isEquivalent_sinh.comp_tendsto (small ωD))
  apply he.symm.tendsto_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change ωH / ωD = (c * ωH / t) / (c * ωD / t)
  field_simp

variable {μH μD k : ℝ}

/-- A common force constant relates the frequency ratio to the inverse mass ratio. -/
theorem kieRatio_forceConstant (hmH : 0 < μH) (hmD : 0 < μD) (_hk : 0 < k)
    (hH : 0 < ωH) (hD : 0 < ωD) (hkH : k = μH * ωH ^ 2) (hkD : k = μD * ωD ^ 2) :
    ωH / ωD = Real.sqrt (μD / μH) := by
  apply Eq.symm
  apply (Real.sqrt_eq_iff_eq_sq (div_pos hmD hmH).le (div_pos hH hD).le).mpr
  field_simp
  linarith only [hkH, hkD]

/-- At fixed stiffness a lighter reduced mass gives a higher frequency. -/
theorem freq_order_of_mass_order (hmH : 0 < μH) (hm : μH < μD) (hk : 0 < k)
    (hH : 0 < ωH) (hD : 0 < ωD) (hkH : k = μH * ωH ^ 2) (hkD : k = μD * ωD ^ 2) :
    ωD < ωH := by
  have hr := kieRatio_forceConstant hmH (hmH.trans hm) hk hH hD hkH hkD
  have hs : 1 < Real.sqrt (μD / μH) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hmH).mpr hm)
  exact (one_lt_div hD).mp (hr.symm ▸ hs)

end Vibration

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Reduced vibrational temperature entering the isotope effect. -/
def vibrationalArgument (c : Quantity (base .temperature + base .time))
    (w : Quantity Frequency) (t : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (c * w / t)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem vibrationalArgument_value (c : Quantity (base .temperature + base .time))
    (w : Quantity Frequency) (t : Quantity (base .temperature)) :
    (vibrationalArgument c w t).value = c.value * w.value / t.value := by
  unfold vibrationalArgument
  chemlib_units

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_vibrationalArgument (u : UnitScale)
    (c : Quantity (base .temperature + base .time))
    (w : Quantity Frequency) (t : Quantity (base .temperature)) :
    toUnits u (vibrationalArgument c w t) =
      toUnits u c * toUnits u w / toUnits u t := by
  rw [vibrationalArgument, toUnits_cast, toUnits_div, toUnits_mul]

/-- The isotope effect uses two dimensionless hyperbolic sine arguments. -/
 theorem kieRatio_quantity (c : Quantity (base .temperature + base .time))
     (h d : Quantity Frequency) (t : Quantity (base .temperature)) :
     kieRatio c.value h.value d.value t.value =
       Real.sinh (vibrationalArgument c h t).value /
         Real.sinh (vibrationalArgument c d t).value := rfl

open Chemlib.Foundations

/-- Molar energy of a one-electronvolt vibrational quantum in kJ/mol. -/
theorem mode_energy_molar :
    toUnits kJPerMolScale (avogadroConstant * electronVolt) = 96.4853321233100184 := by
  chemlib_convert

/-- A molar energy of one kJ/mol per oscillator in eV. -/
theorem mode_energy_particle :
    toUnits evScale (kilojoulePerMole / avogadroConstant) = 1 / 96.4853321233100184 := by
  chemlib_convert

/-- Thermal energy in eV at 298.15 K. -/
theorem thermal_energy_ev :
    boltzmannConstant.value * 298.15 / electronVolt.value ∈ Set.Ioo 0.02569 0.02570 := by
  chemlib_interval

/-- Characteristic temperature in kelvin of a 1 THz mode. -/
theorem vibrational_temperature :
    planckConstant.value * 10 ^ 12 / boltzmannConstant.value ∈ Set.Ioo 47.99 48.00 := by
  chemlib_interval

/-- Compare a scattered photon's energy with the binding energy of a deuteron.
The comparison concerns energy alone and omits recoil of the nuclear centre of mass. -/
theorem scattered_above_binding (m : ComptonScatteringKinematics.ScatteredBeam)
    (w : DeuteronBoundState.Well) (q : ℝ) :
    DeuteronBoundState.bindingEnergy w.mass w.hbar q ≤ LinearTransportLaw.J m 1 ↔
      DeuteronBoundState.bindingEnergy w.mass w.hbar q ≤
        m.E / (1 + m.E / m.R * (1 - Real.cos m.θ)) := by
  rw [ComptonScatteringKinematics.ScatteredBeam.unit_power]

end

end Chemlib.NuclearAndRadiochemistry.IsotopeAndStability
