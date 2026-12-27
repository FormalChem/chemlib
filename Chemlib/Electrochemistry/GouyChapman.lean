/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Chemlib.Electrochemistry.DebyeHuckelActivity
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gouy-Chapman diffuse layer and Grahame equation

A symmetric electrolyte has bulk molar concentration `c` of each ion, valences
`±z`, and absolute permittivity `ε`. Distance increases from the electrode
into the solution. The electrode charge is defined by Gauss's law.

With the standard inverse hyperbolic tangent, the potential has prefactor
`4 R T / (z F)`. The prefactor for the equivalent logarithm is `2 R T / (z F)`.
Using the latter with `artanh` gives only half the prescribed wall potential.

Reference: D. C. Grahame, The electrical double layer and the theory of
electrocapillarity, Chem. Rev. 41 (1947), 441–501.

## Physical scope

- **Physical idealizations**: Planar diffuse double layer of a symmetric binary electrolyte
  with valences `±z`, bulk molar concentration `c` and absolute permittivity `ε`; point
  ions in mean-field Poisson–Boltzmann theory with zero bulk potential and wall potential `ψ`.
- **Validity regime**: Positive `R`, `T`, `F`, `ε`, `c` and `z`; the potential decays to zero
  at infinity, solves the nonlinear Poisson–Boltzmann equation and attains `ψ` at the wall.
- **Failure modes**: Finite ion size, dielectric saturation, specific adsorption, nonsymmetric
  electrolytes and concentrated solutions lie outside the model; the half-sized prefactor
  logarithm gives only half the wall potential (`half_prefactor_at_wall`).
- **Regime-independent results**: `potential_closed_form`, `potential_at_wall`,
  `potential_hasDerivAt`, `potential_second_hasDerivAt`, `potential_tendsto`, `grahame`,
  `surfaceCharge_neg`, `surfaceCharge_eq_zero_iff`, `differentialCapacitance_eq`,
  `differentialCapacitance_min` and `potential_decay_rate`.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.GouyChapman

noncomputable section

open Filter Set
open scoped Topology

/-- Physical parameters of a symmetric binary electrolyte. -/
structure Parameters where
  /-- Molar gas constant. -/
  R : ℝ
  /-- Absolute temperature. -/
  T : ℝ
  /-- Faraday constant. -/
  F : ℝ
  /-- Absolute permittivity of the solution. -/
  ε : ℝ
  /-- Bulk molar concentration of each ionic species. -/
  c : ℝ
  /-- Magnitude of the ionic valence. -/
  z : ℝ
  /-- The molar gas constant is positive. -/
  R_pos : 0 < R
  /-- The absolute temperature is positive. -/
  T_pos : 0 < T
  /-- The Faraday constant is positive. -/
  F_pos : 0 < F
  /-- The medium has positive permittivity. -/
  ε_pos : 0 < ε
  /-- Both ions are present in the bulk. -/
  c_pos : 0 < c
  /-- The valence magnitude is positive. -/
  z_pos : 0 < z

variable (p : Parameters)

/-- Thermal voltage for a species of valence magnitude `z`. -/
def thermalVoltage : ℝ := p.R * p.T / (p.z * p.F)

private theorem voltage_pos : 0 < thermalVoltage p :=
  div_pos (mul_pos p.R_pos p.T_pos) (mul_pos p.z_pos p.F_pos)

/-- The Debye–Hückel susceptibility specialized to two equally concentrated species. -/
def kappa : ℝ :=
  Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength
    p.ε (p.R * p.T) p.F ![p.z, -p.z] ![p.c, p.c]

/-- Evaluate the inverse screening length for a symmetric electrolyte. -/
theorem kappa_eq : kappa p = √(2 * p.z ^ 2 * p.F ^ 2 * p.c / (p.ε * p.R * p.T)) := by
  simp only [kappa, Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength,
    Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

private theorem susceptibility_pos : 0 < 2 * p.z ^ 2 * p.F ^ 2 * p.c / (p.ε * p.R * p.T) :=
  div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos p.z_pos))
    (sq_pos_of_pos p.F_pos)) p.c_pos) (mul_pos (mul_pos p.ε_pos p.R_pos) p.T_pos)

/-- The inverse screening length is positive. -/
theorem kappa_pos : 0 < kappa p := by
  rw [kappa_eq]
  exact Real.sqrt_pos.2 (susceptibility_pos p)

private theorem kappa_sq : kappa p ^ 2 = 2 * p.z ^ 2 * p.F ^ 2 * p.c / (p.ε * p.R * p.T) := by
  rw [kappa_eq, Real.sq_sqrt (susceptibility_pos p).le]

/-- Dimensionless potential corresponding to a physical voltage. -/
def dimensionless (φ : ℝ) : ℝ := p.z * p.F * φ / (p.R * p.T)

private theorem dimensionless_eq (φ : ℝ) : dimensionless p φ = φ / thermalVoltage p := by
  unfold dimensionless thermalVoltage
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private def screeningFactor (ψ x : ℝ) : ℝ :=
  Real.tanh (ψ / (4 * thermalVoltage p)) * Real.exp (-(kappa p * x))

/-- Electrolyte potential at distance `x ≥ 0` for prescribed electrode potential `ψ`. -/
@[no_expose]
def potential (ψ x : ℝ) : ℝ := 4 * thermalVoltage p * Real.artanh (screeningFactor p ψ x)

/-- Write the diffuse-layer potential in terms of the decaying exponential. -/
theorem potential_closed_form (ψ x : ℝ) :
    potential p ψ x = 4 * p.R * p.T / (p.z * p.F) *
      Real.artanh (Real.tanh (p.z * p.F * ψ / (4 * p.R * p.T)) * Real.exp (-(kappa p * x))) := by
  unfold potential screeningFactor thermalVoltage
  rw [show ψ / (4 * (p.R * p.T / (p.z * p.F))) = p.z * p.F * ψ / (4 * p.R * p.T) by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
  ring

/-- Specialize the potential to a monovalent electrolyte. -/
theorem potential_one_one (hz : p.z = 1) (ψ x : ℝ) :
    potential p ψ x = 4 * p.R * p.T / p.F *
      Real.artanh (Real.tanh (p.F * ψ / (4 * p.R * p.T)) * Real.exp (-(kappa p * x))) := by
  simpa [hz] using potential_closed_form p ψ x

/-- The solution attains the prescribed wall potential. -/
theorem potential_at_wall (ψ : ℝ) : potential p ψ 0 = ψ := by
  simp only [potential, screeningFactor, mul_zero, neg_zero, Real.exp_zero, mul_one,
    Real.artanh_tanh]
  field_simp [(voltage_pos p).ne']

/-- Wall value obtained with the catalogue's half-sized prefactor. -/
theorem half_prefactor_at_wall (ψ : ℝ) :
    2 * thermalVoltage p * Real.artanh
      (Real.tanh (ψ / (4 * thermalVoltage p)) * Real.exp (-(kappa p * 0))) = ψ / 2 := by
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, Real.artanh_tanh]
  field_simp [(voltage_pos p).ne']
  ring

private theorem screening_deriv (ψ x : ℝ) :
    HasDerivAt (screeningFactor p ψ) (-(kappa p) * screeningFactor p ψ x) x := by
  have hl : HasDerivAt (fun y => -(kappa p * y)) (-(kappa p)) x := by
    simpa only [neg_mul, id_eq, mul_one] using (hasDerivAt_id x).const_mul (-(kappa p))
  apply (hl.exp.const_mul (Real.tanh (ψ / (4 * thermalVoltage p)))).congr_deriv
  unfold screeningFactor
  ring

private theorem screening_mem (ψ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    screeningFactor p ψ x ∈ Ioo (-1) 1 := by
  apply abs_lt.mp
  rw [screeningFactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (kappa_pos p).le hx)))).trans_lt (Real.abs_tanh_lt_one _)

private theorem artanh_deriv {w : ℝ} (hw : w ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - w ^ 2)) w := by
  have ha : 0 < 1 + w := by linarith [hw.1]
  have hb : 0 < 1 - w := by linarith [hw.2]
  have h := ((((hasDerivAt_id w).const_add 1).log ha.ne').sub
    (((hasDerivAt_id w).const_sub 1).log hb.ne')).const_mul (1 / 2)
  convert h.congr_of_eventuallyEq (f₁ := Real.artanh) ?_ using 1
  · dsimp
    rw [show 1 - w ^ 2 = (1 + w) * (1 - w) by ring]
    field_simp
    ring
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩, Real.log_div
      (by linarith [hy.1] : 1 + y ≠ 0) (by linarith [hy.2] : 1 - y ≠ 0)]
    rfl

private theorem sinh_twice_artanh {w : ℝ} (hw : w ∈ Ioo (-1) 1) :
    Real.sinh (2 * Real.artanh w) = 2 * w / (1 - w ^ 2) := by
  have h : 0 ≤ 1 - w ^ 2 := sub_nonneg.mpr
    ((sq_lt_one_iff_abs_lt_one w).2 (abs_lt.mpr hw)).le
  rw [Real.sinh_two_mul, Real.sinh_artanh hw, Real.cosh_artanh hw]
  calc
    _ = 2 * w / (√(1 - w ^ 2)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt h]

private def fieldSlope (φ : ℝ) : ℝ :=
  -(2 * kappa p * thermalVoltage p) * Real.sinh (φ / (2 * thermalVoltage p))

private theorem first_integral_of_mem (ψ x : ℝ) (hw : screeningFactor p ψ x ∈ Ioo (-1) 1) :
    HasDerivAt (potential p ψ) (fieldSlope p (potential p ψ x)) x := by
  have h := ((artanh_deriv hw).comp x (screening_deriv p ψ x)).const_mul (4 * thermalVoltage p)
  apply h.congr_deriv
  unfold fieldSlope potential
  rw [show 4 * thermalVoltage p * Real.artanh (screeningFactor p ψ x) / (2 * thermalVoltage p) =
    2 * Real.artanh (screeningFactor p ψ x) by field_simp [(voltage_pos p).ne']; ring,
    sinh_twice_artanh hw]
  ring

/-- First integral on the decaying branch, including the wall derivative. -/
theorem potential_hasDerivAt (ψ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (potential p ψ)
      (-(2 * kappa p * thermalVoltage p) *
        Real.sinh (dimensionless p (potential p ψ x) / 2)) x := by
  simpa [fieldSlope, dimensionless_eq, div_div, mul_comm (thermalVoltage p) 2] using
    first_integral_of_mem p ψ x (screening_mem p ψ hx)

private theorem poisson_coefficient :
    kappa p ^ 2 * thermalVoltage p = 2 * p.z * p.F * p.c / p.ε := by
  rw [kappa_sq, thermalVoltage]
  field_simp [p.z_pos.ne', p.F_pos.ne', p.ε_pos.ne', p.R_pos.ne', p.T_pos.ne']

/-- Differentiating the first integral gives the nonlinear Poisson–Boltzmann ODE. -/
theorem potential_second_hasDerivAt (ψ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (deriv (potential p ψ)) (2 * p.z * p.F * p.c / p.ε *
      Real.sinh (dimensionless p (potential p ψ x))) x := by
  have hw := screening_mem p ψ hx
  have hd := first_integral_of_mem p ψ x hw
  have h := ((hd.div_const (2 * thermalVoltage p)).sinh).const_mul
    (-(2 * kappa p * thermalVoltage p))
  have he : deriv (potential p ψ) =ᶠ[𝓝 x] fun y => fieldSlope p (potential p ψ y) := by
    filter_upwards [(screening_deriv p ψ x).continuousAt
      (Ioo_mem_nhds hw.1 hw.2)] with y hy
    exact (first_integral_of_mem p ψ y hy).deriv
  apply (h.congr_of_eventuallyEq he).congr_deriv
  rw [← poisson_coefficient, dimensionless_eq,
    show potential p ψ x / thermalVoltage p = 2 * (potential p ψ x / (2 * thermalVoltage p))
      by ring,
    Real.sinh_two_mul]
  unfold fieldSlope
  field_simp [(voltage_pos p).ne']

private theorem exp_decay :
    Tendsto (fun x => Real.exp (-(kappa p * x))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (kappa_pos p))

/-- The potential vanishes far from the wall. -/
theorem potential_tendsto (ψ : ℝ) : Tendsto (potential p ψ) atTop (𝓝 0) := by
  have hw : Tendsto (screeningFactor p ψ) atTop (𝓝 0) := by
    unfold screeningFactor
    simpa [Function.comp_def] using
      (exp_decay p).const_mul (Real.tanh (ψ / (4 * thermalVoltage p)))
  have ha := (artanh_deriv (w := 0) (by constructor <;> norm_num)).continuousAt.tendsto
  unfold potential
  simpa [Function.comp_def] using (ha.comp hw).const_mul (4 * thermalVoltage p)

/-- The electric field vanishes in the bulk. -/
theorem potential_deriv_tendsto (ψ : ℝ) : Tendsto (deriv (potential p ψ)) atTop (𝓝 0) := by
  have h := (potential_tendsto p ψ).div_const (2 * thermalVoltage p)
  have hs := (Real.continuous_sinh.tendsto _).comp h
  apply Tendsto.congr' (f₁ := fun x => fieldSlope p (potential p ψ x))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (first_integral_of_mem p ψ x (screening_mem p ψ hx)).deriv.symm
  · simpa [fieldSlope, Function.comp_def] using hs.const_mul (-(2 * kappa p * thermalVoltage p))

private theorem scaled_limit {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a 0) (hg : g 0 = 0) :
    Tendsto (fun x => Real.exp (kappa p * x) * g (Real.exp (-(kappa p * x)))) atTop (𝓝 a) := by
  have he := tendsto_nhdsWithin_iff.mpr ⟨exp_decay p, Eventually.of_forall
    (fun x => show Real.exp (-(kappa p * x)) ∈ Ioi 0 from Real.exp_pos _)⟩
  simpa [Function.comp_def, hg, Real.exp_neg] using hd.tendsto_slope_zero_right.comp he

/-- Leading far-field amplitudes of both the potential and its spatial derivative. -/
theorem potential_decay_rate (ψ : ℝ) :
    let A := 4 * thermalVoltage p * Real.tanh (ψ / (4 * thermalVoltage p))
    Tendsto (fun x => Real.exp (kappa p * x) * potential p ψ x) atTop (𝓝 A) ∧
    Tendsto (fun x => Real.exp (kappa p * x) * deriv (potential p ψ) x)
      atTop (𝓝 (-(kappa p) * A)) := by
  let b := Real.tanh (ψ / (4 * thermalVoltage p))
  let g := fun t : ℝ => 4 * thermalVoltage p * Real.artanh (b * t)
  have hg : g 0 = 0 := by simp [g]
  have ha : HasDerivAt Real.artanh 1 (b * 0) := by
    simpa using artanh_deriv (w := 0) (by constructor <;> norm_num)
  have hd : HasDerivAt g (4 * thermalVoltage p * b) 0 := by
    simpa [g] using
      (ha.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul b)).const_mul (4 * thermalVoltage p)
  refine ⟨scaled_limit p hd hg, ?_⟩
  have hs : HasDerivAt (fun t => fieldSlope p (g t))
      (-(kappa p) * (4 * thermalVoltage p * b)) 0 := by
    apply (((hd.div_const (2 * thermalVoltage p)).sinh).const_mul
      (-(2 * kappa p * thermalVoltage p))).congr_deriv
    rw [hg]
    simp only [zero_div, Real.cosh_zero, one_mul]
    field_simp [(voltage_pos p).ne']
  apply (scaled_limit p hs (by simp [fieldSlope, hg])).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [(first_integral_of_mem p ψ x (screening_mem p ψ hx)).deriv]
  rfl

/-- The planar half-space boundary-value problem with a bulk reference potential of zero. -/
structure SolvesPoissonBoltzmann (ψ : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The profile satisfies the Poisson–Boltzmann equation in the solution. -/
  ode : ∀ x ≥ 0, HasDerivAt (deriv φ)
    (2 * p.z * p.F * p.c / p.ε * Real.sinh (dimensionless p (φ x))) x
  /-- The potential has a spatial derivative throughout the solution. -/
  differentiable : ∀ x ≥ 0, DifferentiableAt ℝ φ x
  /-- The profile attains the specified wall potential. -/
  wall : φ 0 = ψ
  /-- The potential tends to zero in the bulk. -/
  bulk : Tendsto φ atTop (𝓝 0)
  /-- The electric field tends to zero in the bulk. -/
  bulk_deriv : Tendsto (deriv φ) atTop (𝓝 0)

/-- The diffuse-layer profile satisfies the Poisson–Boltzmann equation. -/
theorem potential_solves_poissonBoltzmann (ψ : ℝ) :
    SolvesPoissonBoltzmann p ψ (potential p ψ) :=
  ⟨fun _ => potential_second_hasDerivAt p ψ,
   fun _ hx => (potential_hasDerivAt p ψ hx).differentiableAt, potential_at_wall p ψ,
   potential_tendsto p ψ, potential_deriv_tendsto p ψ⟩

/-- Electrode charge density from the normal electric displacement at the wall. -/
def surfaceCharge (ψ : ℝ) : ℝ := -p.ε * deriv (potential p ψ) 0

private theorem charge_from_field (ψ : ℝ) :
    surfaceCharge p ψ = (2 * p.ε * kappa p * thermalVoltage p) *
      Real.sinh (ψ / (2 * thermalVoltage p)) := by
  rw [surfaceCharge, (first_integral_of_mem p ψ 0 (screening_mem p ψ le_rfl)).deriv,
    potential_at_wall, fieldSlope]
  ring

private theorem grahame_coefficient :
    2 * p.ε * kappa p * thermalVoltage p = √(8 * p.R * p.T * p.ε * p.c) := by
  have he := p.ε_pos
  have hr := p.R_pos
  have ht := p.T_pos
  have hc := p.c_pos
  have hk := kappa_pos p
  have hv := voltage_pos p
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ = 4 * p.ε ^ 2 * (kappa p ^ 2 * thermalVoltage p) * thermalVoltage p := by ring
    _ = _ := by
      rw [poisson_coefficient, thermalVoltage]
      field_simp [he.ne', p.z_pos.ne', p.F_pos.ne']
      ring

private theorem half_argument (ψ : ℝ) :
    ψ / (2 * thermalVoltage p) = p.z * p.F * ψ / (2 * p.R * p.T) := by
  simp only [thermalVoltage, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The Grahame relation expresses surface charge through the wall potential. -/
theorem grahame (ψ : ℝ) :
    surfaceCharge p ψ = √(8 * p.R * p.T * p.ε * p.c) *
      Real.sinh (p.z * p.F * ψ / (2 * p.R * p.T)) := by
  rw [charge_from_field, grahame_coefficient, half_argument]

/-- The monovalent Grahame relation uses the thermal voltage. -/
theorem grahame_one_one (hz : p.z = 1) (ψ : ℝ) :
    surfaceCharge p ψ = √(8 * p.R * p.T * p.ε * p.c) *
      Real.sinh (p.F * ψ / (2 * p.R * p.T)) := by simpa [hz] using grahame p ψ

/-- Reversing the wall potential reverses the surface charge. -/
theorem surfaceCharge_neg (ψ : ℝ) : surfaceCharge p (-ψ) = -surfaceCharge p ψ := by
  simp [charge_from_field, neg_div]

/-- Zero wall potential leaves the surface uncharged. -/
theorem surfaceCharge_zero : surfaceCharge p 0 = 0 := by simp [charge_from_field]

/-- The surface is uncharged exactly at zero potential. -/
theorem surfaceCharge_eq_zero_iff (ψ : ℝ) : surfaceCharge p ψ = 0 ↔ ψ = 0 := by
  simp [charge_from_field, Real.sinh_eq_zero, (voltage_pos p).ne', (kappa_pos p).ne', p.ε_pos.ne']

/-- Differential capacitance per unit area as the electrode charge response. -/
def differentialCapacitance : ℝ → ℝ := deriv (surfaceCharge p)

/-- The potential derivative of surface charge is the differential capacitance. -/
theorem surfaceCharge_hasDerivAt (ψ : ℝ) :
    HasDerivAt (surfaceCharge p)
      (p.ε * kappa p * Real.cosh (p.z * p.F * ψ / (2 * p.R * p.T))) ψ := by
  rw [funext (charge_from_field p)]
  have h := (((hasDerivAt_id ψ).div_const (2 * thermalVoltage p)).sinh).const_mul
    (2 * p.ε * kappa p * thermalVoltage p)
  apply h.congr_deriv
  dsimp
  rw [← half_argument]
  field_simp [(voltage_pos p).ne']

/-- The capacitance varies as a hyperbolic cosine of the scaled potential. -/
theorem differentialCapacitance_eq (ψ : ℝ) :
    differentialCapacitance p ψ = p.ε * kappa p * Real.cosh (p.z * p.F * ψ / (2 * p.R * p.T)) :=
  (surfaceCharge_hasDerivAt p ψ).deriv

/-- Reversing the potential preserves differential capacitance. -/
theorem differentialCapacitance_neg (ψ : ℝ) :
    differentialCapacitance p (-ψ) = differentialCapacitance p ψ := by
  simp [differentialCapacitance_eq, neg_div]

/-- The linear charge response at zero bias is the Debye–Hückel capacitance. -/
theorem differentialCapacitance_zero : differentialCapacitance p 0 = p.ε * kappa p := by
  simp [differentialCapacitance_eq]

/-- Differential capacitance is minimized at zero potential. -/
theorem differentialCapacitance_min (ψ : ℝ) :
    differentialCapacitance p 0 ≤ differentialCapacitance p ψ := by
  rw [differentialCapacitance_zero, differentialCapacitance_eq]
  exact le_mul_of_one_le_right (mul_pos p.ε_pos (kappa_pos p)).le (Real.one_le_cosh _)

/-- Only zero potential attains the capacitance minimum. -/
theorem differentialCapacitance_eq_min_iff (ψ : ℝ) :
    differentialCapacitance p ψ = differentialCapacitance p 0 ↔ ψ = 0 := by
  refine ⟨fun h => by
    by_contra hn
    have harg := div_ne_zero (mul_ne_zero (mul_ne_zero p.z_pos.ne' p.F_pos.ne') hn)
      (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) p.R_pos.ne') p.T_pos.ne')
    have hlt := lt_mul_of_one_lt_right (mul_pos p.ε_pos (kappa_pos p)) (Real.one_lt_cosh.mpr harg)
    rw [differentialCapacitance_zero, differentialCapacitance_eq] at h
    exact hlt.ne' h, fun h => h ▸ rfl⟩

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

variable (a : Parameters)

/-- Thermal state supplied by the diffuse-layer parameters. -/
def layerState : ThermalState := { T := a.T, T_pos := a.T_pos, R := a.R, R_pos := a.R_pos }

/-- Potential scale of an ion with positive valence magnitude. -/
def layerVoltage : Quantity ElectricPotential :=
  Quantity.cast (by dim_eq) (molarThermalEnergyQuantity (layerState a) /
    (a.z • faradayQuantity ⟨a.F, a.F_pos⟩))

/-- The voltage scale is positive for a physical electrolyte. -/
theorem layerVoltage_pos (hz : 0 < a.z) : 0 < (layerVoltage a).value :=
  div_pos (mul_pos a.R_pos a.T_pos) (mul_pos hz a.F_pos)

/-- A positive wall voltage reduced by the layer scale gives the model coordinate. -/
theorem layerVoltage_ratio (φ : Quantity ElectricPotential) (_hφ : 0 < φ.value) :
    (φ / layerVoltage a).value = dimensionless a φ.value := by
  change φ.value / (a.R * a.T / (a.z * a.F)) = a.z * a.F * φ.value / (a.R * a.T)
  rw [div_div_eq_mul_div, mul_comm φ.value]

/-- Thermal data of the electrolyte, shared with the voltage calculation. -/
def Parameters.toThermalState (p : Parameters) : ThermalState := layerState p

/-- Molar charge of singly charged ions. -/
def Parameters.toFaradayConstant (p : Parameters) : FaradayConstant := ⟨p.F, p.F_pos⟩

/-- Set the bulk state while retaining permittivity, valence and Faraday constant. -/
def Parameters.withSolutionState (p : Parameters) (s : SolutionState) : Parameters :=
  { p with R := s.R, T := s.T, c := s.c, R_pos := s.R_pos, T_pos := s.T_pos, c_pos := s.c_pos }

/-- The squared screening length is the reciprocal bulk susceptibility. -/
theorem debyeLength_sq_of_solutionState (s : SolutionState) :
    (kappa (a.withSolutionState s))⁻¹ ^ 2 =
      a.ε * s.R * s.T / (2 * a.z ^ 2 * a.toFaradayConstant.F ^ 2 * s.c) := by
  rw [inv_pow, kappa_sq, inv_div]
  rfl

/-- Positive thermal energy and molar charge give a positive ionic voltage scale. -/
theorem thermalVoltage_pos (hz : 0 < a.z) : 0 < thermalVoltage a :=
  div_pos (molarThermalEnergyQuantity_pos a.toThermalState)
    (mul_pos hz a.toFaradayConstant.F_pos)

end

end Chemlib.Electrochemistry.GouyChapman
