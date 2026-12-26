/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hagen-Poiseuille flow in a circular tube

Steady laminar flow of a Newtonian fluid through a circular tube is governed by the radial form of
the Stokes equations, `(1 / r) * d/dr (r * mu * u') = dp/dz`, together with no slip at the wall,
continuity of the axial velocity on the closed radial interval and a finite axial velocity gradient
on the open interval. Writing the equation as a first-order system with an explicit velocity
gradient, solving that boundary value problem gives the parabolic velocity profile, differentiating
it at the wall gives the wall shear stress, and integrating the profile over the cross section with
the fundamental theorem of calculus gives the volumetric flow rate, which is quartic in the radius
and linear in the pressure drop. The mean velocity is exactly half the centreline value and equals
the flow rate divided by the cross-sectional area. The model assumes fully developed, laminar,
isothermal flow of a Newtonian fluid with constant viscosity and positive pressure drop, viscosity,
tube length and radius; entrance effects, turbulence, compressibility and non-Newtonian rheology lie
outside it.

## Physical scope

- **Physical idealizations**: Steady, fully developed laminar flow of an incompressible
  Newtonian fluid with constant viscosity in a circular tube, with no slip at the wall.
- **Validity regime**: Positive pressure drop `dp`, viscosity `mu`, tube length `L` and radius
  `R`; the axial velocity is continuous on the closed radial interval with finite gradient
  on its interior, and the radial Stokes equation holds on `(0, R)`.
- **Failure modes**: Turbulence, entrance effects, compressibility, non-Newtonian rheology
  and nonpositive physical parameters lie outside the model; the wall shear closed form
  requires `mu`, `L` and `R` nonzero.
- **Regime-independent results**: `velocityProfile_eq_of_radialODE`,
  `flowRate_eq_hagenPoiseuille`, `flowRate_quartic`, `flowRate_linear_in_pressure`,
  `flowRate_strictMono_radius`, `meanVelocity_eq_closedForm`,
  `meanVelocity_eq_half_centreline` and `wallShear_eq`.
-/

@[expose] public section

namespace Chemlib.ChemicalEngineering.HagenPoiseuille

noncomputable section

/-- Axial velocity at radial position `r` in a tube of radius `R` driven by the pressure drop `dp`
over the length `L`. -/
def velocityProfile (dp mu L R r : ℝ) : ℝ := dp * (R ^ 2 - r ^ 2) / (4 * mu * L)

/-- Volumetric flow rate through the tube: the axial velocity integrated over the circular cross
section with the annular area element `2 * π * r * dr`. The Hagen-Poiseuille closed form
`π * R ^ 4 * dp / (8 * μ * L)` is a theorem (`flowRate_eq_hagenPoiseuille`), not the definition. -/
noncomputable def flowRate (dp mu L R : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..R, r * velocityProfile dp mu L R r

/-- Cross-section averaged velocity: the volumetric flow rate divided by the cross-sectional area.
Its closed form `dp * R ^ 2 / (8 * μ * L)` is a theorem (`meanVelocity_eq_closedForm`), not the
definition. -/
noncomputable def meanVelocity (dp mu L R : ℝ) : ℝ := flowRate dp mu L R / (Real.pi * R ^ 2)

/-- Wall shear stress, the viscous traction at the tube wall taken from the radial derivative of
the velocity profile. -/
noncomputable def wallShear (mu dp L R : ℝ) : ℝ :=
  -mu * deriv (velocityProfile dp mu L R) R

private theorem profile_hasDerivAt (dp mu L R r : ℝ) :
    HasDerivAt (velocityProfile dp mu L R) (dp * (-2 * r) / (4 * mu * L)) r := by
  unfold velocityProfile
  convert (((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul dp).div_const (4 * mu * L)
    using 1
  ring

private theorem constant_on_radius {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn f (Set.Icc 0 R))
    (hd : ∀ x ∈ Set.Ioo 0 R, HasDerivAt f 0 x) : ∃ k, ∀ x ∈ Set.Icc 0 R, f x = k := by
  obtain ⟨k, hk⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
  have heq : Set.EqOn f (fun _ => k) (Set.Ioo 0 R) := fun _ hx => hk _ hx
  exact ⟨k, fun _ hx => heq.of_subset_closure hcont continuousOn_const Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo hR.ne]) hx⟩

theorem velocityProfile_zero_at_wall {dp mu L R : ℝ} (hmu : mu ≠ 0) (hL : L ≠ 0) :
    velocityProfile dp mu L R R = 0 := by
  rw [velocityProfile, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hmu) hL)]
  simp

theorem velocityProfile_centreline {dp mu L R : ℝ} :
    velocityProfile dp mu L R 0 = dp * R ^ 2 / (4 * mu * L) := by
  simp [velocityProfile]

theorem velocityProfile_strictAntiOn {dp mu L R : ℝ} (hdp : 0 < dp) (hmu : 0 < mu) (hL : 0 < L) :
    StrictAntiOn (velocityProfile dp mu L R) (Set.Ioo 0 R) := by
  intro x hx y _ hxy
  unfold velocityProfile
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (pow_lt_pow_left₀ hxy hx.1.le (by decide : 2 ≠ 0)) _) hdp)
    (by positivity)

theorem velocityProfile_pos {dp mu L R r : ℝ} (hdp : 0 < dp) (hmu : 0 < mu) (hL : 0 < L)
    (hr : r ^ 2 < R ^ 2) :
    0 < velocityProfile dp mu L R r := by
  exact div_pos (mul_pos hdp (sub_pos.mpr hr)) (by positivity)

/-- The parabolic profile solves the radial Stokes equation with the axial pressure gradient
`-dp / L`. The tube has positive length and radius, and the fluid has positive viscosity. -/
theorem velocityProfile_satisfies_radialODE {dp mu L R r : ℝ} (hmu : 0 < mu) (hL : 0 < L)
    (hR : 0 < R) :
    HasDerivAt (fun s => s * mu * deriv (velocityProfile dp mu L R) s) (r * (-(dp / L))) r := by
  have _ := hR -- The physical tube radius is positive.
  have hflux : (fun s => s * mu * deriv (velocityProfile dp mu L R) s) =
      (fun s : ℝ => (-(dp / L) / 2) * s ^ 2) := by
    funext s
    rw [(profile_hasDerivAt dp mu L R s).deriv]
    field_simp [hmu.ne', hL.ne']
    ring
  rw [hflux]
  convert (hasDerivAt_pow 2 r).const_mul (-(dp / L) / 2) using 1
  ring

/-- Uniqueness of the boundary value problem, written as a first-order system: an axial velocity
that is continuous on the closed radial interval, differentiable on its interior with the explicit
velocity gradient `v`, and whose radial flux `r * mu * v` obeys the Stokes equation, coincides with
the parabolic profile on `[0, R]` once no slip holds at the wall. Continuity on the closed interval
is what excludes a jump at the wall, and it is what excludes the `log r` family, which is unbounded
at the axis. -/
theorem velocityProfile_eq_of_radialODE {dp mu L R : ℝ} {u v : ℝ → ℝ} (hmu : 0 < mu) (hL : 0 < L)
    (hR : 0 < R) (hcont : ContinuousOn u (Set.Icc 0 R))
    (hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R, HasDerivAt u (v r) r)
    (hflux : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun s => s * mu * v s) (r * (-(dp / L))) r)
    (hslip : u R = 0) :
    ∀ r ∈ Set.Icc 0 R, u r = velocityProfile dp mu L R r := by
  let p := velocityProfile dp mu L R
  let w := fun x => u x - p x
  let g := fun x => v x - deriv p x
  have hw : ContinuousOn w (Set.Icc 0 R) :=
    hcont.sub (fun x _ => (profile_hasDerivAt dp mu L R x).continuousAt.continuousWithinAt)
  have hd (x : ℝ) (hx : x ∈ Set.Ioo 0 R) : HasDerivAt w (g x) x :=
    (hderiv x hx).sub ((profile_hasDerivAt dp mu L R x).differentiableAt.hasDerivAt)
  -- Subtracting the two flux equations leaves a constant radial flux.
  have hzero (x : ℝ) (hx : x ∈ Set.Ioo 0 R) :
      HasDerivAt (fun s => s * mu * g s) 0 x := by
    simpa only [g, p, mul_sub, sub_self] using
      (hflux x hx).fun_sub (velocityProfile_satisfies_radialODE (dp := dp) hmu hL hR (r := x))
  obtain ⟨c, hc⟩ := IsOpen.exists_is_const_of_deriv_eq_zero
    (f := fun x => x * mu * g x) isOpen_Ioo isPreconnected_Ioo
    (fun x hx => (hzero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hzero x hx).deriv)
  -- Equal fluxes at x and x/2 make w(x) - w(x/2) constant. Continuity fixes it at zero.
  have hhalf : Set.MapsTo (fun x : ℝ => x / 2) (Set.Icc 0 R) (Set.Icc 0 R) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiff (x : ℝ) (hx : x ∈ Set.Ioo 0 R) :
      HasDerivAt (fun s => w s - w (s / 2)) 0 x := by
    have hx' : x / 2 ∈ Set.Ioo 0 R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have heq := (hc x hx).trans (hc (x / 2) hx').symm
    have hg : g x - g (x / 2) * (1 / 2) = 0 := by
      apply (mul_left_cancel₀ (mul_ne_zero hx.1.ne' hmu.ne'))
      linear_combination heq
    rw [← hg]
    have hcomp := (hd (x / 2) hx').comp x (show HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x
      from (hasDerivAt_id x).div_const 2)
    exact (hd x hx).sub hcomp
  obtain ⟨k, hk⟩ := constant_on_radius (f := fun x => w x - w (x / 2)) hR
    (hw.sub (hw.comp (by fun_prop) hhalf)) hdiff
  have hk0 := hk 0 ⟨le_rfl, hR.le⟩
  have hkR := hk R ⟨hR.le, le_rfl⟩
  simp only [zero_div, sub_self] at hk0
  have hends : w (R / 2) = w R := by linarith
  -- Rolle's theorem now supplies a zero gradient, so the constant flux vanishes.
  obtain ⟨z, hz, hgz⟩ := exists_hasDerivAt_eq_zero (by linarith : R / 2 < R)
    (hw.mono (Set.Icc_subset_Icc_left (by linarith))) hends
    (fun x hx => hd x ⟨by linarith [hx.1], hx.2⟩)
  have hcz := hc z ⟨by linarith [hz.1], hz.2⟩
  simp only [hgz, mul_zero] at hcz
  have hgzero (x : ℝ) (hx : x ∈ Set.Ioo 0 R) : g x = 0 := by
    exact (mul_eq_zero.mp ((hc x hx).trans hcz.symm)).resolve_left
      (mul_ne_zero hx.1.ne' hmu.ne')
  obtain ⟨b, hb⟩ := constant_on_radius hR hw (fun x hx => hgzero x hx ▸ hd x hx)
  intro r hr
  have heq := (hb r hr).trans (hb R ⟨hR.le, le_rfl⟩).symm
  simpa [w, p, hslip, velocityProfile_zero_at_wall hmu.ne' hL.ne', sub_eq_zero] using heq

/-- Evaluating the cross-section integral by the fundamental theorem of calculus gives the
Hagen-Poiseuille closed form; the flow rate is quartic in the radius and linear in the pressure
drop. This is a genuine integration, not the definition of `flowRate`. -/
theorem flowRate_eq_hagenPoiseuille {dp mu L R : ℝ} :
    flowRate dp mu L R = Real.pi * R ^ 4 * dp / (8 * mu * L) := by
  let F := fun x : ℝ => dp / (4 * mu * L) * (R ^ 2 * x ^ 2 / 2 - x ^ 4 / 4)
  have hd (x : ℝ) : HasDerivAt F (x * velocityProfile dp mu L R x) x := by
    unfold F velocityProfile
    convert ((((hasDerivAt_pow 2 x).const_mul (R ^ 2)).div_const 2).sub
      ((hasDerivAt_pow 4 x).div_const 4)).const_mul (dp / (4 * mu * L)) using 1
    ring
  have hcont : Continuous (fun x => x * velocityProfile dp mu L R x) :=
    continuous_id.mul (continuous_iff_continuousAt.mpr
      fun x => (profile_hasDerivAt dp mu L R x).continuousAt)
  unfold flowRate
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable ..)]
  simp only [F, div_eq_mul_inv, mul_inv_rev]
  ring

theorem flowRate_quartic {dp mu L R : ℝ} :
    flowRate dp mu L (2 * R) = 16 * flowRate dp mu L R := by
  rw [flowRate_eq_hagenPoiseuille, flowRate_eq_hagenPoiseuille]
  ring

theorem flowRate_linear_in_pressure {dp mu L R c : ℝ} :
    flowRate (c * dp) mu L R = c * flowRate dp mu L R := by
  rw [flowRate_eq_hagenPoiseuille, flowRate_eq_hagenPoiseuille]
  ring

theorem flowRate_strictMono_radius {dp mu L R1 R2 : ℝ} (hdp : 0 < dp) (hmu : 0 < mu) (hL : 0 < L)
    (hR1 : 0 < R1) (hR : R1 < R2) :
    flowRate dp mu L R1 < flowRate dp mu L R2 := by
  rw [flowRate_eq_hagenPoiseuille, flowRate_eq_hagenPoiseuille]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR hR1.le (by decide : 4 ≠ 0)) Real.pi_pos) hdp)
    (by positivity)

/-- The mean velocity reduces to the closed form `dp * R ^ 2 / (8 * μ * L)`, half the centreline
value, obtained from the evaluated flow rate divided by the cross-sectional area. -/
theorem meanVelocity_eq_closedForm {dp mu L R : ℝ} :
    meanVelocity dp mu L R = dp * R ^ 2 / (8 * mu * L) := by
  rw [meanVelocity, flowRate_eq_hagenPoiseuille]
  by_cases hR : R = 0
  · simp [hR]
  · rw [div_eq_iff (mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hR))]
    ring

theorem meanVelocity_eq_half_centreline {dp mu L R : ℝ} :
    meanVelocity dp mu L R = velocityProfile dp mu L R 0 / 2 := by
  rw [meanVelocity_eq_closedForm, velocityProfile_centreline]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The wall shear stress equals `R * dp / (2 * L)`. -/
theorem wallShear_eq {dp mu L R : ℝ} (hmu : mu ≠ 0) (hL : L ≠ 0) (hR : R ≠ 0) :
    wallShear mu dp L R = R * dp / (2 * L) := by
  rw [wallShear, (profile_hasDerivAt dp mu L R R).deriv]
  field_simp [hmu, hL, hR]
  ring

theorem wallShear_pos {dp mu L R : ℝ} (hdp : 0 < dp) (hmu : 0 < mu) (hL : 0 < L) (hR : 0 < R) :
    0 < wallShear mu dp L R := by
  rw [wallShear_eq hmu.ne' hL.ne' hR.ne']
  positivity

theorem velocityProfile_le_centreline {dp mu L R r : ℝ} (hdp : 0 < dp) (hmu : 0 < mu)
    (hL : 0 < L) (hr : r ^ 2 ≤ R ^ 2) :
    velocityProfile dp mu L R r ≤ velocityProfile dp mu L R 0 := by
  have _ := hr -- The stated comparison concerns positions inside the tube.
  rw [velocityProfile_centreline]
  unfold velocityProfile
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg r)) hdp.le) (by positivity)

open Chemlib.Foundations.Premises

/-- Advective solute throughput at uniform concentration, inferred from the
ideal dilute osmotic pressure of a non-dissociating solute. -/
def molarFlow (s : ThermalState) (osm dp mu L R : ℝ) : ℝ :=
  osm / (s.R * s.T) * flowRate dp mu L R

/-- Substitute the capillary flow law into the molar throughput. -/
@[chemlib_simp]
theorem molarFlow_eq (s : ThermalState) {osm dp mu L R : ℝ} (_hosm : 0 < osm)
    (_hdp : 0 < dp) (_hmu : 0 < mu) (_hL : 0 < L) (_hR : 0 < R) :
    molarFlow s osm dp mu L R =
      osm / (s.R * s.T) * (Real.pi * R ^ 4 * dp / (8 * mu * L)) := by
  rw [molarFlow, flowRate_eq_hagenPoiseuille]

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Volumetric flow under a pressure drop in a round tube. -/
noncomputable def pipeFlow
    (dp : Quantity Pressure)
    (mu : Quantity (Pressure + base .time))
    (len : Quantity (base .length))
    (r : Quantity (base .length)) :
    Quantity (Volume - base .time) :=
  Quantity.cast (by dim_eq) ((Real.pi • (r * r * r * r * dp)) / ((8 : ℝ) • (mu * len)))

/-- SI reading of volumetric flow under a pressure drop in a round tube. -/
@[chemlib_simp] theorem pipeFlow_value
    (dp : Quantity Pressure)
    (mu : Quantity (Pressure + base .time))
    (len : Quantity (base .length))
    (r : Quantity (base .length)) :
    (pipeFlow dp mu len r).value =
      flowRate dp.value mu.value len.value r.value := by
  unfold pipeFlow
  rw [flowRate_eq_hagenPoiseuille]
  chemlib_units

/-- Coherent unit conversion for volumetric flow under a pressure drop in a round tube. -/
@[chemlib_simp] theorem pipeFlow_toUnits (u : UnitScale)
    (dp : Quantity Pressure)
    (mu : Quantity (Pressure + base .time))
    (len : Quantity (base .length))
    (r : Quantity (base .length)) :
    toUnits u (pipeFlow dp mu len r) =
      Real.pi * toUnits u r ^ 4 * toUnits u dp / (8 * toUnits u mu * toUnits u len) := by
  simp only [pipeFlow, toUnits_cast, toUnits_mul, toUnits_div, toUnits_smul]
  ring

open Chemlib.Foundations

/-- A passive flow meter preserves the ordering of capillary flows. -/
theorem flow_readout_mono {A : Type*} [LinearTransportLaw A] (a : A)
    {μ l p q : ℝ} (r : ℝ) (hμ : 0 < μ) (hl : 0 < l) (h : p ≤ q) :
    LinearTransportLaw.J a (flowRate p μ l r) ≤ LinearTransportLaw.J a (flowRate q μ l r) := by
  rw [flowRate_eq_hagenPoiseuille, flowRate_eq_hagenPoiseuille]
  exact LinearTransportLaw.flux_mono a (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))

end Chemlib.ChemicalEngineering.HagenPoiseuille
