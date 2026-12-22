/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.DimensionalLaws
import Chemlib.Thermodynamics.VanDerWaals
import Chemlib.Electrochemistry.ButlerVolmer
import Chemlib.ChemicalEngineering.FickDiffusion
import Chemlib.Electrochemistry.LimitingCurrent
import Chemlib.SurfaceAndCatalysis.EyringTST
import Chemlib.Thermodynamics.VanTHoffEquation

/-!
# Dimensional forms of fluid, electrode, transport and equilibrium laws

## Scope

The quantity expressions use coherent SI units. Their magnitudes recover the scalar
laws. Electrode currents are densities, and positive slab flux points from left to right.

## ModelAssumptions

The van der Waals fluid has positive attraction and excluded molar volume, with
physical molar volume above the excluded volume. Butler–Volmer kinetics use a common
exchange density. Steady planar diffusion has constant diffusivity and positive
thickness, with complete surface depletion at limiting current. The Eyring rate
assumes unit transmission and a molar Gibbs barrier. The local van 't Hoff slope
uses fixed-pressure Gibbs charts at positive temperature. Algebraic identities
retain Lean's total division even outside these physical domains.
-/

namespace Chemlib.Foundations.DimensionalLawsExt

open Chemlib.Foundations.Units Chemlib.Foundations.DimensionalLaws
open Chemlib.ChemicalEngineering Chemlib.Electrochemistry
open Chemlib.SurfaceAndCatalysis Chemlib.Thermodynamics

noncomputable section

section VanDerWaalsLaw

variable (a : Quantity (Pressure + 2 • MolarVolume)) (b : Quantity MolarVolume)
    (T : Quantity (base .temperature)) (V : Quantity MolarVolume)

/-- Van der Waals pressure at absolute temperature and molar volume. -/
def vdwPressureQ : Quantity Pressure :=
  Quantity.cast (by dim_eq) (molarThermalEnergy T / (V - b)) -
    Quantity.cast (by dim_eq) (a / V.pow 2)

/-- The pressure magnitude agrees with the scalar equation of state. -/
@[simp, chemlib_simp]
theorem vdwPressureQ_value :
    (vdwPressureQ a b T V).value =
      VanDerWaals.pressure a.value b.value gasConstant.value T.value V.value := rfl

/-- Critical temperature of the mean-field fluid. -/
def vdwCriticalTempQ : Quantity (base .temperature) :=
  Quantity.cast (by dim_eq) (((8 : ℝ) • a) / (((27 : ℝ) • gasConstant) * b))

/-- Magnitude of the critical temperature in kelvin. -/
@[simp, chemlib_simp]
theorem vdwCriticalTempQ_value :
    (vdwCriticalTempQ a b).value = 8 * a.value / (27 * gasConstant.value * b.value) := rfl

/-- Critical molar volume of the mean-field fluid. -/
def vdwCriticalVolumeQ : Quantity MolarVolume := (3 : ℝ) • b

/-- The critical molar volume is three times the excluded molar volume. -/
@[simp, chemlib_simp]
theorem vdwCriticalVolumeQ_value : (vdwCriticalVolumeQ b).value = 3 * b.value := rfl

/-- Critical pressure of the mean-field fluid. -/
def vdwCriticalPressureQ : Quantity Pressure :=
  Quantity.cast (by dim_eq) (a / ((27 : ℝ) • b.pow 2))

/-- Magnitude of the critical pressure in pascals. -/
@[simp, chemlib_simp]
theorem vdwCriticalPressureQ_value :
    (vdwCriticalPressureQ a b).value = a.value / (27 * b.value ^ 2) := rfl

variable {a b}

/-- All three critical scales are positive for positive fluid parameters. -/
theorem vdwCritical_pos (ha : 0 < a) (hb : 0 < b) :
    0 < vdwCriticalTempQ a b ∧ 0 < vdwCriticalVolumeQ b ∧ 0 < vdwCriticalPressureQ a b := by
  rw [Quantity.pos_iff] at ha hb
  simp only [Quantity.pos_iff, vdwCriticalTempQ_value, vdwCriticalVolumeQ_value,
    vdwCriticalPressureQ_value]
  exact ⟨div_pos (mul_pos (by norm_num) ha) (mul_pos (mul_pos (by norm_num) gasConstant_pos) hb),
    by positivity, by positivity⟩

/-- The critical scales give the universal van der Waals compressibility factor. -/
theorem vdwCriticalCompressibility_eq_three_eighths (ha : 0 < a) (hb : 0 < b) :
    (vdwCriticalPressureQ a b).value * (vdwCriticalVolumeQ b).value /
      (gasConstant.value * (vdwCriticalTempQ a b).value) = 3 / 8 := by
  have m : VanDerWaals.ModelAssumptions a.value b.value gasConstant.value :=
    ⟨ha, hb, gasConstant_pos⟩
  have hc : VanDerWaals.IsCritical a.value b.value gasConstant.value
      (vdwCriticalTempQ a b).value (vdwCriticalVolumeQ b).value :=
    (VanDerWaals.isCritical_iff m).mpr ⟨rfl, rfl⟩
  rw [vdwCriticalPressureQ_value, ← VanDerWaals.critical_pressure m hc]
  exact VanDerWaals.critical_compressibility m hc

end VanDerWaalsLaw

section ButlerVolmer

variable (i₀ : Quantity (base .current - Area)) (α : Quantity Dimensionless)
    (f : Quantity (-ElectricPotential)) (η : Quantity ElectricPotential)

/-- Anodic partial current density at overpotential η. -/
def bvForwardQ : Quantity (base .current - Area) :=
  Quantity.cast (add_zero _) (i₀ * Quantity.exp (Quantity.cast (by dim_eq) (α * f * η)))

/-- Cathodic partial current density as a positive magnitude for positive exchange density. -/
def bvReverseQ : Quantity (base .current - Area) :=
  Quantity.cast (add_zero _)
    (i₀ * Quantity.exp (Quantity.cast (by dim_eq) (-(Quantity.one - α) * f * η)))

/-- Net anodic current density. -/
def bvCurrentQ : Quantity (base .current - Area) :=
  bvForwardQ i₀ α f η - bvReverseQ i₀ α f η

/-- Magnitude of the forward Butler–Volmer term. -/
@[simp, chemlib_simp]
theorem bvForwardQ_value :
    (bvForwardQ i₀ α f η).value = bvForward i₀.value α.value f.value η.value := rfl

/-- Magnitude of the reverse Butler–Volmer term. -/
@[simp, chemlib_simp]
theorem bvReverseQ_value :
    (bvReverseQ i₀ α f η).value = bvReverse i₀.value α.value f.value η.value := rfl

/-- The signed density agrees with the scalar Butler–Volmer current. -/
@[simp, chemlib_simp]
theorem bvCurrentQ_value :
    (bvCurrentQ i₀ α f η).value = bvCurrent i₀.value α.value f.value η.value := rfl

/-- Positive exchange density makes the forward term positive. -/
theorem bvForwardQ_pos {i₀ : Quantity (base .current - Area)} (hi : 0 < i₀) :
    0 < bvForwardQ i₀ α f η :=
  bvForward_pos (k0 := i₀.value) hi α.value f.value η.value

/-- Positive exchange density makes the reverse term positive. -/
theorem bvReverseQ_pos {i₀ : Quantity (base .current - Area)} (hi : 0 < i₀) :
    0 < bvReverseQ i₀ α f η :=
  bvReverse_pos (k0 := i₀.value) hi α.value f.value η.value

/-- Net current density is the difference of the two partial densities. -/
theorem bvCurrentQ_eq_sub :
    bvCurrentQ i₀ α f η = bvForwardQ i₀ α f η - bvReverseQ i₀ α f η := rfl

/-- The partial currents cancel at zero overpotential. -/
theorem bvCurrentQ_zero_at_eq : bvCurrentQ i₀ α f 0 = 0 :=
  Quantity.ext (bvCurrent_zero i₀.value α.value f.value)

end ButlerVolmer

section Transport

variable (D : Quantity (Area - base .time)) (L : Quantity (base .length))
    (cLeft cRight : Quantity Concentration)

/-- Signed molar flux through a slab, oriented from left to right. -/
def slabFluxQ : Quantity (base .amount - Area - base .time) :=
  Quantity.cast (by dim_eq) (D * (cLeft - cRight) / L)

/-- The scalar slab law takes the signed concentration drop as its third argument. -/
@[simp, chemlib_simp]
theorem slabFluxQ_value :
    (slabFluxQ D L cLeft cRight).value =
      FickDiffusion.slabFlux D.value L.value (cLeft.value - cRight.value) :=
  (FickDiffusion.slabFlux_eval _ _ _).symm

variable {D L cLeft cRight}

/-- A concentration drop drives positive flux across a slab of positive thickness. -/
theorem slabFluxQ_pos_of_drop (hD : 0 < D) (hL : 0 < L) (hc : cRight < cLeft) :
    0 < slabFluxQ D L cLeft cRight := by
  rw [Quantity.pos_iff, slabFluxQ_value, FickDiffusion.slabFlux_eval]
  exact div_pos (mul_pos hD (sub_pos.mpr hc)) hL

/-- Equal face concentrations give zero flux. -/
theorem slabFluxQ_zero_of_eq (h : cLeft = cRight) :
    slabFluxQ D L cLeft cRight = 0 := by
  apply Quantity.ext
  simp [FickDiffusion.slabFlux_eval, h]

/-- Diffusion-limited current density at complete surface depletion. -/
def limitingCurrentQ (n : Quantity Dimensionless) (D : Quantity (Area - base .time))
    (δ : Quantity (base .length)) (cb : Quantity Concentration) :
    Quantity (base .current - Area) :=
  Quantity.cast (by dim_eq) (n * faradayConstant * (D / δ) * cb)

/-- Magnitude of the limiting current density with the SI Faraday constant. -/
@[simp, chemlib_simp]
theorem limitingCurrentQ_value (n : Quantity Dimensionless) (D : Quantity (Area - base .time))
    (δ : Quantity (base .length)) (cb : Quantity Concentration) :
    (limitingCurrentQ n D δ cb).value =
      LimitingCurrent.limitingCurrent n.value faradayConstant.value D.value δ.value cb.value := rfl

/-- Positive charge number, diffusivity, thickness and bulk concentration give positive density. -/
theorem limitingCurrentQ_pos {n : Quantity Dimensionless} {δ : Quantity (base .length)}
    {cb : Quantity Concentration} (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) :
    0 < limitingCurrentQ n D δ cb := by
  rw [Quantity.pos_iff, limitingCurrentQ_value]
  exact LimitingCurrent.limitingCurrent_pos hn faradayConstant_pos hD hδ hcb

end Transport

/-- Eyring frequency with a molar Gibbs barrier and unit transmission. -/
def eyringGibbsRateQ (T : Quantity (base .temperature)) (G : Quantity MolarEnergy) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq)
    (boltzmannConstant * T / planckConstant * Quantity.exp (molarActivationRatio (-G) T))

/-- The frequency magnitude agrees with the scalar Gibbs rate in SI units. -/
@[simp, chemlib_simp]
theorem eyringGibbsRateQ_value (T : Quantity (base .temperature)) (G : Quantity MolarEnergy) :
    (eyringGibbsRateQ T G).value = EyringTST.gibbsRate boltzmannConstant.value
      planckConstant.value gasConstant.value T.value G.value := rfl

/-- The Eyring frequency is positive at positive absolute temperature. -/
theorem eyringGibbsRateQ_pos {T : Quantity (base .temperature)} (hT : 0 < T)
    (G : Quantity MolarEnergy) : 0 < eyringGibbsRateQ T G := by
  rw [Quantity.pos_iff, eyringGibbsRateQ_value, EyringTST.gibbsRate]
  exact mul_pos (div_pos (mul_pos boltzmannConstant_pos hT) planckConstant_pos) (Real.exp_pos _)

/-- Slope of log equilibrium constant against reciprocal temperature. -/
def vantHoffSlopeQ (ΔH : Quantity MolarEnergy) : Quantity (base .temperature) :=
  Quantity.cast (by dim_eq) (-ΔH / gasConstant)

/-- The inverse-temperature slope has magnitude in kelvin with the sign of negative ΔH. -/
@[simp, chemlib_simp]
theorem vantHoffSlopeQ_value (ΔH : Quantity MolarEnergy) :
    (vantHoffSlopeQ ΔH).value = -ΔH.value / gasConstant.value := rfl

open ChemicalEquilibrium GibbsHelmholtz MaxwellRelations in
/-- The local enthalpy difference determines the derivative in reciprocal temperature. -/
theorem vantHoffSlopeQ_hasDerivAt {Up Ur : Field} {qp qr : State → State}
    {P : ℝ} {D : Set ℝ} (m : VanTHoffEquation.ModelAssumptions Up Ur qp qr gasConstant.value P D)
    {T : Quantity (base .temperature)} (hT : T.value ∈ D) :
    HasDerivAt (fun b => Real.log (vanTHoffConstant Up Ur qp qr gasConstant.value P b⁻¹))
      (vantHoffSlopeQ ⟨enthalpyTP Up qp (T.value, P) - enthalpyTP Ur qr (T.value, P)⟩).value
      T.value⁻¹ :=
  (VanTHoffEquation.logK_derivatives m hT).2

end
end Chemlib.Foundations.DimensionalLawsExt
