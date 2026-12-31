/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.Basic
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.Positivity

/-!
# Dimensional transport

## Physical Scope

All readings are positive magnitudes. Fick flux uses a linear concentration profile and constant
diffusivity. The flow scale omits the circular tube factor π/8 for steady laminar Newtonian flow.
Residence time assumes constant volumetric throughput. Both dimensionless numbers use the same
characteristic length convention.
-/

@[expose] public section

namespace Chemlib.ChemicalEngineering.DimensionalTransport

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Area per time. -/
@[chemlib_dim] def Diffusivity : Dimension := Area - base .time

/-- Dynamic viscosity. -/
@[chemlib_dim] def Viscosity : Dimension := Pressure + base .time

/-- Volume per time. -/
@[chemlib_dim] def VolumeFlow : Dimension := Volume - base .time

/-- Amount per area per time. -/
@[chemlib_dim] def MolarFlux : Dimension := base .amount - Area - base .time

section

variable (D : Quantity Diffusivity) (c : Quantity Concentration) (L : Quantity (base .length))

/-- Diffusive molar flux magnitude. -/
def fickFlux (D : Quantity Diffusivity) (c : Quantity Concentration) (L : Quantity (base .length))
    :
    Quantity MolarFlux :=
  Quantity.cast (by dim_eq) ((D * c) / L)

/-- Positivity of the diffusive molar flux magnitude. -/
theorem fickFlux_pos (hD : 0 < D.value) (hc : 0 < c.value) (hL : 0 < L.value) :
    0 < (fickFlux D c L).value :=
  div_pos (mul_pos hD hc) hL

/-- Coherent unit conversion for the diffusive molar flux magnitude. -/
theorem fickFlux_toUnits (u : UnitScale)
    (_hD : 0 < D.value) (_hc : 0 < c.value) (_hL : 0 < L.value) :
    toUnits u (fickFlux D c L) =
      (toUnits u D * toUnits u c) / toUnits u L := by
  simp only [fickFlux, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the diffusive molar flux magnitude. -/
theorem fickFlux_si (hD : 0 < D.value) (hc : 0 < c.value) (hL : 0 < L.value) :
    (fickFlux D c L).value =
      (D.value * c.value) / L.value := by
  simpa only [toUnits_si] using fickFlux_toUnits D c L siScale hD hc hL

end

section

variable (v : Quantity Velocity) (L : Quantity (base .length)) (D : Quantity Diffusivity)

/-- Mass Péclet number. -/
def pecletNumber (v : Quantity Velocity) (L : Quantity (base .length)) (D : Quantity Diffusivity)
    :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((v * L) / D)

/-- Positivity of the mass Péclet number. -/
theorem pecletNumber_pos (hv : 0 < v.value) (hL : 0 < L.value) (hD : 0 < D.value) :
    0 < (pecletNumber v L D).value :=
  div_pos (mul_pos hv hL) hD

/-- Coherent unit conversion for the mass Péclet number. -/
theorem pecletNumber_toUnits (u : UnitScale)
    (_hv : 0 < v.value) (_hL : 0 < L.value) (_hD : 0 < D.value) :
    toUnits u (pecletNumber v L D) =
      (toUnits u v * toUnits u L) / toUnits u D := by
  simp only [pecletNumber, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the mass Péclet number. -/
theorem pecletNumber_si (hv : 0 < v.value) (hL : 0 < L.value) (hD : 0 < D.value) :
    (pecletNumber v L D).value =
      (v.value * L.value) / D.value := by
  simpa only [toUnits_si] using pecletNumber_toUnits v L D siScale hv hL hD

end

section

variable (P : Quantity Pressure) (r : Quantity (base .length)) (μ : Quantity Viscosity)
    (L : Quantity (base .length))

/-- Hagen–Poiseuille flow scale. -/
def poiseuilleScale (P : Quantity Pressure) (r : Quantity (base .length)) (μ : Quantity Viscosity)
    (L : Quantity (base .length)) :
    Quantity VolumeFlow :=
  Quantity.cast (by dim_eq) (P * r * r * r * r / (μ * L))

/-- Positivity of the Hagen–Poiseuille flow scale. -/
theorem poiseuilleScale_pos (hP : 0 < P.value) (hr : 0 < r.value) (hμ : 0 < μ.value)
    (hL : 0 < L.value) :
    0 < (poiseuilleScale P r μ L).value :=
  div_pos (mul_pos (mul_pos (mul_pos (mul_pos hP hr) hr) hr) hr) (mul_pos hμ hL)

/-- Coherent unit conversion for the Hagen–Poiseuille flow scale. -/
theorem poiseuilleScale_toUnits (u : UnitScale)
    (_hP : 0 < P.value) (_hr : 0 < r.value) (_hμ : 0 < μ.value) (_hL : 0 < L.value) :
    toUnits u (poiseuilleScale P r μ L) =
      toUnits u P * toUnits u r ^ 4 / (toUnits u μ * toUnits u L) := by
  simp only [poiseuilleScale, toUnits_cast, toUnits_mul, toUnits_div, pow_succ, pow_zero,
    one_mul, mul_assoc]

/-- SI reading of the Hagen–Poiseuille flow scale. -/
theorem poiseuilleScale_si (hP : 0 < P.value) (hr : 0 < r.value) (hμ : 0 < μ.value)
    (hL : 0 < L.value) :
    (poiseuilleScale P r μ L).value =
      P.value * r.value ^ 4 / (μ.value * L.value) := by
  simpa only [toUnits_si] using poiseuilleScale_toUnits P r μ L siScale hP hr hμ hL

end

section

variable (V : Quantity Volume) (Q : Quantity VolumeFlow)

/-- Mean residence time. -/
def residenceTime (V : Quantity Volume) (Q : Quantity VolumeFlow) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) (V / Q)

/-- Positivity of the mean residence time. -/
theorem residenceTime_pos (hV : 0 < V.value) (hQ : 0 < Q.value) :
    0 < (residenceTime V Q).value :=
  div_pos hV hQ

/-- Coherent unit conversion for the mean residence time. -/
theorem residenceTime_toUnits (u : UnitScale)
    (_hV : 0 < V.value) (_hQ : 0 < Q.value) :
    toUnits u (residenceTime V Q) =
      toUnits u V / toUnits u Q := by
  simp only [residenceTime, toUnits_cast, toUnits_div]

/-- SI reading of the mean residence time. -/
theorem residenceTime_si (hV : 0 < V.value) (hQ : 0 < Q.value) :
    (residenceTime V Q).value =
      V.value / Q.value := by
  simpa only [toUnits_si] using residenceTime_toUnits V Q siScale hV hQ

end

section

variable (a : Quantity Velocity) (L : Quantity (base .length)) (D : Quantity Diffusivity)

/-- Sherwood number for transfer coefficient a. -/
def sherwoodNumber (a : Quantity Velocity) (L : Quantity (base .length))
    (D : Quantity Diffusivity) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((a * L) / D)

/-- Positivity of the Sherwood number for transfer coefficient a. -/
theorem sherwoodNumber_pos (ha : 0 < a.value) (hL : 0 < L.value) (hD : 0 < D.value) :
    0 < (sherwoodNumber a L D).value :=
  div_pos (mul_pos ha hL) hD

/-- Coherent unit conversion for the Sherwood number for transfer coefficient a. -/
theorem sherwoodNumber_toUnits (u : UnitScale)
    (_ha : 0 < a.value) (_hL : 0 < L.value) (_hD : 0 < D.value) :
    toUnits u (sherwoodNumber a L D) =
      (toUnits u a * toUnits u L) / toUnits u D := by
  simp only [sherwoodNumber, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the Sherwood number for transfer coefficient a. -/
theorem sherwoodNumber_si (ha : 0 < a.value) (hL : 0 < L.value) (hD : 0 < D.value) :
    (sherwoodNumber a L D).value =
      (a.value * L.value) / D.value := by
  simpa only [toUnits_si] using sherwoodNumber_toUnits a L D siScale ha hL hD

end

end

open Chemlib.Foundations.LinearTransportLaw

/-- Uniform diffusion film with a signed concentration drop. -/
structure DiffusionFilm where
  /-- Diffusivity. -/
  D : Quantity Diffusivity
  /-- Thickness. -/
  width : Quantity (base .length)
  /-- Passive diffusion. -/
  hD : 0 ≤ D.value
  /-- Positive path length. -/
  hw : 0 < width.value

/-- Scalar response in SI coordinates, with fixed material parameters. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw DiffusionFilm where
  L m := m.D.value / m.width.value
  J m x := (fickFlux m.D ⟨x⟩ m.width).value
  nonneg m := div_nonneg m.hD m.hw.le
  linear m x := by
    change m.D.value * x / m.width.value = _
    rw [div_mul_eq_mul_div]

/-- With equal reservoir concentrations the diffusive flux vanishes. -/
@[chemlib_simp] theorem DiffusionFilm.zero (m : DiffusionFilm) :
    fickFlux m.D 0 m.width = 0 := Quantity.ext (flux_zero m)

/-- Exchanging the reservoirs reverses the molar flux. -/
@[chemlib_simp] theorem DiffusionFilm.reverse (m : DiffusionFilm) (c : Quantity Concentration) :
    fickFlux m.D (-c) m.width = -fickFlux m.D c m.width := Quantity.ext (flux_neg m c.value)

/-- The film law integrates over area to yield molar throughput. -/
theorem DiffusionFilm.throughput (m : DiffusionFilm) (c : Quantity Concentration)
    (a : Quantity Area) :
    (Quantity.cast (by dim_eq) (fickFlux m.D c m.width * a) :
      Quantity (base .amount - base .time)).value = J m c.value * a.value := by
  change _ = (fickFlux m.D c m.width).value * a.value
  chemlib_units

/-- Fick's first law is a native Quantity flux-gradient expression. -/
def fickFluxGradient (D : Quantity Diffusivity)
    (gradient : Quantity (Concentration - base .length)) :
    Quantity MolarFlux :=
  Quantity.cast (by dim_eq) (-(D * gradient))

/-- The flux derivative with respect to the concentration gradient is `-D`. -/
theorem fickFluxGradient_hasQuantityDerivAt
    (D : Quantity Diffusivity) (gradient : Quantity (Concentration - base .length)) :
    HasQuantityDerivAt (fun g : Quantity (Concentration - base .length) => fickFluxGradient D g)
      (Quantity.cast (by dim_eq) (-D)) gradient := by
  change HasDerivAt (fun t : ℝ => -(D.value * t)) (-D.value) gradient.value
  simpa [mul_comm] using (hasDerivAt_id gradient.value).const_mul (-D.value)

/-- A differentiable concentration profile supplies the physical gradient at which
    the Fick flux derivative is evaluated. -/
theorem fickFluxGradient_profile
    (D : Quantity Diffusivity) (c : Quantity (base .length) → Quantity Concentration)
    (gradC : Quantity (Concentration - base .length)) (x : Quantity (base .length))
    (hc : HasQuantityDerivAt c gradC x) :
    (fickFluxGradient D gradC).value = -D.value * gradC.value ∧
      HasQuantityDerivAt (fun q => fickFluxGradient D q)
        (Quantity.cast (by dim_eq) (-D)) gradC ∧ HasQuantityDerivAt c gradC x := by
  refine ⟨?_, fickFluxGradient_hasQuantityDerivAt D gradC, hc⟩
  change -(D.value * gradC.value) = _
  ring

end Chemlib.ChemicalEngineering.DimensionalTransport
