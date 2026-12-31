/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dimensional chemistry laws

## Physical Scope

All readings use coherent units. The SI formulas use ordinary frequency and momentum
magnitude. Absorbance assumes a homogeneous dilute sample and a decadic extinction
coefficient. The enzyme law describes initial rates with a single substrate. Electrolysis
assumes unit current efficiency and a positive electron count per reaction event.
Mobility relates velocity to applied force. Spherical drag assumes a continuum solvent,
no slip and low Reynolds number. All physical inputs are strictly positive.
-/

@[expose] public section

namespace Chemlib.Foundations.DimensionalChemistry

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Path length or hydrodynamic radius. -/
@[chemlib_dim] def Length : Dimension := base .length

/-- Linear momentum. -/
@[chemlib_dim] def Momentum : Dimension := base .mass + Velocity

/-- Area per amount of absorbing substance. -/
@[chemlib_dim] def MolarAbsorptivity : Dimension := Area - base .amount

/-- Area per time. -/
@[chemlib_dim] def Diffusivity : Dimension := Area - base .time

/-- Drift velocity per applied force. -/
@[chemlib_dim] def MechanicalMobility : Dimension := Velocity - Force

/-- Dynamic viscosity. -/
@[chemlib_dim] def Viscosity : Dimension := Pressure + base .time

section

variable (ν : Quantity Frequency)

/-- Photon energy. -/
def photonEnergy (ν : Quantity Frequency) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (planckConstant * ν)

/-- Photon energy is positive on the physical domain. -/
theorem photonEnergy_pos (hν : 0 < ν.value) :
    0 < (photonEnergy ν).value :=
  mul_pos planckConstant_pos hν

/-- The photon energy formula holds in any coherent unit system. -/
theorem photonEnergy_toUnits (u : UnitScale)
    (_hν : 0 < ν.value) :
    toUnits u (photonEnergy ν) =
      toUnits u planckConstant * toUnits u ν := by
  simp only [photonEnergy, toUnits_cast, toUnits_mul]

/-- SI reading of photon energy. -/
theorem photonEnergy_si (hν : 0 < ν.value) :
    (photonEnergy ν).value =
      planckConstantOfUnits.h * ν.value := by
  rw [planckConstantOfUnits_h]
  simpa only [toUnits_si] using photonEnergy_toUnits ν siScale hν

end

section

variable (p : Quantity Momentum)

/-- de Broglie wavelength. -/
def deBroglieWavelength (p : Quantity Momentum) :
    Quantity Length :=
  Quantity.cast (by dim_eq) (planckConstant / p)

/-- de Broglie wavelength is positive on the physical domain. -/
theorem deBroglieWavelength_pos (hp : 0 < p.value) :
    0 < (deBroglieWavelength p).value :=
  div_pos planckConstant_pos hp

/-- The de Broglie wavelength formula holds in any coherent unit system. -/
theorem deBroglieWavelength_toUnits (u : UnitScale)
    (_hp : 0 < p.value) :
    toUnits u (deBroglieWavelength p) =
      toUnits u planckConstant / toUnits u p := by
  simp only [deBroglieWavelength, toUnits_cast, toUnits_div]

/-- SI reading of de Broglie wavelength. -/
theorem deBroglieWavelength_si (hp : 0 < p.value) :
    (deBroglieWavelength p).value =
      planckConstantOfUnits.h / p.value := by
  rw [planckConstantOfUnits_h]
  simpa only [toUnits_si] using deBroglieWavelength_toUnits p siScale hp

end

section

variable (ε : Quantity MolarAbsorptivity) (b : Quantity Length) (c : Quantity Concentration)

/-- Decadic absorbance. -/
def beerLambert (ε : Quantity MolarAbsorptivity) (b : Quantity Length)
    (c : Quantity Concentration) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (ε * b * c)

/-- Decadic absorbance is positive on the physical domain. -/
theorem beerLambert_pos (hε : 0 < ε.value) (hb : 0 < b.value) (hc : 0 < c.value) :
    0 < (beerLambert ε b c).value :=
  mul_pos (mul_pos hε hb) hc

/-- The decadic absorbance formula holds in any coherent unit system. -/
theorem beerLambert_toUnits (u : UnitScale)
    (_hε : 0 < ε.value) (_hb : 0 < b.value) (_hc : 0 < c.value) :
    toUnits u (beerLambert ε b c) =
      toUnits u ε * toUnits u b * toUnits u c := by
  simp only [beerLambert, toUnits_cast, toUnits_mul]

/-- SI reading of decadic absorbance. -/
theorem beerLambert_si (hε : 0 < ε.value) (hb : 0 < b.value) (hc : 0 < c.value) :
    (beerLambert ε b c).value =
      ε.value * b.value * c.value := by
  simpa only [toUnits_si] using beerLambert_toUnits ε b c siScale hε hb hc

end

section

variable (v : Quantity ReactionRate) (K : Quantity Concentration) (s : Quantity Concentration)

/-- Initial reaction velocity. -/
def michaelisMenten (v : Quantity ReactionRate) (K : Quantity Concentration)
    (s : Quantity Concentration) :
    Quantity ReactionRate :=
  Quantity.cast (by dim_eq) (v * s / (K + s))

/-- Initial reaction velocity is positive on the physical domain. -/
theorem michaelisMenten_pos (hv : 0 < v.value) (hK : 0 < K.value) (hs : 0 < s.value) :
    0 < (michaelisMenten v K s).value :=
  div_pos (mul_pos hv hs) (add_pos hK hs)

/-- The initial reaction velocity formula holds in any coherent unit system. -/
theorem michaelisMenten_toUnits (u : UnitScale)
    (_hv : 0 < v.value) (_hK : 0 < K.value) (_hs : 0 < s.value) :
    toUnits u (michaelisMenten v K s) =
      toUnits u v * toUnits u s / (toUnits u K + toUnits u s) := by
  simp only [michaelisMenten, toUnits_cast, toUnits_mul, toUnits_div, toUnits_add]

/-- SI reading of initial reaction velocity. -/
theorem michaelisMenten_si (hv : 0 < v.value) (hK : 0 < K.value) (hs : 0 < s.value) :
    (michaelisMenten v K s).value =
      v.value * s.value / (K.value + s.value) := by
  simpa only [toUnits_si] using michaelisMenten_toUnits v K s siScale hv hK hs

end

section

variable (z : ℝ) (n : Quantity (base .amount))

/-- Charge for electrolysis of n moles with electron count z. -/
def faradayCharge (z : ℝ) (n : Quantity (base .amount)) :
    Quantity Charge :=
  Quantity.cast (by dim_eq) ((z • faradayConstant) * n)

/-- Charge for electrolysis of n moles with electron count z is positive on the physical domain. -/
theorem faradayCharge_pos (hz : 0 < z) (hn : 0 < n.value) :
    0 < (faradayCharge z n).value :=
  mul_pos (mul_pos hz faradayConstant_pos) hn

/-- Faraday's charge law in any coherent unit system. -/
theorem faradayCharge_toUnits (u : UnitScale)
    (_hz : 0 < z) (_hn : 0 < n.value) :
    toUnits u (faradayCharge z n) =
      (z * toUnits u faradayConstant) * toUnits u n := by
  simp only [faradayCharge, toUnits_cast, toUnits_mul, toUnits_smul]

/-- SI reading of charge for electrolysis of n moles with electron count z. -/
theorem faradayCharge_si (hz : 0 < z) (hn : 0 < n.value) :
    (faradayCharge z n).value =
      (z * faradayConstantOfUnits.F) * n.value := by
  rw [faradayConstantOfUnits_F]
  simpa only [toUnits_si] using faradayCharge_toUnits z n siScale hz hn

end

section

variable (z : ℝ) (q : Quantity Charge)

/-- Amount electrolyzed by charge q. -/
def faradayAmount (z : ℝ) (q : Quantity Charge) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (q / (z • faradayConstant))

/-- Amount electrolyzed by charge q is positive on the physical domain. -/
theorem faradayAmount_pos (hz : 0 < z) (hq : 0 < q.value) :
    0 < (faradayAmount z q).value :=
  div_pos hq (mul_pos hz faradayConstant_pos)

/-- The amount electrolyzed by charge q formula holds in any coherent unit system. -/
theorem faradayAmount_toUnits (u : UnitScale)
    (_hz : 0 < z) (_hq : 0 < q.value) :
    toUnits u (faradayAmount z q) =
      toUnits u q / (z * toUnits u faradayConstant) := by
  simp only [faradayAmount, toUnits_cast, toUnits_div, toUnits_smul]

/-- SI reading of amount electrolyzed by charge q. -/
theorem faradayAmount_si (hz : 0 < z) (hq : 0 < q.value) :
    (faradayAmount z q).value =
      q.value / (z * faradayConstantOfUnits.F) := by
  rw [faradayConstantOfUnits_F]
  simpa only [toUnits_si] using faradayAmount_toUnits z q siScale hz hq

end

section

variable (T : Quantity (base .temperature)) (μ : Quantity MechanicalMobility)

/-- Diffusivity from mechanical mobility. -/
def nernstEinstein (T : Quantity (base .temperature)) (μ : Quantity MechanicalMobility) :
    Quantity Diffusivity :=
  Quantity.cast (by dim_eq) (boltzmannConstant * T * μ)

/-- Diffusivity from mechanical mobility is positive on the physical domain. -/
theorem nernstEinstein_pos (hT : 0 < T.value) (hμ : 0 < μ.value) :
    0 < (nernstEinstein T μ).value :=
  mul_pos (mul_pos boltzmannConstant_pos hT) hμ

/-- The diffusivity from mechanical mobility formula holds in any coherent unit system. -/
theorem nernstEinstein_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hμ : 0 < μ.value) :
    toUnits u (nernstEinstein T μ) =
      toUnits u boltzmannConstant * toUnits u T * toUnits u μ := by
  simp only [nernstEinstein, toUnits_cast, toUnits_mul]

/-- SI reading of diffusivity from mechanical mobility. -/
theorem nernstEinstein_si (hT : 0 < T.value) (hμ : 0 < μ.value) :
    (nernstEinstein T μ).value =
      boltzmannConstantOfUnits.kB * T.value * μ.value := by
  rw [boltzmannConstantOfUnits_kB]
  simpa only [toUnits_si] using nernstEinstein_toUnits T μ siScale hT hμ

end

section

variable (T : Quantity (base .temperature)) (η : Quantity Viscosity) (r : Quantity Length)

/-- Diffusivity of a spherical particle. -/
def stokesEinstein (T : Quantity (base .temperature)) (η : Quantity Viscosity)
    (r : Quantity Length) :
    Quantity Diffusivity :=
  Quantity.cast (by dim_eq) (boltzmannConstant * T / ((6 * Real.pi : ℝ) • η * r))

/-- Diffusivity of a spherical particle is positive on the physical domain. -/
theorem stokesEinstein_pos (hT : 0 < T.value) (hη : 0 < η.value) (hr : 0 < r.value) :
    0 < (stokesEinstein T η r).value :=
  div_pos (mul_pos boltzmannConstant_pos hT)
    (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hη) hr)

/-- The diffusivity of a spherical particle formula holds in any coherent unit system. -/
theorem stokesEinstein_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hη : 0 < η.value) (_hr : 0 < r.value) :
    toUnits u (stokesEinstein T η r) =
      toUnits u boltzmannConstant * toUnits u T / (6 * Real.pi * toUnits u η * toUnits u r) := by
  simp only [stokesEinstein, toUnits_cast, toUnits_mul, toUnits_div, toUnits_smul]

/-- SI reading of diffusivity of a spherical particle. -/
theorem stokesEinstein_si (hT : 0 < T.value) (hη : 0 < η.value) (hr : 0 < r.value) :
    (stokesEinstein T η r).value =
      boltzmannConstantOfUnits.kB * T.value / (6 * Real.pi * η.value * r.value) := by
  rw [boltzmannConstantOfUnits_kB]
  simpa only [toUnits_si] using stokesEinstein_toUnits T η r siScale hT hη hr

end

section

variable (v : Quantity ReactionRate) (K s : Quantity Concentration)

/-- Every finite positive substrate concentration gives a rate below capacity. -/
theorem michaelisMenten_lt_max (hv : 0 < v.value) (hK : 0 < K.value) (hs : 0 < s.value) :
    (michaelisMenten v K s).value < v.value := by
  rw [michaelisMenten_si v K s hv hK hs, div_lt_iff₀ (add_pos hK hs)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hK) hv

/-- Increasing substrate strictly increases the initial velocity. -/
theorem michaelisMenten_strictMono (t : Quantity Concentration)
    (hv : 0 < v.value) (hK : 0 < K.value) (hs : 0 < s.value) (hst : s.value < t.value) :
    (michaelisMenten v K s).value < (michaelisMenten v K t).value := by
  have ht := hs.trans hst
  rw [michaelisMenten_si v K s hv hK hs, michaelisMenten_si v K t hv hK ht,
    div_lt_div_iff₀ (add_pos hK hs) (add_pos hK ht)]
  calc
    _ = v.value * K.value * s.value + v.value * s.value * t.value := by ring
    _ < v.value * K.value * t.value + v.value * s.value * t.value :=
      add_lt_add_left (mul_lt_mul_of_pos_left hst (mul_pos hv hK)) _
    _ = _ := by ring

/-- At the Michaelis concentration the rate is half the capacity. -/
theorem michaelisMenten_half_max (hv : 0 < v.value) (hK : 0 < K.value) :
    (michaelisMenten v K K).value = v.value / 2 := by
  rw [michaelisMenten_si v K K hv hK hK, div_eq_div_iff (add_pos hK hK).ne' two_ne_zero]
  ring

/-! The saturation law keeps the reaction-rate dimension of the established
    `michaelisMenten` definition. -/
/-- Michaelis--Menten saturation with reaction-rate output units. -/
def michaelisMentenQuantity (Vmax : Quantity ReactionRate) (Km S : Quantity Concentration) :
    Quantity ReactionRate :=
  michaelisMenten Vmax Km S

/-- The Michaelis--Menten rate has the exact substrate derivative. -/
theorem michaelisMenten_hasQuantityDerivAt
    (Vmax : Quantity ReactionRate) (Km S : Quantity Concentration)
    (hKmS : 0 < Km.value + S.value) :
    HasQuantityDerivAt (fun s : Quantity Concentration => michaelisMentenQuantity Vmax Km s)
      (Quantity.cast (by dim_eq) (Vmax * Km / ((Km + S) * (Km + S)))) S := by
  change HasDerivAt (fun t : ℝ => Vmax.value * t / (Km.value + t))
    (Vmax.value * Km.value / ((Km.value + S.value) * (Km.value + S.value))) S.value
  have hden : Km.value + S.value ≠ 0 := hKmS.ne'
  have h := ((hasDerivAt_id S.value).const_mul Vmax.value).div
    ((hasDerivAt_id S.value).const_add Km.value) hden
  convert h using 1
  · funext t
    simp [id_eq, div_eq_mul_inv]
  · simp [id_eq]
    field_simp [hden]
    ring

/-- The initial-rate slope at zero substrate is `Vmax / Km`. -/
theorem michaelisMenten_initialRate_slope
    (Vmax : Quantity ReactionRate) (Km : Quantity Concentration) (hKm : 0 < Km.value) :
    HasQuantityDerivAt (fun s : Quantity Concentration => michaelisMentenQuantity Vmax Km s)
      (Quantity.cast (by dim_eq) (Vmax / Km)) 0 := by
  change HasDerivAt (fun t : ℝ => Vmax.value * t / (Km.value + t))
    (Vmax.value / Km.value) 0
  have hden : Km.value + (0 : ℝ) ≠ 0 := by simpa using hKm.ne'
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul Vmax.value).div
    ((hasDerivAt_id (0 : ℝ)).const_add Km.value) hden
  convert h using 1
  · funext t
    simp [id_eq, div_eq_mul_inv]
  · simp [id_eq]
    field_simp [hKm.ne']

end

/-- Recover the original amount from the corresponding electrolytic charge. -/
theorem faradayAmount_charge (z : ℝ) (n : Quantity (base .amount))
    (hz : 0 < z) (hn : 0 < n.value) : faradayAmount z (faradayCharge z n) = n := by
  apply Quantity.value_injective
  rw [faradayAmount_si z _ hz (faradayCharge_pos z n hz hn), faradayCharge_si z n hz hn]
  exact mul_div_cancel_left₀ _ (mul_pos hz faradayConstantOfUnits.F_pos).ne'

section

variable (T : Quantity (base .temperature)) (η : Quantity Viscosity) (r : Quantity Length)

/-- A more viscous solvent lowers the diffusion coefficient. -/
theorem stokesEinstein_strictAnti_viscosity (η' : Quantity Viscosity)
    (hT : 0 < T.value) (hη : 0 < η.value) (hr : 0 < r.value) (h : η.value < η'.value) :
    (stokesEinstein T η' r).value < (stokesEinstein T η r).value := by
  rw [stokesEinstein_si T η' r hT (hη.trans h) hr, stokesEinstein_si T η r hT hη hr]
  exact div_lt_div_of_pos_left (mul_pos boltzmannConstantOfUnits.kB_pos hT)
    (by positivity) (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (by positivity)) hr)

/-- A larger hydrodynamic radius lowers the diffusion coefficient. -/
theorem stokesEinstein_strictAnti_radius (r' : Quantity Length)
    (hT : 0 < T.value) (hη : 0 < η.value) (hr : 0 < r.value) (h : r.value < r'.value) :
    (stokesEinstein T η r').value < (stokesEinstein T η r).value := by
  rw [stokesEinstein_si T η r' hT hη (hr.trans h), stokesEinstein_si T η r hT hη hr]
  exact div_lt_div_of_pos_left (mul_pos boltzmannConstantOfUnits.kB_pos hT)
    (by positivity) (mul_lt_mul_of_pos_left h (by positivity))

end

end

end Chemlib.Foundations.DimensionalChemistry
