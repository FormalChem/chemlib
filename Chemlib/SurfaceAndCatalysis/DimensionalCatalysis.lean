/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.SurfaceAndCatalysis.ThermalDesorptionQuantity
public import Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood
public import Chemlib.SurfaceAndCatalysis.FowlerGuggenheim
public import Chemlib.SurfaceAndCatalysis.EyringTST
public import Chemlib.Meta.CRNTactics

public import Chemlib.SurfaceAndCatalysis.MetalDispersion
public import Chemlib.SurfaceAndCatalysis.AdsorptionRelaxation
public import Chemlib.SurfaceAndCatalysis.MarsVanKrevelen
public import Chemlib.SurfaceAndCatalysis.SurfaceDiffusion
public import Chemlib.SurfaceAndCatalysis.UnicyclicCatalyticCycle
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.NormNum

/-!
# Dimensional laws for surface catalysis

## Physical scope

Turnover uses a molar rate and the amount of active sites. Langmuir exposure assumes a single gas.
BET capacity is the amount covering the accessible area at a fixed molar footprint. The ideal gas
factor P/(k_B T) in Hertz–Knudsen impingement is a number density. A one-sided normal velocity
factor is still needed for flux.
-/

@[expose] public section

namespace Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (r : Quantity (base .amount - base .time)) (n : Quantity (base .amount))

/-- Site turnover frequency. -/
def turnoverFrequency (r : Quantity (base .amount - base .time)) (n : Quantity (base .amount)) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) (r / n)

/-- Positivity of site turnover frequency in the stated regime. -/
theorem turnoverFrequency_pos (hr : 0 < r.value) (hn : 0 < n.value) :
    0 < (turnoverFrequency r n).value :=
  div_pos hr hn

/-- Coherent unit conversion for site turnover frequency. -/
theorem turnoverFrequency_toUnits (u : UnitScale)
    (_hr : 0 < r.value) (_hn : 0 < n.value) :
    toUnits u (turnoverFrequency r n) =
      toUnits u r / toUnits u n := by
  simp only [turnoverFrequency, toUnits_cast, toUnits_div]

/-- SI reading of site turnover frequency. -/
theorem turnoverFrequency_si (hr : 0 < r.value) (hn : 0 < n.value) :
    (turnoverFrequency r n).value =
      r.value / n.value := by
  simpa only [toUnits_si] using turnoverFrequency_toUnits r n siScale hr hn

end

section

variable (K : Quantity InversePressure) (P : Quantity Pressure)

/-- Langmuir exposure. -/
def langmuirExposure (K : Quantity InversePressure) (P : Quantity Pressure) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (K * P)

/-- Positivity of Langmuir exposure in the stated regime. -/
theorem langmuirExposure_pos (hK : 0 < K.value) (hP : 0 < P.value) :
    0 < (langmuirExposure K P).value :=
  mul_pos hK hP

/-- Coherent unit conversion for Langmuir exposure. -/
theorem langmuirExposure_toUnits (u : UnitScale)
    (_hK : 0 < K.value) (_hP : 0 < P.value) :
    toUnits u (langmuirExposure K P) =
      toUnits u K * toUnits u P := by
  simp only [langmuirExposure, toUnits_cast, toUnits_mul]

/-- SI reading of Langmuir exposure. -/
theorem langmuirExposure_si (hK : 0 < K.value) (hP : 0 < P.value) :
    (langmuirExposure K P).value =
      K.value * P.value := by
  simpa only [toUnits_si] using langmuirExposure_toUnits K P siScale hK hP

end

section

variable (γ : Quantity (Energy - Area)) (A : Quantity Area)

/-- Surface formation energy. -/
def surfaceEnergy (γ : Quantity (Energy - Area)) (A : Quantity Area) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (γ * A)

/-- Positivity of surface formation energy in the stated regime. -/
theorem surfaceEnergy_pos (hγ : 0 < γ.value) (hA : 0 < A.value) :
    0 < (surfaceEnergy γ A).value :=
  mul_pos hγ hA

/-- Coherent unit conversion for surface formation energy. -/
theorem surfaceEnergy_toUnits (u : UnitScale)
    (_hγ : 0 < γ.value) (_hA : 0 < A.value) :
    toUnits u (surfaceEnergy γ A) =
      toUnits u γ * toUnits u A := by
  simp only [surfaceEnergy, toUnits_cast, toUnits_mul]

/-- SI reading of surface formation energy. -/
theorem surfaceEnergy_si (hγ : 0 < γ.value) (hA : 0 < A.value) :
    (surfaceEnergy γ A).value =
      γ.value * A.value := by
  simpa only [toUnits_si] using surfaceEnergy_toUnits γ A siScale hγ hA

end

section

variable (A : Quantity Area) (a : Quantity (Area - base .amount))

/-- BET monolayer amount. -/
def betCapacity (A : Quantity Area) (a : Quantity (Area - base .amount)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (A / a)

/-- Positivity of BET monolayer amount in the stated regime. -/
theorem betCapacity_pos (hA : 0 < A.value) (ha : 0 < a.value) :
    0 < (betCapacity A a).value :=
  div_pos hA ha

/-- Coherent unit conversion for BET monolayer amount. -/
theorem betCapacity_toUnits (u : UnitScale)
    (_hA : 0 < A.value) (_ha : 0 < a.value) :
    toUnits u (betCapacity A a) =
      toUnits u A / toUnits u a := by
  simp only [betCapacity, toUnits_cast, toUnits_div]

/-- SI reading of BET monolayer amount. -/
theorem betCapacity_si (hA : 0 < A.value) (ha : 0 < a.value) :
    (betCapacity A a).value =
      A.value / a.value := by
  simpa only [toUnits_si] using betCapacity_toUnits A a siScale hA ha

end

section

variable (P : Quantity Pressure) (T : Quantity (base .temperature))

/-- Hertz–Knudsen number density factor. -/
def impingementDensity (P : Quantity Pressure) (T : Quantity (base .temperature)) :
    Quantity (-Volume) :=
  Quantity.cast (by dim_eq) (P / (boltzmannConstant * T))

/-- Positivity of Hertz–Knudsen number density factor in the stated regime. -/
theorem impingementDensity_pos (hP : 0 < P.value) (hT : 0 < T.value) :
    0 < (impingementDensity P T).value :=
  div_pos hP (mul_pos boltzmannConstant_pos hT)

/-- Coherent unit conversion for Hertz–Knudsen number density factor. -/
theorem impingementDensity_toUnits (u : UnitScale)
    (_hP : 0 < P.value) (_hT : 0 < T.value) :
    toUnits u (impingementDensity P T) =
      toUnits u P / (toUnits u boltzmannConstant * toUnits u T) := by
  simp only [impingementDensity, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of Hertz–Knudsen number density factor. -/
theorem impingementDensity_si (hP : 0 < P.value) (hT : 0 < T.value) :
    (impingementDensity P T).value =
      P.value / (boltzmannConstant.value * T.value) := by
  simpa only [toUnits_si] using impingementDensity_toUnits P T siScale hP hT

end

end

end Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

noncomputable section

namespace Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open IsothermClass AdsorptionIsotherm

/-- Number of moles adsorbed at the specified pressure on a surface of known capacity. -/
def adsorbedAmount {M : Type*} [AdsorptionIsotherm M] (m : M)
    (p : Quantity Pressure) (n : Quantity (base .amount)) : Quantity (base .amount) :=
  coverage m p.value • n

/-- Fractional coverage bounds uptake by the site inventory. -/
theorem adsorbedAmount_bounds {M : Type*} [AdsorptionIsotherm M] (m : M)
    (p : Quantity Pressure) (n : Quantity (base .amount)) (hp : 0 ≤ p.value) (hn : 0 ≤ n.value) :
    (adsorbedAmount m p n).value ∈ Set.Icc 0 n.value := by
  obtain ⟨h₀, h₁⟩ := coverage_mem_Icc_of_pressureQuantity m p hp
  exact ⟨mul_nonneg h₀ hn, mul_le_of_le_one_left hn h₁⟩

/-- Coherent amount units preserve the fractional loading. -/
@[chemlib_simp] theorem adsorbedAmount_units {M : Type*} [AdsorptionIsotherm M] (m : M)
    (u : UnitScale) (p : Quantity Pressure) (n : Quantity (base .amount)) :
    toUnits u (adsorbedAmount m p n) = coverage m p.value * toUnits u n :=
  toUnits_smul u _ _

/-- The equilibrium adsorption fraction bounds uptake for a kinetic bath too. -/
theorem equilibrium_uptake_le {ka kd : ℝ} (ha : 0 ≤ ka) (hd : 0 < kd)
    (p : Quantity Pressure) (n : Quantity (base .amount)) (hp : 0 ≤ p.value) (hn : 0 ≤ n.value) :
    (AdsorptionRelaxation.equilibrium ka kd p.value • n).value ≤ n.value :=
  mul_le_of_le_one_left hn (AdsorptionRelaxation.equilibrium_mem_unitInterval ha hd hp).2

/-- Geometric dispersion stays physical exactly above the critical diameter. -/
theorem dispersion_limit (v : Quantity Volume) (a : Quantity Area) (d : Quantity (base .length))
    (hv : 0 < v.value) (ha : 0 < a.value) (hd : 0 < d.value) :
    MetalDispersion.dispersion v.value a.value d.value ≤ 1 ↔
      (MetalDispersion.criticalDiameterQ v a).value ≤ d.value := by
  rw [MetalDispersion.criticalDiameterQ_value, MetalDispersion.dispersion_le_one_iff hv ha hd]

/-- The two-dimensional lattice walk contributes a factor of four. -/
@[chemlib_simp] theorem planar_hopping (a : Quantity (base .length)) (r : Quantity Frequency) :
    (SurfaceDiffusion.hopDiffusivity 2 a r).value = a.value ^ 2 * r.value / 4 := by
  rw [SurfaceDiffusion.hopDiffusivity_value, SurfaceDiffusion.diffusivity_two]

/-- Converting steady production back to turnover recovers the signed frequency. -/
@[chemlib_simp] theorem recover_turnover (n : Quantity (base .amount)) (r : Quantity Frequency)
    (dt : Quantity (base .time)) (hn : 0 < n.value) (ht : 0 < dt.value) :
    (UnicyclicCatalyticCycle.turnoverAmount n r dt / dt / n).value = r.value := by
  rw [Quantity.div_value, Quantity.div_value, UnicyclicCatalyticCycle.turnoverAmount_value,
    mul_div_cancel_right₀ _ ht.ne', mul_comm, mul_div_cancel_right₀ _ hn.ne']

/-- The reciprocal of a two-stage redox frequency adds the elementary residence times. -/
@[chemlib_simp] theorem redox_residence (a b : Quantity Frequency)
    (ha : 0 < a.value) (hb : 0 < b.value) :
    (MarsVanKrevelen.turnoverQ a b).value⁻¹ = a.value⁻¹ + b.value⁻¹ := by
  rw [MarsVanKrevelen.turnoverQ_value]
  exact (MarsVanKrevelen.rate_resistance_and_bounds ha hb).1

end Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

end

namespace Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

/-- Four successive surface intermediates in a turnover cycle. -/
def turnoverMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![-1, 0, 0, 1;
     1, -1, 0, 0;
     0, 1, -1, 0;
     0, 0, 1, -1]

/-- A strictly positive conserved weighting of the turnover coordinates. -/
theorem turnover_conserved_weights :
    ∃ w : Fin 4 → ℚ, (∀ i, 0 < w i) ∧ ∀ j : Fin 4,
      ∑ i, w i * turnoverMatrix i j = 0 := by
  chemlib_crn

/-- A steady flux that uses every turnover channel. -/
theorem turnover_steady_flux :
    ∃ v : Fin 4 → ℚ, (∀ j, 0 < v j) ∧ ∀ i : Fin 4,
      ∑ j, turnoverMatrix i j * v j = 0 := by
  chemlib_crn

end Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

namespace Chemlib.SurfaceAndCatalysis.DimensionalCatalysis

open Chemlib.Foundations.Units

/-- A subunit partition ratio and repulsive lateral interactions give a positive
sum of the activation and interaction energies. -/
theorem corrected_barrier_pos (R : Quantity MolarEntropy) (T : Quantity (base .temperature))
    (K : Quantity Dimensionless) (W : Quantity MolarEnergy) (θ : ℝ)
    (hR : 0 < R.value) (hT : 0 < T.value) (hk : 0 < K.value) (hl : K.value < 1)
    (hw : 0 ≤ W.value) :
    0 < (EyringTST.activationGibbsQ R T K).value + (FowlerGuggenheim.lateralEnergy W θ).value :=
  add_pos_of_pos_of_nonneg (EyringTST.activationGibbsQ_pos R T K hR hT hk hl)
    (FowlerGuggenheim.lateralEnergy_nonneg W θ hw)

/-- At positive pressures the bimolecular surface rate lies strictly between
zero and a quarter of its turnover scale. -/
theorem turnover_window (k : Quantity Frequency) {a b x y : ℝ} (hk : 0 < k.value)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    LangmuirHinshelwood.rate k.value a b x y ∈ Set.Ioo 0 (k.value / 4) :=
  ⟨LangmuirHinshelwood.rate_pos hk ha hb hx hy,
    LangmuirHinshelwood.rate_lt_quarter hk ha hb hx.le hy⟩

open ThermalDesorptionQuantity

/-- A positive temperature ramp preserves positive desorption at fixed loading. -/
theorem ramp_desorption_pos (ν : Quantity Frequency) (E : Quantity MolarEnergy)
    (R : Quantity MolarEntropy) (T : Quantity (base .temperature)) (β : Quantity HeatingRate)
    (t : Quantity (base .time)) (θ : ℝ) (hν : 0 < ν.value) (hR : 0 < R.value)
    (hT : 0 < T.value) (hβ : 0 < β.value) (ht : 0 ≤ t.value) (hθ : 0 < θ) :
    0 < (polanyiWigner ν E R (ramp T β t) θ).value :=
  polanyiWigner_pos ν E R _ θ hν hR (ramp_pos T β t hT hβ ht) hθ

end Chemlib.SurfaceAndCatalysis.DimensionalCatalysis
