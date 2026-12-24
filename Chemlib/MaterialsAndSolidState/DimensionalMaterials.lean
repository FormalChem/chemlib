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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum

/-!
# Dimensional laws for solids

## Physical scope

The classical harmonic limit uses a molar gas constant R per mole of atoms. The electrostatic
scale absorbs the geometric factor into effective permittivity ε. Nucleation assumes a spherical
interface and positive bulk driving magnitude. Free particles have parabolic dispersion with
reduced Planck constant ℏ. Thermal wavelengths use the ordinary Planck constant.
-/

@[expose] public section

namespace Chemlib.MaterialsAndSolidState.DimensionalMaterials

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

section

variable (R : Quantity MolarEntropy)

/-- Dulong–Petit molar heat capacity. -/
def dulongPetit (R : Quantity MolarEntropy) :
    Quantity MolarEntropy :=
  Quantity.cast (by dim_eq) ((3 : ℝ) • R)

/-- Positivity of Dulong–Petit molar heat capacity in the stated regime. -/
theorem dulongPetit_pos (hR : 0 < R.value) :
    0 < (dulongPetit R).value :=
  mul_pos (by norm_num) hR

/-- Coherent unit conversion for Dulong–Petit molar heat capacity. -/
theorem dulongPetit_toUnits (u : UnitScale)
    (_hR : 0 < R.value) :
    toUnits u (dulongPetit R) =
      3 * toUnits u R := by
  simp only [dulongPetit, toUnits_cast, toUnits_smul]

/-- SI reading of Dulong–Petit molar heat capacity. -/
theorem dulongPetit_si (hR : 0 < R.value) :
    (dulongPetit R).value =
      3 * R.value := by
  simpa only [toUnits_si] using dulongPetit_toUnits R siScale hR

end

section

variable (q : Quantity Charge) (ε : Quantity (Charge + Charge - Energy - base .length))
    (r : Quantity (base .length))

/-- Electrostatic lattice energy magnitude. -/
def latticeEnergy (q : Quantity Charge) (ε : Quantity (Charge + Charge - Energy - base .length))
    (r : Quantity (base .length)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (q * q / (ε * r))

/-- Positivity of electrostatic lattice energy magnitude in the stated regime. -/
theorem latticeEnergy_pos (hq : 0 < q.value) (hε : 0 < ε.value) (hr : 0 < r.value) :
    0 < (latticeEnergy q ε r).value :=
  div_pos (mul_pos hq hq) (mul_pos hε hr)

/-- Coherent unit conversion for electrostatic lattice energy magnitude. -/
theorem latticeEnergy_toUnits (u : UnitScale)
    (_hq : 0 < q.value) (_hε : 0 < ε.value) (_hr : 0 < r.value) :
    toUnits u (latticeEnergy q ε r) =
      toUnits u q * toUnits u q / (toUnits u ε * toUnits u r) := by
  simp only [latticeEnergy, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of electrostatic lattice energy magnitude. -/
theorem latticeEnergy_si (hq : 0 < q.value) (hε : 0 < ε.value) (hr : 0 < r.value) :
    (latticeEnergy q ε r).value =
      q.value * q.value / (ε.value * r.value) := by
  simpa only [toUnits_si] using latticeEnergy_toUnits q ε r siScale hq hε hr

end

section

variable (γ : Quantity (Energy - Area)) (g : Quantity (Energy - Volume))

/-- Critical nucleus radius. -/
def criticalRadius (γ : Quantity (Energy - Area)) (g : Quantity (Energy - Volume)) :
    Quantity (base .length) :=
  Quantity.cast (by dim_eq) ((2 : ℝ) • γ / g)

/-- Positivity of critical nucleus radius in the stated regime. -/
theorem criticalRadius_pos (hγ : 0 < γ.value) (hg : 0 < g.value) :
    0 < (criticalRadius γ g).value :=
  div_pos (mul_pos (by norm_num) hγ) hg

/-- Coherent unit conversion for critical nucleus radius. -/
theorem criticalRadius_toUnits (u : UnitScale)
    (_hγ : 0 < γ.value) (_hg : 0 < g.value) :
    toUnits u (criticalRadius γ g) =
      2 * toUnits u γ / toUnits u g := by
  simp only [criticalRadius, toUnits_cast, toUnits_div, toUnits_smul]

/-- SI reading of critical nucleus radius. -/
theorem criticalRadius_si (hγ : 0 < γ.value) (hg : 0 < g.value) :
    (criticalRadius γ g).value =
      2 * γ.value / g.value := by
  simpa only [toUnits_si] using criticalRadius_toUnits γ g siScale hγ hg

end

section

variable (ℏ : Quantity Action) (k : Quantity (-base .length)) (m : Quantity (base .mass))

/-- Free electron Fermi energy. -/
def fermiEnergy (ℏ : Quantity Action) (k : Quantity (-base .length)) (m : Quantity (base .mass)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (ℏ * ℏ * (k * k) / ((2 : ℝ) • m))

/-- Positivity of free electron Fermi energy in the stated regime. -/
theorem fermiEnergy_pos (hℏ : 0 < ℏ.value) (hk : 0 < k.value) (hm : 0 < m.value) :
    0 < (fermiEnergy ℏ k m).value :=
  div_pos (mul_pos (mul_pos hℏ hℏ) (mul_pos hk hk)) (mul_pos (by norm_num) hm)

/-- Coherent unit conversion for free electron Fermi energy. -/
theorem fermiEnergy_toUnits (u : UnitScale)
    (_hℏ : 0 < ℏ.value) (_hk : 0 < k.value) (_hm : 0 < m.value) :
    toUnits u (fermiEnergy ℏ k m) =
      toUnits u ℏ * toUnits u ℏ * (toUnits u k * toUnits u k) / (2 * toUnits u m) := by
  simp only [fermiEnergy, toUnits_cast, toUnits_mul, toUnits_div, toUnits_smul]

/-- SI reading of free electron Fermi energy. -/
theorem fermiEnergy_si (hℏ : 0 < ℏ.value) (hk : 0 < k.value) (hm : 0 < m.value) :
    (fermiEnergy ℏ k m).value =
      ℏ.value * ℏ.value * (k.value * k.value) / (2 * m.value) := by
  simpa only [toUnits_si] using fermiEnergy_toUnits ℏ k m siScale hℏ hk hm

end

section

variable (m : Quantity (base .mass)) (T : Quantity (base .temperature))

/-- Squared thermal de Broglie wavelength. -/
def thermalWavelengthSq (m : Quantity (base .mass)) (T : Quantity (base .temperature)) :
    Quantity Area :=
  Quantity.cast (by dim_eq)
    (planckConstant * planckConstant / ((2 * Real.pi) • m * boltzmannConstant * T))

/-- Positivity of squared thermal de Broglie wavelength in the stated regime. -/
theorem thermalWavelengthSq_pos (hm : 0 < m.value) (hT : 0 < T.value) :
    0 < (thermalWavelengthSq m T).value :=
  div_pos (mul_pos planckConstant_pos planckConstant_pos)
    (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm) boltzmannConstant_pos) hT)

/-- Coherent unit conversion for squared thermal de Broglie wavelength. -/
theorem thermalWavelengthSq_toUnits (u : UnitScale)
    (_hm : 0 < m.value) (_hT : 0 < T.value) :
    toUnits u (thermalWavelengthSq m T) =
      toUnits u planckConstant * toUnits u planckConstant /
        ((2 * Real.pi) * toUnits u m * toUnits u boltzmannConstant * toUnits u T) := by
  simp only [thermalWavelengthSq, toUnits_cast, toUnits_mul, toUnits_div, toUnits_smul]

/-- SI reading of squared thermal de Broglie wavelength. -/
theorem thermalWavelengthSq_si (hm : 0 < m.value) (hT : 0 < T.value) :
    (thermalWavelengthSq m T).value =
      planckConstant.value * planckConstant.value / ((2 * Real.pi) * m.value *
        boltzmannConstant.value * T.value) := by
  simpa only [toUnits_si] using thermalWavelengthSq_toUnits m T siScale hm hT

end

end

end Chemlib.MaterialsAndSolidState.DimensionalMaterials
