/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.StatisticalMechanics.CanonicalSystem

public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Meta.DimEq
public import Mathlib.Tactic.Positivity

/-!
# Dimensional spectroscopy

## Physical scope

The speed v and wavelength refer to the same medium. Frequency and wavenumber count cycles. The
rotor is rigid and the oscillator harmonic. The thermal to photon energy ratio compares scales
only and does not predict a Doppler linewidth. All inputs are positive.
-/

@[expose] public section

namespace Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Cycles per length. -/
@[chemlib_dim] def Wavenumber : Dimension := -base .length

/-- Moment of inertia. -/
@[chemlib_dim] def Inertia : Dimension := base .mass + Area

section

variable (v : Quantity Velocity) (lam : Quantity (base .length))

/-- Photon energy from wavelength. -/
def photonEnergy (v : Quantity Velocity) (lam : Quantity (base .length)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) ((planckConstant * v) / lam)

/-- Positivity of the photon energy from wavelength. -/
theorem photonEnergy_pos (hv : 0 < v.value) (hlam : 0 < lam.value) :
    0 < (photonEnergy v lam).value :=
  div_pos (mul_pos planckConstant_pos hv) hlam

/-- Coherent unit conversion for the photon energy from wavelength. -/
theorem photonEnergy_toUnits (u : UnitScale)
    (_hv : 0 < v.value) (_hlam : 0 < lam.value) :
    toUnits u (photonEnergy v lam) =
      (toUnits u planckConstant * toUnits u v) / toUnits u lam := by
  simp only [photonEnergy, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the photon energy from wavelength. -/
theorem photonEnergy_si (hv : 0 < v.value) (hlam : 0 < lam.value) :
    (photonEnergy v lam).value =
      (planckConstantOfUnits.h * v.value) / lam.value := by
  rw [planckConstantOfUnits_h]
  simpa only [toUnits_si] using photonEnergy_toUnits v lam siScale hv hlam

end

section

variable (v : Quantity Velocity) (w : Quantity Wavenumber)

/-- Frequency from wavenumber. -/
def spectralFrequency (v : Quantity Velocity) (w : Quantity Wavenumber) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) (v * w)

/-- Positivity of the frequency from wavenumber. -/
theorem spectralFrequency_pos (hv : 0 < v.value) (hw : 0 < w.value) :
    0 < (spectralFrequency v w).value :=
  mul_pos hv hw

/-- Coherent unit conversion for the frequency from wavenumber. -/
theorem spectralFrequency_toUnits (u : UnitScale)
    (_hv : 0 < v.value) (_hw : 0 < w.value) :
    toUnits u (spectralFrequency v w) =
      toUnits u v * toUnits u w := by
  simp only [spectralFrequency, toUnits_cast, toUnits_mul]

/-- SI reading of the frequency from wavenumber. -/
theorem spectralFrequency_si (hv : 0 < v.value) (hw : 0 < w.value) :
    (spectralFrequency v w).value =
      v.value * w.value := by
  simpa only [toUnits_si] using spectralFrequency_toUnits v w siScale hv hw

end

section

variable (J : Quantity Inertia)

/-- Rigid rotor energy scale. -/
def rotationalEnergy (J : Quantity Inertia) :
    Quantity Energy :=
  let hbar := (1 / (2 * Real.pi) : ℝ) • planckConstant
  Quantity.cast (by dim_eq) (hbar * hbar / ((2 : ℝ) • J))

/-- Positivity of the rigid rotor energy scale. -/
theorem rotationalEnergy_pos (hJ : 0 < J.value) :
    0 < (rotationalEnergy J).value :=
  let hp := mul_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)) planckConstant_pos
  div_pos (mul_pos hp hp) (mul_pos zero_lt_two hJ)

/-- Coherent unit conversion for the rigid rotor energy scale. -/
theorem rotationalEnergy_toUnits (u : UnitScale)
    (_hJ : 0 < J.value) :
    toUnits u (rotationalEnergy J) =
      (1 / (2 * Real.pi) * toUnits u planckConstant) ^ 2 / (2 * toUnits u J) := by
  simp only [rotationalEnergy, toUnits_cast, toUnits_smul, toUnits_mul, toUnits_div, sq]

/-- SI reading of the rigid rotor energy scale. -/
theorem rotationalEnergy_si (hJ : 0 < J.value) :
    (rotationalEnergy J).value =
      (1 / (2 * Real.pi) * planckConstantOfUnits.h) ^ 2 / (2 * J.value) := by
  rw [planckConstantOfUnits_h]
  simpa only [toUnits_si] using rotationalEnergy_toUnits J siScale hJ

end

section

variable (ν : Quantity Frequency)

/-- Harmonic zero-point energy. -/
def zeroPointEnergy (ν : Quantity Frequency) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (((1 / 2) : ℝ) • (planckConstant * ν))

/-- Positivity of the harmonic zero-point energy. -/
theorem zeroPointEnergy_pos (hν : 0 < ν.value) :
    0 < (zeroPointEnergy ν).value :=
  mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos planckConstant_pos hν)

/-- Coherent unit conversion for the harmonic zero-point energy. -/
theorem zeroPointEnergy_toUnits (u : UnitScale)
    (_hν : 0 < ν.value) :
    toUnits u (zeroPointEnergy ν) =
      ((1 / 2) : ℝ) * (toUnits u planckConstant * toUnits u ν) := by
  simp only [zeroPointEnergy, toUnits_cast, toUnits_mul, toUnits_smul]

/-- SI reading of the harmonic zero-point energy. -/
theorem zeroPointEnergy_si (hν : 0 < ν.value) :
    (zeroPointEnergy ν).value =
      ((1 / 2) : ℝ) * (planckConstantOfUnits.h * ν.value) := by
  rw [planckConstantOfUnits_h]
  simpa only [toUnits_si] using zeroPointEnergy_toUnits ν siScale hν

end

section

variable (T : Quantity (base .temperature)) (ν : Quantity Frequency)

/-- Thermal to photon energy ratio. -/
def thermalPhotonRatio (T : Quantity (base .temperature)) (ν : Quantity Frequency) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((boltzmannConstant * T) / (planckConstant * ν))

/-- Positivity of the thermal to photon energy ratio. -/
theorem thermalPhotonRatio_pos (hT : 0 < T.value) (hν : 0 < ν.value) :
    0 < (thermalPhotonRatio T ν).value :=
  div_pos (mul_pos boltzmannConstant_pos hT) (mul_pos planckConstant_pos hν)

/-- Coherent unit conversion for the thermal to photon energy ratio. -/
theorem thermalPhotonRatio_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hν : 0 < ν.value) :
    toUnits u (thermalPhotonRatio T ν) =
      (toUnits u boltzmannConstant * toUnits u T) / (toUnits u planckConstant * toUnits u ν) := by
  simp only [thermalPhotonRatio, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the thermal to photon energy ratio. -/
theorem thermalPhotonRatio_si (hT : 0 < T.value) (hν : 0 < ν.value) :
    (thermalPhotonRatio T ν).value =
      (boltzmannConstantOfUnits.kB * T.value) / (planckConstantOfUnits.h * ν.value) := by
  rw [boltzmannConstantOfUnits_kB, planckConstantOfUnits_h]
  simpa only [toUnits_si] using thermalPhotonRatio_toUnits T ν siScale hT hν

end

end

end Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy

namespace Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.StatisticalMechanics.CanonicalSystem
open CanonicalEnsemble

noncomputable section

/-- Transport all observables along a map to a canonical model at the same temperature. -/
@[instance_reducible]
def spectrumEnsemble {M A : Type*} [CanonicalEnsemble A] (f : M → A) :
    CanonicalEnsemble M where
  invTemp m := invTemp (f m)
  partitionZ m := partitionZ (f m)
  meanEnergy m := meanEnergy (f m)
  energyVariance m := energyVariance (f m)
  freeEnergy m := freeEnergy (f m)
  heatCapacity m := heatCapacity (f m)
  partitionZ_pos m := partitionZ_pos (f m)
  energyVariance_nonneg m := energyVariance_nonneg (f m)
  freeEnergy_eq m := freeEnergy_eq (f m)
  heatCapacity_eq m := heatCapacity_eq (f m)

/-- A cavity mode in thermal equilibrium, including its vacuum energy. -/
structure CavityMode where
  /-- Ordinary frequency. -/
  ν : Quantity Frequency
  /-- Inverse thermal energy. -/
  β : ℝ
  /-- The photon energy must be positive. -/
  frequency_pos : 0 < ν.value
  /-- The thermal sum converges at positive inverse temperature. -/
  beta_pos : 0 < β

/-- One photon costs twice the zero-point energy. -/
def CavityMode.oscillator (m : CavityMode) : HarmonicCanonical :=
  ⟨2 * (zeroPointEnergy m.ν).value, m.β,
    mul_pos (by chemlib_pos) (zeroPointEnergy_pos m.ν m.frequency_pos), m.beta_pos⟩

instance : CanonicalEnsemble CavityMode := spectrumEnsemble CavityMode.oscillator

/-- The thermal spectrum has the ordinary Planck spacing. -/
@[chemlib_simp] theorem CavityMode.spacing (m : CavityMode) :
    m.oscillator.e = planckConstant.value * m.ν.value := by
  change 2 * (1 / 2 * (planckConstant.value * m.ν.value)) = _
  ring

/-- Partition function in terms of the observed frequency. -/
@[chemlib_simp] theorem CavityMode.partition (m : CavityMode) :
    partitionZ m = Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpePartition
      (m.β * (planckConstant.value * m.ν.value)) := by
  rw [← m.spacing]
  rfl

end

end Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy
