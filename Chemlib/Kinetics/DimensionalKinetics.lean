/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.SensitivityControl
public import Chemlib.SurfaceAndCatalysis.Units
public import Chemlib.SurfaceAndCatalysis.ThermalDesorption

public import Chemlib.Kinetics.Autocatalysis.Units
public import Chemlib.Kinetics.ActivationVolume
public import Chemlib.Kinetics.RRKMRate
public import Chemlib.Kinetics.ParallelReactions
public import Chemlib.Kinetics.DiffusionControlled
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises

/-!
# Dimensional kinetics

## Physical Scope

Positive rate constants describe irreversible first-order decay and a quadratic rate law. The
Eyring frequency excludes the transmission factor. The squared speed is a single Cartesian thermal
variance. The Arrhenius ratio is the magnitude of the exponent for positive molar activation
energy. Mass and absolute temperature are positive.
-/

@[expose] public section

namespace Chemlib.Kinetics.DimensionalKinetics

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Rate coefficient for a quadratic concentration law. -/
@[chemlib_dim] def SecondOrder : Dimension := Frequency - Concentration

section

variable (k : Quantity Frequency)

/-- First-order half-life. -/
def firstOrderHalfLife (k : Quantity Frequency) :
    Quantity (base .time) :=
  Quantity.cast (by dim_eq) ((Real.log 2 • Quantity.one) / k)

/-- Positivity of the first-order half-life. -/
theorem firstOrderHalfLife_pos (hk : 0 < k.value) :
    0 < (firstOrderHalfLife k).value :=
  div_pos (mul_pos (Real.log_pos one_lt_two) one_pos) hk

/-- Coherent unit conversion for the first-order half-life. -/
theorem firstOrderHalfLife_toUnits (u : UnitScale)
    (_hk : 0 < k.value) :
    toUnits u (firstOrderHalfLife k) =
      Real.log 2 / toUnits u k := by
  have hOne : toUnits u Quantity.one = 1 := by
    change 1 / dimScale u 0 = 1
    rw [dimScale_zero, div_one]
  rw [firstOrderHalfLife, toUnits_cast, toUnits_div, toUnits_smul, hOne, mul_one]

/-- SI reading of the first-order half-life. -/
theorem firstOrderHalfLife_si (hk : 0 < k.value) :
    (firstOrderHalfLife k).value =
      Real.log 2 / k.value := by
  simpa only [toUnits_si] using firstOrderHalfLife_toUnits k siScale hk

end

section

variable (b : Quantity SecondOrder) (c : Quantity Concentration)

/-- Quadratic initial rate. -/
def secondOrderRate (b : Quantity SecondOrder) (c : Quantity Concentration) :
    Quantity ReactionRate :=
  Quantity.cast (by dim_eq) ((b * c) * c)

/-- Positivity of the quadratic initial rate. -/
theorem secondOrderRate_pos (hb : 0 < b.value) (hc : 0 < c.value) :
    0 < (secondOrderRate b c).value :=
  mul_pos (mul_pos hb hc) hc

/-- Coherent unit conversion for the quadratic initial rate. -/
theorem secondOrderRate_toUnits (u : UnitScale)
    (_hb : 0 < b.value) (_hc : 0 < c.value) :
    toUnits u (secondOrderRate b c) =
      toUnits u b * toUnits u c ^ 2 := by
  simp only [secondOrderRate, toUnits_cast, toUnits_mul, sq, mul_assoc]

/-- SI reading of the quadratic initial rate. -/
theorem secondOrderRate_si (hb : 0 < b.value) (hc : 0 < c.value) :
    (secondOrderRate b c).value =
      b.value * c.value ^ 2 := by
  simpa only [toUnits_si] using secondOrderRate_toUnits b c siScale hb hc

end

section

variable (T : Quantity (base .temperature))

/-- Eyring frequency. -/
def eyringPrefactor (T : Quantity (base .temperature)) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) ((boltzmannConstant * T) / planckConstant)

/-- Positivity of the Eyring frequency. -/
theorem eyringPrefactor_pos (hT : 0 < T.value) :
    0 < (eyringPrefactor T).value :=
  div_pos (mul_pos boltzmannConstant_pos hT) planckConstant_pos

/-- Coherent unit conversion for the Eyring frequency. -/
theorem eyringPrefactor_toUnits (u : UnitScale)
    (_hT : 0 < T.value) :
    toUnits u (eyringPrefactor T) =
      (toUnits u boltzmannConstant * toUnits u T) / toUnits u planckConstant := by
  simp only [eyringPrefactor, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the Eyring frequency. -/
theorem eyringPrefactor_si (hT : 0 < T.value) :
    (eyringPrefactor T).value =
      (boltzmannConstantOfUnits.kB * T.value) / planckConstantOfUnits.h := by
  rw [boltzmannConstantOfUnits_kB, planckConstantOfUnits_h]
  simpa only [toUnits_si] using eyringPrefactor_toUnits T siScale hT

end

section

variable (T : Quantity (base .temperature)) (m : Quantity (base .mass))

/-- Squared thermal speed scale. -/
def thermalSpeedSquared (T : Quantity (base .temperature)) (m : Quantity (base .mass)) :
    Quantity (Velocity + Velocity) :=
  Quantity.cast (by dim_eq) ((boltzmannConstant * T) / m)

/-- Positivity of the squared thermal speed scale. -/
theorem thermalSpeedSquared_pos (hT : 0 < T.value) (hm : 0 < m.value) :
    0 < (thermalSpeedSquared T m).value :=
  div_pos (mul_pos boltzmannConstant_pos hT) hm

/-- Coherent unit conversion for the squared thermal speed scale. -/
theorem thermalSpeedSquared_toUnits (u : UnitScale)
    (_hT : 0 < T.value) (_hm : 0 < m.value) :
    toUnits u (thermalSpeedSquared T m) =
      (toUnits u boltzmannConstant * toUnits u T) / toUnits u m := by
  simp only [thermalSpeedSquared, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the squared thermal speed scale. -/
theorem thermalSpeedSquared_si (hT : 0 < T.value) (hm : 0 < m.value) :
    (thermalSpeedSquared T m).value =
      (boltzmannConstantOfUnits.kB * T.value) / m.value := by
  rw [boltzmannConstantOfUnits_kB]
  simpa only [toUnits_si] using thermalSpeedSquared_toUnits T m siScale hT hm

end

section

variable (E : Quantity MolarEnergy) (T : Quantity (base .temperature))

/-- Reduced activation energy. -/
def arrheniusRatio (E : Quantity MolarEnergy) (T : Quantity (base .temperature)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (E / (gasConstant * T))

/-- Positivity of the reduced activation energy. -/
theorem arrheniusRatio_pos (hE : 0 < E.value) (hT : 0 < T.value) :
    0 < (arrheniusRatio E T).value :=
  div_pos hE (mul_pos gasConstant_pos hT)

/-- Coherent unit conversion for the reduced activation energy. -/
theorem arrheniusRatio_toUnits (u : UnitScale)
    (_hE : 0 < E.value) (_hT : 0 < T.value) :
    toUnits u (arrheniusRatio E T) =
      toUnits u E / (toUnits u gasConstant * toUnits u T) := by
  simp only [arrheniusRatio, toUnits_cast, toUnits_mul, toUnits_div]

/-- SI reading of the reduced activation energy. -/
theorem arrheniusRatio_si (hE : 0 < E.value) (hT : 0 < T.value) :
    (arrheniusRatio E T).value =
      E.value / (gasConstantOfUnits.R * T.value) := by
  rw [gasConstantOfUnits_R]
  simpa only [toUnits_si] using arrheniusRatio_toUnits E T siScale hE hT

end

open ActivatedRateClass

/-- Parallel activated pathways have a finite, positive first-order half-life. -/
theorem parallel_halfLife_pos {M ι : Type*} [ActivatedRateLaw M] [Fintype ι] [Nonempty ι]
    (m : ι → M) {rt : ℝ} (ht : 0 < rt) :
    0 < (firstOrderHalfLife
      ⟨ParallelReactions.totalRate (fun i => ActivatedRateLaw.rate (m i) rt)⟩).value :=
  firstOrderHalfLife_pos _ (ParallelReactions.totalRate_pos fun i =>
    ActivatedRateClass.rate_pos (m i) ht)

/-- Doubling of the autocatalytic ratio and halving under the same linear frequency take
the same time, including the unit conversion. -/
@[chemlib_simp] theorem ratio_doubling_time (m : Autocatalysis.AutocatalysisModel) :
    firstOrderHalfLife (Autocatalysis.growthFrequency m) = Autocatalysis.doublingTime m := by
  apply Quantity.ext
  exact firstOrderHalfLife_si (Autocatalysis.growthFrequency m)
    (mul_pos m.rate_pos m.total_pos)

/-- The integrated exposure of a pressure sample at its half-life is log two. -/
@[chemlib_simp] theorem pressure_half_exposure (m : ActivationVolume.PressureSample) :
    (ActivationVolume.pressureExposure m.bath m.G ⟨m.p⟩
      (firstOrderHalfLife ⟨ActivationVolume.rate m.bath m.G m.p⟩)).value = Real.log 2 := by
  have h : 0 < ActivationVolume.rate m.bath m.G m.p := by
    rw [← ActivationVolume.sampled_rate m]
    exact ActivatedRateClass.rate_pos m (mul_pos m.bath.R_pos m.bath.T_pos)
  rw [ActivationVolume.pressureExposure_value]
  change ActivationVolume.rate m.bath m.G m.p * (Real.log 2 * 1 /
    ActivationVolume.rate m.bath m.G m.p) = _
  rw [mul_one, mul_div_cancel₀ _ h.ne']

/-- No RRKM exposure can accumulate below threshold. -/
@[chemlib_simp] theorem subthreshold_exposure (m : RRKMRate.RRKMRateModel)
    (E : Quantity Energy) (h : E.value < m.barrier) (dt : Quantity (base .time)) :
    RRKMRate.microExposure m E dt = 0 := by
  apply Quantity.ext
  rw [RRKMRate.microExposure_value, RRKMRate.rate, RRKMRate.microRate_below h, zero_mul]
  rfl

/-- The transition-state sum still vanishes exactly at threshold. -/
@[chemlib_simp] theorem threshold_exposure (m : RRKMRate.RRKMRateModel)
    (dt : Quantity (base .time)) : RRKMRate.microExposure m ⟨m.barrier⟩ dt = 0 := by
  apply Quantity.ext
  rw [RRKMRate.microExposure_value]
  change RRKMRate.microRate m.ts m.rho m.h m.barrier m.barrier * dt.value = 0
  rw [RRKMRate.microRate_at_threshold, zero_mul]

/-- In a uniformly mixed volume, a capture flux gives the volumetric removal rate. -/
@[chemlib_simp] theorem capture_density (r D : ℝ) (c : Quantity Concentration)
    (hc : 0 < c.value) (g : ℝ → ℝ) (V : Quantity Volume) :
    (DiffusionControlled.captureFlux
      ⟨DiffusionControlled.uptakeRate r D c.value g⟩ c / V).value =
      DiffusionControlled.inwardFlux r D g / V.value := by
  rw [Quantity.div_value, DiffusionControlled.captureFlux_uptake r D c hc g]

open Chemlib.SurfaceAndCatalysis.Units

/-- Positive site turnover defines a positive equivalent first-order half-life. -/
theorem turnover_halfLife_pos (r : Quantity (base .amount - base .time))
    (n : Quantity (base .amount)) (hr : 0 < r.value) (hn : 0 < n.value) :
    0 < (firstOrderHalfLife (turnoverFrequency r n)).value :=
  firstOrderHalfLife_pos _ (turnoverFrequency_pos r n hr hn)

/-- Apportioning a measured rate by its flux control coefficients recovers
the original reading, including when individual controls are negative. -/
theorem control_total {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (m : SensitivityControl.SensitivityControlModel ι μ) (k : ι) (q : Quantity ReactionRate) :
    ∑ i, SensitivityControl.fluxControl m k i * q.value = q.value := by
  rw [← Finset.sum_mul, SensitivityControl.flux_control_summation, one_mul]

/-- A typed autocatalytic concentration profile has the production-rate derivative. -/
theorem autocatalysis_quantity_closure
    (m : Autocatalysis.AutocatalysisModel) (τ t : Quantity (base .time)) :
    HasQuantityDerivAt (fun s : Quantity (base .time) =>
      Autocatalysis.productConcentration m τ s) (Autocatalysis.production m τ t) t := by
  exact Autocatalysis.production_derivative m τ t

/-- A typed thermal-desorption rate is positive and obeys the scalar Arrhenius law. -/
def thermalDesorptionRateQ (θ₀ : Quantity Dimensionless) (E : Quantity MolarEnergy)
    (ν : Quantity Frequency) (β : Quantity (base .temperature + Frequency))
    (R : Quantity MolarEntropy) (T₀ T : Quantity (base .temperature)) : Quantity Frequency :=
  ⟨Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate θ₀.value E.value ν.value
    β.value R.value T₀.value T.value⟩

theorem thermalDesorption_quantity_closure
    (θ₀ : Quantity Dimensionless) (E : Quantity MolarEnergy) (ν : Quantity Frequency)
    (β : Quantity (base .temperature + Frequency)) (R : Quantity MolarEntropy)
    (T₀ T : Quantity (base .temperature)) (hθ₀ : 0 < θ₀.value) (hν : 0 < ν.value) :
    0 < (thermalDesorptionRateQ θ₀ E ν β R T₀ T).value ∧
      (thermalDesorptionRateQ θ₀ E ν β R T₀ T).value =
        Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate θ₀.value E.value ν.value
          β.value R.value T₀.value T.value := by
  constructor
  · exact Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos hθ₀ hν
  · rfl

/-- The typed desorption rate differentiates with the Redhead peak-slope factor. -/
theorem thermalDesorption_quantity_derivative
    (θ₀ : Quantity Dimensionless) (E : Quantity MolarEnergy) (ν : Quantity Frequency)
    (β : Quantity (base .temperature + Frequency)) (R : Quantity MolarEntropy)
    (T₀ T : Quantity (base .temperature)) (hν : 0 < ν.value) (hR : 0 < R.value)
    (hT₀ : 0 < T₀.value) (hT : 0 < T.value) :
    HasQuantityDerivAt (fun temp : Quantity (base .temperature) =>
      thermalDesorptionRateQ θ₀ E ν β R T₀ temp)
      (⟨Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate θ₀.value E.value ν.value
        β.value R.value T₀.value T.value *
        Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor E.value ν.value β.value
          R.value T.value⟩ : Quantity (Frequency - base .temperature)) T := by
  change HasDerivAt (fun temp : ℝ =>
      Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate θ₀.value E.value ν.value
        β.value R.value T₀.value temp)
    (Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate θ₀.value E.value ν.value
      β.value R.value T₀.value T.value *
      Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor E.value ν.value β.value
        R.value T.value) T.value
  exact (Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt
    hν hR hT₀ hT).congr_deriv (by rfl)

/-- Arrhenius rate with a native dimensionless exponential. -/
def arrheniusQuantity (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity (base .temperature)) : Quantity Frequency :=
  Quantity.cast (add_zero Frequency) (A * Quantity.exp (-arrheniusRatio Ea T))

/-- The typed Arrhenius rate has its exact temperature derivative. -/
theorem arrheniusQuantity_exp_deriv
    (A : Quantity Frequency) (Ea : Quantity MolarEnergy) (T : Quantity (base .temperature))
    (hA : 0 < A.value) (hT : 0 < T.value) :
    HasQuantityDerivAt (fun temp : Quantity (base .temperature) => arrheniusQuantity A Ea temp)
      (⟨ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value *
        (Ea.value / (gasConstant.value * T.value ^ 2))⟩ :
        Quantity (Frequency - base .temperature)) T := by
  unfold HasQuantityDerivAt
  have h := ArrheniusLaw.arrhenius_hasDerivAt (A := A.value) (Ea := Ea.value)
    (R := gasConstant.value) hA gasConstant_pos hT
  convert h using 1
  · funext t
    change A.value * Real.exp (-(Ea.value / (gasConstant.value * t))) = _
    rfl

/-- Typed Eyring theory with a molar Gibbs activation barrier. -/
def eyringQuantity (kB : Quantity Entropy) (T : Quantity (base .temperature))
    (h : Quantity Action) (R : Quantity MolarEntropy) (dGbar : Quantity MolarEnergy) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq)
    ((kB * T / h) * Quantity.exp
      (Quantity.cast (by dim_eq) (-(dGbar / (R * T)))))

theorem eyringQuantity_bridge (kB : Quantity Entropy) (T : Quantity (base .temperature))
    (h : Quantity Action) (R : Quantity MolarEntropy) (dGbar : Quantity MolarEnergy) :
    (eyringQuantity kB T h R dGbar).value =
      Chemlib.SurfaceAndCatalysis.EyringTST.gibbsRate kB.value h.value R.value T.value
        dGbar.value := by
  change (kB.value * T.value / h.value) *
    Real.exp (-(dGbar.value / (R.value * T.value))) = _
  unfold Chemlib.SurfaceAndCatalysis.EyringTST.gibbsRate
  congr 2
  ring_nf

end

end Chemlib.Kinetics.DimensionalKinetics
