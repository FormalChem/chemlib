/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Classical equipartition for quadratic degrees of freedom

At positive temperature, each independent quadratic term with a positive coefficient
contributes half the thermal energy scale to the canonical mean. Summing these
contributions gives the heat capacities of a monatomic ideal gas, a harmonic
oscillator, and a classical harmonic crystal. Quantum freeze-out is outside this model.

## Physical scope

Each independent classical degree of freedom has a positive quadratic energy coefficient.
The canonical average integrates over the real line at positive absolute temperature.
-/

@[expose] public section

namespace Chemlib.StatisticalMechanics.Equipartition

noncomputable section
open MeasureTheory Filter

/-- Boltzmann weight for a quadratic term with scaled coefficient `b`. -/
def boltzWeight (b x : ℝ) : ℝ := Real.exp (-(b * x ^ 2))

/-- Configurational partition function of one quadratic degree of freedom. -/
def gaussZ (b : ℝ) : ℝ := ∫ x : ℝ, boltzWeight b x

/-- Normalized second moment under the quadratic Boltzmann weight. -/
def gaussMoment2 (b : ℝ) : ℝ := (∫ x : ℝ, x ^ 2 * boltzWeight b x) / gaussZ b

/-- Thermal mean energy of a quadratic term with coefficient `c`. -/
def dofEnergy (k T c : ℝ) : ℝ := c * gaussMoment2 (c / (k * T))

/-- Total mean energy of independent quadratic terms with coefficients `c i`. -/
def dofSumEnergy (k T : ℝ) (n : ℕ) (c : Fin n → ℝ) : ℝ := ∑ i, dofEnergy k T (c i)

/-- Mean energy of the three translational degrees of freedom per gas particle. -/
def idealGasMeanEnergy (N : ℕ) (k T : ℝ) : ℝ :=
  dofSumEnergy k T (3 * N) (fun _ => 1)

/-- Mean kinetic and potential energy of a one-dimensional harmonic oscillator. -/
def harmonicMeanEnergy (k T m kappa : ℝ) : ℝ := dofEnergy k T m + dofEnergy k T kappa

/-- Mean energy of three kinetic and three potential quadratic terms per crystal atom. -/
def crystalMeanEnergy (N : ℕ) (k T : ℝ) : ℝ :=
  dofSumEnergy k T (6 * N) (fun _ => 1)

/-- Reflection doubles the positive half-line integral, where the Gamma formula applies. -/
private theorem gaussianMomentIntegral {b q : ℝ} (hb : 0 < b) (hq : -1 < q) :
    (∫ x : ℝ, |x| ^ q * boltzWeight b x) =
      2 * (b ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2)) := by
  calc
    _ = 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ q * boltzWeight b x := by
      simpa only [boltzWeight, sq_abs] using
        integral_comp_abs (f := fun x : ℝ => x ^ q * boltzWeight b x)
    _ = _ := by
      congr 1
      simpa only [boltzWeight, Real.rpow_two, neg_mul] using
        integral_rpow_mul_exp_neg_mul_rpow (p := 2) two_pos hq hb

theorem gaussZ_eq {b : ℝ} (hb : 0 < b) : gaussZ b = Real.sqrt (Real.pi / b) := by
  have h := gaussianMomentIntegral (q := 0) hb neg_one_lt_zero
  simp only [Real.rpow_zero, one_mul, zero_add, neg_div, Real.rpow_neg hb.le,
    ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq] at h
  rw [gaussZ, h, Real.sqrt_div Real.pi_pos.le]
  ring

theorem gaussMoment2_eq {b : ℝ} (hb : 0 < b) : gaussMoment2 b = 1 / (2 * b) := by
  have h := gaussianMomentIntegral (q := 2) hb (by norm_num)
  have harg : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have hexp : (-((2 : ℝ) + 1)) / 2 = -(1 / 2 + 1) := by norm_num
  simp only [Real.rpow_two, sq_abs, harg, hexp, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq, Real.rpow_neg hb.le, Real.rpow_add_one hb.ne', ← Real.sqrt_eq_rpow] at h
  rw [gaussMoment2, h, gaussZ_eq hb, Real.sqrt_div Real.pi_pos.le]
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']

theorem gaussZ_pos {b : ℝ} (hb : 0 < b) : 0 < gaussZ b := by
  rw [gaussZ_eq hb]
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos hb)

theorem gaussMoment2_pos {b : ℝ} (hb : 0 < b) : 0 < gaussMoment2 b := by
  rw [gaussMoment2_eq hb]
  positivity

theorem equipartition_per_degree {k T c : ℝ} (hk : 0 < k) (hT : 0 < T) (hc : 0 < c) :
    dofEnergy k T c = k * T / 2 := by
  rw [dofEnergy, gaussMoment2_eq (div_pos hc (mul_pos hk hT))]
  field_simp

theorem equipartition_dofSum {k T : ℝ} {n : ℕ} (c : Fin n → ℝ) (hk : 0 < k) (hT : 0 < T)
    (hc : ∀ i, 0 < c i) : dofSumEnergy k T n c = n * (k * T / 2) := by
  simp [dofSumEnergy, fun i => equipartition_per_degree hk hT (hc i), nsmul_eq_mul]

theorem equipartition_ratio_independent_of_T {k T c₁ c₂ : ℝ} (hk : 0 < k) (hT : 0 < T)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    gaussMoment2 (c₁ / (k * T)) / gaussMoment2 (c₂ / (k * T)) = c₂ / c₁ := by
  rw [gaussMoment2_eq (div_pos h₁ (mul_pos hk hT)), gaussMoment2_eq (div_pos h₂ (mul_pos hk hT))]
  field_simp

theorem equipartition_strictMono_in_T {k c T₁ T₂ : ℝ} (hk : 0 < k) (hc : 0 < c) (hT₁ : 0 < T₁)
    (hT₁₂ : T₁ < T₂) : dofEnergy k T₁ c < dofEnergy k T₂ c := by
  rw [equipartition_per_degree hk hT₁ hc, equipartition_per_degree hk (hT₁.trans hT₁₂) hc]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT₁₂ hk) two_pos

theorem idealGasMeanEnergy_eq {N : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    idealGasMeanEnergy N k T = 3 * N * k * T / 2 := by
  rw [idealGasMeanEnergy, equipartition_dofSum _ hk hT (fun _ => zero_lt_one)]
  push_cast
  ring

private theorem hasDerivAt_linear (a t : ℝ) : HasDerivAt (fun s : ℝ => a * s) a t := by
  simpa using (hasDerivAt_id t).const_mul a

theorem idealGasHeatCapacity {N : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun T => idealGasMeanEnergy N k T) (3 * N * k / 2) T := by
  apply (hasDerivAt_linear _ T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with t ht
  rw [idealGasMeanEnergy_eq hk ht]
  ring

theorem harmonic_kinetic_eq_potential {k T m kappa : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m)
    (hkappa : 0 < kappa) : dofEnergy k T m = dofEnergy k T kappa := by
  rw [equipartition_per_degree hk hT hm, equipartition_per_degree hk hT hkappa]

theorem harmonicMeanEnergy_eq {k T m kappa : ℝ} (hk : 0 < k) (hT : 0 < T) (hm : 0 < m)
    (hkappa : 0 < kappa) : harmonicMeanEnergy k T m kappa = k * T := by
  rw [harmonicMeanEnergy, equipartition_per_degree hk hT hm, equipartition_per_degree hk hT hkappa]
  ring

theorem harmonicHeatCapacity {k m kappa T : ℝ} (hk : 0 < k) (hm : 0 < m) (hkappa : 0 < kappa)
    (hT : 0 < T) : HasDerivAt (fun T => harmonicMeanEnergy k T m kappa) k T := by
  apply (hasDerivAt_linear k T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with t ht
  exact harmonicMeanEnergy_eq hk ht hm hkappa

theorem dulongPetit {N : ℕ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun T => crystalMeanEnergy N k T) (3 * N * k) T := by
  apply (hasDerivAt_linear _ T).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hT] with t ht
  rw [crystalMeanEnergy, equipartition_dofSum _ hk ht (fun _ => zero_lt_one)]
  push_cast
  ring

theorem dofSumEnergy_nonneg {k T : ℝ} {n : ℕ} (c : Fin n → ℝ) (hk : 0 < k) (hT : 0 < T)
    (hc : ∀ i, 0 < c i) : 0 ≤ dofSumEnergy k T n c := by
  rw [equipartition_dofSum c hk hT hc]
  positivity

open Chemlib.Foundations.Premises

/-- Mean energy of a positive quadratic mode at a prescribed temperature. -/
def modeEnergy (k : BoltzmannConstant) (t : PositiveTemperature) (c : ℝ) : ℝ :=
  dofEnergy k.kB t.T c

/-- Each quadratic mode contributes half the thermal energy. -/
@[chemlib_simp]
theorem modeEnergy_eq (k : BoltzmannConstant) (t : PositiveTemperature) {c : ℝ}
    (hc : 0 < c) : modeEnergy k t c = k.kB * t.T / 2 :=
  equipartition_per_degree k.kB_pos t.T_pos hc

end
end Chemlib.StatisticalMechanics.Equipartition

namespace Chemlib.StatisticalMechanics.Equipartition

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Equipartition gives one thermal energy for two quadratic degrees of freedom. -/
@[chemlib_thermo_simp] theorem oscillatorEnergyQuantity
    (k : BoltzmannConstant) (t : PositiveTemperature)
    {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    (⟨harmonicMeanEnergy k.kB t.T m c⟩ : Quantity Energy) =
      molecularThermalEnergyQuantity k t := by
  rw [harmonicMeanEnergy_eq k.kB_pos t.T_pos hm hc]
  rfl

/-- The energy reading factors into the Boltzmann constant and temperature readings. -/
@[chemlib_simp] theorem toUnits_oscillatorEnergy (u : UnitScale)
    (k : BoltzmannConstant) (t : PositiveTemperature)
    {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    toUnits u (⟨harmonicMeanEnergy k.kB t.T m c⟩ : Quantity Energy) =
      toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t) := by
  rw [oscillatorEnergyQuantity k t hm hc]
  unfold molecularThermalEnergyQuantity
  chemlib_units

end Chemlib.StatisticalMechanics.Equipartition

noncomputable section

namespace Chemlib.StatisticalMechanics.Equipartition

open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises

/-- A single quadratic coordinate with potential c x² in a thermal bath. -/
structure QuadraticMode where
  /-- Stiffness in the chosen coordinate. -/
  c : ℝ
  /-- Thermal energy. -/
  ε : Quantity Energy
  c_pos : 0 < c
  ε_pos : 0 < ε.value

/-- The Gaussian partition integral yields one half unit of heat capacity. -/
instance : CanonicalEnsemble QuadraticMode where
  invTemp m := m.ε.value⁻¹
  partitionZ m := gaussZ (m.c / m.ε.value)
  meanEnergy m := m.c * gaussMoment2 (m.c / m.ε.value)
  energyVariance m := m.ε.value ^ 2 / 2
  freeEnergy m := -m.ε.value * Real.log (gaussZ (m.c / m.ε.value))
  heatCapacity _ := 1 / 2
  partitionZ_pos m := gaussZ_pos (div_pos m.c_pos m.ε_pos)
  energyVariance_nonneg _ := by chemlib_pos
  heatCapacity_eq m := by field_simp [m.ε_pos.ne']
  freeEnergy_eq _ := by rw [one_div, inv_inv]

/-- The mean energy of a quadratic coordinate is half the thermal energy. -/
@[chemlib_simp] theorem QuadraticMode.mean (m : QuadraticMode) :
    CanonicalEnsemble.meanEnergy m = m.ε.value / 2 := by
  change m.c * gaussMoment2 (m.c / m.ε.value) = _
  rw [gaussMoment2_eq (div_pos m.c_pos m.ε_pos)]
  field_simp [m.c_pos.ne', m.ε_pos.ne']

/-- Mean energy per bath temperature has the dimensions of heat capacity. -/
def QuadraticMode.capacity (m : QuadraticMode) (t : Quantity (base .temperature)) :
    Quantity Entropy :=
  Quantity.cast (by dim_eq) ((⟨CanonicalEnsemble.meanEnergy m⟩ : Quantity Energy) / t)

/-- In equilibrium the mean energy per temperature is half of the Boltzmann constant. -/
@[chemlib_simp] theorem QuadraticMode.capacity_value (m : QuadraticMode) (k : BoltzmannConstant)
    (t : PositiveTemperature) (h : m.ε.value = k.kB * t.T) :
    (m.capacity (temperatureQuantity t)).value = k.kB / 2 := by
  change CanonicalEnsemble.meanEnergy m / t.T = _
  rw [m.mean, h]
  field_simp [t.T_pos.ne']


/-- Eliminate the stiffness from the energy contribution to the Gaussian entropy. -/
@[chemlib_simp] theorem QuadraticMode.entropy (m : QuadraticMode) :
    canonicalEntropy m = Real.log (gaussZ (m.c / m.ε.value)) + 1 / 2 := by
  have hb : CanonicalEnsemble.invTemp m ≠ 0 := inv_ne_zero m.ε_pos.ne'
  rw [canonicalEntropy_eq_log_partition_add_meanEnergy m hb, m.mean]
  change Real.log (gaussZ (m.c / m.ε.value)) + m.ε.value⁻¹ * (m.ε.value / 2) = _
  rw [← mul_div_assoc, inv_mul_cancel₀ m.ε_pos.ne']

end Chemlib.StatisticalMechanics.Equipartition

end
