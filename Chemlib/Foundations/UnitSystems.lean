/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.Units
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Coherent unit systems

## ModelAssumptions

- **Premise structure**: Each base unit has a strictly positive magnitude in SI. A thermal state
  supplies the absolute temperature and molar gas constant.
- **Physical idealizations**: Conversion factors are exact real numbers. The atomic length,
  energy and time scales are supplied independently.
- **Validity regime**: Rational powers of the seven base scales determine all derived units.
  Thermal ratios use a common unit system.
- **Failure modes**: Multiplicative conversion cannot represent offsets such as Celsius zero.
  Independent symbolic constants need calibration to recover the Avogadro relation.
- **Regime-independent results**: Conversion preserves order and arithmetic. Derivatives
  and interval integrals transform by the corresponding input and output factors.
  Ratios of like dimensions are invariant. The Avogadro factor scales as inverse amount.
-/
@[expose] public section
namespace Chemlib.Foundations.UnitSystems

open Chemlib.Foundations.Units

noncomputable section

/-- Magnitudes in SI of the base units of a coherent system. -/
@[ext] structure UnitScale where
  /-- SI magnitude of one unit of each base dimension. -/
  scale : BaseDimension → ℝ
  /-- Every base unit has positive magnitude. -/
  scale_pos : ∀ b, 0 < scale b

/-- The coherent SI system has unit conversion factors. -/
def siScale : UnitScale := ⟨fun _ => 1, fun _ => one_pos⟩

/-- Compose two changes of scale componentwise. -/
def UnitScale.mul (u v : UnitScale) : UnitScale :=
  ⟨fun b => u.scale b * v.scale b, fun b => mul_pos (u.scale_pos b) (v.scale_pos b)⟩

/-- Reverse a change of scale by taking reciprocal factors. -/
def UnitScale.inv (u : UnitScale) : UnitScale :=
  ⟨fun b => (u.scale b)⁻¹, fun b => inv_pos.mpr (u.scale_pos b)⟩

/-- SI magnitude of one coherent unit of dimension `d`. -/
def dimScale (u : UnitScale) (d : Dimension) : ℝ :=
  u.scale .length ^ (d .length : ℝ) *
  u.scale .mass ^ (d .mass : ℝ) *
  u.scale .time ^ (d .time : ℝ) *
  u.scale .current ^ (d .current : ℝ) *
  u.scale .temperature ^ (d .temperature : ℝ) *
  u.scale .amount ^ (d .amount : ℝ) *
  u.scale .luminousIntensity ^ (d .luminousIntensity : ℝ)

theorem dimScale_pos (u : UnitScale) (d : Dimension) : 0 < dimScale u d := by
  unfold dimScale
  repeat' first | apply mul_pos | exact Real.rpow_pos_of_pos (u.scale_pos _) _

@[simp, chemlib_simp] theorem dimScale_zero (u : UnitScale) : dimScale u 0 = 1 := by
  simp [dimScale]

@[simp, chemlib_simp] theorem dimScale_base (u : UnitScale) (b : BaseDimension) :
    dimScale u (base b) = u.scale b := by
  cases b <;> simp [dimScale, base]

@[simp, chemlib_simp] theorem dimScale_si (d : Dimension) : dimScale siScale d = 1 := by
  simp [dimScale, siScale]

@[chemlib_simp] theorem dimScale_add (u : UnitScale) (d e : Dimension) :
    dimScale u (d + e) = dimScale u d * dimScale u e := by
  simp only [dimScale, Pi.add_apply, Rat.cast_add, Real.rpow_add (u.scale_pos _)]
  ring

@[chemlib_simp] theorem dimScale_neg (u : UnitScale) (d : Dimension) :
    dimScale u (-d) = (dimScale u d)⁻¹ := by
  simp only [dimScale, Pi.neg_apply, Rat.cast_neg, Real.rpow_neg (u.scale_pos _).le,
    mul_inv]

@[chemlib_simp] theorem dimScale_sub (u : UnitScale) (d e : Dimension) :
    dimScale u (d - e) = dimScale u d / dimScale u e := by
  rw [sub_eq_add_neg, dimScale_add, dimScale_neg, div_eq_mul_inv]

@[chemlib_simp] theorem dimScale_smul (u : UnitScale) (r : ℚ) (d : Dimension) :
    dimScale u (r • d) = dimScale u d ^ (r : ℝ) := by
  have h (b : BaseDimension) :
      u.scale b ^ ((r * d b : ℚ) : ℝ) = (u.scale b ^ (d b : ℝ)) ^ (r : ℝ) := by
    rw [Rat.cast_mul, mul_comm, Real.rpow_mul (u.scale_pos b).le]
  simp only [dimScale, Pi.smul_apply, smul_eq_mul, h]
  simp (disch := (repeat' first | apply mul_nonneg |
    exact Real.rpow_nonneg (u.scale_pos _).le _)) only [Real.mul_rpow]

@[chemlib_simp] theorem dimScale_mul_scale (u v : UnitScale) (d : Dimension) :
    dimScale (u.mul v) d = dimScale u d * dimScale v d := by
  simp only [dimScale, UnitScale.mul, Real.mul_rpow (u.scale_pos _).le (v.scale_pos _).le]
  ring

@[chemlib_simp] theorem dimScale_inv_scale (u : UnitScale) (d : Dimension) :
    dimScale u.inv d = (dimScale u d)⁻¹ := by
  simp only [dimScale, UnitScale.inv, Real.inv_rpow (u.scale_pos _).le, mul_inv]

/-- Numerical reading of an SI quantity in the chosen units. -/
def toUnits (u : UnitScale) {d : Dimension} (q : Quantity d) : ℝ := q.value / dimScale u d

/-- Recover a quantity in SI from its reading in the chosen units. -/
def ofUnits (u : UnitScale) (d : Dimension) (x : ℝ) : Quantity d := ⟨x * dimScale u d⟩

@[simp, chemlib_simp] theorem toUnits_ofUnits (u : UnitScale) (d : Dimension) (x : ℝ) :
    toUnits u (ofUnits u d x) = x :=
  mul_div_cancel_right₀ x (dimScale_pos u d).ne'

@[simp, chemlib_simp] theorem ofUnits_toUnits (u : UnitScale) {d : Dimension} (q : Quantity d) :
    ofUnits u d (toUnits u q) = q :=
  Quantity.ext (div_mul_cancel₀ q.value (dimScale_pos u d).ne')

@[simp, chemlib_simp] theorem toUnits_si {d : Dimension} (q : Quantity d) :
    toUnits siScale q = q.value := by simp [toUnits]

@[simp, chemlib_simp] theorem toUnits_cast (u : UnitScale) {d e : Dimension}
    (h : d = e) (q : Quantity d) : toUnits u (Quantity.cast h q) = toUnits u q := by
  subst e
  rfl

@[chemlib_simp] theorem toUnits_add (u : UnitScale) {d : Dimension} (x y : Quantity d) :
    toUnits u (x + y) = toUnits u x + toUnits u y := add_div _ _ _

@[chemlib_simp] theorem toUnits_smul (u : UnitScale) {d : Dimension} (r : ℝ) (x : Quantity d) :
    toUnits u (r • x) = r * toUnits u x := mul_div_assoc _ _ _

@[chemlib_simp] theorem toUnits_mul (u : UnitScale) {d e : Dimension}
    (x : Quantity d) (y : Quantity e) :
    toUnits u (x * y) = toUnits u x * toUnits u y := by
  simp only [toUnits, Quantity.mul_value, dimScale_add, div_mul_div_comm]

@[chemlib_simp] theorem toUnits_div (u : UnitScale) {d e : Dimension}
    (x : Quantity d) (y : Quantity e) :
    toUnits u (x / y) = toUnits u x / toUnits u y := by
  rw [toUnits, Quantity.div_value, dimScale_sub, div_div_div_comm]
  rfl

theorem toUnits_strictMono (u : UnitScale) (d : Dimension) :
    StrictMono (toUnits u (d := d)) :=
  fun _ _ h => div_lt_div_of_pos_right h (dimScale_pos u d)

@[gcongr] theorem toUnits_le_toUnits (u : UnitScale) {d : Dimension} {q₁ q₂ : Quantity d}
    (h : q₁ ≤ q₂) : toUnits u q₁ ≤ toUnits u q₂ :=
  (toUnits_strictMono u d).monotone h

theorem hasDerivAt_toUnits {u : UnitScale} {dIn dOut : Dimension} {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' (x * dimScale u dIn)) :
    HasDerivAt (fun s => f (s * dimScale u dIn) / dimScale u dOut)
      (f' * dimScale u (dIn - dOut)) x := by
  have h : HasDerivAt (fun s => s * dimScale u dIn) (dimScale u dIn) x := by
    simpa using (hasDerivAt_id' x).mul_const (dimScale u dIn)
  rw [dimScale_sub, ← mul_div_assoc]
  exact (hf.comp x h).div_const _

theorem intervalIntegral_toUnits (u : UnitScale) (dIn dOut : Dimension) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f (x * dimScale u dIn) / dimScale u dOut) =
      (∫ t in (a * dimScale u dIn)..(b * dimScale u dIn), f t) / dimScale u (dIn + dOut) := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_right _ (dimScale_pos u dIn).ne', smul_eq_mul,
    ← div_eq_inv_mul, div_div, dimScale_add]

/-- One electronvolt in joules, using the exact SI elementary charge. -/
def electronVolt : Quantity Energy := ⟨elementaryCharge.value⟩

/-- One kilojoule per mole in joules per mole. -/
def kilojoulePerMole : Quantity MolarEnergy := ⟨1000⟩

/-- One thermochemical calorie in joules. -/
def thermochemicalCalorie : Quantity Energy := ⟨4184 / 1000⟩

/-- One thermochemical kilocalorie per mole in joules per mole. -/
def kilocaloriePerMole : Quantity MolarEnergy := ⟨4184⟩

/-- One bar in pascals. -/
def barPressure : Quantity Pressure := ⟨100000⟩

/-- One standard atmosphere in pascals. -/
def standardAtmosphere : Quantity Pressure := ⟨101325⟩

/-- The numerical molar energy in joules per mole for one electronvolt per particle
equals the numerical Faraday constant in coulombs per mole. -/
theorem eV_mul_avogadro_eq_faraday :
    electronVolt.value * avogadroConstant.value = faradayConstant.value := by
  rw [faradayConstant_value_eq, mul_comm]
  rfl

/-- Atomic units parametrized by positive SI magnitudes for the Bohr radius, Hartree
energy and atomic time. The luminous intensity unit remains the candela. -/
def atomicUnitScale (a0 Eh t0 : ℝ) (ha : 0 < a0) (hE : 0 < Eh) (ht : 0 < t0) : UnitScale where
  scale
    | .length => a0
    | .mass => Eh * t0 ^ 2 / a0 ^ 2
    | .time => t0
    | .current => elementaryCharge.value / t0
    | .temperature => Eh / boltzmannConstant.value
    | .amount => 1 / avogadroConstant.value
    | .luminousIntensity => 1
  scale_pos := by
    intro b
    cases b
    · exact ha
    · exact div_pos (mul_pos hE (pow_pos ht _)) (pow_pos ha _)
    · exact ht
    · exact div_pos elementaryCharge_pos ht
    · exact div_pos hE boltzmannConstant_pos
    · exact div_pos one_pos avogadroConstant_pos
    · exact one_pos

variable (a0 Eh t0 : ℝ) (ha : 0 < a0) (hE : 0 < Eh) (ht : 0 < t0)

theorem atomicUnitScale_energy :
    dimScale (atomicUnitScale a0 Eh t0 ha hE ht) Energy = Eh := by
  simp only [Energy, two_smul, dimScale_sub, dimScale_add, dimScale_base, atomicUnitScale]
  rw [← sq, ← sq, div_mul_cancel₀ _ (pow_pos ha 2).ne', mul_div_cancel_right₀ _ (pow_pos ht 2).ne']

theorem atomicUnitScale_charge :
    dimScale (atomicUnitScale a0 Eh t0 ha hE ht) Charge = elementaryCharge.value := by
  simp only [Charge, dimScale_add, dimScale_base]
  exact div_mul_cancel₀ _ ht.ne'

theorem atomicUnitScale_boltzmann :
    dimScale (atomicUnitScale a0 Eh t0 ha hE ht) (Energy - base .temperature) =
      boltzmannConstant.value := by
  rw [dimScale_sub, atomicUnitScale_energy, dimScale_base]
  exact div_div_cancel₀ hE.ne'

theorem unitScale_nonempty : Nonempty UnitScale := ⟨siScale⟩

/-! ## Thermal quantities in coherent units -/

open Chemlib.Foundations.Premises

/-- Absolute temperature. -/
def temperatureQuantity (t : PositiveTemperature) : Quantity (base .temperature) := ⟨t.T⟩

/-- Molar gas constant. -/
def gasConstantQuantity (r : GasConstant) : Quantity MolarEntropy := ⟨r.R⟩

/-- Boltzmann constant. -/
def boltzmannQuantity (k : BoltzmannConstant) : Quantity Entropy := ⟨k.kB⟩

/-- Faraday constant. -/
def faradayQuantity (f : FaradayConstant) : Quantity MolarCharge := ⟨f.F⟩

/-- Planck constant. -/
def planckQuantity (p : PlanckConstant) : Quantity Action := ⟨p.h⟩

/-- Molar thermal energy at the state's temperature. -/
def molarThermalEnergyQuantity (s : ThermalState) : Quantity MolarEnergy :=
  Quantity.cast molarEntropy_add_temperature
    (gasConstantQuantity s.toGasConstant * temperatureQuantity s.toPositiveTemperature)

/-- Thermal energy per particle. -/
def molecularThermalEnergyQuantity (k : BoltzmannConstant) (t : PositiveTemperature) :
    Quantity Energy :=
  Quantity.cast entropy_add_temperature (boltzmannQuantity k * temperatureQuantity t)

theorem temperatureQuantity_pos (t : PositiveTemperature) :
    0 < (temperatureQuantity t).value := t.T_pos

theorem gasConstantQuantity_pos (r : GasConstant) : 0 < (gasConstantQuantity r).value := r.R_pos

theorem boltzmannQuantity_pos (k : BoltzmannConstant) : 0 < (boltzmannQuantity k).value := k.kB_pos

theorem faradayQuantity_pos (f : FaradayConstant) : 0 < (faradayQuantity f).value := f.F_pos

theorem planckQuantity_pos (p : PlanckConstant) : 0 < (planckQuantity p).value := p.h_pos

theorem molarThermalEnergyQuantity_pos (s : ThermalState) :
    0 < (molarThermalEnergyQuantity s).value := mul_pos s.R_pos s.T_pos

theorem molecularThermalEnergyQuantity_pos (k : BoltzmannConstant) (t : PositiveTemperature) :
    0 < (molecularThermalEnergyQuantity k t).value := mul_pos k.kB_pos t.T_pos

theorem temperatureOf_temperatureQuantity (t : PositiveTemperature) :
    temperatureOf (temperatureQuantity t).value (temperatureQuantity_pos t) = t := rfl

theorem temperatureQuantity_thermalStateOfQuantity (q : Quantity (base .temperature))
    (hq : 0 < q.value) :
    temperatureQuantity (thermalStateOfQuantity q hq).toPositiveTemperature = q := rfl

theorem gasConstantQuantity_ofUnits : gasConstantQuantity gasConstantOfUnits = gasConstant := rfl

theorem boltzmannQuantity_ofUnits :
    boltzmannQuantity boltzmannConstantOfUnits = boltzmannConstant := rfl

theorem faradayQuantity_ofUnits : faradayQuantity faradayConstantOfUnits = faradayConstant := rfl

theorem planckQuantity_ofUnits : planckQuantity planckConstantOfUnits = planckConstant := rfl

variable (u : UnitScale)

theorem toUnits_pos {d : Dimension} {q : Quantity d} (hq : 0 < q.value) :
    0 < toUnits u q := div_pos hq (dimScale_pos u d)

theorem ofUnits_pos (d : Dimension) {x : ℝ} (hx : 0 < x) :
    0 < (ofUnits u d x).value := mul_pos hx (dimScale_pos u d)

/-- Interpret a positive reading in the given temperature unit and use the SI gas constant. -/
def thermalStateOfUnits (x : ℝ) (hx : 0 < x) : ThermalState :=
  thermalStateOfQuantity (ofUnits u (base .temperature) x) (ofUnits_pos u _ hx)

theorem thermalStateOfUnits_reading (x : ℝ) (hx : 0 < x) :
    toUnits u (temperatureQuantity (thermalStateOfUnits u x hx).toPositiveTemperature) = x :=
  toUnits_ofUnits u _ x

theorem thermalStateOfUnits_toUnits (q : Quantity (base .temperature)) (hq : 0 < q.value) :
    thermalStateOfUnits u (toUnits u q) (toUnits_pos u hq) = thermalStateOfQuantity q hq := by
  unfold thermalStateOfUnits
  simp only [ofUnits_toUnits]

theorem toUnits_molarThermalEnergy (s : ThermalState) :
    toUnits u (molarThermalEnergyQuantity s) =
      toUnits u (gasConstantQuantity s.toGasConstant) *
        toUnits u (temperatureQuantity s.toPositiveTemperature) := by
  rw [molarThermalEnergyQuantity, toUnits_cast, toUnits_mul]

theorem toUnits_molecularThermalEnergy (k : BoltzmannConstant) (t : PositiveTemperature) :
    toUnits u (molecularThermalEnergyQuantity k t) =
      toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t) := by
  rw [molecularThermalEnergyQuantity, toUnits_cast, toUnits_mul]

theorem dimensionless_ratio_unit_invariant {d : Dimension} (x y : Quantity d) :
    toUnits u x / toUnits u y = x.value / y.value := by
  rw [← toUnits_div, toUnits,
    Quantity.div_value, sub_self, dimScale_zero, div_one]

theorem molar_ratio_unit_invariant (E : Quantity MolarEnergy) (s : ThermalState) :
    toUnits u E / (toUnits u (gasConstantQuantity s.toGasConstant) *
      toUnits u (temperatureQuantity s.toPositiveTemperature)) = E.value / (s.R * s.T) := by
  rw [← toUnits_molarThermalEnergy, dimensionless_ratio_unit_invariant]
  rfl

theorem molecular_ratio_unit_invariant (E : Quantity Energy) (k : BoltzmannConstant)
    (t : PositiveTemperature) :
    toUnits u E / (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t)) =
      E.value / (k.kB * t.T) := by
  rw [← toUnits_molecularThermalEnergy, dimensionless_ratio_unit_invariant]
  rfl

theorem potential_ratio_unit_invariant (f : FaradayConstant) (φ : Quantity ElectricPotential)
    (s : ThermalState) :
    toUnits u (faradayQuantity f) * toUnits u φ /
      (toUnits u (gasConstantQuantity s.toGasConstant) *
        toUnits u (temperatureQuantity s.toPositiveTemperature)) =
      f.F * φ.value / (s.R * s.T) := by
  have h : MolarCharge + ElectricPotential = MolarEnergy := by
    rw [← molarEnergy_sub_molarCharge, add_comm, sub_add_cancel]
  rw [← toUnits_mul, ← toUnits_cast u h, molar_ratio_unit_invariant]
  rfl

theorem thermalEnergy_avogadro (t : PositiveTemperature) :
    toUnits u (molarThermalEnergyQuantity (thermalStateOf t.T t.T_pos)) =
      toUnits u avogadroConstant *
        toUnits u (molecularThermalEnergyQuantity boltzmannConstantOfUnits t) := by
  rw [← toUnits_mul, ← toUnits_cast u reciprocalAmount_add_energy]
  exact congrArg (toUnits u)
    (Quantity.ext (molarEnergy_eq_avogadro_mul_molecularEnergy t.T t.T_pos))

/-- Coherent scale with energy in thermochemical kilocalories and amount in moles.
Only the mass unit changes, to 4184 kilograms. -/
def thermochemScale : UnitScale where
  scale b := if b = .mass then 4184 else 1
  scale_pos b := by split <;> norm_num

theorem thermochemScale_kilocaloriePerMole :
    toUnits thermochemScale kilocaloriePerMole = 1 := by
  norm_num [toUnits, kilocaloriePerMole, MolarEnergy,
    two_smul, dimScale_sub, dimScale_add,
    dimScale_base, thermochemScale]

/-- One thermochemical kilocalorie per mole at 298.15 K. -/
theorem thermal_ratio_298_15 :
    let t := temperatureOf (29815 / 100) (by norm_num)
    toUnits siScale kilocaloriePerMole /
      (toUnits siScale gasConstant * toUnits siScale (temperatureQuantity t)) =
    toUnits thermochemScale kilocaloriePerMole /
      (toUnits thermochemScale gasConstant * toUnits thermochemScale (temperatureQuantity t)) := by
  let s := thermalStateOf (29815 / 100) (by norm_num)
  exact (molar_ratio_unit_invariant siScale kilocaloriePerMole s).trans
    (molar_ratio_unit_invariant thermochemScale kilocaloriePerMole s).symm

end
end Chemlib.Foundations.UnitSystems
