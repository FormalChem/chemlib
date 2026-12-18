/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Meta.Attributes
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Base dimensions and units

## ModelAssumptions

- **Premise structure**: `Quantity d` pairs a real magnitude with a dimension index consisting
  of seven rational SI base exponents. No separate physical state is required.
- **Physical idealizations**: Magnitudes use coherent SI units and exact defining constants.
- **Validity regime**: Products and quotients add and subtract exponents. Addition and
  subtraction require equal dimensions. Powers scale exponents. Exponentials and logarithms
  take dimensionless arguments.
- **Failure modes**: Matching dimensions cannot detect inconsistent unit scales, a zero
  denominator or a nonpositive argument to a physical logarithm.
- **Regime-independent results**: At each fixed dimension the magnitude preserves addition,
  real scalar multiplication and order. Casts preserve magnitude.
-/

namespace Chemlib.Foundations.Units

noncomputable section

/-- Primitive dimensions indexing the exponent vector. -/
inductive BaseDimension
  | length | mass | time | current | temperature | amount | luminousIntensity
  deriving DecidableEq

/-- Rational exponent of each base dimension. -/
abbrev Dimension := BaseDimension → ℚ

/-- Unit exponent vector for one base dimension. -/
def base (b : BaseDimension) : Dimension := fun i => if i = b then 1 else 0

/-- Dimension of cubed length. -/
@[chemlib_dim] def Volume : Dimension := 3 • base .length
/-- A pure number. -/
@[chemlib_dim] def Dimensionless : Dimension := 0
/-- Force per area. -/
@[chemlib_dim] def Pressure : Dimension := base .mass - base .length - 2 • base .time
/-- Inverse time. -/
@[chemlib_dim] def Frequency : Dimension := -base .time
/-- Reciprocal pressure, as in an adsorption equilibrium constant. -/
@[chemlib_dim] def InversePressure : Dimension := -Pressure
/-- Adsorption frequency per unit pressure. -/
@[chemlib_dim] def AdsorptionRateConst : Dimension := Frequency - Pressure
/-- Volume per amount of substance. -/
@[chemlib_dim] def MolarVolume : Dimension := Volume - base .amount
/-- Amount of substance per volume. -/
@[chemlib_dim] def Concentration : Dimension := base .amount - Volume
/-- Concentration change per unit time. -/
@[chemlib_dim] def ReactionRate : Dimension := Concentration - base .time
/-- Energy per electric charge. -/
@[chemlib_dim] def ElectricPotential : Dimension :=
  base .mass + 2 • base .length - 3 • base .time - base .current
/-- Energy per amount of substance. -/
@[chemlib_dim] def MolarEnergy : Dimension :=
  base .mass + 2 • base .length - 2 • base .time - base .amount

/-- Electric current times duration. -/
@[chemlib_dim] def Charge : Dimension := base .current + base .time
/-- Mass times squared length divided by squared time. -/
@[chemlib_dim] def Energy : Dimension := base .mass + 2 • base .length - 2 • base .time
/-- Energy per absolute temperature. -/
@[chemlib_dim] def Entropy : Dimension := Energy - base .temperature
/-- Entropy per amount of substance. -/
@[chemlib_dim] def MolarEntropy : Dimension := Entropy - base .amount
/-- Energy times duration. -/
@[chemlib_dim] def Action : Dimension := Energy + base .time
/-- Charge per amount of substance. -/
@[chemlib_dim] def MolarCharge : Dimension := Charge - base .amount
/-- Inverse dimension of amount of substance. -/
@[chemlib_dim] def ReciprocalAmount : Dimension := -base .amount

/-- Mass times acceleration. -/
@[chemlib_dim] def Force : Dimension := base .mass + base .length - 2 • base .time
/-- Squared length. -/
@[chemlib_dim] def Area : Dimension := 2 • base .length
/-- Displacement per unit time. -/
@[chemlib_dim] def Velocity : Dimension := base .length - base .time
/-- Energy transferred per unit time. -/
@[chemlib_dim] def Power : Dimension := Energy - base .time
/-- Mass per amount of substance. -/
@[chemlib_dim] def MolarMass : Dimension := base .mass - base .amount
/-- Mass per volume. -/
@[chemlib_dim] def Density : Dimension := base .mass - Volume

/-- Real magnitude indexed by its physical dimension. -/
@[ext] structure Quantity (d : Dimension) where
  /-- Numerical magnitude of the quantity. -/
  value : ℝ

namespace Quantity

variable {d e : Dimension}

/-- Transport a quantity along equality of dimensions without changing its magnitude. -/
def cast (h : d = e) (q : Quantity d) : Quantity e :=
  have _ := h
  ⟨q.value⟩

@[simp, chemlib_simp] theorem cast_value (h : d = e) (q : Quantity d) :
    (cast h q).value = q.value := rfl

theorem value_injective : Function.Injective (Quantity.value (d := d)) :=
  fun _ _ h => Quantity.ext h

instance : Zero (Quantity d) := ⟨⟨0⟩⟩
instance : Neg (Quantity d) := ⟨fun x => ⟨-x.value⟩⟩
instance : SMul ℕ (Quantity d) := ⟨fun n x => ⟨n • x.value⟩⟩
instance : SMul ℤ (Quantity d) := ⟨fun n x => ⟨n • x.value⟩⟩
instance : SMul ℝ (Quantity d) := ⟨fun r x => ⟨r * x.value⟩⟩
instance : Add (Quantity d) := ⟨fun x y => ⟨x.value + y.value⟩⟩
instance : Sub (Quantity d) := ⟨fun x y => ⟨x.value - y.value⟩⟩
instance : HMul (Quantity d) (Quantity e) (Quantity (d + e)) :=
  ⟨fun x y => ⟨x.value * y.value⟩⟩
instance : HDiv (Quantity d) (Quantity e) (Quantity (d - e)) :=
  ⟨fun x y => ⟨x.value / y.value⟩⟩

instance : AddCommGroup (Quantity d) :=
  Function.Injective.addCommGroup Quantity.value Quantity.value_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Quantity d) :=
  Function.Injective.module ℝ
    { toFun := Quantity.value, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Quantity.value_injective (fun _ _ => rfl)

instance : LinearOrder (Quantity d) := LinearOrder.lift' Quantity.value Quantity.value_injective

instance : IsOrderedAddMonoid (Quantity d) where
  add_le_add_left := fun a b h c => by
    have h' : a.value ≤ b.value := h
    exact add_le_add_left h' c.value

instance : PosSMulMono ℝ (Quantity d) where
  smul_le_smul_of_nonneg_left := fun a ha b₁ b₂ h => by
    have h' : b₁.value ≤ b₂.value := h
    exact mul_le_mul_of_nonneg_left h' ha

instance : PosSMulStrictMono ℝ (Quantity d) where
  smul_lt_smul_of_pos_left := fun a ha b₁ b₂ h => by
    have h' : b₁.value < b₂.value := h
    exact mul_lt_mul_of_pos_left h' ha

/-- Magnitude as an additive equivalence at fixed dimension. -/
def valueAddEquiv (d : Dimension) : Quantity d ≃+ ℝ where
  toFun := Quantity.value
  invFun := Quantity.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Magnitude as a real linear equivalence at fixed dimension. -/
def valueLinearEquiv (d : Dimension) : Quantity d ≃ₗ[ℝ] ℝ where
  toAddEquiv := valueAddEquiv d
  map_smul' _ _ := rfl

/-- Magnitude as an order isomorphism at fixed dimension. -/
def valueOrderIso (d : Dimension) : Quantity d ≃o ℝ where
  toEquiv := (valueAddEquiv d).toEquiv
  map_rel_iff' := Iff.rfl

@[simp] theorem valueAddEquiv_apply (x : Quantity d) : valueAddEquiv d x = x.value := rfl
@[simp] theorem valueLinearEquiv_apply (x : Quantity d) : valueLinearEquiv d x = x.value := rfl
@[simp] theorem valueOrderIso_apply (x : Quantity d) : valueOrderIso d x = x.value := rfl

@[chemlib_simp] theorem le_iff (x y : Quantity d) : x ≤ y ↔ x.value ≤ y.value := Iff.rfl
@[chemlib_simp] theorem lt_iff (x y : Quantity d) : x < y ↔ x.value < y.value := Iff.rfl
@[chemlib_simp] theorem pos_iff (x : Quantity d) : 0 < x ↔ 0 < x.value := Iff.rfl
@[chemlib_simp] theorem nonneg_iff (x : Quantity d) : 0 ≤ x ↔ 0 ≤ x.value := Iff.rfl

@[simp, chemlib_simp] theorem zero_value : (0 : Quantity d).value = 0 := rfl
@[simp, chemlib_simp] theorem neg_value (x : Quantity d) : (-x).value = -x.value := rfl
@[simp, chemlib_simp] theorem smul_value (r : ℝ) (x : Quantity d) :
    (r • x).value = r * x.value := rfl
@[simp, chemlib_simp] theorem nsmul_value (n : ℕ) (x : Quantity d) :
    (n • x).value = n • x.value := rfl
@[simp, chemlib_simp] theorem zsmul_value (n : ℤ) (x : Quantity d) :
    (n • x).value = n • x.value := rfl
@[simp, chemlib_simp] theorem add_value (x y : Quantity d) :
    (x + y).value = x.value + y.value := rfl
@[simp, chemlib_simp] theorem sub_value (x y : Quantity d) :
    (x - y).value = x.value - y.value := rfl
@[simp, chemlib_simp] theorem mul_value (x : Quantity d) (y : Quantity e) :
    (x * y).value = x.value * y.value := rfl
@[simp, chemlib_simp] theorem div_value (x : Quantity d) (y : Quantity e) :
    (x / y).value = x.value / y.value := rfl

theorem add_sub_cancel (x y : Quantity d) : x + y - y = x :=
  add_sub_cancel_right x y

@[simp] theorem cast_rfl (x : Quantity d) : cast rfl x = x := rfl
@[simp] theorem cast_cast {f : Dimension} (h : d = e) (k : e = f) (x : Quantity d) :
    cast k (cast h x) = cast (h.trans k) x := rfl
@[simp] theorem cast_zero (h : d = e) : cast h 0 = 0 := rfl
@[simp] theorem cast_add (h : d = e) (x y : Quantity d) :
    cast h (x + y) = cast h x + cast h y := rfl
@[simp] theorem cast_sub (h : d = e) (x y : Quantity d) :
    cast h (x - y) = cast h x - cast h y := rfl
@[simp] theorem cast_neg (h : d = e) (x : Quantity d) : cast h (-x) = -cast h x := rfl
@[simp] theorem cast_smul (h : d = e) (r : ℝ) (x : Quantity d) :
    cast h (r • x) = r • cast h x := rfl

/-- Dimensionless unity. -/
def one : Quantity Dimensionless := ⟨1⟩
/-- Reciprocal with negated dimension exponents. -/
def inv (x : Quantity d) : Quantity (-d) := ⟨x.value⁻¹⟩
/-- Natural power with scaled dimension exponents. -/
def pow (x : Quantity d) (n : ℕ) : Quantity (n • d) := ⟨x.value ^ n⟩
/-- Integer power with scaled dimension exponents. -/
def zpow (x : Quantity d) (n : ℤ) : Quantity (n • d) := ⟨x.value ^ n⟩
/-- Absolute value preserves dimension. -/
def abs (x : Quantity d) : Quantity d := ⟨|x.value|⟩
/-- Exponential of a dimensionless quantity. -/
def exp (x : Quantity Dimensionless) : Quantity Dimensionless := ⟨Real.exp x.value⟩
/-- Natural logarithm of a dimensionless quantity. -/
def log (x : Quantity Dimensionless) : Quantity Dimensionless := ⟨Real.log x.value⟩

@[simp, chemlib_simp] theorem one_value : one.value = 1 := rfl
@[simp, chemlib_simp] theorem inv_value (x : Quantity d) : x.inv.value = x.value⁻¹ := rfl
@[simp, chemlib_simp] theorem pow_value (x : Quantity d) (n : ℕ) :
    (x.pow n).value = x.value ^ n := rfl
@[simp, chemlib_simp] theorem zpow_value (x : Quantity d) (n : ℤ) :
    (x.zpow n).value = x.value ^ n := rfl
@[simp, chemlib_simp] theorem abs_value (x : Quantity d) : x.abs.value = |x.value| := rfl
@[simp, chemlib_simp] theorem exp_value (x : Quantity Dimensionless) :
    x.exp.value = Real.exp x.value := rfl
@[simp, chemlib_simp] theorem log_value (x : Quantity Dimensionless) :
    x.log.value = Real.log x.value := rfl

theorem exp_pos (x : Quantity Dimensionless) : 0 < Quantity.exp x := Real.exp_pos x.value

theorem abs_nonneg (x : Quantity d) : 0 ≤ Quantity.abs x := _root_.abs_nonneg x.value

theorem mul_pos_value {x : Quantity d} {y : Quantity e} (hx : 0 < x.value) (hy : 0 < y.value) :
    0 < (x * y).value := mul_pos hx hy

theorem div_pos_value {x : Quantity d} {y : Quantity e} (hx : 0 < x.value) (hy : 0 < y.value) :
    0 < (x / y).value := div_pos hx hy

theorem inv_pos_value {x : Quantity d} (hx : 0 < x.value) : 0 < x.inv.value := inv_pos.mpr hx

end Quantity

theorem concentration_add_volume : Concentration + Volume = base .amount := by dim_eq

theorem reactionRate_add_time : ReactionRate + base .time = Concentration := by dim_eq

theorem electricPotential_add_charge : ElectricPotential + (base .current + base .time) =
    MolarEnergy + base .amount := by dim_eq

theorem pressure_add_volume : Pressure + Volume = Energy := by dim_eq

theorem amount_add_molarVolume : base .amount + MolarVolume = Volume := by dim_eq

theorem amount_add_molarEntropy_add_temperature :
    base .amount + MolarEntropy + base .temperature = Energy := by dim_eq

theorem dimensionless_sub_frequency : Dimensionless - Frequency = base .time := by dim_eq

theorem entropy_add_temperature : Entropy + base .temperature = Energy := by dim_eq

theorem molarEntropy_add_temperature : MolarEntropy + base .temperature = MolarEnergy := by dim_eq

theorem molarEnergy_sub_molarEnergy : MolarEnergy - MolarEnergy = Dimensionless := by dim_eq

theorem molarEnergy_sub_molarCharge : MolarEnergy - MolarCharge = ElectricPotential := by dim_eq

theorem reciprocalAmount_add_energy : ReciprocalAmount + Energy = MolarEnergy := by dim_eq

theorem reciprocalAmount_add_entropy : ReciprocalAmount + Entropy = MolarEntropy := by dim_eq

theorem reciprocalAmount_add_charge : ReciprocalAmount + Charge = MolarCharge := by dim_eq

theorem force_sub_area : Force - Area = Pressure := by dim_eq

theorem energy_sub_time : Energy - base .time = Power := by dim_eq

theorem molarMass_add_concentration : MolarMass + Concentration = Density := by dim_eq

/-- Exact SI Avogadro constant in reciprocal moles. -/
def avogadroConstant : Quantity ReciprocalAmount := ⟨(602214076 : ℝ) * (10 : ℝ) ^ (15 : ℕ)⟩
/-- Exact SI Boltzmann constant in joules per kelvin. -/
def boltzmannConstant : Quantity Entropy := ⟨(1380649 : ℝ) / (10 : ℝ) ^ (29 : ℕ)⟩
/-- Exact elementary charge in coulombs. -/
def elementaryCharge : Quantity Charge := ⟨(1602176634 : ℝ) / (10 : ℝ) ^ (28 : ℕ)⟩
/-- Exact Planck constant in joule seconds. -/
def planckConstant : Quantity Action := ⟨(662607015 : ℝ) / (10 : ℝ) ^ (42 : ℕ)⟩
/-- Molar gas constant from the Avogadro and Boltzmann constants. -/
def gasConstant : Quantity MolarEntropy :=
  Quantity.cast reciprocalAmount_add_entropy (avogadroConstant * boltzmannConstant)
/-- Faraday constant from the Avogadro constant and elementary charge. -/
def faradayConstant : Quantity MolarCharge :=
  Quantity.cast reciprocalAmount_add_charge (avogadroConstant * elementaryCharge)

theorem avogadroConstant_pos : 0 < avogadroConstant.value := by
  unfold avogadroConstant
  exact mul_pos (by norm_num) (pow_pos (by norm_num) _)

theorem boltzmannConstant_pos : 0 < boltzmannConstant.value := by
  unfold boltzmannConstant
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem elementaryCharge_pos : 0 < elementaryCharge.value := by
  unfold elementaryCharge
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem planckConstant_pos : 0 < planckConstant.value := by
  unfold planckConstant
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem gasConstant_value_eq :
    gasConstant.value = avogadroConstant.value * boltzmannConstant.value := rfl

theorem faradayConstant_value_eq :
    faradayConstant.value = avogadroConstant.value * elementaryCharge.value := rfl

theorem gasConstant_pos : 0 < gasConstant.value :=
  mul_pos avogadroConstant_pos boltzmannConstant_pos

theorem faradayConstant_pos : 0 < faradayConstant.value :=
  mul_pos avogadroConstant_pos elementaryCharge_pos

end
end Chemlib.Foundations.Units
