/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.Attributes
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Base dimensions and units
## Physical Scope
- **Premise structure**: `Quantity d` pairs a real magnitude with a dimension index consisting
  of seven rational SI base exponents. A thermal state pairs a positive kelvin temperature
  with the SI molar gas constant.
- **Physical idealizations**: Magnitudes use coherent SI units and exact defining constants.
- **Validity regime**: Products and quotients add and subtract exponents. Addition and
  subtraction require equal dimensions. Powers scale exponents. Exponentials and logarithms
  take dimensionless arguments.
- **Failure modes**: Matching dimensions cannot detect inconsistent unit scales, a zero
  denominator or a nonpositive argument to a physical logarithm. Temperature readings
  on other scales require conversion before constructing a thermal state.
- **Regime-independent results**: At each fixed dimension the magnitude preserves addition,
  real scalar multiplication and order. Casts preserve magnitude. The Avogadro factor
  relates molecular and molar thermal energy at every positive temperature.
-/
@[expose] public section
assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform
namespace Chemlib.Foundations.Units
noncomputable section
/-- Primitive dimensions indexing the exponent vector. -/
inductive BaseDimension
  | length | mass | time | current | temperature | amount | luminousIntensity
  deriving DecidableEq, Fintype
/-- Rational exponent of each base dimension. -/
abbrev Dimension := BaseDimension → ℚ
theorem card_baseDimension : Fintype.card BaseDimension = 7 := by
  rfl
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
/-- Dimension transport leaves the numerical magnitude unchanged. -/
@[simp, chemlib_simp] theorem cast_value (h : d = e) (q : Quantity d) :
    (cast h q).value = q.value := rfl
/-- At fixed dimension the magnitude determines the quantity. -/
theorem value_injective : Function.Injective (Quantity.value (d := d)) :=
  fun _ _ h => Quantity.ext h
/-- The zero quantity has zero magnitude. -/
instance : Zero (Quantity d) := ⟨⟨0⟩⟩
/-- Negation keeps the dimension fixed. -/
instance : Neg (Quantity d) := ⟨fun x => ⟨-x.value⟩⟩
/-- Natural multiples represent repeated addition. -/
instance : SMul ℕ (Quantity d) := ⟨fun n x => ⟨n • x.value⟩⟩
/-- Integer multiples allow signed repetitions. -/
instance : SMul ℤ (Quantity d) := ⟨fun n x => ⟨n • x.value⟩⟩
/-- Real scaling preserves dimensions. -/
instance : SMul ℝ (Quantity d) := ⟨fun r x => ⟨r * x.value⟩⟩
/-- Addition combines magnitudes of like dimensions. -/
instance : Add (Quantity d) := ⟨fun x y => ⟨x.value + y.value⟩⟩
/-- Subtraction compares quantities of like dimensions. -/
instance : Sub (Quantity d) := ⟨fun x y => ⟨x.value - y.value⟩⟩
/-- Multiplication adds dimension exponents. -/
instance : HMul (Quantity d) (Quantity e) (Quantity (d + e)) :=
  ⟨fun x y => ⟨x.value * y.value⟩⟩
/-- Division subtracts dimension exponents. -/
instance : HDiv (Quantity d) (Quantity e) (Quantity (d - e)) :=
  ⟨fun x y => ⟨x.value / y.value⟩⟩
/-- Quantities of one dimension form an additive commutative group. -/
instance : AddCommGroup (Quantity d) :=
  Function.Injective.addCommGroup Quantity.value Quantity.value_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
/-- Real scalar multiplication gives a module at each dimension. -/
instance : Module ℝ (Quantity d) :=
  Function.Injective.module ℝ
    { toFun := Quantity.value, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Quantity.value_injective (fun _ _ => rfl)
/-- The order on magnitudes orders quantities of the same dimension. -/
instance : LinearOrder (Quantity d) := LinearOrder.lift' Quantity.value Quantity.value_injective
/-- Adding a common quantity preserves order. -/
instance : IsOrderedAddMonoid (Quantity d) where
  add_le_add_left := fun a b h c => by
    have h' : a.value ≤ b.value := h
    exact add_le_add_left h' c.value
/-- Nonnegative scaling preserves weak inequalities. -/
instance : PosSMulMono ℝ (Quantity d) where
  smul_le_smul_of_nonneg_left := fun a ha b₁ b₂ h => by
    have h' : b₁.value ≤ b₂.value := h
    exact mul_le_mul_of_nonneg_left h' ha
/-- Positive scaling preserves strict inequalities. -/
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
/-- The additive equivalence returns the numerical value. -/
@[simp] theorem valueAddEquiv_apply (x : Quantity d) : valueAddEquiv d x = x.value := rfl
/-- The linear equivalence returns the numerical value. -/
@[simp] theorem valueLinearEquiv_apply (x : Quantity d) : valueLinearEquiv d x = x.value := rfl
/-- The order isomorphism returns the numerical value. -/
@[simp] theorem valueOrderIso_apply (x : Quantity d) : valueOrderIso d x = x.value := rfl
noncomputable instance : NormedAddCommGroup (Quantity d) :=
  NormedAddCommGroup.induced (Quantity d) ℝ (valueLinearEquiv d) value_injective
noncomputable instance : NormedSpace ℝ (Quantity d) :=
  NormedSpace.induced ℝ (Quantity d) ℝ (valueLinearEquiv d)
/-- Weak comparison reduces to comparison of values. -/
@[chemlib_simp] theorem le_iff (x y : Quantity d) : x ≤ y ↔ x.value ≤ y.value := Iff.rfl
/-- Strict comparison reduces to comparison of values. -/
@[chemlib_simp] theorem lt_iff (x y : Quantity d) : x < y ↔ x.value < y.value := Iff.rfl
/-- A quantity is positive exactly when its value is positive. -/
@[chemlib_simp] theorem pos_iff (x : Quantity d) : 0 < x ↔ 0 < x.value := Iff.rfl
/-- A quantity is nonnegative exactly when its value is nonnegative. -/
@[chemlib_simp] theorem nonneg_iff (x : Quantity d) : 0 ≤ x ↔ 0 ≤ x.value := Iff.rfl
/-- The value of zero is zero. -/
@[simp, chemlib_simp] theorem zero_value : (0 : Quantity d).value = 0 := rfl
/-- Negation negates the value. -/
@[simp, chemlib_simp] theorem neg_value (x : Quantity d) : (-x).value = -x.value := rfl
/-- Real scalar multiplication scales the value. -/
@[simp, chemlib_simp] theorem smul_value (r : ℝ) (x : Quantity d) :
    (r • x).value = r * x.value := rfl
/-- Natural scalar multiplication scales the value. -/
@[simp, chemlib_simp] theorem nsmul_value (n : ℕ) (x : Quantity d) :
    (n • x).value = n • x.value := rfl
/-- Integer scalar multiplication scales the value. -/
@[simp, chemlib_simp] theorem zsmul_value (n : ℤ) (x : Quantity d) :
    (n • x).value = n • x.value := rfl
/-- The value of a sum is the sum of the values. -/
@[simp, chemlib_simp] theorem add_value (x y : Quantity d) :
    (x + y).value = x.value + y.value := rfl
/-- The value of a difference is the difference of the values. -/
@[simp, chemlib_simp] theorem sub_value (x y : Quantity d) :
    (x - y).value = x.value - y.value := rfl
/-- The value of a product is the product of the values. -/
@[simp, chemlib_simp] theorem mul_value (x : Quantity d) (y : Quantity e) :
    (x * y).value = x.value * y.value := rfl
/-- The value of a quotient is the quotient of the values. -/
@[simp, chemlib_simp] theorem div_value (x : Quantity d) (y : Quantity e) :
    (x / y).value = x.value / y.value := rfl
/-- Subtracting the quantity just added restores the original quantity. -/
theorem add_sub_cancel (x y : Quantity d) : x + y - y = x :=
  add_sub_cancel_right x y
/-- Transport along reflexivity fixes the quantity. -/
@[simp] theorem cast_rfl (x : Quantity d) : cast rfl x = x := rfl
/-- Successive dimension transports compose. -/
@[simp] theorem cast_cast {f : Dimension} (h : d = e) (k : e = f) (x : Quantity d) :
    cast k (cast h x) = cast (h.trans k) x := rfl
/-- Dimension transport preserves zero. -/
@[simp] theorem cast_zero (h : d = e) : cast h 0 = 0 := rfl
/-- Dimension transport preserves addition. -/
@[simp] theorem cast_add (h : d = e) (x y : Quantity d) :
    cast h (x + y) = cast h x + cast h y := rfl
/-- Dimension transport preserves subtraction. -/
@[simp] theorem cast_sub (h : d = e) (x y : Quantity d) :
    cast h (x - y) = cast h x - cast h y := rfl
/-- Dimension transport preserves negation. -/
@[simp] theorem cast_neg (h : d = e) (x : Quantity d) : cast h (-x) = -cast h x := rfl
/-- Dimension transport commutes with real scaling. -/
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
/-- Dimensionless unity has value one. -/
@[simp, chemlib_simp] theorem one_value : one.value = 1 := rfl
/-- Inverting a quantity inverts its value. -/
@[simp, chemlib_simp] theorem inv_value (x : Quantity d) : x.inv.value = x.value⁻¹ := rfl
/-- A natural power raises the value to the same power. -/
@[simp, chemlib_simp] theorem pow_value (x : Quantity d) (n : ℕ) :
    (x.pow n).value = x.value ^ n := rfl
/-- An integer power raises the value to the same power. -/
@[simp, chemlib_simp] theorem zpow_value (x : Quantity d) (n : ℤ) :
    (x.zpow n).value = x.value ^ n := rfl
/-- The absolute value acts on the magnitude. -/
@[simp, chemlib_simp] theorem abs_value (x : Quantity d) : x.abs.value = |x.value| := rfl
/-- Dimensionless exponentiation applies the real exponential. -/
@[simp, chemlib_simp] theorem exp_value (x : Quantity Dimensionless) :
    x.exp.value = Real.exp x.value := rfl
/-- The dimensionless logarithm applies the real logarithm. -/
@[simp, chemlib_simp] theorem log_value (x : Quantity Dimensionless) :
    x.log.value = Real.log x.value := rfl
/-- A dimensionless exponential is positive. -/
theorem exp_pos (x : Quantity Dimensionless) : 0 < Quantity.exp x := Real.exp_pos x.value
/-- The absolute value of a quantity is nonnegative. -/
theorem abs_nonneg (x : Quantity d) : 0 ≤ Quantity.abs x := _root_.abs_nonneg x.value
/-- Positive values give a positive product. -/
theorem mul_pos_value {x : Quantity d} {y : Quantity e} (hx : 0 < x.value) (hy : 0 < y.value) :
    0 < (x * y).value := mul_pos hx hy
/-- Positive values give a positive quotient. -/
theorem div_pos_value {x : Quantity d} {y : Quantity e} (hx : 0 < x.value) (hy : 0 < y.value) :
    0 < (x / y).value := div_pos hx hy
/-- The reciprocal of a positive value is positive. -/
theorem inv_pos_value {x : Quantity d} (hx : 0 < x.value) : 0 < x.inv.value := inv_pos.mpr hx
theorem neg_neg_dimension (d : Dimension) : -(-d) = d := by
  funext b
  exact neg_neg (d b)
theorem zero_smul_dimension (d : Dimension) : Dimensionless = 0 • d := by
  funext b
  change 0 = (0 : ℚ) * d b
  ring
theorem one_smul_dimension (d : Dimension) : d = 1 • d := by
  funext b
  change d b = (1 : ℚ) * d b
  ring
theorem dimensionless_add_neg (d : Dimension) : Dimensionless = d + -d := by
  funext b
  change 0 = d b + -d b
  ring
theorem dimensionless_neg_add (d : Dimension) : Dimensionless = -d + d := by
  funext b
  change 0 = -d b + d b
  ring
theorem dimensionless_add : Dimensionless + Dimensionless = Dimensionless := by
  funext b
  change (0 : ℚ) + 0 = 0
  ring
theorem dimensionless_neg : -Dimensionless = Dimensionless := by
  funext b
  change -0 = 0
  ring
theorem dimensionless_smul (r : ℚ) : r • Dimensionless = Dimensionless := by
  funext b
  change r * 0 = 0
  ring
theorem dimensionless_sub : Dimensionless - Dimensionless = Dimensionless := by
  funext b
  change (0 : ℚ) - 0 = 0
  ring
theorem inv_inv (x : Quantity d) :
    x.inv.inv = x.cast (neg_neg_dimension d).symm := by
  apply Quantity.ext
  change (x.value⁻¹)⁻¹ = x.value
  exact _root_.inv_inv x.value
theorem mul_inv_cancel (x : Quantity d) (hx : x.value ≠ 0) :
    x * x.inv = (one : Quantity Dimensionless).cast (dimensionless_add_neg d) := by
  apply Quantity.ext
  change x.value * x.value⁻¹ = 1
  exact mul_inv_cancel₀ hx
theorem inv_mul_cancel (x : Quantity d) (hx : x.value ≠ 0) :
    x.inv * x = (one : Quantity Dimensionless).cast (dimensionless_neg_add d) := by
  apply Quantity.ext
  change x.value⁻¹ * x.value = 1
  exact inv_mul_cancel₀ hx
theorem inv_pos_iff (x : Quantity d) : 0 < x.inv.value ↔ 0 < x.value := by
  rw [inv_value, inv_pos]
theorem inv_mul (x : Quantity d) (y : Quantity e) :
    (x * y).inv = (x.inv * y.inv).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change (x.value * y.value)⁻¹ = x.value⁻¹ * y.value⁻¹
  exact _root_.mul_inv x.value y.value
theorem div_eq_mul_inv (x : Quantity d) (y : Quantity e) :
    x / y = (x * y.inv).cast (by
      show d + (-e) = d - e
      exact (sub_eq_add_neg d e).symm) := by
  apply Quantity.ext
  change x.value / y.value = x.value * y.value⁻¹
  exact _root_.div_eq_mul_inv _ _
theorem pow_zero (x : Quantity d) :
    x.pow 0 = (one : Quantity Dimensionless).cast (zero_smul_dimension d) := by
  apply Quantity.ext
  change x.value ^ 0 = 1
  exact _root_.pow_zero x.value
theorem pow_one (x : Quantity d) : x.pow 1 = x.cast (one_smul_dimension d) := by
  apply Quantity.ext
  change x.value ^ 1 = x.value
  exact _root_.pow_one x.value
theorem pow_succ (x : Quantity d) (n : ℕ) :
    x.pow (n + 1) = (x.pow n * x).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (n + 1) = x.value ^ n * x.value
  change x.value ^ n * x.value = x.value ^ n * x.value
  rfl
theorem pow_add (x : Quantity d) (m n : ℕ) :
    x.pow (m + n) = (x.pow m * x.pow n).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (m + n) = x.value ^ m * x.value ^ n
  exact _root_.pow_add x.value m n
theorem pow_mul (x : Quantity d) (m n : ℕ) :
    x.pow (m * n) = ((x.pow m).pow n).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (m * n) = (x.value ^ m) ^ n
  exact _root_.pow_mul x.value m n
theorem mul_pow (x : Quantity d) (y : Quantity e) (n : ℕ) :
    (x * y).pow n = (x.pow n * y.pow n).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change (x.value * y.value) ^ n = x.value ^ n * y.value ^ n
  exact _root_.mul_pow x.value y.value n
theorem pow_pos (x : Quantity d) (n : ℕ) (hx : 0 < x.value) : 0 < (x.pow n).value := by
  rw [pow_value]
  exact _root_.pow_pos hx n
theorem zpow_zero (x : Quantity d) :
    x.zpow 0 = (one : Quantity Dimensionless).cast (by
      funext b
      dsimp [Dimensionless, Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (0 : ℤ) = 1
  exact _root_.zpow_zero x.value
theorem zpow_one (x : Quantity d) : x.zpow 1 = x.cast (by
    funext b
    dsimp [Dimension]
    ring) := by
  apply Quantity.ext
  change x.value ^ (1 : ℤ) = x.value
  exact _root_.zpow_one x.value
theorem zpow_neg (x : Quantity d) (z : ℤ) :
    x.zpow (-z) = (x.zpow z).inv.cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (-z) = (x.value ^ z)⁻¹
  exact _root_.zpow_neg x.value z
theorem zpow_add (x : Quantity d) (m n : ℤ) (hx : x.value ≠ 0) :
    x.zpow (m + n) = (x.zpow m * x.zpow n).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (m + n) = x.value ^ m * x.value ^ n
  exact zpow_add₀ hx m n
theorem zpow_mul (x : Quantity d) (m n : ℤ) :
    x.zpow (m * n) = ((x.zpow m).zpow n).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ (m * n) = (x.value ^ m) ^ n
  exact _root_.zpow_mul x.value m n
theorem zpow_pos (x : Quantity d) (z : ℤ) (hx : 0 < x.value) : 0 < (x.zpow z).value := by
  rw [zpow_value]
  exact _root_.zpow_pos hx z
/-- Raise a quantity to a rational power and scale its dimension accordingly. -/
def qpow (x : Quantity d) (q : ℚ) : Quantity (q • d) := ⟨x.value ^ (q : ℝ)⟩
@[simp, chemlib_simp] theorem qpow_value (x : Quantity d) (q : ℚ) :
    (x.qpow q).value = x.value ^ (q : ℝ) := rfl
theorem qpow_zero (x : Quantity d) :
    x.qpow 0 = (one : Quantity Dimensionless).cast (by
      funext b
      dsimp [Dimensionless, Dimension]
      ring) := by
  apply Quantity.ext
  rw [qpow_value]
  unfold Quantity.cast one
  norm_num
theorem qpow_one (x : Quantity d) : x.qpow 1 = x.cast (by
    funext b
    dsimp [Dimension]
    ring) := by
  apply Quantity.ext
  rw [qpow_value]
  unfold Quantity.cast
  norm_num
theorem qpow_add (x : Quantity d) (p q : ℚ) (hx : 0 < x.value) :
    x.qpow (p + q) = (x.qpow p * x.qpow q).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ ((p + q : ℚ) : ℝ) =
    x.value ^ (p : ℝ) * x.value ^ (q : ℝ)
  rw [Rat.cast_add]
  exact Real.rpow_add hx (p : ℝ) (q : ℝ)
theorem qpow_mul (x : Quantity d) (p q : ℚ) (hx : 0 ≤ x.value) :
    x.qpow (p * q) = ((x.qpow p).qpow q).cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ ((p * q : ℚ) : ℝ) = (x.value ^ (p : ℝ)) ^ (q : ℝ)
  rw [Rat.cast_mul]
  exact Real.rpow_mul hx (p : ℝ) (q : ℝ)
theorem qpow_neg (x : Quantity d) (q : ℚ) (hx : 0 ≤ x.value) :
    x.qpow (-q) = (x.qpow q).inv.cast (by
      funext b
      dsimp [Dimension]
      ring) := by
  apply Quantity.ext
  change x.value ^ ((-q : ℚ) : ℝ) = (x.value ^ (q : ℝ))⁻¹
  rw [Rat.cast_neg]
  exact Real.rpow_neg hx (q : ℝ)
theorem qpow_pos (x : Quantity d) (q : ℚ) (hx : 0 < x.value) : 0 < (x.qpow q).value := by
  exact Real.rpow_pos_of_pos hx _
theorem qpow_dimensionless_cast (q : ℚ) : q • Dimensionless = Dimensionless := by
  funext b
  change q * 0 = 0
  ring
/-- Raise a dimensionless quantity to a real power. -/
def rpow (x : Quantity Dimensionless) (r : ℝ) : Quantity Dimensionless := ⟨x.value ^ r⟩
@[simp, chemlib_simp] theorem rpow_value (x : Quantity Dimensionless) (r : ℝ) :
    (x.rpow r).value = x.value ^ r := rfl
theorem rpow_zero (x : Quantity Dimensionless) : x.rpow 0 = one := by
  apply Quantity.ext
  change x.value ^ (0 : ℝ) = 1
  exact Real.rpow_zero x.value
theorem rpow_one (x : Quantity Dimensionless) : x.rpow 1 = x := by
  apply Quantity.ext
  change x.value ^ (1 : ℝ) = x.value
  exact Real.rpow_one x.value
theorem rpow_add (x : Quantity Dimensionless) (p q : ℝ) (hx : 0 < x.value) :
    x.rpow (p + q) = (x.rpow p * x.rpow q).cast dimensionless_add := by
  apply Quantity.ext
  change x.value ^ (p + q) = x.value ^ p * x.value ^ q
  exact Real.rpow_add hx p q
theorem rpow_mul (x : Quantity Dimensionless) (p q : ℝ) (hx : 0 ≤ x.value) :
    x.rpow (p * q) = (x.rpow p).rpow q := by
  apply Quantity.ext
  change x.value ^ (p * q) = (x.value ^ p) ^ q
  exact Real.rpow_mul hx p q
theorem rpow_pos (x : Quantity Dimensionless) (r : ℝ) (hx : 0 < x.value) :
    0 < (x.rpow r).value := Real.rpow_pos_of_pos hx _
theorem exp_zero :
    exp (0 : Quantity Dimensionless) = one := by
  apply Quantity.ext
  change Real.exp 0 = 1
  exact Real.exp_zero
theorem exp_add (x y : Quantity Dimensionless) :
    exp (x + y) = (exp x * exp y).cast dimensionless_add := by
  apply Quantity.ext
  change Real.exp (x.value + y.value) = Real.exp x.value * Real.exp y.value
  exact Real.exp_add _ _
theorem exp_neg (x : Quantity Dimensionless) :
    exp (-x) = (exp x).inv.cast dimensionless_neg := by
  apply Quantity.ext
  change Real.exp (-x.value) = (Real.exp x.value)⁻¹
  exact Real.exp_neg _
theorem exp_strictMono :
    StrictMono (fun x : Quantity Dimensionless => exp x) := by
  intro x y hxy
  exact Real.exp_strictMono hxy
theorem exp_injective :
    Function.Injective (fun x : Quantity Dimensionless => exp x) := by
  intro x y h
  apply Quantity.value_injective
  exact Real.exp_injective (congrArg Quantity.value h)
theorem log_one :
    log (one : Quantity Dimensionless) = 0 := by
  apply Quantity.ext
  change Real.log 1 = 0
  exact Real.log_one
theorem log_exp (x : Quantity Dimensionless) :
    log (exp x) = x := by
  apply Quantity.ext
  change Real.log (Real.exp x.value) = x.value
  exact Real.log_exp x.value
theorem exp_log (x : Quantity Dimensionless)
    (hx : 0 < x.value) : exp (log x) = x := by
  apply Quantity.ext
  change Real.exp (Real.log x.value) = x.value
  exact Real.exp_log hx
theorem log_mul (p q : Quantity Dimensionless)
    (hp : 0 < p.value) (hq : 0 < q.value) :
    log (Quantity.cast dimensionless_add (p * q)) =
      (log p + log q).cast rfl := by
  apply Quantity.ext
  change Real.log (p.value * q.value) = Real.log p.value + Real.log q.value
  exact Real.log_mul hp.ne' hq.ne'
theorem log_div (p q : Quantity Dimensionless)
    (hp : 0 < p.value) (hq : 0 < q.value) :
    log (Quantity.cast dimensionless_sub (p / q)) =
      (log p - log q).cast rfl := by
  apply Quantity.ext
  change Real.log (p.value / q.value) = Real.log p.value - Real.log q.value
  exact Real.log_div hp.ne' hq.ne'
theorem log_qpow (x : Quantity Dimensionless)
    (q : ℚ) (hx : 0 < x.value) :
    log (Quantity.cast (qpow_dimensionless_cast q) (x.qpow q)) =
      ((q : ℝ) • log x).cast rfl := by
  apply Quantity.ext
  change Real.log (x.value ^ (q : ℝ)) = (q : ℝ) * Real.log x.value
  rw [Real.log_rpow hx]
theorem log_rpow (x : Quantity Dimensionless)
    (r : ℝ) (hx : 0 < x.value) :
    log (x.rpow r) = (r • log x).cast rfl := by
  apply Quantity.ext
  change Real.log (x.value ^ r) = r * Real.log x.value
  exact Real.log_rpow hx r
theorem log_strictMonoOn :
    StrictMonoOn (fun x : Quantity Dimensionless => log x) {x | 0 < x.value} := by
  intro x hx y hy hxy
  exact Real.strictMonoOn_log hx hy hxy
end Quantity
/-- Concentration times volume has the dimension of amount. -/
theorem concentration_add_volume : Concentration + Volume = base .amount := by dim_eq
/-- Reaction rate times duration has the dimension of concentration. -/
theorem reactionRate_add_time : ReactionRate + base .time = Concentration := by dim_eq
/-- Potential times charge has the dimension of energy. -/
theorem electricPotential_add_charge : ElectricPotential + (base .current + base .time) =
    MolarEnergy + base .amount := by dim_eq
/-- Pressure times volume has the dimension of energy. -/
theorem pressure_add_volume : Pressure + Volume = Energy := by dim_eq
/-- Amount times molar volume has the dimension of volume. -/
theorem amount_add_molarVolume : base .amount + MolarVolume = Volume := by dim_eq
/-- Amount times molar entropy times temperature has the dimension of energy. -/
theorem amount_add_molarEntropy_add_temperature :
    base .amount + MolarEntropy + base .temperature = Energy := by dim_eq
/-- The reciprocal of frequency has the dimension of time. -/
theorem dimensionless_sub_frequency : Dimensionless - Frequency = base .time := by dim_eq
/-- Entropy times temperature has the dimension of energy. -/
theorem entropy_add_temperature : Entropy + base .temperature = Energy := by dim_eq
/-- Molar entropy times temperature has the dimension of molar energy. -/
theorem molarEntropy_add_temperature : MolarEntropy + base .temperature = MolarEnergy := by dim_eq
/-- The ratio of molar energies is dimensionless. -/
theorem molarEnergy_sub_molarEnergy : MolarEnergy - MolarEnergy = Dimensionless := by dim_eq
/-- Molar energy per molar charge has the dimension of electric potential. -/
theorem molarEnergy_sub_molarCharge : MolarEnergy - MolarCharge = ElectricPotential := by dim_eq
/-- Energy per amount has the dimension of molar energy. -/
theorem reciprocalAmount_add_energy : ReciprocalAmount + Energy = MolarEnergy := by dim_eq
/-- Entropy per amount has the dimension of molar entropy. -/
theorem reciprocalAmount_add_entropy : ReciprocalAmount + Entropy = MolarEntropy := by dim_eq
/-- Charge per amount has the dimension of molar charge. -/
theorem reciprocalAmount_add_charge : ReciprocalAmount + Charge = MolarCharge := by dim_eq
/-- Force per area has the dimension of pressure. -/
theorem force_sub_area : Force - Area = Pressure := by dim_eq
/-- Energy per time has the dimension of power. -/
theorem energy_sub_time : Energy - base .time = Power := by dim_eq
/-- Molar mass times concentration has the dimension of density. -/
theorem molarMass_add_concentration : MolarMass + Concentration = Density := by dim_eq
/-- Exact SI Avogadro constant in reciprocal moles. -/
def avogadroConstant : Quantity ReciprocalAmount :=
  ⟨(602214076 : ℝ) * (10 : ℝ) ^ (15 : ℕ)⟩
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
/-- The SI Avogadro constant is positive. -/
theorem avogadroConstant_pos : 0 < avogadroConstant.value := by
  unfold avogadroConstant
  exact mul_pos (by norm_num) (pow_pos (by norm_num) _)
/-- The SI Boltzmann constant is positive. -/
theorem boltzmannConstant_pos : 0 < boltzmannConstant.value := by
  unfold boltzmannConstant
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)
/-- The elementary charge is positive. -/
theorem elementaryCharge_pos : 0 < elementaryCharge.value := by
  unfold elementaryCharge
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)
/-- The Planck constant is positive. -/
theorem planckConstant_pos : 0 < planckConstant.value := by
  unfold planckConstant
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)
/-- The molar gas constant is the Avogadro constant times the Boltzmann constant. -/
theorem gasConstant_value_eq :
    gasConstant.value = avogadroConstant.value * boltzmannConstant.value := rfl
/-- The Faraday constant is the Avogadro constant times the elementary charge. -/
theorem faradayConstant_value_eq :
    faradayConstant.value = avogadroConstant.value * elementaryCharge.value := rfl
/-- The molar gas constant is positive. -/
theorem gasConstant_pos : 0 < gasConstant.value :=
  mul_pos avogadroConstant_pos boltzmannConstant_pos
/-- The Faraday constant is positive. -/
theorem faradayConstant_pos : 0 < faradayConstant.value :=
  mul_pos avogadroConstant_pos elementaryCharge_pos
/-! ## SI constants and thermal states -/
open Chemlib.Foundations.Premises
/-- Symbolic molar gas constant populated from the exact 2019 SI `gasConstant`. -/
def gasConstantOfUnits : GasConstant :=
  ⟨gasConstant.value, gasConstant_pos⟩
/-- Symbolic Boltzmann constant populated from the exact 2019 SI `boltzmannConstant`. -/
def boltzmannConstantOfUnits : BoltzmannConstant :=
  ⟨boltzmannConstant.value, boltzmannConstant_pos⟩
/-- Symbolic Faraday constant populated from the exact 2019 SI `faradayConstant`. -/
def faradayConstantOfUnits : FaradayConstant :=
  ⟨faradayConstant.value, faradayConstant_pos⟩
/-- Symbolic Planck constant populated from the exact 2019 SI `planckConstant`. -/
def planckConstantOfUnits : PlanckConstant :=
  ⟨planckConstant.value, planckConstant_pos⟩
/-- Construct a `PositiveTemperature` premise record from a positive kelvin value `T`. -/
def temperatureOf (T : ℝ) (hT : 0 < T) : PositiveTemperature := ⟨T, hT⟩
/-- Construct a `ThermalState` at temperature `T` using the exact 2019 SI molar gas constant. -/
def thermalStateOf (T : ℝ) (hT : 0 < T) : ThermalState :=
  { T := T, T_pos := hT, R := gasConstant.value, R_pos := gasConstant_pos }
/-- Construct a `ThermalState` from a positive dimensioned temperature quantity `T`. -/
def thermalStateOfQuantity (T : Quantity (base .temperature)) (hT : 0 < T.value) :
    ThermalState :=
  thermalStateOf T.value hT
/-- The symbolic gas constant uses its SI value. -/
theorem gasConstantOfUnits_R : gasConstantOfUnits.R = gasConstant.value := rfl
/-- The symbolic Boltzmann constant uses its SI value. -/
theorem boltzmannConstantOfUnits_kB : boltzmannConstantOfUnits.kB = boltzmannConstant.value := rfl
/-- The symbolic Faraday constant uses its SI value. -/
theorem faradayConstantOfUnits_F : faradayConstantOfUnits.F = faradayConstant.value := rfl
/-- The symbolic Planck constant uses its SI value. -/
theorem planckConstantOfUnits_h : planckConstantOfUnits.h = planckConstant.value := rfl
/-- Constructing a thermal state preserves the input temperature. -/
theorem thermalStateOf_T (T : ℝ) (hT : 0 < T) : (thermalStateOf T hT).T = T := rfl
/-- The thermal state uses the SI gas constant. -/
theorem thermalStateOf_R (T : ℝ) (hT : 0 < T) :
    (thermalStateOf T hT).R = gasConstant.value := rfl
/-- A thermal state reads the kelvin value from its temperature quantity. -/
theorem thermalStateOfQuantity_value (T : Quantity (base .temperature)) (hT : 0 < T.value) :
    (thermalStateOfQuantity T hT).T = T.value := rfl
/-- Transported from `gasConstant_value_eq`. -/
theorem gasConstantOfUnits_eq_avogadro_mul_boltzmann :
    gasConstantOfUnits.R = avogadroConstant.value * boltzmannConstantOfUnits.kB :=
  gasConstant_value_eq
/-- Transported from `faradayConstant_value_eq`. -/
theorem faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge :
    faradayConstantOfUnits.F = avogadroConstant.value * elementaryCharge.value :=
  faradayConstant_value_eq
/-- Molar and molecular thermal energy scales agree: `R * T = N_A * (k_B * T)`. -/
theorem molarEnergy_eq_avogadro_mul_molecularEnergy (T : ℝ) (hT : 0 < T) :
    (thermalStateOf T hT).R * T = avogadroConstant.value * (boltzmannConstantOfUnits.kB * T) := by
  rw [thermalStateOf_R, boltzmannConstantOfUnits_kB, gasConstant_value_eq, mul_assoc]
/-- The dimension of `R` differs from that of `k_B` by one reciprocal mole. -/
theorem gasConstant_dimension_sub_boltzmann :
    MolarEntropy - Entropy = ReciprocalAmount := by
  funext i
  unfold MolarEntropy Entropy ReciprocalAmount
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring
end
end Chemlib.Foundations.Units
