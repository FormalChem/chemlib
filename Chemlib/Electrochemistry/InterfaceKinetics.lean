/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.Electrochemistry.Marcus
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units
/-!
# Electrode interface kinetics from activation barriers

## ModelAssumptions

- **Premise structure**: `IsInterfaceKinetics` requires positive branch currents, a common
  exchange current `i0 > 0`, detailed balance with `f > 0` and strict monotonicity in opposite
  directions.
- **Physical idealizations**: Both branches share a prefactor and an equilibrium barrier.
  The linear model assigns fractions `α` and `1 - α` of the electrical work to the two barriers.
  The equal-curvature crossing in `Marcus.marcusBarrier_from_parabolas` gives only the symmetric
  coefficient `α = 1/2` at self-exchange.
- **Validity regime**: For positive `n`, `F`, `R` and `T`, the work `n * F * η` and the barriers
  are molar energies. The thermal energy argument of `Marcus.marcusRate` is `kBT = R * T`.
  The linear partition assumes `0 < α < 1`. Marcus kinetics requires `lam > 0`.
- **Failure modes**: The Marcus inverted region precludes global branch monotonicity.
  The linear approximation loses accuracy as the quadratic barrier correction grows relative
  to `R * T`.
- **Regime-independent results**: The Marcus ratio, quadratic remainder and Gaussian rate
  factorization are exact at every bias for the stated parameters.
-/
@[expose] public section
namespace Chemlib.Electrochemistry.InterfaceKinetics

noncomputable section

/-- Reciprocal of the Nernst slope, in inverse volts. -/
def inverseThermalVoltage (n F R T : ℝ) : ℝ := n * F / (R * T)

/-- Signed current with the forward direction taken as positive. -/
def netCurrent (jFwd jRev : ℝ → ℝ) (η : ℝ) : ℝ := jFwd η - jRev η

/-- Rate at a molar activation barrier `dG` and molar thermal energy `RT`. -/
def activatedRate (prefactor dG RT : ℝ) : ℝ := prefactor * Real.exp (-dG / RT)

/-- Branch laws for a charge-transfer step with monotone response and detailed balance. -/
structure IsInterfaceKinetics (i0 f : ℝ) (jFwd jRev : ℝ → ℝ) : Prop where
  i0_pos : 0 < i0
  f_pos : 0 < f
  jFwd_pos : ∀ η, 0 < jFwd η
  jRev_pos : ∀ η, 0 < jRev η
  jFwd_zero : jFwd 0 = i0
  jRev_zero : jRev 0 = i0
  detailed_balance_ratio : ∀ η, jFwd η / jRev η = Real.exp (f * η)
  jFwd_strictMono : StrictMono jFwd
  jRev_strictAnti : StrictAnti jRev

theorem inverseThermalVoltage_pos {n F R T : ℝ} (hn : 0 < n) (hF : 0 < F)
    (hR : 0 < R) (hT : 0 < T) : 0 < inverseThermalVoltage n F R T :=
  div_pos (mul_pos hn hF) (mul_pos hR hT)

theorem nernstSlope_mul_inverseThermalVoltage {n F R T : ℝ} (hn : 0 < n) (hF : 0 < F)
    (hR : 0 < R) (hT : 0 < T) :
    NernstEquation.nernstSlope R T n F * inverseThermalVoltage n F R T = 1 := by
  unfold NernstEquation.nernstSlope inverseThermalVoltage
  field_simp

section Branches

variable {i0 f : ℝ} {jFwd jRev : ℝ → ℝ}

theorem netCurrent_zero (h : IsInterfaceKinetics i0 f jFwd jRev) :
    netCurrent jFwd jRev 0 = 0 := by
  rw [netCurrent, h.jFwd_zero, h.jRev_zero, sub_self]

theorem netCurrent_strictMono (h : IsInterfaceKinetics i0 f jFwd jRev) :
    StrictMono (netCurrent jFwd jRev) :=
  fun _ _ hxy => sub_lt_sub (h.jFwd_strictMono hxy) (h.jRev_strictAnti hxy)

theorem netCurrent_eq_zero_iff (h : IsInterfaceKinetics i0 f jFwd jRev) (η : ℝ) :
    netCurrent jFwd jRev η = 0 ↔ η = 0 := by
  simpa only [netCurrent_zero h] using
    (netCurrent_strictMono h).injective.eq_iff (a := η) (b := 0)

/-- For `η > 0` this is the anodic relative error normalized by the forward current.
For `η < 0` it is the reverse-to-forward current ratio, which exceeds one. -/
theorem reverse_to_forward_ratio (h : IsInterfaceKinetics i0 f jFwd jRev) (η : ℝ) :
    |netCurrent jFwd jRev η / jFwd η - 1| = Real.exp (-f * η) := by
  rw [netCurrent, sub_div, div_self (h.jFwd_pos η).ne', sub_sub_cancel_left, abs_neg,
    abs_of_pos (div_pos (h.jRev_pos η) (h.jFwd_pos η)), neg_mul, Real.exp_neg,
    ← h.detailed_balance_ratio, inv_div]

theorem bv_isInterfaceKinetics {α : ℝ} (hi : 0 < i0) (hα : 0 < α) (hα1 : α < 1)
    (hf : 0 < f) : IsInterfaceKinetics i0 f (bvForward i0 α f) (bvReverse i0 α f) where
  i0_pos := hi
  f_pos := hf
  jFwd_pos := bvForward_pos hi α f
  jRev_pos := bvReverse_pos hi α f
  jFwd_zero := by simp [bvForward]
  jRev_zero := by simp [bvReverse]
  detailed_balance_ratio η := by rw [bv_ratio, div_self hi.ne', one_mul]
  jFwd_strictMono := fun _ _ hxy => mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (mul_pos hα hf))) hi
  jRev_strictAnti := fun _ _ hxy => mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hα1)) hf))) hi

/-- Unit exchange current and inverse thermal voltage with symmetric barrier partition. -/
theorem isInterfaceKinetics_witness :
    ∃ i0 f jFwd jRev, IsInterfaceKinetics i0 f jFwd jRev :=
  ⟨1, 1, bvForward 1 (1 / 2) 1, bvReverse 1 (1 / 2) 1,
    bv_isInterfaceKinetics one_pos (by norm_num) (by norm_num) one_pos⟩

end Branches

section LinearBarriers

variable {α : ℝ} (A dG n F R T η : ℝ)

/-- The assumed linear reduction in the forward barrier gives the anodic exponential. -/
theorem activatedRate_forward_eq_bvForward (_hα : 0 < α ∧ α < 1) :
    activatedRate A (dG - α * (n * F * η)) (R * T) =
      bvForward (activatedRate A dG (R * T)) α (inverseThermalVoltage n F R T) η := by
  unfold activatedRate bvForward inverseThermalVoltage
  rw [mul_assoc A, ← Real.exp_add]
  congr 2
  ring

/-- The complementary share of the work raises the reverse barrier. -/
theorem activatedRate_reverse_eq_bvReverse (_hα : 0 < α ∧ α < 1) :
    activatedRate A (dG + (1 - α) * (n * F * η)) (R * T) =
      bvReverse (activatedRate A dG (R * T)) α (inverseThermalVoltage n F R T) η := by
  unfold activatedRate bvReverse inverseThermalVoltage
  rw [mul_assoc A, ← Real.exp_add]
  congr 2
  ring

/-- The common zero-bias activated rate sets the exchange current. -/
theorem activatedRate_net_eq_bvCurrent (hα : 0 < α ∧ α < 1) :
    activatedRate A (dG - α * (n * F * η)) (R * T) -
      activatedRate A (dG + (1 - α) * (n * F * η)) (R * T) =
      bvCurrent (activatedRate A dG (R * T)) α (inverseThermalVoltage n F R T) η := by
  rw [activatedRate_forward_eq_bvForward A dG n F R T η hα,
    activatedRate_reverse_eq_bvReverse A dG n F R T η hα, bvCurrent]

end LinearBarriers

section MarcusBarriers

variable {lam : ℝ} (hlam : 0 < lam) (n F : ℝ)

include hlam

/-- Opposite biases cancel the even terms of the two crossing barriers. -/
theorem marcus_electrochemical_barrier_diff (η : ℝ) :
    Marcus.marcusBarrier lam (-(n * F * η)) - Marcus.marcusBarrier lam (n * F * η) =
      -(n * F * η) := by
  unfold Marcus.marcusBarrier
  field_simp
  ring

/-- The common prefactor cancels and the barrier difference gives detailed balance. -/
theorem marcus_electrochemical_ratio {A : ℝ} (hA : 0 < A) (R T η : ℝ) :
    Marcus.marcusRate A lam (R * T) (-(n * F * η)) /
      Marcus.marcusRate A lam (R * T) (n * F * η) =
        Real.exp (inverseThermalVoltage n F R T * η) := by
  unfold Marcus.marcusRate inverseThermalVoltage
  rw [mul_div_mul_left _ _ hA.ne', ← Real.exp_sub, ← sub_div, neg_sub_neg,
    ← neg_sub, marcus_electrochemical_barrier_diff hlam n F η, neg_neg, div_mul_eq_mul_div]

/-- The tangent at self-exchange leaves exactly the quadratic crossing term. -/
theorem marcus_barrier_linearization_remainder (η : ℝ) :
    Marcus.marcusBarrier lam (-(n * F * η)) =
      lam / 4 - (1 / 2) * (n * F * η) + (n * F * η) ^ 2 / (4 * lam) := by
  unfold Marcus.marcusBarrier
  field_simp
  ring

/-- The symmetric forward branch carries an exact Gaussian attenuation at finite bias. -/
theorem marcus_rate_eq_symmetric_bv_mul_gaussian (A R T η : ℝ) :
    Marcus.marcusRate A lam (R * T) (-(n * F * η)) =
      bvForward (Marcus.marcusRate A lam (R * T) 0) (1 / 2)
        (inverseThermalVoltage n F R T) η *
          Real.exp (-((n * F * η) ^ 2) / (4 * lam * (R * T))) := by
  have h0 : Marcus.marcusBarrier lam 0 = lam / 4 := by
    simpa using marcus_barrier_linearization_remainder hlam n F 0
  have hα : 0 < Marcus.transferCoeff lam 0 ∧ Marcus.transferCoeff lam 0 < 1 := by
    rw [Marcus.transferCoeff_selfExchange hlam]
    norm_num
  have hex : Marcus.marcusRate A lam (R * T) 0 = activatedRate A (lam / 4) (R * T) := by
    rw [Marcus.marcusRate, h0, activatedRate]
  rw [hex, Marcus.marcusRate, marcus_barrier_linearization_remainder hlam,
    ← Marcus.transferCoeff_selfExchange hlam,
    ← activatedRate_forward_eq_bvForward A (lam / 4) n F R T η hα]
  unfold activatedRate
  rw [mul_assoc A, ← Real.exp_add]
  congr 2
  ring

end MarcusBarriers

/-- At zero overpotential the current is the difference of the two branch values. -/
@[simp, chemlib_simp]
theorem netCurrent_zero_apply (jFwd jRev : ℝ → ℝ) :
    netCurrent jFwd jRev 0 = jFwd 0 - jRev 0 := rfl

/-- Equal forward and reverse branches give zero net current. -/
@[simp, chemlib_simp]
theorem netCurrent_self (j : ℝ → ℝ) (η : ℝ) : netCurrent j j η = 0 := by
  simp [netCurrent]

/-- A zero barrier leaves the prefactor unchanged. -/
@[simp, chemlib_simp]
theorem activatedRate_zero_barrier (A RT : ℝ) : activatedRate A 0 RT = A := by
  simp [activatedRate]

/-- A zero prefactor gives zero activated rate. -/
@[simp, chemlib_simp]
theorem activatedRate_zero_prefactor (dG RT : ℝ) : activatedRate 0 dG RT = 0 := by
  simp [activatedRate]

/-- Zero charge number gives zero inverse thermal voltage. -/
@[simp, chemlib_simp]
theorem inverseThermalVoltage_zero_n (F R T : ℝ) : inverseThermalVoltage 0 F R T = 0 := by
  simp [inverseThermalVoltage]

/-- Activated rate increases with the prefactor. -/
@[gcongr]
theorem activatedRate_mono_prefactor {A B dG RT : ℝ} (h : A ≤ B) :
    activatedRate A dG RT ≤ activatedRate B dG RT :=
  mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- Increasing the barrier decreases the activated rate. -/
@[gcongr]
theorem activatedRate_anti_barrier {A G₁ G₂ RT : ℝ} (hA : 0 ≤ A) (hRT : 0 ≤ RT)
    (h : G₁ ≤ G₂) : activatedRate A G₂ RT ≤ activatedRate A G₁ RT :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hRT)) hA

/-- Inverse thermal voltage increases with charge number. -/
@[gcongr]
theorem inverseThermalVoltage_mono_n {n m F R T : ℝ} (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hT : 0 ≤ T) (h : n ≤ m) :
    inverseThermalVoltage n F R T ≤ inverseThermalVoltage m F R T :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hF) (mul_nonneg hR hT)

open Chemlib.Foundations.Premises

/-- The Nernst slope cancels the inverse thermal voltage at a common thermal state. -/
theorem nernstSlope_mul_inverseThermalVoltage_at (s : ThermalState) (f : FaradayConstant)
    {n : ℝ} (hn : 0 < n) :
    NernstEquation.nernstSlope s.R s.T n f.F * inverseThermalVoltage n f.F s.R s.T = 1 :=
  nernstSlope_mul_inverseThermalVoltage hn f.F_pos s.R_pos s.T_pos

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Signed electrical work per mole of reaction at an applied overpotential. -/
def biasWork (f : FaradayConstant) (n : ℝ) (η : Quantity ElectricPotential) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((n • (⟨f.F⟩ : Quantity MolarCharge)) * η)

/-- Molar work uses the same charge scale as the electrochemical barrier difference. -/
@[chemlib_simp] theorem biasWork_value (f : FaradayConstant) (n : ℝ)
    (η : Quantity ElectricPotential) : (biasWork f n η).value = n * f.F * η.value := rfl

/-- Even in the inverted regime, detailed balance fixes the direction of the net Marcus
current. Global monotonicity of the two branches is unnecessary. -/
theorem marcus_forward_dominates_iff (θ : ThermalState) (f : FaradayConstant)
    {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {lam : Quantity MolarEnergy} (hl : 0 < lam.value)
    (η : Quantity ElectricPotential) :
    Marcus.marcusRate A lam.value (θ.R * θ.T) (biasWork f n η).value <
      Marcus.marcusRate A lam.value (θ.R * θ.T) (-(biasWork f n η).value) ↔ 0 < η := by
  have hv := inverseThermalVoltage_pos hn f.F_pos θ.R_pos θ.T_pos
  have hr := Marcus.marcusRate_pos hA hl (mul_pos θ.R_pos θ.T_pos) (biasWork f n η).value
  rw [← one_lt_div hr, biasWork_value, marcus_electrochemical_ratio hl n f.F hA,
    Real.one_lt_exp_iff, mul_pos_iff_of_pos_left hv, Quantity.pos_iff]

end
end Chemlib.Electrochemistry.InterfaceKinetics

noncomputable section

namespace Chemlib.Electrochemistry.InterfaceKinetics

open Chemlib.Kinetics

/-- Interface branches with a common exchange current and thermal voltage scale. -/
structure Electrode where
  /-- Exchange current. -/
  exchange : ℝ
  /-- Inverse thermal voltage including charge number. -/
  scale : ℝ
  /-- Forward current. -/
  forward : ℝ → ℝ
  /-- Reverse current. -/
  reverse : ℝ → ℝ
  laws : IsInterfaceKinetics exchange scale forward reverse

/-- Detailed balance gives the affinity without taking a logarithm numerically. -/
instance electrodeBalance : ReversibleInterface Electrode ℝ where
  domain _ := Set.univ
  fwd m := m.forward
  rev m := m.reverse
  affinity m η := m.scale * η
  fwd_pos m η _ := m.laws.jFwd_pos η
  rev_pos m η _ := m.laws.jRev_pos η
  ratio m η _ := m.laws.detailed_balance_ratio η

/-- The electrical power density is nonnegative in this current convention. -/
theorem Electrode.power_nonneg (m : Electrode) (η : ℝ) :
    0 ≤ netCurrent m.forward m.reverse η * η := by
  have h : 0 ≤ netCurrent m.forward m.reverse η * (m.scale * η) :=
    ReversibleInterface.dissipation_nonneg m η (Set.mem_univ _)
  rw [mul_left_comm] at h
  exact nonneg_of_mul_nonneg_right h m.laws.f_pos

/-- Exchange equilibrium has zero net current. -/
@[chemlib_simp] theorem Electrode.net_zero (m : Electrode) :
    netCurrent m.forward m.reverse 0 = 0 := by
  rw [netCurrent, m.laws.jFwd_zero, m.laws.jRev_zero, sub_self]

end Chemlib.Electrochemistry.InterfaceKinetics

end
