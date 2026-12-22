/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Foundations.Premises
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.Electrochemistry.InterfaceKinetics

/-!
# Activated rates at fixed prefactor and barrier

## ModelAssumptions

- **Thermal scale**: Thermal energy is positive and uses the same units as the barrier.
- **Prefactor**: Each process has a positive prefactor independent of thermal energy.
- **Barrier**: The effective barrier is constant and may have either sign.
- **Electrode conditions**: Overpotential and transfer parameters stay fixed as temperature varies.
- **Scope**: The law describes a single branch and excludes temperature-dependent prefactors.
-/

namespace Chemlib.Kinetics.ActivatedRateClass

noncomputable section

open Chemlib.Electrochemistry

/-- A process with a fixed attempt rate and a Boltzmann factor at positive thermal energy. -/
class ActivatedRateLaw (α : Type*) where
  /-- Rate scale in the absence of a barrier. -/
  prefactor : α → ℝ
  /-- Signed activation energy. -/
  barrier : α → ℝ
  /-- The attempt rate is positive. -/
  prefactor_pos : ∀ m, 0 < prefactor m
  /-- Rate as a function of thermal energy. -/
  rate : α → ℝ → ℝ
  /-- The barrier sets the exponential correction to the attempt rate. -/
  rate_eq : ∀ (m : α) {rt : ℝ}, 0 < rt → rate m rt = prefactor m * Real.exp (-barrier m / rt)

open ActivatedRateLaw

section

variable {α : Type*} [ActivatedRateLaw α] (m : α) {rt : ℝ}

/-- Activation gives a positive rate at positive thermal energy. -/
theorem rate_pos (hrt : 0 < rt) : 0 < rate m rt := by
  rw [rate_eq m hrt]
  exact mul_pos (prefactor_pos m) (Real.exp_pos _)

/-- The log rate is affine in reciprocal thermal energy. -/
theorem log_rate_eq (hrt : 0 < rt) :
    Real.log (rate m rt) = Real.log (prefactor m) - barrier m / rt := by
  rw [rate_eq m hrt, Real.log_mul (prefactor_pos m).ne' (Real.exp_pos _).ne',
    Real.log_exp, neg_div, sub_eq_add_neg]

/-- Removing the log prefactor isolates the dimensionless barrier with reversed sign. -/
theorem log_rate_sub_log_prefactor (hrt : 0 < rt) :
    Real.log (rate m rt) - Real.log (prefactor m) = -barrier m / rt := by
  rw [log_rate_eq m hrt, neg_div]
  ring

/-- With no barrier the rate equals the attempt rate. -/
theorem rate_eq_prefactor_of_barrier_zero (hb : barrier m = 0) (hrt : 0 < rt) :
    rate m rt = prefactor m := by
  simp [rate_eq m hrt, hb]

/-- A nonnegative barrier cannot enhance the rate above its prefactor. -/
theorem rate_le_prefactor_of_barrier_nonneg (hb : 0 ≤ barrier m) (hrt : 0 < rt) :
    rate m rt ≤ prefactor m := by
  rw [rate_eq m hrt]
  exact mul_le_of_le_one_right (prefactor_pos m).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hrt.le))

/-- Heating accelerates a process with a positive barrier. -/
theorem rate_strictMonoOn_of_barrier_pos (hb : 0 < barrier m) :
    StrictMonoOn (rate m) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [rate_eq m hx, rate_eq m hy, neg_div, neg_div]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (neg_lt_neg (div_lt_div_of_pos_left hb hx hxy))) (prefactor_pos m)

/-- Heating slows a process with a negative effective barrier. -/
theorem rate_strictAntiOn_of_barrier_neg (hb : barrier m < 0) :
    StrictAntiOn (rate m) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [rate_eq m hx, rate_eq m hy]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_left (neg_pos.mpr hb) hx hxy)) (prefactor_pos m)

/-- The rate ratio at two thermal energies eliminates the common prefactor. -/
theorem rate_ratio_eq_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rate m y / rate m x = Real.exp (barrier m * (1 / x - 1 / y)) := by
  rw [rate_eq m hy, rate_eq m hx, mul_div_mul_left _ _ (prefactor_pos m).ne', ← Real.exp_sub]
  congr 1
  ring

end

/-- An Arrhenius process with fixed activation energy and frequency factor. -/
structure ArrheniusProcess where
  /-- Arrhenius frequency factor. -/
  A : ℝ
  /-- Molar activation energy. -/
  Ea : ℝ
  A_pos : 0 < A

/-- Unit frequency and zero barrier describe a temperature-independent process. -/
theorem arrhenius_process_nonempty : Nonempty ArrheniusProcess := ⟨⟨1, 0, one_pos⟩⟩

instance : ActivatedRateLaw ArrheniusProcess where
  prefactor := ArrheniusProcess.A
  barrier := ArrheniusProcess.Ea
  prefactor_pos := ArrheniusProcess.A_pos
  rate m := ArrheniusLaw.arrhenius m.A m.Ea 1
  rate_eq m _ _ := by simp [ArrheniusLaw.arrhenius, neg_div]

/-- Evaluating at molar thermal energy recovers the gas-constant and temperature form. -/
theorem rate_eq_arrhenius (m : ArrheniusProcess) (R T : ℝ) :
    rate m (R * T) = ArrheniusLaw.arrhenius m.A m.Ea R T := by
  change ArrheniusLaw.arrhenius m.A m.Ea 1 (R * T) = _
  simp [ArrheniusLaw.arrhenius]

/-- An interfacial reaction with a fixed free-energy barrier. -/
structure InterfacialProcess where
  /-- Interfacial rate prefactor. -/
  A : ℝ
  /-- Free-energy barrier. -/
  g : ℝ
  A_pos : 0 < A

/-- Unit prefactor and unit free-energy barrier give an admissible interface reaction. -/
theorem interfacial_process_nonempty : Nonempty InterfacialProcess := ⟨⟨1, 1, one_pos⟩⟩

instance : ActivatedRateLaw InterfacialProcess where
  prefactor := InterfacialProcess.A
  barrier := InterfacialProcess.g
  prefactor_pos := InterfacialProcess.A_pos
  rate m := InterfaceKinetics.activatedRate m.A m.g
  rate_eq _ _ _ := rfl

/-- An anodic Butler–Volmer branch at fixed overpotential and equilibrium rate. -/
structure ButlerVolmerAnodic where
  /-- Equilibrium rate constant. -/
  k0 : ℝ
  /-- Anodic transfer coefficient. -/
  α : ℝ
  /-- Number of electrons transferred. -/
  n : ℝ
  /-- Faraday constant. -/
  F : ℝ
  /-- Electrode overpotential. -/
  η : ℝ
  k0_pos : 0 < k0

/-- A symmetric one-electron transfer at zero overpotential in normalized units. -/
theorem butler_volmer_anodic_nonempty : Nonempty ButlerVolmerAnodic :=
  ⟨⟨1, 1 / 2, 1, 1, 0, one_pos⟩⟩

instance : ActivatedRateLaw ButlerVolmerAnodic where
  prefactor := ButlerVolmerAnodic.k0
  barrier m := -(m.α * m.n * m.F * m.η)
  prefactor_pos := ButlerVolmerAnodic.k0_pos
  rate m rt := bvForward m.k0 m.α (m.n * m.F / rt) m.η
  rate_eq m _ _ := by
    unfold bvForward
    rw [neg_neg]
    congr 2
    ring

open Chemlib.Foundations.Premises

/-- Evaluate a law with a molar barrier at an absolute temperature. -/
def molarRate {α : Type*} [ActivatedRateLaw α] (m : α) (r : GasConstant)
    (t : PositiveTemperature) : ℝ := rate m (r.R * t.T)

theorem molarRate_pos {α : Type*} [ActivatedRateLaw α] (m : α) (r : GasConstant)
    (t : PositiveTemperature) : 0 < molarRate m r t :=
  rate_pos m (mul_pos r.R_pos t.T_pos)

@[chemlib_simp] theorem molarRate_eq_arrhenius (m : ArrheniusProcess) (r : GasConstant)
    (t : PositiveTemperature) :
    molarRate m r t = ArrheniusLaw.arrhenius m.A m.Ea r.R t.T :=
  rate_eq_arrhenius m r.R t.T

/-- The cathodic branch uses the same electrode parameters as the anodic branch. -/
structure ButlerVolmerCathodic where
  /-- Matching anodic branch, with anodic transfer coefficient α. -/
  anodic : ButlerVolmerAnodic

theorem butler_volmer_cathodic_nonempty : Nonempty ButlerVolmerCathodic :=
  butler_volmer_anodic_nonempty.map ButlerVolmerCathodic.mk

instance : ActivatedRateLaw ButlerVolmerCathodic where
  prefactor m := m.anodic.k0
  barrier m := (1 - m.anodic.α) * m.anodic.n * m.anodic.F * m.anodic.η
  prefactor_pos m := m.anodic.k0_pos
  rate m rt := bvReverse m.anodic.k0 m.anodic.α (m.anodic.n * m.anodic.F / rt) m.anodic.η
  rate_eq m _ _ := by
    unfold bvReverse
    congr 2
    ring

@[chemlib_simp] theorem rate_eq_bvReverse (m : ButlerVolmerCathodic) (rt : ℝ) :
    rate m rt =
      bvReverse m.anodic.k0 m.anodic.α (m.anodic.n * m.anodic.F / rt) m.anodic.η := rfl

/-- Detailed balance eliminates both the exchange rate and the transfer coefficient
at positive thermal energy. -/
theorem butlerVolmer_rate_ratio (m : ButlerVolmerAnodic) {rt : ℝ} (_hrt : 0 < rt) :
    rate m rt / rate (ButlerVolmerCathodic.mk m) rt = Real.exp (m.n * m.F / rt * m.η) := by
  change bvForward m.k0 m.α (m.n * m.F / rt) m.η /
    bvReverse m.k0 m.α (m.n * m.F / rt) m.η = _
  rw [bv_ratio, div_self m.k0_pos.ne', one_mul]

/-- Electron transfer with fixed driving free energy and positive reorganization energy. -/
structure MarcusElectronTransfer where
  /-- Attempt rate. -/
  A : ℝ
  /-- Reorganization energy. -/
  lam : ℝ
  /-- Standard reaction free energy in the same units as the reorganization energy. -/
  dG0 : ℝ
  A_pos : 0 < A
  lam_pos : 0 < lam

theorem marcusElectronTransfer_nonempty : Nonempty MarcusElectronTransfer :=
  ⟨⟨1, 1, 0, one_pos, one_pos⟩⟩

instance : ActivatedRateLaw MarcusElectronTransfer where
  prefactor := MarcusElectronTransfer.A
  barrier m := Marcus.marcusBarrier m.lam m.dG0
  prefactor_pos := MarcusElectronTransfer.A_pos
  rate m rt := Marcus.marcusRate m.A m.lam rt m.dG0
  rate_eq _ _ _ := rfl

@[chemlib_simp] theorem rate_eq_marcusRate (m : MarcusElectronTransfer) (rt : ℝ) :
    rate m rt = Marcus.marcusRate m.A m.lam rt m.dG0 := rfl

/-- The activationless Marcus point is the unique driving energy attaining the prefactor. -/
theorem MarcusElectronTransfer.rate_eq_prefactor_iff (m : MarcusElectronTransfer)
    {rt : ℝ} (hrt : 0 < rt) : rate m rt = prefactor m ↔ m.dG0 = -m.lam :=
  Marcus.marcusRate_eq_A_iff m.A_pos m.lam_pos hrt m.dG0

end

end Chemlib.Kinetics.ActivatedRateClass
