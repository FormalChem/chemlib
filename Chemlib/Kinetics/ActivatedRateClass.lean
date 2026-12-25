/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.Electrochemistry.InterfaceKinetics

/-!
# Activated rates at fixed prefactor and barrier

## ModelAssumptions

- **Thermal scale**: Thermal energy is positive and uses the same units as the barrier.
- **Prefactor**: Each process has a positive prefactor independent of thermal energy.
- **Barrier**: The effective barrier is constant and may have either sign.
- **Electrode conditions**: Overpotential and transfer parameters stay fixed as temperature varies.
- **Scope**: The law describes a single branch and excludes temperature-dependent prefactors.
-/

@[expose] public section

namespace Chemlib.Kinetics.ActivatedRateClass

noncomputable section

open Chemlib.Electrochemistry

open ActivatedRateLaw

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

@[chemlib_simp] theorem molarRate_eq_arrhenius (m : ArrheniusProcess) (r : GasConstant)
    (t : PositiveTemperature) :
    molarRate m r t = ArrheniusLaw.arrhenius m.A m.Ea r.R t.T :=
  ArrheniusLaw.molarRate_eq_of_activatedRateLaw m r t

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
  apply bv_ratio_of_barrier_gap m (ButlerVolmerCathodic.mk m) m.n m.F m.η _hrt rfl
  change (1 - m.α) * m.n * m.F * m.η - -(m.α * m.n * m.F * m.η) = _
  ring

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

namespace Chemlib.Kinetics.ActivatedRateClass

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- First-order exposure at fixed thermal energy. -/
noncomputable def arrheniusExposure (m : ArrheniusProcess) (e : Quantity MolarEnergy)
    (dt : Quantity (base .time)) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) ((⟨ActivatedRateLaw.rate m e.value⟩ : Quantity Frequency) * dt)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem arrheniusExposure_value (m : ArrheniusProcess) (e : Quantity MolarEnergy)
    (dt : Quantity (base .time)) :
    (arrheniusExposure m e dt).value =
      ActivatedRateLaw.rate m e.value * dt.value := by
  unfold arrheniusExposure
  chemlib_units

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_arrheniusExposure (u : UnitScale)
    (m : ArrheniusProcess) (e : Quantity MolarEnergy)
    (dt : Quantity (base .time)) :
    toUnits u (arrheniusExposure m e dt) =
      toUnits u (⟨ActivatedRateLaw.rate m e.value⟩ : Quantity Frequency) * toUnits u dt := by
  unfold arrheniusExposure
  rw [toUnits_cast, toUnits_mul]

end Chemlib.Kinetics.ActivatedRateClass
