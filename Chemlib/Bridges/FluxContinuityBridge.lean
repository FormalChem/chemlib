/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.FluxContinuity
public import Chemlib.Foundations.StoichiometricSystemClass
public import Chemlib.ChemicalEngineering.Reactors
public import Chemlib.ChemicalEngineering.FlashCalculation
public import Chemlib.ChemicalEngineering.FickDiffusion

/-!
# Bridges from chemical balances to flux continuity

## Physical Scope

The bridges instantiate control-volume, spatial, and stoichiometric conservation
principles on existing reactor, flash, diffusion, and stoichiometric-system models.
-/

@[expose] public section

namespace Chemlib.Bridges.FluxContinuityBridge

open Set
open scoped BigOperators
open Chemlib.Foundations
open Chemlib.Foundations.FluxContinuity
open Chemlib.Foundations.Stoichiometry
open Chemlib.ChemicalEngineering
open Chemlib.ChemicalEngineering.Reactors
open Chemlib.ChemicalEngineering.FlashCalculation
open Chemlib.ChemicalEngineering.FickDiffusion

noncomputable section

/-- A stoichiometric conservation vector is a left-nullspace vector. -/
theorem stoichiometric_left_nullspace {M S R : Type*} [Fintype S] [Fintype R]
    [StoichiometricSystem M S R] (m : M) {w : S → ℝ}
    (hw : w ∈ conservationSubspace (castReal (StoichiometricSystem.ν m))) :
    FluxContinuity.IsLeftNullspace (castReal (StoichiometricSystem.ν m)) w := by
  intro r
  have h := (mem_conservationSubspace_iff.mp hw) r
  simpa [dotProduct, Matrix.col, mul_comm] using h

/-- A stoichiometric trajectory conserves every left-nullspace moiety. -/
theorem stoichiometric_moiety_conserved {M S R : Type*} [Fintype S] [Fintype R]
    [StoichiometricSystem M S R] (m : M) {w : S → ℝ}
    (hw : w ∈ conservationSubspace (castReal (StoichiometricSystem.ν m)))
    (c : ℝ → S → ℝ) (v : ℝ → R → ℝ)
    (hc : ∀ t s, HasDerivAt (fun τ => c τ s)
      (StoichiometricSystem.change m (v t) s) t) (t : ℝ) :
    ∑ s, w s * c t s = ∑ s, w s * c 0 s := by
  apply FluxContinuity.moiety_conserved (stoichiometric_left_nullspace m hw) c v
    (fun u s => ?_) t
  simpa [StoichiometricSystem.balance] using hc u s

/-- A steady CSTR balance is a control-volume balance with reaction generation. -/
def cstrControlVolumeBalance {Q V Cin Cout : ℝ} {r : ℝ → ℝ}
    (h : IsSteadyCSTRBalance Q V Cin Cout r) : ControlVolumeBalance :=
  { inflow := Q * Cin
    outflow := Q * Cout
    generation := -(V * r Cout)
    accumulation := 0
    balance := by linarith [h.balance] }

theorem cstr_steady_outflow {Q V Cin Cout : ℝ} {r : ℝ → ℝ}
    (h : IsSteadyCSTRBalance Q V Cin Cout r) :
    Q * Cout = Q * Cin - V * r Cout := by
  have hb := ControlVolumeBalance.steady_state_outflow
    (cstrControlVolumeBalance h) rfl
  simpa [cstrControlVolumeBalance, sub_eq_add_neg] using hb

/-- The total flash split is a steady control-volume balance. -/
def flashTotalControlVolumeBalance (F V L : ℝ) (h : F = V + L) :
    ControlVolumeBalance :=
  { inflow := F
    outflow := V + L
    generation := 0
    accumulation := 0
    balance := by linarith }

theorem flash_total_balance (F V L : ℝ) (h : F = V + L) :
    (flashTotalControlVolumeBalance F V L h).outflow =
      (flashTotalControlVolumeBalance F V L h).inflow := by
  exact ControlVolumeBalance.steady_state_no_generation
    (flashTotalControlVolumeBalance F V L h) rfl rfl

/-- Each component flash split is a zero-generation control-volume balance. -/
def flashComponentControlVolumeBalance (F V L zi yi xi : ℝ)
    (h : F * zi = V * yi + L * xi) : ControlVolumeBalance :=
  { inflow := F * zi
    outflow := V * yi + L * xi
    generation := 0
    accumulation := 0
    balance := by linarith }

theorem flash_component_balance (F V L zi yi xi : ℝ)
    (h : F * zi = V * yi + L * xi) :
    (flashComponentControlVolumeBalance F V L zi yi xi h).outflow =
      (flashComponentControlVolumeBalance F V L zi yi xi h).inflow := by
  exact ControlVolumeBalance.steady_state_no_generation
    (flashComponentControlVolumeBalance F V L zi yi xi h) rfl rfl

/-- A steady interior Fick flux is spatially constant. -/
theorem fick_steady_flux_constant {D L a b : ℝ} {c J : ℝ → ℝ}
    (h : SteadySlabProfile D L a b c J) {x y : ℝ}
    (hx : x ∈ Ioo 0 L) (hy : y ∈ Ioo 0 L) : J x = J y := by
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (h.steady z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h.steady z hz).deriv) hx hy

end
end Chemlib.Bridges.FluxContinuityBridge
