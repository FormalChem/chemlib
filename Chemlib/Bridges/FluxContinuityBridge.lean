/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.FluxContinuity
public import Chemlib.Foundations.StoichiometricSystemClass
public import Chemlib.ChemicalEngineering.Reactors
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

/-- A steady interior Fick flux is spatially constant. -/
theorem fick_steady_flux_constant {D L a b : ℝ} {c J : ℝ → ℝ}
    (h : SteadySlabProfile D L a b c J) {x y : ℝ}
    (hx : x ∈ Ioo 0 L) (hy : y ∈ Ioo 0 L) : J x = J y := by
  rcases le_total x y with hxy | hyx
  · have hsub : Icc x y ⊆ Ioo 0 L := by
      intro z hz
      exact ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
    exact FluxContinuity.flux_const_on_Icc J hxy
      (fun z hz => h.steady z (hsub hz)) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
  · symm
    exact FluxContinuity.flux_const_on_Icc J hyx
      (fun z hz => h.steady z ⟨lt_of_lt_of_le hy.1 hz.1,
        lt_of_le_of_lt hz.2 hx.2⟩) ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩

end
end Chemlib.Bridges.FluxContinuityBridge
