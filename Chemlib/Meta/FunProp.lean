/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.FunPropContinuity
public import Chemlib.Meta.FunPropDifferentiability

/-!
# Function properties of chemical laws

This module re-exports the continuity rules from `Chemlib.Meta.FunPropContinuity` and the
differentiability rules from `Chemlib.Meta.FunPropDifferentiability`. The examples below
combine these rules for parameter functions on a common domain.

## ModelAssumptions

- **Premise structure**: Each varying input has the requested regularity.
- **Physical idealizations**: The laws use real scalars and fixed microstate energies.
- **Validity regime**: Varying denominators and logarithm arguments must stay nonzero.
- **Failure modes**: The rules give no extension through a pole or zero activity.
- **Regime-independent results**: Fixed divisors use Lean's total division. A specified
  microstate witnesses nonemptiness, so the finite partition sum is positive for every β.
-/

@[expose] public section

namespace Chemlib.Meta.FunProp

open Chemlib.ChemicalEngineering.HenryLaw Chemlib.Kinetics.ArrheniusLaw
open Chemlib.Electrochemistry Chemlib.Electrochemistry.InterfaceKinetics
open Chemlib.Electrochemistry.LimitingCurrent Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
open Chemlib.StatisticalMechanics.BoltzmannGibbs Chemlib.StatisticalMechanics.EnsembleCore
open Chemlib.Thermodynamics.ChemicalPotential Chemlib.Thermodynamics.VanDerWaals

section Examples

/-- A temperature-dependent rate inside the net current. -/
theorem continuous_at_arrhenius_current (A Ea R T α f η : ℝ) (h : R * T ≠ 0) :
    ContinuousAt (fun t => bvCurrent (arrhenius A Ea R t) α f η) T := by fun_prop

/-- Coverage along a pressure path avoiding the pole. -/
theorem continuous_on_coverage_path (K : ℝ) {s : Set ℝ} {p : ℝ → ℝ}
    (hp : ContinuousOn p s) (h : ∀ x ∈ s, 1 + K * p x ≠ 0) :
    ContinuousOn (fun x => coverage K (p x)) s := by fun_prop

/-- A limiting current with an activated diffusion coefficient. -/
theorem differentiable_at_activated_current (n F A g δ cb t : ℝ) (ht : t ≠ 0) :
    DifferentiableAt ℝ (fun x => limitingCurrent n F (activatedRate A g x) δ cb) t := by fun_prop

end Examples

end Chemlib.Meta.FunProp
