/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.OnsagerResponse
public import Chemlib.Foundations.ReversibleGenerator
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.ChemicalEngineering.FickDiffusion
public import Chemlib.Thermodynamics.EntropyProduction
public import Chemlib.Thermodynamics.DeDonderAffinity
public import Chemlib.Dynamics.DetailedBalance

/-!
# Response and spectrum bridges

## Physical Scope

The declarations below instantiate finite response operators and reversible generators
at existing transport, thermodynamic, stochastic, and kinetic models.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Bridges.ResponseSpectrumBridge

open Chemlib.Foundations
open Chemlib.Foundations.OnsagerResponse
open Chemlib.Foundations.ReversibleGenerator
open Matrix

/-- A nonnegative scalar coefficient gives a positive one-state response. -/
theorem scalar_response_nonneg {a : ℝ} (ha : 0 ≤ a) :
    IsPositiveSemidefinite (scalarResponse a) := by
  intro x
  calc
    dissipation (scalarResponse a) x = a * (x 0) ^ 2 := by
      simp [dissipation, scalarResponse, Matrix.mulVec, dotProduct]
      ring
    _ ≥ 0 := mul_nonneg ha (sq_nonneg _)

/-- Every linear transport law embeds into the response abstraction. -/
theorem linear_transport_response {M : Type*} [LinearTransportLaw M] (m : M) :
    IsPositiveSemidefinite (scalarResponse (LinearTransportLaw.L m)) := by
  exact scalar_response_nonneg (LinearTransportLaw.nonneg m)

/-- A steady Fick profile embeds its conductance into the response abstraction. -/
theorem fick_response {D L a b : ℝ} {c J : ℝ → ℝ}
    (P : Chemlib.ChemicalEngineering.FickDiffusion.SteadySlabProfile D L a b c J) :
    IsPositiveSemidefinite (scalarResponse (D / L)) := by
  apply scalar_response_nonneg
  exact (div_pos P.diffusivity_pos P.thickness_pos).le

/-- Entropy-production matrices are positive responses. -/
theorem entropy_production_response {n : ℕ}
    (S : Chemlib.Thermodynamics.EntropyProduction.System n) :
    IsPositiveSemidefinite S.L := by
  intro x
  simpa [dissipation, Chemlib.Thermodynamics.EntropyProduction.sigma,
    Chemlib.Thermodynamics.EntropyProduction.flux] using
    Chemlib.Thermodynamics.EntropyProduction.sigma_nonneg S x

/-- Local detailed balance gives a scalar response for a reaction channel. -/
theorem de_donder_response {A R T f b : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hf : 0 < f) (hb : 0 < b)
    (hA : A = R * T * Real.log (f / b)) :
    IsPositiveSemidefinite (scalarResponse (A * (f - b) / T)) := by
  apply scalar_response_nonneg
  exact (Chemlib.Thermodynamics.DeDonderAffinity.mass_action_production
    hR hT hf hb hA).2.1

/-- Dynamics detailed balance supplies a reversible-generator inner-product identity. -/
theorem dynamics_detailed_balance_response {α : Type*} [Fintype α]
    (Q : Matrix α α ℝ) (π : α → ℝ)
    (q : Chemlib.Dynamics.DetailedBalance.IsGenerator Q)
    (hb : Chemlib.Dynamics.DetailedBalance.IsDetailedBalanced Q π)
    (hp : ∀ i, 0 < π i) (f g : α → ℝ) :
    weightedInner π f (Q *ᵥ g) = weightedInner π (Q *ᵥ f) g := by
  classical
  let G : Chemlib.Foundations.ReversibleGenerator.Generator α :=
    { Q := Q
      π := π
      pi_pos := hp
      row_sum_zero := q.row_sum
      offdiag_nonneg := fun i j hij => q.offDiag hij
      detailed_balance := hb }
  exact Chemlib.Foundations.ReversibleGenerator.weighted_self_adjoint G f g

end Chemlib.Bridges.ResponseSpectrumBridge
