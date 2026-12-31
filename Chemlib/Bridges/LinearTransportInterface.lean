/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Electrochemistry.LimitingCurrent
public import Chemlib.EnvironmentalAndGeochemistry.DarcyFlow
public import Chemlib.Thermodynamics.EntropyProduction
public import Chemlib.Foundations.Units

/-!
# Scalar transport channels and the Onsager response

## Physical Scope

Each scalar channel has fixed coefficients. The driving drop follows the sign convention
of the corresponding flux law. The Onsager system adds symmetry and positive definiteness.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Foundations

namespace LinearTransportLaw

open Chemlib.ChemicalEngineering Chemlib.EnvironmentalAndGeochemistry
open Chemlib.Electrochemistry Premises

/-- Diffusivity and thickness of a uniform slab. -/
structure FickSlab where
  /-- Diffusivity. -/
  D : ℝ
  /-- Transport distance. -/
  thickness : ℝ
  /-- Diffusivity is positive. -/
  D_pos : 0 < D
  /-- The transport distance is positive. -/
  thickness_pos : 0 < thickness

/-- The slab conductance is diffusivity divided by thickness. -/
instance instFickSlab : LinearTransportLaw FickSlab where
  L a := a.D / a.thickness
  J a := FickDiffusion.slabFlux a.D a.thickness
  nonneg a := (div_pos a.D_pos a.thickness_pos).le
  linear a x := by rw [FickDiffusion.slabFlux_eval, div_mul_eq_mul_div]

/-- The response to a concentration drop is the steady slab flux. -/
theorem fick_flux (a : FickSlab) (x : ℝ) :
    J a x = FickDiffusion.slabFlux a.D a.thickness x := rfl

/-- A saturated column with fixed hydraulic conductivity. -/
structure DarcyColumn where
  /-- Hydraulic conductivity. -/
  K : ℝ
  /-- Column length. -/
  length : ℝ
  /-- Hydraulic conductivity is positive. -/
  K_pos : 0 < K
  /-- The flow path has positive length. -/
  length_pos : 0 < length

/-- Column conductance converts a hydraulic head drop into discharge. -/
instance instDarcyColumn : LinearTransportLaw DarcyColumn where
  L a := a.K / a.length
  J a x := DarcyFlow.columnDischarge a.K x 0 a.length
  nonneg a := (div_pos a.K_pos a.length_pos).le
  linear a x := by rw [DarcyFlow.columnDischarge, sub_zero, div_mul_eq_mul_div]

/-- Only the difference of the two hydraulic heads affects discharge. -/
theorem darcy_flux (a : DarcyColumn) (h₁ h₂ : ℝ) :
    J a (h₁ - h₂) = DarcyFlow.columnDischarge a.K h₁ h₂ a.length := by
  rw [linear]
  exact div_mul_eq_mul_div a.K a.length (h₁ - h₂)

/-- A cylindrical pipe in the laminar regime. -/
structure ViscousPipe where
  /-- Dynamic viscosity. -/
  μ : ℝ
  /-- Pipe length. -/
  length : ℝ
  /-- Internal radius. -/
  radius : ℝ
  /-- Viscosity is positive. -/
  viscosity_pos : 0 < μ
  /-- The flow path has positive length. -/
  length_pos : 0 < length
  /-- The internal radius is positive. -/
  radius_pos : 0 < radius

/-- Poiseuille conductance converts a pressure drop into a volume flow rate. -/
instance instViscousPipe : LinearTransportLaw ViscousPipe where
  L a := Real.pi * a.radius ^ 4 / (8 * a.μ * a.length)
  J a x := HagenPoiseuille.flowRate x a.μ a.length a.radius
  nonneg a := by
    have := a.viscosity_pos
    have := a.length_pos
    positivity
  linear a x := by rw [HagenPoiseuille.flowRate_eq_hagenPoiseuille, div_mul_eq_mul_div]

/-- Pressure-driven flow agrees with the integral of the velocity profile. -/
theorem pipe_flux (a : ViscousPipe) (dp : ℝ) :
    J a dp = HagenPoiseuille.flowRate dp a.μ a.length a.radius := rfl

/-- A stagnant electrochemical film with a fixed charge conversion factor. -/
structure DiffusionFilm extends FaradayConstant where
  /-- Number of electrons transferred per event. -/
  n : ℝ
  /-- Diffusivity. -/
  D : ℝ
  /-- Film thickness. -/
  δ : ℝ
  /-- The electron count is positive. -/
  n_pos : 0 < n
  /-- Diffusivity is positive. -/
  D_pos : 0 < D
  /-- The transport distance is positive. -/
  thickness_pos : 0 < δ

/-- Charge transfer scales the mass-transfer coefficient to a current response. -/
instance instDiffusionFilm : LinearTransportLaw DiffusionFilm where
  L a := a.n * a.F * LimitingCurrent.massTransfer a.D a.δ
  J a := LimitingCurrent.limitingCurrent a.n a.F a.D a.δ
  nonneg a := (mul_pos (mul_pos a.n_pos a.F_pos) (div_pos a.D_pos a.thickness_pos)).le
  linear _ _ := rfl

/-- Driving by the bulk-to-surface drop recovers the film current. -/
theorem film_current (a : DiffusionFilm) (cs cb : ℝ) :
    J a (cb - cs) = LimitingCurrent.current a.n a.F a.D a.δ cs cb := rfl

/-- Complete surface depletion gives the limiting current. -/
theorem film_limitingCurrent (a : DiffusionFilm) (cb : ℝ) :
    J a cb = LimitingCurrent.limitingCurrent a.n a.F a.D a.δ cb := rfl

/-- A single ionic species driven by the negative potential gradient. -/
structure ElectrolyteMigration extends ThermalState, FaradayConstant where
  /-- Signed charge number. -/
  z : ℝ
  /-- Diffusivity. -/
  D : ℝ
  /-- Concentration. -/
  c : ℝ
  /-- Diffusivity is positive. -/
  D_pos : 0 < D
  /-- Concentration is nonnegative. -/
  c_nonneg : 0 ≤ c

/-- The partial conductivity converts the electric field into ionic current. -/
instance instElectrolyteMigration : LinearTransportLaw ElectrolyteMigration where
  L a := NernstPlanck.partialConductivity a.F a.R a.T a.z a.D a.c
  J a x := NernstPlanck.migrationCurrent a.F a.R a.T a.z a.D a.c (-x)
  nonneg a := mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos a.R_pos a.T_pos).le)
    (mul_nonneg (mul_nonneg (sq_nonneg _) a.D_pos.le) a.c_nonneg)
  linear a x := by rw [NernstPlanck.migrationCurrent_eq, neg_mul_neg]

/-- The channel conductance is the partial ionic conductivity. -/
theorem migration_conductivity (a : ElectrolyteMigration) :
    L a = NernstPlanck.partialConductivity a.F a.R a.T a.z a.D a.c := rfl

/-- A potential gradient p drives the channel with electric field -p. -/
theorem migration_current (a : ElectrolyteMigration) (p : ℝ) :
    J a (-p) = NernstPlanck.migrationCurrent a.F a.R a.T a.z a.D a.c p := by
  change NernstPlanck.migrationCurrent _ _ _ _ _ _ (- -p) = _
  rw [neg_neg]

end LinearTransportLaw

namespace LinearFluxLaw

open Chemlib.Thermodynamics.EntropyProduction

variable {n : ℕ}

/-- The dual pairing evaluates the actual Onsager flux on a test force. -/
theorem onsager_response (a : System n) (x y : Force n) :
    a.fluxLaw.response x y = dotProduct x (flux a y) := form_apply a x y

/-- Diagonal evaluation recovers entropy production in thermodynamic force units. -/
theorem onsager_dissipation (a : System n) (x : Force n) :
    a.fluxLaw.dissipation x = sigma a x := onsager_response a x x

/-- Positive definiteness of the Onsager system ensures passive response. -/
theorem onsager_nonneg (a : System n) (x : Force n) :
    0 ≤ a.fluxLaw.dissipation x := by
  apply dissipation_nonneg_of_posSemidef
  intro y
  rw [onsager_response]
  exact sigma_nonneg a y

/-- The Onsager matrix supplies the extra symmetry required for reciprocity. -/
theorem onsager_reciprocity (a : System n) (x y : Force n) :
    a.fluxLaw.response x y = a.fluxLaw.response y x := by
  apply reciprocity_of_symm
  ext u v
  exact form_symmetric a v u

end LinearFluxLaw

namespace LinearTransportQuantity

open Chemlib.Foundations.Units

/-- A finite family of dimensioned channels with a shared linear response. -/
def multiChannelFlux {ι : Type*} [Fintype ι] {d e : Dimension}
    (conductance : ι → Quantity d) (force : ι → Quantity e) :
    Quantity (d + e) :=
  ⟨∑ i, (conductance i).value * (force i).value⟩

/-- The multi-channel response is additive in each channel. -/
theorem multiChannelFlux_add {ι : Type*} [Fintype ι] {d e : Dimension}
    (conductance : ι → Quantity d) (force₁ force₂ : ι → Quantity e) :
    multiChannelFlux conductance (fun i => force₁ i + force₂ i) =
      multiChannelFlux conductance force₁ + multiChannelFlux conductance force₂ := by
  apply Quantity.ext
  simp only [multiChannelFlux, Quantity.add_value, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Nonnegative channel coefficients and forces yield nonnegative total response. -/
theorem multiChannelFlux_nonneg {ι : Type*} [Fintype ι] {d e : Dimension}
    (conductance : ι → Quantity d) (force : ι → Quantity e)
    (hc : ∀ i, 0 ≤ (conductance i).value) (hf : ∀ i, 0 ≤ (force i).value) :
    0 ≤ (multiChannelFlux conductance force).value := by
  simp only [multiChannelFlux]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hf i)

end LinearTransportQuantity

end Chemlib.Foundations
