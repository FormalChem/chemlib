/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Electrochemistry.LimitingCurrent
import Chemlib.EnvironmentalAndGeochemistry.DarcyFlow
import Chemlib.Thermodynamics.EntropyProduction

/-!
# Scalar and coupled linear transport

## Physical scope

For a scalar drop x, the mathematical power x * J is nonnegative. For conjugate variables
in power units at absolute temperature T > 0, the entropy production is σ = (x * J) / T.
Concentration and head drops may require additional physical conversion factors.
The coupled law pairs a test force with a flux in the dual space. Nonnegative dissipation
does not imply reciprocity. Antisymmetric responses, including Hall terms in a magnetic
field, make no contribution to the diagonal pairing.
-/

noncomputable section

namespace Chemlib.Foundations

/-- A passive scalar channel with fixed conductance. -/
class LinearTransportLaw (M : Type*) where
  /-- Conductance. -/
  L : M → ℝ
  /-- Flux as a function of the driving drop. -/
  J : M → ℝ → ℝ
  /-- The conductance is nonnegative. -/
  nonneg : ∀ m, 0 ≤ L m
  /-- Flux is proportional to the drop. -/
  linear : ∀ m x, J m x = L m * x

namespace LinearTransportLaw

variable {M N : Type*} [LinearTransportLaw M] [LinearTransportLaw N] (m : M)

/-- No driving drop gives no flux. -/
theorem flux_zero : J m 0 = 0 := by rw [linear, mul_zero]

/-- Reversing the drop reverses the flux. -/
theorem flux_neg (x : ℝ) : J m (-x) = -J m x := by rw [linear, linear, mul_neg]

/-- Responses to superposed drops add. -/
theorem flux_add (x y : ℝ) : J m (x + y) = J m x + J m y := by
  simp only [linear, mul_add]

/-- Scaling the drive scales the response. -/
theorem flux_smul (a x : ℝ) : J m (a * x) = a * J m x := by
  rw [linear, linear, mul_left_comm]

/-- Passivity of the scalar pairing. -/
theorem dissipation_nonneg (x : ℝ) : 0 ≤ x * J m x := by
  rw [linear, mul_left_comm, ← sq]
  exact mul_nonneg (nonneg m) (sq_nonneg x)

/-- Increasing the drop cannot decrease flux. -/
theorem flux_mono : Monotone (J m) := by
  intro x y h
  rw [linear, linear]
  exact mul_le_mul_of_nonneg_left h (nonneg m)

/-- Positive conductance gives a strictly increasing flux. -/
theorem strictMono_of_pos (h : 0 < L m) : StrictMono (J m) := by
  intro x y hxy
  rw [linear, linear]
  exact mul_lt_mul_of_pos_left hxy h

/-- A common flux through two conducting channels gives additive resistances. -/
theorem series_resistance (n : N) (hm : 0 < L m) (hn : 0 < L n)
    {x y q : ℝ} (hx : J m x = q) (hy : J n y = q) :
    x + y = ((L m)⁻¹ + (L n)⁻¹) * q := by
  rw [add_mul]
  congr 1
  · rw [← hx, linear, inv_mul_cancel_left₀ hm.ne']
  · rw [← hy, linear, inv_mul_cancel_left₀ hn.ne']

/-- A common drop gives additive conductances. -/
theorem parallel_conductance (n : N) (x : ℝ) :
    J m x + J n x = (L m + L n) * x := by rw [linear, linear, add_mul]

open Chemlib.ChemicalEngineering Chemlib.EnvironmentalAndGeochemistry
open Chemlib.Electrochemistry Premises

/-- Diffusivity and thickness of a uniform slab. -/
structure FickSlab where
  /-- Diffusivity. -/
  D : ℝ
  /-- Transport distance. -/
  thickness : ℝ
  D_pos : 0 < D
  thickness_pos : 0 < thickness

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
  K_pos : 0 < K
  length_pos : 0 < length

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
  viscosity_pos : 0 < μ
  length_pos : 0 < length
  radius_pos : 0 < radius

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
  n_pos : 0 < n
  D_pos : 0 < D
  thickness_pos : 0 < δ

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
  D_pos : 0 < D
  c_nonneg : 0 ≤ c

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

/-- A coupled response pairing a test force with the flux driven by another force. -/
class LinearFluxLaw (M E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Continuous bilinear pairing in test-force, driving-force order. -/
  response : M → E →L[ℝ] E →L[ℝ] ℝ

namespace LinearFluxLaw

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearFluxLaw M E]
    (m : M)

/-- Power evaluated at the driving force. -/
def dissipation (x : E) : ℝ := response m x x

/-- A positive semidefinite response has nonnegative dissipation. -/
theorem dissipation_nonneg_of_posSemidef (h : ∀ y : E, 0 ≤ response m y y) (x : E) :
    0 ≤ dissipation m x := h x

/-- Reciprocity follows from symmetry under interchange of the two forces. -/
theorem reciprocity_of_symm (h : (response m (E := E)).flip = response m) (x y : E) :
    response m x y = response m y x :=
  congrArg (fun f : E →L[ℝ] E →L[ℝ] ℝ => f y x) h

/-- The symmetric part of the continuous response. -/
def symmPart : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (response m + (response m (E := E)).flip)

/-- Antisymmetric terms drop out of the quadratic pairing. -/
theorem dissipation_eq_symm_part (x : E) : dissipation m x = symmPart m x x := by
  simp only [dissipation, symmPart, smul_apply,
    add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

open Chemlib.Thermodynamics.EntropyProduction

/-- Finite Onsager channels equipped with their thermodynamic response matrix. -/
structure OnsagerLinearFlux (n : ℕ) where
  /-- Underlying positive definite system. -/
  system : System n

variable {n : ℕ}

instance instOnsagerLinearFlux : LinearFluxLaw (OnsagerLinearFlux n) (Force n) where
  response a := form a.system

/-- The dual pairing evaluates the actual Onsager flux on a test force. -/
theorem onsager_response (a : OnsagerLinearFlux n) (x y : Force n) :
    response a x y = dotProduct x (flux a.system y) := form_apply a.system x y

/-- Diagonal evaluation recovers entropy production in thermodynamic force units. -/
theorem onsager_dissipation (a : OnsagerLinearFlux n) (x : Force n) :
    dissipation a x = sigma a.system x := onsager_response a x x

/-- Positive definiteness of the Onsager system ensures passive response. -/
theorem onsager_nonneg (a : OnsagerLinearFlux n) (x : Force n) :
    0 ≤ dissipation a x := by
  apply dissipation_nonneg_of_posSemidef
  intro y
  rw [onsager_response]
  exact sigma_nonneg a.system y

/-- The Onsager matrix supplies the extra symmetry required for reciprocity. -/
theorem onsager_reciprocity (a : OnsagerLinearFlux n) (x y : Force n) :
    response a x y = response a y x := by
  apply reciprocity_of_symm
  ext u v
  exact form_symmetric a.system v u

end LinearFluxLaw

end Chemlib.Foundations
