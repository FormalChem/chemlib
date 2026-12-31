/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.ChemicalEngineering.DimensionalTransport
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
theorem fick_flux (a : LinearTransportLaw.FickSlab) (x : ℝ) :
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
theorem darcy_flux (a : LinearTransportLaw.DarcyColumn) (h₁ h₂ : ℝ) :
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
theorem pipe_flux (a : LinearTransportLaw.ViscousPipe) (dp : ℝ) :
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
theorem film_current (a : LinearTransportLaw.DiffusionFilm) (cs cb : ℝ) :
    J a (cb - cs) = LimitingCurrent.current a.n a.F a.D a.δ cs cb := rfl

/-- Complete surface depletion gives the limiting current. -/
theorem film_limitingCurrent (a : LinearTransportLaw.DiffusionFilm) (cb : ℝ) :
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
theorem migration_conductivity (a : LinearTransportLaw.ElectrolyteMigration) :
    L a = NernstPlanck.partialConductivity a.F a.R a.T a.z a.D a.c := rfl

/-- A potential gradient p drives the channel with electric field -p. -/
theorem migration_current (a : LinearTransportLaw.ElectrolyteMigration) (p : ℝ) :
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

/-- A heterogeneous family of typed linear channel fluxes. -/
def heterogeneousFlux {ι : Type*}
    (d e : ι → Dimension) (conductance : (i : ι) → Quantity (d i))
    (force : (i : ι) → Quantity (e i)) :
    (i : ι) → Quantity (d i + e i) := fun i => conductance i * force i

/-- Total entropy production is the sum of force--flux pairings. -/
def totalDissipation {ι : Type*} [Fintype ι]
    (d e : ι → Dimension) (conductance : (i : ι) → Quantity (d i))
    (force : (i : ι) → Quantity (e i)) : ℝ :=
  ∑ i, (force i).value * (heterogeneousFlux d e conductance force i).value

theorem totalDissipation_nonneg {ι : Type*} [Fintype ι]
    (d e : ι → Dimension) (conductance : (i : ι) → Quantity (d i))
    (force : (i : ι) → Quantity (e i)) (hc : ∀ i, 0 ≤ (conductance i).value) :
    0 ≤ totalDissipation d e conductance force := by
  unfold totalDissipation heterogeneousFlux
  exact Finset.sum_nonneg fun i _ => by
    have hi : 0 ≤ (conductance i).value * (force i).value ^ 2 :=
      mul_nonneg (hc i) (sq_nonneg _)
    convert hi using 1
    change (force i).value * ((conductance i).value * (force i).value) = _
    ring

/-- Fick slab conductance in its explicit typed channel dimension. -/
def fickConductance (a : LinearTransportLaw.FickSlab) :
    Quantity (Chemlib.ChemicalEngineering.DimensionalTransport.MolarFlux - Concentration) :=
  ⟨LinearTransportLaw.L a⟩

/-- Darcy column conductance in its explicit typed channel dimension. -/
def darcyConductance (a : LinearTransportLaw.DarcyColumn) : Quantity (Volume - Pressure) :=
  ⟨LinearTransportLaw.L a⟩

/-- Poiseuille conductance in its explicit typed channel dimension. -/
def poiseuilleConductance (a : LinearTransportLaw.ViscousPipe) :
    Quantity (Chemlib.ChemicalEngineering.DimensionalTransport.VolumeFlow - Pressure) :=
  ⟨LinearTransportLaw.L a⟩

/-- Film current conductance in its explicit typed channel dimension. -/
def filmConductance (a : LinearTransportLaw.DiffusionFilm) :
    Quantity (base .current - Concentration) :=
  ⟨LinearTransportLaw.L a⟩

/-- Migration conductance in its explicit typed channel dimension. -/
def migrationConductance (a : LinearTransportLaw.ElectrolyteMigration) :
    Quantity (base .current - ElectricPotential) :=
  ⟨LinearTransportLaw.L a⟩

theorem fick_quantity_flux (a : LinearTransportLaw.FickSlab) (dc : Quantity Concentration) :
    (heterogeneousFlux (fun _ : Unit =>
      Chemlib.ChemicalEngineering.DimensionalTransport.MolarFlux - Concentration)
      (fun _ : Unit => Concentration) (fun _ => fickConductance a) (fun _ => dc) ()).value =
      LinearTransportLaw.J a dc.value := by
  rw [LinearTransportLaw.linear]
  rfl

theorem darcy_quantity_flux (a : LinearTransportLaw.DarcyColumn) (dh : Quantity Pressure) :
    (heterogeneousFlux (fun _ : Unit => Volume - Pressure)
      (fun _ : Unit => Pressure) (fun _ => darcyConductance a) (fun _ => dh) ()).value =
      LinearTransportLaw.J a dh.value := by
  rw [LinearTransportLaw.linear]
  rfl

theorem poiseuille_quantity_flux (a : LinearTransportLaw.ViscousPipe) (dp : Quantity Pressure) :
    (heterogeneousFlux (fun _ : Unit =>
      Chemlib.ChemicalEngineering.DimensionalTransport.VolumeFlow - Pressure)
      (fun _ : Unit => Pressure) (fun _ => poiseuilleConductance a) (fun _ => dp) ()).value =
      LinearTransportLaw.J a dp.value := by
  rw [LinearTransportLaw.linear]
  rfl

theorem film_quantity_flux (a : LinearTransportLaw.DiffusionFilm) (dc : Quantity Concentration) :
    (heterogeneousFlux (fun _ : Unit => base .current - Concentration)
      (fun _ : Unit => Concentration) (fun _ => filmConductance a) (fun _ => dc) ()).value =
      LinearTransportLaw.J a dc.value := by
  rw [LinearTransportLaw.linear]
  rfl

theorem migration_quantity_flux (a : LinearTransportLaw.ElectrolyteMigration)
    (dφ : Quantity ElectricPotential) :
    (heterogeneousFlux (fun _ : Unit => base .current - ElectricPotential)
      (fun _ : Unit => ElectricPotential) (fun _ => migrationConductance a)
        (fun _ => dφ) ()).value =
      LinearTransportLaw.J a dφ.value := by
  rw [LinearTransportLaw.linear]
  rfl

end LinearTransportQuantity

end Chemlib.Foundations
