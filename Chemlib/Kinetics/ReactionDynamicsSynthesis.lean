module

public import Chemlib.Kinetics.DeficiencyZeroKernel
public import Chemlib.Kinetics.DeficiencyZeroExistence
public import Chemlib.Kinetics.KineticsNetworkInstances
public import Chemlib.Kinetics.ActivationVolume
public import Chemlib.Kinetics.AutocatalysisQuantity
public import Chemlib.Kinetics.ChemicalMasterLargeDeviations
public import Chemlib.Kinetics.DiffusionControlled
public import Chemlib.Kinetics.LindemannTransientBounds
public import Chemlib.Kinetics.OpenStoichiometryBridge
public import Chemlib.Kinetics.RRKMRate
public import Chemlib.Kinetics.ReactionNetworkInstances
public import Chemlib.Dynamics.BendixsonDulac
public import Chemlib.Dynamics.LaSalle
public import Chemlib.Dynamics.LogisticGrowth
public import Chemlib.Dynamics.NagumoTangency
public import Chemlib.Dynamics.ReactionDiffusionPDE
public import Chemlib.Dynamics.TuringInstability
public import Chemlib.Meta.StoichTactics
public import Chemlib.Kinetics.ParallelReactions
public import Chemlib.Kinetics.SensitivityControl
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Dynamics.Brusselator
public import Chemlib.Dynamics.LotkaVolterra
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.ChemTacticsCore

/-! # Reaction fluxes, invariant constraints and diffusion scales -/

@[expose] public section

namespace Chemlib.Kinetics.ReactionDynamicsSynthesis

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge
open Chemlib.Foundations.UnitSystems
open Chemlib.Dynamics Chemlib.Foundations ReactionNetworkSystem
open ActivatedRateClass ActivatedRateLaw ParallelReactions SensitivityControl
open scoped Matrix

/-- The zero of the Poisson cost has zero species increments at complex balance. -/
theorem zeroCostStep {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
    (n : N) {b x : S → ℝ} (hb : IsComplexBalanced n b) (hx : IsPos x)
    (hz : ReactionNetwork.poissonRate b x = 0) (i : S) (dt : Quantity (base .time)) :
    concentrationStep n x i dt = 0 := by
  rw [(ReactionNetwork.poissonRate_zero_iff hb.1 hx).mp hz]
  exact concentrationStep_eq_zero n hb i dt

/-- At positive complex balance each channel advances despite zero net species change. -/
theorem balancedTurnover {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
    (n : N) {x : S → ℝ} (h : IsComplexBalanced n x) (r : Fin (reactionCount n))
    (dt : Quantity (base .time)) (ht : 0 < dt.value) :
    0 < (channelStep n x r dt).value ∧ netFlux n x = 0 :=
  ⟨channelStep_pos n h.1 r dt ht, steady_of_complexBalanced n h⟩

/-- A conserved weight annihilates a kinetic flux plus any additional internal extent. -/
theorem augmentedBalance {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
    (n : N) (x w : S → ℝ) (v : Fin (reactionCount n) → ℝ)
    (hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (Matrix.of (StoichCore.intStoich (toNetwork n))))) :
    dotProduct w (netFlux n x +
      Stoichiometry.castReal (Matrix.of (StoichCore.intStoich (toNetwork n))) *ᵥ v) = 0 := by
  rw [dotProduct_add, Stoichiometry.conserved_extent hw v, add_zero]
  apply conserved_weight
  rw [OpenStoichiometryBridge.netStoichMatrix_eq_intStoich]
  exact hw

/-- Activated enzyme channels give a positive ratio to production in a batch reactor. -/
theorem lossToProduction {M ι μ : Type*} [ActivatedRateLaw M] [Fintype ι] [Nonempty ι]
    (m : (μ → ℝ) → ι → M) (s : μ → ℝ) {e : ι → ℝ} (he : ∀ i, 0 < e i)
    {rt : ℝ} (ht : 0 < rt) (c : Quantity Concentration) (hc : 0 < c.value)
    (u : UnitScale) (b : Autocatalysis.ModelAssumptions) (τ t : Quantity (base .time)) :
    0 < toUnits u (sameDimRatio (totalLoss (rates (fun x j => rate (m x j) rt) e s) c)
      (Autocatalysis.production b τ t)) := by
  rw [toUnits_dimensionless, sameDimRatio_value, totalLoss_value]
  exact div_pos (mul_pos (totalRate_pos (activatedRates_pos m s he ht)) hc)
    (Autocatalysis.production_pos b τ t)

open LindemannFalloff

/-- The RRKM collision approximation inherits the exact transient flux discrepancy. -/
theorem collisionError {k ω : ℝ} (hk : 0 < k) (hw : 0 < ω) (m : ℝ)
    (a b : ℝ → ℝ) (t : ℝ) :
    let K : RateConstants := ⟨ω, ω, k, hw, hw, hk⟩
    |productFlux K (b t) - RRKMRate.collisionRate k ω m * a t| =
      k * |residual K m a b t| := by
  rw [RRKMRate.collisionRate_eq_lindemann hk hw]
  exact productFlux_error _ m a b t

open DiffusionControlled

/-- Zero activation volume fixes the ratio to a pressure-independent capture frequency. -/
theorem relativeCapture (I : ActivationVolume.Isotherm) {G : ℝ → ℝ} {s : Set ℝ}
    {p q radius bulk : ℝ} (hs : Convex ℝ s) (hg : ∀ z ∈ s, HasDerivAt G 0 z)
    (hp : p ∈ s) (hq : q ∈ s) {c g : ℝ → ℝ} (h : SteadyExterior radius bulk c g)
    (hr : 0 < radius) (hb : 0 < bulk) (ha : c radius = 0) (D : ℝ) :
    ActivationVolume.rate I G p / (uptakeRate radius D bulk g * bulk) =
      ActivationVolume.rate I G q / (4 * Real.pi * radius * D * bulk) := by
  rw [ActivationVolume.rate_eq_of_zero_volume I hs hg hq hp, smoluchowski_rate h hr hb ha]

open BendixsonDulac LotkaVolterra FirstIntegrals

/-- Weighting the Lotka–Volterra field by its first integral introduces no divergence term. -/
theorem weightedDivergence (p : LotkaVolterra.Rates) {z : Plane} (hz : z ∈ quadrant)
    (he : DifferentiableAt ℝ (energy p) z) (hf : DifferentiableAt ℝ (field p) z) :
    divergence (rescale (energy p) (field p)) z = energy p z * divergence (field p) z := by
  rw [divergence_rescale he hf, lieDerivative_zero p hz, add_zero]

/-- The stable Brusselator admits a positive quadratic energy with isotropic decay. -/
theorem brusselatorEnergy {A B : ℝ} (ha : 0 < A) (hb : B < 1 + A ^ 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, LaSalle.PositiveDefinite (LaSalle.quadratic P) 0 ∧
      ∃ q > (0 : ℝ), (Brusselator.jacobian A B)ᵀ * P + P * Brusselator.jacobian A B =
        -(q • 1) := by
  obtain ⟨P, hp, h⟩ := Brusselator.quadratic_lyapunov ha hb
  exact ⟨P, LaSalle.quadratic_positiveDefinite hp, h⟩

open NagumoTangency LogisticGrowth

/-- A locally increasing active constraint cannot admit subcapacity logistic growth. -/
theorem growth_not_tangent {ι : Type*} {g : ι → ℝ → ℝ} {r K x : ℝ}
    (hr : 0 < r) (hk : 0 < K) (hx : 0 < x) (hlt : x < K)
    (i : ι) (hi : g i x = 0) (hd : DifferentiableAt ℝ (g i) x)
    (hp : 0 < fderiv ℝ (g i) x 1) :
    rhs r K x ∉ posTangentConeAt (region g) x := by
  intro hv
  have h := active_derivative_nonpos i hi hd hv
  have hpos := mul_pos (rhs_pos_of_between hr hk hx hlt) hp
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one] at hpos
  exact h.not_gt hpos

open TuringInstability ReactionDiffusionPDE

/-- A positive dispersion vertex selects a wavelength with positive diffusion time. -/
theorem vertexRelaxation (m : TuringInstability.Model) (hs : 0 < m.slope)
    (D : Quantity DimensionalChemistry.Diffusivity) (hd : 0 < D.value) :
    0 < (relaxationTime (wavelength ⟨√m.vertex⟩) D).value :=
  relaxation_pos (vertex_wavelength m hs).1 (by chemlib_pos)

section

open Chemlib.Kinetics ReactionNetworkSystem
variable {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]

/-- Weak reversibility supplies a positive null vector for the class rate matrix. -/
theorem positiveTreeKernel (n : N) (h : (toNetwork n).IsWeaklyReversible) :
    ∃ w, IsPos w ∧ (toNetwork n).laplacian (rateConst n) w = 0 :=
  ⟨_, (toNetwork n).treeWeight_pos (rateConst_pos n) h,
    (toNetwork n).laplacian_treeWeight (rateConst n)⟩

/-- Every positive class contains a state with zero production in each coordinate. -/
theorem stationaryCoordinates (n : N) (hd : (toNetwork n).deficiency = 0)
    (hw : (toNetwork n).IsWeaklyReversible) (x : S → ℝ) (hx : IsPos x) :
    ∃ y, (toNetwork n).PosCompatClass x y ∧
      ∀ i, ∑ j, massActionFlux n y j * (toNetwork n).rxnVec j i = 0 := by
  obtain ⟨y, ⟨hy, he, _⟩, _⟩ :=
    (toNetwork n).deficiency_zero_theorem (rateConst_pos n) hd hw x hx
  refine ⟨y, hy, fun i => ?_⟩
  rw [← coordinate_flux]
  have hs : netFlux n y = 0 := he.2
  rw [hs]
  rfl

/-- Unit activities give a rate-weighted stoichiometric production vector. -/
theorem unitProduction (n : N) (i : S) :
    netFlux n (fun _ => 1) i = ∑ j, rateConst n j * (toNetwork n).rxnVec j i := by
  simp only [coordinate_flux, unit_flux]

end

end Chemlib.Kinetics.ReactionDynamicsSynthesis
