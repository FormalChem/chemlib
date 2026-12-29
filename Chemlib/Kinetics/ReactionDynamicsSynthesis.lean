module

public import Chemlib.Dynamics.PositiveInvariance
public import Chemlib.Kinetics.DirectedKernelBridge

public import Chemlib.Kinetics.DeficiencyZeroKernel
public import Chemlib.Kinetics.DeficiencyZeroExistence
public import Chemlib.Kinetics.LindemannFalloff
public import Chemlib.Kinetics.ActivationVolume
public import Chemlib.Kinetics.Autocatalysis.Units
public import Chemlib.Kinetics.ChemicalMasterLargeDeviations
public import Chemlib.Kinetics.DiffusionControlled
public import Chemlib.Kinetics.LindemannTransientBounds
public import Chemlib.Kinetics.OpenStoichiometryBridge
public import Chemlib.Kinetics.RRKMRate
public import Chemlib.Kinetics.DeficiencyZeroTheorem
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

/-! # Reaction fluxes, invariant constraints and diffusion scales
## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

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
    (n : N) {x : S → ℝ} (h : IsComplexBalanced n x) (r : ReactionLabel n)
    (dt : Quantity (base .time)) (ht : 0 < dt.value) :
    0 < (channelStep n x r dt).value ∧ netFlux n x = 0 :=
  ⟨channelStep_pos n h.1 r dt ht, steady_of_complexBalanced n h⟩

/-- A conserved weight annihilates a kinetic flux plus any additional internal extent. -/
theorem augmentedBalance {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
    (n : N) (x w : S → ℝ) (v : ReactionLabel n → ℝ)
    (hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (Matrix.of (Stoich.intStoich (toNetwork n))))) :
    dotProduct w (netFlux n x +
      Stoichiometry.castReal (Matrix.of (Stoich.intStoich (toNetwork n))) *ᵥ v) = 0 := by
  rw [dotProduct_add, Stoichiometry.conserved_extent hw v, add_zero]
  apply conserved_weight
  rw [OpenStoichiometryBridge.netStoichMatrix_eq_intStoich]
  exact hw

/-- Activated enzyme channels give a positive ratio to production in a batch reactor. -/
theorem lossToProduction {M ι μ : Type*} [ActivatedRateLaw M] [Fintype ι] [Nonempty ι]
    (m : (μ → ℝ) → ι → M) (s : μ → ℝ) {e : ι → ℝ} (he : ∀ i, 0 < e i)
    {rt : ℝ} (ht : 0 < rt) (c : Quantity Concentration) (hc : 0 < c.value)
    (u : UnitScale) (b : Autocatalysis.AutocatalysisModel) (τ t : Quantity (base .time)) :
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

/-- A locally increasing active constraint excludes subcapacity logistic growth. -/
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

/-- Weak reversibility gives a strictly positive right kernel vector for the directed matrix. -/
theorem directedKernel (n : N) (hw : (toNetwork n).IsWeaklyReversible) :
    ∃ w, IsPos w ∧ ((toNetwork n).directedGraph (rateConst n)).directedLaplacian *ᵥ w = 0 := by
  refine ⟨_, ?_, (toNetwork n).linkageWeights_kernel (rateConst n)⟩
  rw [(toNetwork n).linkageWeights_eq]
  exact (toNetwork n).treeWeight_pos (rateConst_pos n) hw

/-- A positive stationary state at deficiency zero supplies directed kernel weights. -/
theorem directedKernelOfSteady (n : N) (hd : (toNetwork n).deficiency = 0)
    {x : S → ℝ} (hp : IsPos x) (hz : netFlux n x = 0) :
    ∃ w, IsPos w ∧ ((toNetwork n).directedGraph (rateConst n)).directedLaplacian *ᵥ w = 0 :=
  directedKernel n (weaklyReversible_of_steady n hd hp hz)

/-- The complex monomials are a directed kernel vector exactly at complex balance. -/
theorem balancedDirected (n : N) {x : S → ℝ} (hp : IsPos x) :
    IsComplexBalanced n x ↔
      ((toNetwork n).directedGraph (rateConst n)).directedLaplacian *ᵥ
        (fun c => monomial ((toNetwork n).complexVec c) x) = 0 := by
  rw [balanced_iff, ReactionNetwork.IsComplexBalanced, and_iff_right hp,
    ReactionNetwork.directedGraph_mulVec]

/-- At deficiency zero the directed monomial condition detects species stationarity. -/
theorem steadyDirected (n : N) (hd : (toNetwork n).deficiency = 0) {x : S → ℝ} (hp : IsPos x) :
    netFlux n x = 0 ↔
      ((toNetwork n).directedGraph (rateConst n)).directedLaplacian *ᵥ
        (fun c => monomial ((toNetwork n).complexVec c) x) = 0 := by
  rw [← balancedDirected n hp]
  exact ⟨complexBalanced_of_steady n hp hd, steady_of_complexBalanced n⟩

/-- At a depleted species, freezing the current rate gives a nonnegative increment. -/
theorem depletedStep (n : N) {z : S → ℝ} (hz : ∀ j, 0 ≤ z j) {i : S} (hi : z i = 0)
    (dt : Quantity (base .time)) (ht : 0 ≤ dt.value) :
    0 ≤ (concentrationStep n z i dt).value :=
  mul_nonneg (PositiveInvariance.inward (toNetwork n)
    (k := rateConst n) (fun r => (rateConst_pos n r).le) hz hi) ht

variable (n : N) {x₀ : S → ℝ} {x : ℝ → S → ℝ}
    (hx : IsGlobalForwardSolution (netFlux n) x₀ x)

include hx in
/-- Every forward trajectory from the closed orthant retains nonnegative channel rates. -/
theorem forwardChannelNonneg (h₀ : ∀ i, 0 ≤ x₀ i) {t : ℝ} (ht : 0 ≤ t)
    (r : ReactionLabel n) : 0 ≤ massActionFlux n (x t) r := by
  apply massActionFlux_nonneg n _ r
  exact PositiveInvariance.nonneg (fun j => (rateConst_pos n j).le)
    ((solution_iff n x₀ x).mp hx) (by rw [hx.1.1]; exact h₀) ht

include hx in
/-- A positive initial state stays strictly positive at every finite forward time. -/
theorem forwardPositive (h₀ : IsPos x₀) {t : ℝ} (ht : 0 ≤ t) : IsPos (x t) := by
  have hc : ContinuousOn x (Set.Icc 0 t) :=
    fun s hs => (hx.1.2 s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hp : IsPos (x 0) := hx.1.1.symm ▸ h₀
  have bound : ∀ s ∈ Set.Icc 0 t, ∀ i, |x s i| ≤ B := by
    intro s hs i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x s) i).trans (hb s hs)
  obtain ⟨_, _, h⟩ := PositiveInvariance.exists_exponential_lower_bound
    (fun j => (rateConst_pos n j).le) ((solution_iff n x₀ x).mp hx)
    (fun i => (hp i).le) bound
  intro i
  exact (h i (hp i) t ⟨ht, le_rfl⟩).1.trans_le (h i (hp i) t ⟨ht, le_rfl⟩).2

include hx in
/-- No channel loses its positive instantaneous extent along a positive trajectory. -/
theorem forwardChannelStep (h₀ : IsPos x₀) {t : ℝ} (ht : 0 ≤ t)
    (r : ReactionLabel n) (dt : Quantity (base .time)) (hd : 0 < dt.value) :
    0 < (channelStep n (x t) r dt).value :=
  channelStep_pos n (forwardPositive n hx h₀ ht) r dt hd

include hx in
/-- At zero deficiency, a positive orbit can be stationary only at complex balance. -/
theorem forwardStationary (h₀ : IsPos x₀) {t : ℝ} (ht : 0 ≤ t)
    (hd : (toNetwork n).deficiency = 0) (hz : netFlux n (x t) = 0) :
    IsComplexBalanced n (x t) :=
  complexBalanced_of_steady n (forwardPositive n hx h₀ ht) hd hz

end

end Chemlib.Kinetics.ReactionDynamicsSynthesis
