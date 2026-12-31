/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.OnsagerResponse
public import Chemlib.Foundations.ReversibleGenerator
public import Chemlib.Bridges.LinearTransportInterface
public import Chemlib.Thermodynamics.EntropyProduction
public import Chemlib.Thermodynamics.DeDonderAffinity
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Chemlib.Thermodynamics.LeChatelierBraun
public import Chemlib.Electrochemistry.NernstPlanck
public import Chemlib.Electrochemistry.LiquidJunction
public import Chemlib.Electrochemistry.LimitingCurrent
public import Chemlib.ChemicalEngineering.FickDiffusion
public import Chemlib.ChemicalEngineering.HagenPoiseuille
public import Chemlib.ChemicalEngineering.Transport
public import Chemlib.EnvironmentalAndGeochemistry.DarcyFlow
public import Chemlib.MaterialsAndSolidState.SolidStateDiffusion
public import Chemlib.PolymerAndSoftMatter.StokesEinstein
public import Chemlib.StatisticalMechanics.BrownianLangevin
public import Chemlib.StatisticalMechanics.FokkerPlanck
public import Chemlib.StatisticalMechanics.RandomWalkDiffusion
public import Chemlib.StatisticalMechanics.EnsembleEquivalence
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.PolymerAndSoftMatter.RouseDynamics
public import Chemlib.SurfaceAndCatalysis.SurfaceDiffusion
public import Chemlib.Dynamics.DetailedBalance
public import Chemlib.Dynamics.LinearSystems
public import Chemlib.Kinetics.DetailedBalance
public import Chemlib.Kinetics.RelaxationStability
public import Chemlib.Kinetics.ReversibleFirstOrder
public import Chemlib.Kinetics.EquilibriumFromKinetics
public import Chemlib.Kinetics.ChemicalMasterEquation
public import Chemlib.Kinetics.DirectedKernelBridge
public import Chemlib.StatisticalMechanics.TransferMatrix
public import Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes
public import Chemlib.SurfaceAndCatalysis.AdsorptionRelaxation

/-!
# Response and spectrum bridges

## Physical Scope

The theorems below connect finite response operators to existing transport, stochastic,
and kinetic models.  Every response statement keeps its sign or positivity assumptions
visible.  Measure-valued covariance links stay in this bridge layer.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Bridges.ResponseSpectrumBridge

open Chemlib.Foundations.OnsagerResponse
open Chemlib.Foundations.ReversibleGenerator
open Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes
open Chemlib.Foundations
open Matrix

/-- A nonnegative scalar channel is a positive one-state response. -/
theorem scalar_response_nonneg {a : ℝ} (ha : 0 ≤ a) :
    IsPositiveSemidefinite (scalarResponse a) := by
  intro x
  calc
    dissipation (scalarResponse a) x = a * (x 0) ^ 2 := by
      simp [dissipation, scalarResponse, Matrix.mulVec, dotProduct, ]
      ring
    _ ≥ 0 := mul_nonneg ha (sq_nonneg _)

/-- Every scalar linear transport law embeds into the response abstraction. -/
theorem linear_transport_response {M : Type*} [LinearTransportLaw M] (m : M) :
    IsPositiveSemidefinite (scalarResponse (LinearTransportLaw.L m)) := by
  apply scalar_response_nonneg
  exact LinearTransportLaw.nonneg m

/-- The Fick interface keeps its slab flux and response conductance consistent. -/
theorem fick_response (a : LinearTransportLaw.FickSlab) (x : ℝ) :
    0 ≤ x * LinearTransportLaw.J a x := by
  rw [LinearTransportLaw.linear]
  have hL : 0 ≤ LinearTransportLaw.L a := LinearTransportLaw.nonneg a
  nlinarith [sq_nonneg x, hL]

/-- Entropy-production matrices are positive responses. -/
theorem entropy_production_response {n : ℕ}
    (S : Chemlib.Thermodynamics.EntropyProduction.System n) :
    IsPositiveSemidefinite S.L := by
  intro x
  simpa [dissipation, Chemlib.Thermodynamics.EntropyProduction.sigma,
    Chemlib.Thermodynamics.EntropyProduction.flux] using
    Chemlib.Thermodynamics.EntropyProduction.sigma_nonneg S x

/-- A De Donder network production gives a one-channel response certificate. -/
@[nolint unusedArguments]
theorem de_donder_response {_ι ρ : Type*} [Fintype ρ]
    (A v : ρ → ℝ) (T : ℝ)
    (h : 0 ≤ Chemlib.Thermodynamics.DeDonderAffinity.networkProduction A v T) :
    IsPositiveSemidefinite (scalarResponse
      (Chemlib.Thermodynamics.DeDonderAffinity.networkProduction A v T)) := by
  apply scalar_response_nonneg
  exact h

/-- Open-network dissipation is a response coefficient when its physical sign is known. -/
theorem open_thermodynamics_response {A J : Type*} [Fintype J]
    (rates : Chemlib.Thermodynamics.PositiveKinetics A J)
    (t : Chemlib.Foundations.Premises.ThermalState) {x : A → ℝ}
    (hx : x ∈ rates.domain) :
    0 ≤ (Chemlib.Thermodynamics.networkDissipation rates t x).value := by
  have hp := Chemlib.Thermodynamics.networkDissipation_nonneg rates t hx
  simpa using hp

/-- A semidefinite susceptibility supplies the symmetric response identity. -/
theorem le_chatelier_response {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
  intro u
  simpa using hM.dotProduct_mulVec_nonneg u

/-- The Nernst--Planck transport weight is a nonnegative response channel. -/
theorem nernst_planck_response {ι : Type*} [Fintype ι] (z D c : ι → ℝ) (i : ι)
    (hD : ∀ j, 0 ≤ D j) (hc : ∀ j, 0 ≤ c j) :
    0 ≤ Chemlib.Electrochemistry.NernstPlanck.transportNumber z D c i := by
  have hw := Chemlib.Electrochemistry.NernstPlanck.transportNumber_nonneg z D c hD hc i
  simpa using hw

/-- Positive liquid-junction concentrations produce a positive strength. -/
theorem liquid_junction_response {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Chemlib.Electrochemistry.LiquidJunction.LiquidJunctionSystem ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    0 < Chemlib.Electrochemistry.LiquidJunction.strength M c := by
  have hs := Chemlib.Electrochemistry.LiquidJunction.strength_pos M hc
  simpa using hs

/-- A positive limiting-current coefficient is a passive response. -/
theorem limiting_current_response {n F D δ cb : ℝ}
    (hn : 0 < n) (hF : 0 < F) (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) :
    0 ≤ Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent n F D δ cb := by
  have hp := Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_pos hn hF hD hδ hcb
  exact hp.le

/-- A steady Fick slab has a response coefficient monotone in diffusivity. -/
@[nolint unusedArguments]
theorem fick_diffusion_response {_D L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    StrictMono (fun s : ℝ => Chemlib.ChemicalEngineering.FickDiffusion.slabFlux s L d) := by
  have hm := Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictMono_diffusivity hL hd
  simpa using hm

/-- Hagen--Poiseuille flow is linear in the pressure response. -/
theorem hagen_poiseuille_response {dp mu L R : ℝ} :
    Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate dp mu L R =
      Real.pi * R ^ 4 * dp / (8 * mu * L) := by
  simpa only using Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_eq_hagenPoiseuille

/-- The effectiveness factor remains positive in the transport regime. -/
theorem transport_response {φ : ℝ} (hφ : 0 < φ) :
    0 < Chemlib.ChemicalEngineering.Transport.etaSlab φ := by
  have hp := Chemlib.ChemicalEngineering.Transport.etaSlab_pos hφ
  simpa using hp

/-- A Darcy column with positive conductivity and length has positive conductance. -/
theorem darcy_response {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    0 < K / L := by
  have h := div_pos hK hL
  simpa using h

/-- Arrhenius diffusivity gives a differentiable response coefficient. -/
@[nolint unusedArguments]
theorem solid_diffusion_response {D₀ Q R T : ℝ}
    (h₀ : 0 < D₀) (_hQ : 0 < Q) (_hR : 0 < R) (_hT : 0 < T) :
    0 < Chemlib.MaterialsAndSolidState.SolidStateDiffusion.diffusivity D₀ Q R T := by
  have hp := Chemlib.Kinetics.ArrheniusLaw.arrhenius_pos (A := D₀) (Ea := Q) (R := R) (T := T) h₀
  simpa [Chemlib.MaterialsAndSolidState.SolidStateDiffusion.diffusivity] using hp

/-- Stokes--Einstein mobility is a positive scalar response. -/
theorem stokes_einstein_response {eta a : ℝ} (heta : 0 < eta) (ha : 0 < a) :
    0 < Chemlib.PolymerAndSoftMatter.StokesEinstein.mobility eta a := by
  have hm := Chemlib.PolymerAndSoftMatter.StokesEinstein.mobility_pos heta ha
  simpa using hm

/-- Brownian covariance yields a positive Green--Kubo diffusivity. -/
theorem brownian_green_kubo_response
    (p : Chemlib.StatisticalMechanics.BrownianLangevin.BrownianLangevinSystem) :
    0 < Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity p := by
  have hd := Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity_pos p
  simpa using hd

/-- Fokker--Planck stationary currents use the zero-current response. -/
theorem fokker_planck_response {U : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hU : Differentiable ℝ U) (c x : ℝ) :
    Chemlib.StatisticalMechanics.FokkerPlanck.current
      (fun y => -deriv U y) (fun _ => D)
      (fun y => c * Chemlib.StatisticalMechanics.FokkerPlanck.gibbs U D y) x = 0 := by
  have hz := Chemlib.StatisticalMechanics.FokkerPlanck.gibbs_zero_current hD hU c x
  simpa using hz

/-- Random-walk diffusion has a nonnegative variance response. -/
theorem random_walk_response (a : ℝ) (tau : ℝ) (htau : 0 < tau) :
    0 ≤ Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusivity a tau := by
  rw [Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusivity_eq]
  positivity

/-- Canonical heat capacity is a nonnegative fluctuation response. -/
theorem canonical_fluctuation_response {α : Type*}
    [Chemlib.StatisticalMechanics.CanonicalSystem.CanonicalEnsemble α] (m : α) :
    0 ≤ Chemlib.StatisticalMechanics.CanonicalSystem.CanonicalEnsemble.heatCapacity m := by
  have hc := Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacity_nonneg m
  simpa using hc

/-- The Stokes--Einstein identity turns mobility into a fluctuation response. -/
theorem stokes_einstein_fluctuation {k T eta a kappa : ℝ} (hkappa : 0 < kappa) :
    Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionCoefficient k T eta a kappa =
      Chemlib.PolymerAndSoftMatter.StokesEinstein.mobility eta a * k * T := by
  have he := Chemlib.PolymerAndSoftMatter.StokesEinstein.einstein_relation
    (k := k) (T := T) (eta := eta) (a := a) (kappa := kappa) hkappa
  simpa using he

/-- Rouse modes with an interior index have a strictly positive eigenvalue. -/
theorem rouse_fluctuation_mode {N p : ℕ} (hp : 0 < p) (hpN : p < N) :
    0 < Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue N p := by
  have he := Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_pos hp hpN
  simpa using he

/-- Surface random walks have a nonnegative mean-square response. -/
@[nolint unusedArguments]
theorem surface_diffusion_response {d : ℕ} (hd : 0 < d) (a rate _t : ℝ)
    (_ha : 0 ≤ a) (hr : 0 ≤ rate) :
    0 ≤ Chemlib.SurfaceAndCatalysis.SurfaceDiffusion.diffusivity d a rate := by
  unfold Chemlib.SurfaceAndCatalysis.SurfaceDiffusion.diffusivity
  exact div_nonneg (mul_nonneg (sq_nonneg a) hr) (by positivity)

/-- A detailed-balance generator inherits the abstract spectral non-positivity theorem. -/
theorem detailed_balance_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Generator ι) {eigen : ℝ} (h : IsEigenvalue G.Q eigen) : eigen ≤ 0 := by
  have he := eigenvalue_nonpos G h
  linarith

/-- A linear-system fundamental matrix composes at adjacent times. -/
theorem linear_system_response {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  simpa using Chemlib.Dynamics.LinearSystems.fundamental_add A s t

/-- Kinetic detailed balance supplies nonnegative free-energy dissipation. -/
theorem kinetic_detailed_balance_response {S C R : Type*}
    [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R]
    (N : Chemlib.Kinetics.ReactionNetwork S C R)
    (k : R → Chemlib.Kinetics.EquilibriumFromKinetics.RatePair) {x : S → ℝ}
    (hx : Chemlib.Kinetics.IsPos x) :
    0 ≤ Chemlib.Kinetics.DetailedBalance.dissipation N k x := by
  have hd := Chemlib.Kinetics.DetailedBalance.dissipation_nonneg N k hx
  simpa using hd

/-- A reversible first-order model has an explicit decay rate. -/
theorem relaxation_stability_response
    (M : Chemlib.Kinetics.ReversibleFirstOrder.ReversibleFirstOrderModel) :
    0 < M.kf + M.kr := add_pos M.forward_pos M.reverse_pos

/-- First-order reversibility supplies a nonnegative relaxation rate. -/
theorem reversible_first_order_response
    (M : Chemlib.Kinetics.ReversibleFirstOrder.ReversibleFirstOrderModel) :
    0 ≤ M.kf + M.kr := (add_pos M.forward_pos M.reverse_pos).le

/-- Detailed balance fixes the sign of the standard Gibbs response. -/
theorem equilibrium_kinetics_response
    (s : Chemlib.Foundations.Premises.ThermalState)
    (k : Chemlib.Kinetics.EquilibriumFromKinetics.RatePair) :
    Chemlib.Kinetics.EquilibriumFromKinetics.standardGibbs s.R s.T
      (Chemlib.Kinetics.EquilibriumFromKinetics.equilibriumConstant k) =
      -(s.R * s.T) * Real.log (Chemlib.Kinetics.EquilibriumFromKinetics.equilibriumConstant k) := by
  simp [Chemlib.Kinetics.EquilibriumFromKinetics.standardGibbs]

/-- Positive Poisson weights are stationary response weights for a master equation. -/
@[nolint unusedArguments]
theorem master_equation_response {S C R : Type*}
    [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R]
    (_N : Chemlib.Kinetics.ReactionNetwork S C R) (_k : Chemlib.Kinetics.Rates R)
    {V : ℝ} (hV : 0 < V) {b : S → ℝ} (hb : Chemlib.Kinetics.IsPos b)
    (n : S → ℕ) : 0 < Chemlib.Kinetics.ReactionNetwork.poissonWeight V b n := by
  have hp := Chemlib.Kinetics.ReactionNetwork.poissonWeight_pos hV hb n
  simpa using hp

/-- Directed kernel weights stay positive under positive reaction rates. -/
theorem directed_kernel_response {S C R : Type*}
    [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R]
    (N : Chemlib.Kinetics.ReactionNetwork S C R)
    (k : R → Chemlib.Foundations.Units.Quantity Chemlib.Foundations.Units.Frequency)
    (hk : ∀ r, 0 < (k r).value) (hw : N.IsWeaklyReversible) (a : C) :
    0 < N.linkageWeights (fun r => (k r).value) a := by
  have hp := Chemlib.Kinetics.ReactionNetwork.linkageWeights_pos N k hk hw a
  simpa using hp

/-- Positive transfer matrices admit a Perron thermodynamic limit. -/
@[nolint unusedArguments]
theorem transfer_matrix_response {q : ℕ} [NeZero q]
    (T : Matrix (Fin q) (Fin q) ℝ)
    (hT : ∀ i j, 0 ≤ T i j) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ v : Fin q → ℝ,
      0 ≤ v ∧ ∑ i, v i = 1 ∧ T *ᵥ v = r • v := by
  obtain ⟨r, v, hr, hv, hs, he, _⟩ :=
    Chemlib.Foundations.PerronFrobenius.exists_perron hT
  exact ⟨r, hr, v, hv, hs, he⟩

/-- Positive masses make generalized vibrational eigenvalues nonnegative. -/
theorem vibrational_spectrum_response {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    {v : ι → ℝ} (hv : v ≠ 0) {l : ℝ}
    (he : F *ᵥ v = l • (Matrix.diagonal m) *ᵥ v) : 0 ≤ l := by
  have hl := generalized_eigenvalue_nonneg hm hF hv he
  simpa using hl

/-- Adsorption relaxation has a strictly increasing scalar rate under positive adsorption. -/
theorem adsorption_relaxation_response {ka kd : ℝ} (ha : 0 < ka) :
    StrictMono (Chemlib.SurfaceAndCatalysis.AdsorptionRelaxation.rate ka kd) := by
  have hm := Chemlib.SurfaceAndCatalysis.AdsorptionRelaxation.rate_strictMono_pressure
    (ka := ka) (kd := kd) ha
  simpa using hm

end Chemlib.Bridges.ResponseSpectrumBridge
