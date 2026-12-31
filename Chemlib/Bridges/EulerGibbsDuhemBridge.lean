/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ExtensiveHomogeneity
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Thermodynamics.GibbsDuhem
public import Chemlib.Thermodynamics.ChemicalEquilibrium
public import Chemlib.Thermodynamics.ExcessGibbsPhaseEq
public import Chemlib.Thermodynamics.ActivityCoefficients
public import Chemlib.Thermodynamics.NonidealSolution
public import Chemlib.Thermodynamics.IdealSolutionMixing
public import Chemlib.Thermodynamics.GibbsPhaseRule
public import Chemlib.Biochemistry.MetabolicControlAnalysis
public import Chemlib.Kinetics.SensitivityControl
public import Chemlib.SurfaceAndCatalysis.CatalyticCycle
public import Chemlib.SurfaceAndCatalysis.TemkinIsotherm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Euler and Gibbs--Duhem domain bridges

The Euler identity is connected here to mixture, equilibrium, activity, control and
catalytic models.  The source modules retain their own hypotheses, including
extensivity, differentiability and positive-composition conditions.

## Physical Scope

- **Premise structure**: Extensive potentials, chemical mixtures and control profiles
  provide the structural data for every result.
- **Physical idealizations**: Homogeneity and Gibbs--Duhem constraints are explicit
  model assumptions rather than inferred numerical facts.
- **Validity regime**: Each bridge preserves the source domain and regularity inputs.
- **Failure modes**: A nonextensive potential or a boundary composition can invalidate
  the corresponding residual identity.
- **Regime-independent results**: Finite sums and Euler residuals are algebraic once
  the domain lemmas have been supplied.
-/

@[expose] public section

namespace Chemlib.Bridges.EulerGibbsDuhemBridge

open Set Filter
open scoped Topology BigOperators
open Chemlib.Foundations
open Chemlib.Foundations.ExtensiveHomogeneity
open Chemlib.Thermodynamics

noncomputable section

/-- Degree-one Euler identity in the Gibbs--Duhem state representation. -/
theorem gibbsDuhem_euler_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : GibbsDuhem.State ι → ℝ} {D : Set (GibbsDuhem.State ι)}
    (h : GibbsDuhem.ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : GibbsDuhem.State ι} (hx : x ∈ D) :
    U x = (GibbsDuhem.intensiveVariables U x).1 * x.1 -
      (GibbsDuhem.intensiveVariables U x).2.1 * x.2.1 +
      ∑ i, (GibbsDuhem.intensiveVariables U x).2.2 i * x.2.2 i := by
  have he := GibbsDuhem.euler_internalEnergy h hU hx
  calc
    U x = (GibbsDuhem.intensiveVariables U x).1 * x.1 -
        (GibbsDuhem.intensiveVariables U x).2.1 * x.2.1 +
        ∑ i, (GibbsDuhem.intensiveVariables U x).2.2 i * x.2.2 i := he

/-- Chemical-equilibrium mole fractions satisfy a Gibbs--Duhem differential sum. -/
theorem chemicalEquilibrium_gibbsDuhem {ι : Type*} [Fintype ι]
    (n0 ν : ι → ℝ) (ξ : ℝ) (hm : ∀ i, 0 < ChemicalEquilibrium.moles n0 ν i ξ)
    (hN : 0 < ChemicalEquilibrium.totalMoles n0 ν ξ) :
    ∑ i, ChemicalEquilibrium.moles n0 ν i ξ *
      deriv (fun x => Real.log (ChemicalEquilibrium.moleFraction n0 ν x i)) ξ = 0 := by
  have h := ChemicalEquilibrium.gibbs_duhem n0 ν ξ hm hN
  simpa using h

/-- Excess Gibbs activity derivatives obey the mixture Gibbs--Duhem cancellation. -/
theorem excessGibbs_gibbsDuhem {k : ℕ} {g : ExcessGibbsPhaseEq.Mix k → ℝ}
    {x : ExcessGibbsPhaseEq.Mix k} (hx : x ∈ ExcessGibbsPhaseEq.simplex k)
    (hd : DifferentiableAt ℝ g x) (h₂ : DifferentiableAt ℝ (fderiv ℝ g) x)
    (v : ExcessGibbsPhaseEq.Mix k) :
    ∑ i, x i * (fderiv ℝ
      (fun z => Real.log (ExcessGibbsPhaseEq.gamma g z i)) x) v = 0 := by
  have h := ExcessGibbsPhaseEq.gibbsDuhem hx hd h₂ v
  simpa using h

/-- Fitted activity coefficients preserve the differential Gibbs--Duhem sum. -/
theorem activityCoefficients_gibbsDuhem {k : ℕ}
    {G : ActivityCoefficients.Amounts k → ℝ}
    {D : Set (ActivityCoefficients.Amounts k)} {rt : ℝ}
    (M : ActivityCoefficients.ExcessGibbsDomain G D rt)
    {gamma : ActivityCoefficients.Amounts k → Fin k → ℝ}
    (hfit : ∀ n ∈ D, ActivityCoefficients.FitsExcess G rt gamma n)
    {n : ℝ → ActivityCoefficients.Amounts k} {t : ℝ}
    {v : ActivityCoefficients.Amounts k} {dlog : Fin k → ℝ}
    (ht : n t ∈ D) (hn : HasDerivAt n v t)
    (hd : ∀ i, HasDerivAt (fun s => Real.log (gamma (n s) i)) (dlog i) t) :
    ∑ i, IdealSolutionMixing.moleFraction (n t) i * dlog i = 0 := by
  have h := ActivityCoefficients.gibbsDuhem M hfit ht hn hd
  simpa using h

/-- A nonideal solution's chemical-potential sum is its entropy-volume residual. -/
theorem nonidealSolution_gibbsDuhem {ι : Type*} [Fintype ι]
    (G : NonidealSolution.GibbsState ι → ℝ) [DecidableEq ι]
    {x : ℝ → NonidealSolution.GibbsState ι} {t : ℝ}
    {v : NonidealSolution.GibbsState ι} {dμ : ι → ℝ}
    (hlocal : ∀ᶠ s in nhds t, DifferentiableAt ℝ G (x s) ∧
      NonidealSolution.ExtensiveAt G (x s))
    (hx : HasDerivAt x v t)
    (hμ : HasDerivAt (NonidealSolution.partialMolar G ∘ x) dμ t) :
    ∑ i, (x t).2.2 i * dμ i =
      -NonidealSolution.entropy G (x t) * v.1 +
        NonidealSolution.volume G (x t) * v.2.1 := by
  have h := NonidealSolution.gibbsDuhem G hlocal hx hμ
  simpa using h

/-- Ideal-solution chemical potentials cancel in an isothermal-isobaric variation. -/
theorem idealSolution_gibbsDuhem {n : ℕ} (hn : 0 < n) (R T : ℝ)
    (mu0 : Fin n → ℝ) {N : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hN : N t ∈ IdealSolutionMixing.posOrthant n) (hd : HasDerivAt N v t) :
    ∑ i, N t i * deriv
      (fun s => IdealSolutionMixing.idealChemicalPotential R T mu0 (N s) i) t = 0 := by
  have h := IdealSolutionMixing.idealSolution_gibbsDuhem_isothermal_isobaric
    hn R T mu0 hN hd
  simpa using h

/-- The phase-rule derivative is a continuous Gibbs--Duhem residual map. -/
theorem gibbsPhaseRule_residual {ι Phase : Type*} [Fintype ι]
    (x : Phase → GibbsDuhem.State ι) (v : GibbsDuhem.State ι) (p : Phase) :
    GibbsPhaseRule.gibbsDuhemPhaseDeriv x v p =
      GibbsDuhem.intensiveResidual (x p) v := by
  simp [GibbsPhaseRule.gibbsDuhemPhaseDeriv]

/-- A differentiable mixture path with a total-Gibbs derivative has zero residual. -/
theorem chemicalMixture_gibbsDuhem {M S : Type*} [Fintype S]
    [ChemicalMixture M S] (x : ℝ → M) (t : ℝ) (dn dμ : S → ℝ)
    (hn : ∀ i, HasDerivAt (fun s => ChemicalMixture.moles (x s) i) (dn i) t)
    (hμ : ∀ i, HasDerivAt (fun s => ChemicalMixture.chemPot (x s) i) (dμ i) t)
    (hg : HasDerivAt (fun s => ChemicalMixture.totalGibbs (x s))
      (∑ i, dn i * ChemicalMixture.chemPot (x t) i) t) :
    ∑ i, ChemicalMixture.moles (x t) i * dμ i = 0 := by
  have h := ChemicalMixture.gibbs_duhem x t dn dμ hn hμ hg
  simpa using h

/-- A steady metabolic pathway profile supplies the normalized flux Euler sum. -/
theorem metabolicControl_flux_euler {R S : Type*} [Fintype R] [Fintype S]
    {P : Chemlib.Biochemistry.MetabolicControlAnalysis.Pathway R S}
    (h : Chemlib.Biochemistry.MetabolicControlAnalysis.SteadyPathwayProfile P) :
    Chemlib.Biochemistry.MetabolicControlAnalysis.fluxMap P 1 = 1 := by
  have hflux := Chemlib.Biochemistry.MetabolicControlAnalysis.flux_euler h
  simpa using hflux

/-- Sensitivity-control coefficients sum to one on every input branch. -/
theorem sensitivityControl_flux_sum {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ]
    (M : Chemlib.Kinetics.SensitivityControl.SensitivityControlModel ι μ) (k : ι) :
    ∑ i, Chemlib.Kinetics.SensitivityControl.fluxControl M k i = 1 := by
  have h := Chemlib.Kinetics.SensitivityControl.flux_control_summation M k
  simpa using h

/-- A homogeneous catalytic rate has unit Campbell control share. -/
theorem catalyticCycle_euler_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hd : DifferentiableAt ℝ F 1) (hn : F 1 ≠ 0)
    (hscale : ∀ t : ℝ, 0 < t → F (fun _x => t) = t * F 1) :
    ∑ i, Chemlib.SurfaceAndCatalysis.CatalyticCycle.rateControl F i = 1 := by
  have h := Chemlib.SurfaceAndCatalysis.CatalyticCycle.campbell_sum_of_homogeneous hd hn hscale
  simpa using h

/-- Temkin's zero-affinity limit recovers the Langmuir coverage response. -/
theorem temkin_homogeneous_limit {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage K 0 p =
      Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p := by
  have h := Chemlib.SurfaceAndCatalysis.TemkinIsotherm.homogeneous_limit hK hp
  simpa using h.1

end

end Chemlib.Bridges.EulerGibbsDuhemBridge
