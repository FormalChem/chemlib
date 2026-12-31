/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ConjugatePotential
public import Chemlib.Foundations.LegendreDuality
public import Chemlib.Foundations.ExtensiveHomogeneity
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Bridges.PhaseCanonicalBridge
public import Chemlib.Thermodynamics.LegendreStability
public import Chemlib.Thermodynamics.ThermodynamicManifold
public import Chemlib.Thermodynamics.GibbsHelmholtz
public import Chemlib.Thermodynamics.VanDerWaals
public import Chemlib.Thermodynamics.CaratheodoryIntegrability
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.MaxwellRelations
public import Chemlib.Thermodynamics.ThirdLawNernst
public import Chemlib.Thermodynamics.LeChatelierBraun
public import Chemlib.Thermodynamics.EntropyProduction
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Chemlib.StatisticalMechanics.EnsembleEquivalence
public import Chemlib.StatisticalMechanics.GrandCanonical
public import Chemlib.Biochemistry.WymanLinkage
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Legendre and Maxwell domain bridges

These declarations connect the low-layer potential interfaces with the existing
thermodynamic, statistical and response models.  Each result retains the structural
hypothesis that makes the domain identity meaningful.

## Physical Scope

- **Premise structure**: Existing canonical ensembles, thermodynamic phases, equations
  of state and response systems are connected to generic potential identities.
- **Physical idealizations**: The assumptions are exactly those carried by each source
  model and are not inferred from scalar values.
- **Validity regime**: Convexity, smoothness, positivity and chart hypotheses remain
  explicit in every bridge.
- **Failure modes**: Removing a domain hypothesis invalidates the corresponding bound,
  response sign, or mixed-partial identity.
- **Regime-independent results**: The bridge equations are kernel-checked consequences
  of the imported domain lemmas.
-/

@[expose] public section

namespace Chemlib.Bridges.LegendreMaxwellBridge

open Set
open Filter
open Chemlib.Foundations
open Chemlib.Foundations.Premises
open Chemlib.Foundations.LegendreDuality
open Chemlib.Foundations.ConjugatePotential
open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Thermodynamics
open Chemlib.Thermodynamics.ThermodynamicPhase

noncomputable section

@[chemlib_maxwell_simp]
theorem canonical_partition_positive {A : Type*} [CanonicalEnsemble A] (a : A) :
    0 < CanonicalEnsemble.partitionZ a := CanonicalEnsemble.partitionZ_pos a

@[chemlib_maxwell_simp]
theorem canonical_heatCapacity_nonneg {A : Type*} [CanonicalEnsemble A] (a : A) :
    0 ≤ CanonicalEnsemble.heatCapacity a := by
  rw [CanonicalEnsemble.heatCapacity_eq]
  exact mul_nonneg (sq_nonneg _) (CanonicalEnsemble.energyVariance_nonneg a)

@[chemlib_maxwell_simp]
theorem phase_gibbs_legendre {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) :
    molarGibbs p = molarHelmholtz p + (ThermodynamicPhase.pressure p).P *
      ThermodynamicPhase.molarVolume p := by
  have h := ThermodynamicPhase.gibbs_eq_helmholtz_add_pv p
  calc
    molarGibbs p = molarHelmholtz p + (pressure p).P * molarVolume p := h
    _ = molarHelmholtz p + (ThermodynamicPhase.pressure p).P *
        ThermodynamicPhase.molarVolume p := rfl

@[chemlib_maxwell_simp]
theorem legendre_young_bound (u : ℝ → ℝ) {D : Set ℝ} {s t : ℝ}
    (hs : s ∈ D) (hb : BddAbove ((fun x => t * x - u x) '' D)) :
    t * s ≤ u s + LegendreStability.legendreStar u D t := by
  have h := LegendreStability.legendreStar_add_ge u hs hb
  linarith

@[chemlib_maxwell_simp]
theorem real_fenchel_young_bound (f : ℝ → ℝ) {x p : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ))) :
    p * x ≤ f x + realFenchelConjugate f p := by
  change p * x ≤ f x + fenchelConjugate realPairing f p
  have h := fenchel_young (x := x) realPairing f hb
  simpa [realPairing] using h

@[chemlib_maxwell_simp]
theorem gibbs_helmholtz_legendre
    {U s v : MaxwellRelations.Field} {q : MaxwellRelations.State → MaxwellRelations.State}
    {x : MaxwellRelations.State}
    (ctv : MaxwellRelations.ChartAt (MaxwellRelations.tv U) (MaxwellRelations.fromTV s) x)
    (csp : MaxwellRelations.ChartAt (MaxwellRelations.sp U) (MaxwellRelations.fromSP v) x)
    (ctp : MaxwellRelations.ChartAt (MaxwellRelations.tp U) q x) :
    MaxwellRelations.gibbs U q (MaxwellRelations.tp U x) =
      MaxwellRelations.helmholtz U s (MaxwellRelations.tv U x) +
        MaxwellRelations.pressure U x * x.2 := by
  have h := GibbsHelmholtz.legendre_identities ctv csp ctp
  linarith [h.2.2.1]

@[chemlib_maxwell_simp]
theorem vanDerWaals_pressure_bridge {a b R T V : ℝ} (hb : 0 < b) (hV : b < V) :
    VanDerWaals.pressure a b R T V =
      -deriv (VanDerWaals.helmholtzFreeEnergy a b R T) V := by
  have h := VanDerWaals.pressure_eq_neg_deriv_helmholtz
    (a := a) (b := b) (R := R) (T := T) (V := V) hb hV
  simpa using h

@[chemlib_maxwell_simp]
theorem caratheodory_idealGas_integratingFactor (Cv nR : ℝ) (hCv : 0 < Cv) :
    CaratheodoryIntegrability.HasIntegratingFactor
      (CaratheodoryIntegrability.idealGasHeat Cv nR) Prod.fst
      (CaratheodoryIntegrability.idealGasEntropy Cv nR) (Ioi 0 ×ˢ Ioi 0) := by
  have h := CaratheodoryIntegrability.idealGas_integratingFactor Cv nR
  have hCv0 : Cv ≠ 0 := ne_of_gt hCv
  rcases h with ⟨hden, hdiff, hform⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using hden
  · simpa using hdiff
  · simpa [hCv0] using hform

@[chemlib_maxwell_simp]
theorem boltzmann_gibbs_bound {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have h := Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
    p q hp hq hp1 hq1
  simpa using h

@[chemlib_maxwell_simp]
theorem ensemble_legendre_bound {L : Finset ℝ} {Ω : ℝ → ℕ} {e : ℝ}
    (he : e ∈ L) (hΩ : 0 < Ω e) (b : ℝ) :
    Real.log (Ω e) ≤ Real.log
      (Chemlib.StatisticalMechanics.EnsembleEquivalence.levelPartition L Ω b) + b * e := by
  have h := Chemlib.StatisticalMechanics.EnsembleEquivalence.legendre_bound he hΩ b
  simpa using h

@[chemlib_maxwell_simp]
theorem phaseCanonical_molecularLegendre {A : Type*} [CanonicalEnsemble A]
    (a : A) (k : BoltzmannConstant) (t : PositiveTemperature)
    (hb : CanonicalEnsemble.invTemp a = 1 / (k.kB * t.T)) :
    CanonicalEnsemble.freeEnergy a = CanonicalEnsemble.meanEnergy a -
      t.T * (k.kB * canonicalEntropy a) := by
  have h := PhaseCanonicalBridge.molecularLegendre a k t hb
  simpa using h

@[chemlib_maxwell_simp]
theorem maxwell_internalEnergy_bridge {U : MaxwellRelations.Field}
    {x : MaxwellRelations.State} (hU : ContDiffAt ℝ 2 U x) :
    MaxwellRelations.secondPartial (MaxwellRelations.temperature U) x =
      -MaxwellRelations.firstPartial (MaxwellRelations.pressure U) x := by
  have h := MaxwellRelations.maxwell_internalEnergy hU
  simpa using h

@[chemlib_maxwell_simp]
theorem thirdLaw_debye_response {s : ℝ} {p : ℝ} (hp : p ∈ Icc 0 1) :
    Tendsto (fun t => t ^ 3 / ThirdLawNernst.debyeVolume t p)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h := ThirdLawNernst.debye_pressure_maxwell s hp
  simpa using h.2

@[chemlib_maxwell_simp]
theorem leChatelier_inverse_response {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : (M⁻¹).PosSemidef := by
  have h := LeChatelierBraun.susceptibility_posSemidef hM
  simpa using h.2

@[chemlib_maxwell_simp]
theorem entropyProduction_nonneg_bridge {n : ℕ}
    (S : EntropyProduction.System n) (X : EntropyProduction.Force n) :
    0 ≤ EntropyProduction.sigma S X := by
  have h := EntropyProduction.sigma_nonneg S X
  linarith

@[chemlib_maxwell_simp]
theorem equationOfState_compressibility_bridge
    (m : MaxwellRelations.MaxwellFluidEOS) {T V d : ℝ}
    (ht : 0 < T) (hv : 0 < V)
    (hd : HasDerivAt (fun v => MaxwellRelations.pressure m.U
      (MaxwellRelations.fromTV m.s (T, v))) d V) (hs : d < 0) :
    0 < EquationOfStateClass.isothermalCompressibility m T V := by
  have h := MaxwellRelations.MaxwellFluidEOS.compressibility_pos m ht hv hd hs
  simpa using h

@[chemlib_maxwell_simp]
theorem grandCanonical_maxwell_bridge {ι A : Type*} [Fintype ι] [Fintype A]
    [DecidableEq A] {coeff : ι → ℝ}
    (h : Chemlib.StatisticalMechanics.GrandCanonical.IsGrandEnsemble coeff)
    (obs : A → ι → ℝ)
    (η : A → ℝ) (a b : A) :
    deriv (fun z => Chemlib.StatisticalMechanics.GrandCanonical.mean coeff obs
      (obs a) (Function.update η b z)) (η b) =
      deriv (fun z => Chemlib.StatisticalMechanics.GrandCanonical.mean coeff obs
        (obs b) (Function.update η a z)) (η a) := by
  have hmax := Chemlib.StatisticalMechanics.GrandCanonical.maxwell_linkage h obs η a b
  simpa using hmax

@[chemlib_maxwell_simp]
theorem wyman_covariance_bridge {ι : Type*} [Fintype ι]
    (M : Chemlib.Biochemistry.WymanLinkage.WymanLinkageSystem ι) (u v : ℝ) :
    deriv (fun t => deriv (fun z =>
      Chemlib.Biochemistry.WymanLinkage.logPartition M z t) u) v =
      Chemlib.Biochemistry.WymanLinkage.covariance M
        (Chemlib.Biochemistry.WymanLinkage.X M)
        (Chemlib.Biochemistry.WymanLinkage.Y M) u v := by
  have h := Chemlib.Biochemistry.WymanLinkage.mixedPartials_eq_covariance M u v
  simpa using h.1

@[chemlib_maxwell_simp]
theorem strict_legendre_gradient_inverse {f g : ℝ → ℝ} {U : Set ℝ}
    (hopen : IsOpen U) (hconvex : Convex ℝ U)
    (hstrict : StrictConvexOn ℝ U f) (hf : DifferentiableOn ℝ f U)
    (hgradient : ∀ x ∈ U, g x = deriv f x)
    (hmono : StrictMonoOn g U) : Set.InjOn g U := by
  have h := legendre_deriv_inv hopen hconvex hstrict hf hgradient hmono
  simpa using h.1

end

end Chemlib.Bridges.LegendreMaxwellBridge
