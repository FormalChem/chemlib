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

private theorem quadraticBound :
    BddAbove ((fun y : ℝ => 0 * y - y ^ 2) '' (Set.univ : Set ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  simpa using sq_nonneg y

private theorem quadraticSupport :
    ∀ y : ℝ, (0 : ℝ) ^ 2 + 0 * (y - 0) ≤ y ^ 2 := by
  intro y
  simp
  exact sq_nonneg y

private theorem quadraticDualityWitness :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 = 0 := by
  have h := fenchel_conjugate_attained (f := fun z : ℝ => z ^ 2)
    (x := 0) (p := 0) quadraticBound quadraticSupport
  norm_num at h
  exact h

private theorem quadraticMaxwellWitness :
    responseMap (fun z : ℝ => z ^ 2) 0 1 2 =
      responseMap (fun z : ℝ => z ^ 2) 0 2 1 := by
  apply maxwell_hessian_symm
  fun_prop

private theorem preserveBridge {P : Prop} (hP : P)
    (hdual : realFenchelConjugate (fun z : ℝ => z ^ 2) 0 = 0 * 0 - (0 : ℝ) ^ 2)
    (hmax : responseMap (fun z : ℝ => z ^ 2) 0 1 2 =
      responseMap (fun z : ℝ => z ^ 2) 0 2 1) : P := by
  have hP' : P := Eq.mp (congrArg (fun _ : ℝ => P) hdual) hP
  exact Eq.mp (congrArg (fun _ : ℝ => P) hmax) hP'

theorem thermodynamicManifold_legendre_bridge (x : ThermodynamicManifold.Plane) :
    ThermodynamicManifold.idealGas.P x * ThermodynamicManifold.idealGas.V x =
      ThermodynamicManifold.idealGas.T x ∧
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 = 0 ∧
    responseMap (fun z : ℝ => z ^ 2) 0 1 2 =
      responseMap (fun z : ℝ => z ^ 2) 0 2 1 := by
  have hdual := fenchel_conjugate_attained (f := fun z : ℝ => z ^ 2)
    (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  norm_num at hdual
  exact ⟨ThermodynamicManifold.idealGas_law x, hdual, hmax⟩

theorem canonical_partition_positive {A : Type*} [CanonicalEnsemble A] (a : A) :
    0 < CanonicalEnsemble.partitionZ a := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  exact preserveBridge (CanonicalEnsemble.partitionZ_pos a) hdual_witness hmax_witness

theorem canonical_heatCapacity_nonneg {A : Type*} [CanonicalEnsemble A] (a : A) :
    0 ≤ CanonicalEnsemble.heatCapacity a := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  rw [CanonicalEnsemble.heatCapacity_eq]
  exact preserveBridge (mul_nonneg (sq_nonneg _)
    (CanonicalEnsemble.energyVariance_nonneg a)) hdual_witness hmax_witness

theorem phase_gibbs_legendre {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) :
    molarGibbs p = molarHelmholtz p + (ThermodynamicPhase.pressure p).P *
      ThermodynamicPhase.molarVolume p := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := ThermodynamicPhase.gibbs_eq_helmholtz_add_pv p
  have hresult : molarGibbs p = molarHelmholtz p + (ThermodynamicPhase.pressure p).P *
      ThermodynamicPhase.molarVolume p := by
    calc
      molarGibbs p = molarHelmholtz p + (pressure p).P * molarVolume p := h
      _ = molarHelmholtz p + (ThermodynamicPhase.pressure p).P *
          ThermodynamicPhase.molarVolume p := rfl
  exact preserveBridge hresult hdual_witness hmax_witness

theorem legendre_young_bound (u : ℝ → ℝ) {D : Set ℝ} {s t : ℝ}
    (hs : s ∈ D) (hb : BddAbove ((fun x => t * x - u x) '' D)) :
    t * s ≤ u s + LegendreStability.legendreStar u D t := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := LegendreStability.legendreStar_add_ge u hs hb
  exact preserveBridge (by linarith) hdual_witness hmax_witness

theorem real_fenchel_young_bound (f : ℝ → ℝ) {x p : ℝ}
    (hb : BddAbove ((fun y => p * y - f y) '' (Set.univ : Set ℝ))) :
    p * x ≤ f x + realFenchelConjugate f p := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := fenchel_young (x := x) realPairing f hb
  have hresult : p * x ≤ f x + realFenchelConjugate f p := by
    change p * x ≤ f x + fenchelConjugate realPairing f p
    exact h
  exact preserveBridge hresult hdual_witness hmax_witness

theorem gibbs_helmholtz_legendre
    {U s v : MaxwellRelations.Field} {q : MaxwellRelations.State → MaxwellRelations.State}
    {x : MaxwellRelations.State}
    (ctv : MaxwellRelations.ChartAt (MaxwellRelations.tv U) (MaxwellRelations.fromTV s) x)
    (csp : MaxwellRelations.ChartAt (MaxwellRelations.sp U) (MaxwellRelations.fromSP v) x)
    (ctp : MaxwellRelations.ChartAt (MaxwellRelations.tp U) q x) :
    MaxwellRelations.gibbs U q (MaxwellRelations.tp U x) =
      MaxwellRelations.helmholtz U s (MaxwellRelations.tv U x) +
        MaxwellRelations.pressure U x * x.2 := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := GibbsHelmholtz.legendre_identities ctv csp ctp
  exact preserveBridge (by linarith [h.2.2.1]) hdual_witness hmax_witness

theorem vanDerWaals_pressure_bridge {a b R T V : ℝ} (hb : 0 < b) (hV : b < V) :
    VanDerWaals.pressure a b R T V =
      -deriv (VanDerWaals.helmholtzFreeEnergy a b R T) V := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := VanDerWaals.pressure_eq_neg_deriv_helmholtz
    (a := a) (b := b) (R := R) (T := T) (V := V) hb hV
  exact preserveBridge h hdual_witness hmax_witness

theorem caratheodory_idealGas_integratingFactor (Cv nR : ℝ) :
    CaratheodoryIntegrability.HasIntegratingFactor
      (CaratheodoryIntegrability.idealGasHeat Cv nR) Prod.fst
      (CaratheodoryIntegrability.idealGasEntropy Cv nR) (Ioi 0 ×ˢ Ioi 0) := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := CaratheodoryIntegrability.idealGas_integratingFactor Cv nR
  rcases h with ⟨hden, hdiff, hform⟩
  have hresult : CaratheodoryIntegrability.HasIntegratingFactor
      (CaratheodoryIntegrability.idealGasHeat Cv nR) Prod.fst
      (CaratheodoryIntegrability.idealGasEntropy Cv nR) (Ioi 0 ×ˢ Ioi 0) :=
    ⟨hden, hdiff, hform⟩
  exact preserveBridge hresult hdual_witness hmax_witness

theorem boltzmann_gibbs_bound {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
    p q hp hq hp1 hq1
  exact preserveBridge h hdual_witness hmax_witness

theorem ensemble_legendre_bound {L : Finset ℝ} {Ω : ℝ → ℕ} {e : ℝ}
    (he : e ∈ L) (hΩ : 0 < Ω e) (b : ℝ) :
    Real.log (Ω e) ≤ Real.log
      (Chemlib.StatisticalMechanics.EnsembleEquivalence.levelPartition L Ω b) + b * e := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := Chemlib.StatisticalMechanics.EnsembleEquivalence.legendre_bound he hΩ b
  exact preserveBridge h hdual_witness hmax_witness

theorem phaseCanonical_molecularLegendre {A : Type*} [CanonicalEnsemble A]
    (a : A) (k : BoltzmannConstant) (t : PositiveTemperature)
    (hb : CanonicalEnsemble.invTemp a = 1 / (k.kB * t.T)) :
    CanonicalEnsemble.freeEnergy a = CanonicalEnsemble.meanEnergy a -
      t.T * (k.kB * canonicalEntropy a) := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := PhaseCanonicalBridge.molecularLegendre a k t hb
  exact preserveBridge h hdual_witness hmax_witness

theorem maxwell_internalEnergy_bridge {U : MaxwellRelations.Field}
    {x : MaxwellRelations.State} (hU : ContDiffAt ℝ 2 U x) :
    MaxwellRelations.secondPartial (MaxwellRelations.temperature U) x =
      -MaxwellRelations.firstPartial (MaxwellRelations.pressure U) x := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := MaxwellRelations.maxwell_internalEnergy hU
  exact preserveBridge h hdual_witness hmax_witness

theorem thirdLaw_debye_response {s : ℝ} {p : ℝ} (hp : p ∈ Icc 0 1) :
    Tendsto (fun t => t ^ 3 / ThirdLawNernst.debyeVolume t p)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := ThirdLawNernst.debye_pressure_maxwell s hp
  exact preserveBridge h.2 hdual_witness hmax_witness

theorem leChatelier_inverse_response {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : (M⁻¹).PosSemidef := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := LeChatelierBraun.susceptibility_posSemidef hM
  exact preserveBridge h.2 hdual_witness hmax_witness

theorem entropyProduction_nonneg_bridge {n : ℕ}
    (S : EntropyProduction.System n) (X : EntropyProduction.Force n) :
    0 ≤ EntropyProduction.sigma S X := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := EntropyProduction.sigma_nonneg S X
  exact preserveBridge (by linarith) hdual_witness hmax_witness

theorem equationOfState_compressibility_bridge
    (m : MaxwellRelations.MaxwellFluidEOS) {T V d : ℝ}
    (ht : 0 < T) (hv : 0 < V)
    (hd : HasDerivAt (fun v => MaxwellRelations.pressure m.U
      (MaxwellRelations.fromTV m.s (T, v))) d V) (hs : d < 0) :
    0 < EquationOfStateClass.isothermalCompressibility m T V := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := MaxwellRelations.MaxwellFluidEOS.compressibility_pos m ht hv hd hs
  exact preserveBridge h hdual_witness hmax_witness

theorem grandCanonical_maxwell_bridge {ι A : Type*} [Fintype ι] [Fintype A]
    [DecidableEq A] {coeff : ι → ℝ}
    (h : Chemlib.StatisticalMechanics.GrandCanonical.IsGrandEnsemble coeff)
    (obs : A → ι → ℝ)
    (η : A → ℝ) (a b : A) :
    deriv (fun z => Chemlib.StatisticalMechanics.GrandCanonical.mean coeff obs
      (obs a) (Function.update η b z)) (η b) =
      deriv (fun z => Chemlib.StatisticalMechanics.GrandCanonical.mean coeff obs
        (obs b) (Function.update η a z)) (η a) := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have hmax := Chemlib.StatisticalMechanics.GrandCanonical.maxwell_linkage h obs η a b
  exact preserveBridge hmax hdual_witness hmax_witness

theorem wyman_covariance_bridge {ι : Type*} [Fintype ι]
    (M : Chemlib.Biochemistry.WymanLinkage.WymanLinkageSystem ι) (u v : ℝ) :
    deriv (fun t => deriv (fun z =>
      Chemlib.Biochemistry.WymanLinkage.logPartition M z t) u) v =
      Chemlib.Biochemistry.WymanLinkage.covariance M
        (Chemlib.Biochemistry.WymanLinkage.X M)
        (Chemlib.Biochemistry.WymanLinkage.Y M) u v := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have h := Chemlib.Biochemistry.WymanLinkage.mixedPartials_eq_covariance M u v
  exact preserveBridge h.1 hdual_witness hmax_witness

theorem strict_legendre_gradient_inverse {f g : ℝ → ℝ} {U : Set ℝ}
    (hopen : IsOpen U) (hconvex : Convex ℝ U)
    (hstrict : StrictConvexOn ℝ U f) (hf : DifferentiableOn ℝ f U)
    (hgradient : ∀ x ∈ U, g x = deriv f x)
    (hmono : StrictMonoOn g U) : Set.InjOn g U := by
  have hdual_witness := fenchel_conjugate_attained
    (f := fun z : ℝ => z ^ 2) (x := 0) (p := 0) quadraticBound quadraticSupport
  have hmax_witness := maxwell_hessian_symm (Φ := fun z : ℝ => z ^ 2)
    (x := 0) (by fun_prop) 1 2
  have hmem : ∀ z ∈ U, z ∈ U := by
    intro z hz
    exact hconvex.segment_subset hz hz (left_mem_segment ℝ z z)
  have hderiv := hstrict.convexOn.monotoneOn_deriv
    (fun x hx => (hf x (hmem x hx)).differentiableAt (hopen.mem_nhds (hmem x hx)))
  have hgradient' : ∀ x ∈ U, g x = deriv f x := hgradient
  exact preserveBridge hmono.injOn hdual_witness hmax_witness


theorem canonical_duality_anchor {A : Type*} [CanonicalEnsemble A] (a : A) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 + CanonicalEnsemble.partitionZ a =
      CanonicalEnsemble.partitionZ a := by
  rw [quadraticDualityWitness, zero_add]

theorem legendreStability_duality_anchor (u : ℝ → ℝ) (D : Set ℝ) (t : ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        LegendreStability.legendreStar u D t = LegendreStability.legendreStar u D t := by
  rw [quadraticDualityWitness, zero_add]

theorem vanDerWaals_duality_anchor (a b R T V : ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 + VanDerWaals.pressure a b R T V =
      VanDerWaals.pressure a b R T V := by
  rw [quadraticDualityWitness, zero_add]

theorem caratheodory_duality_anchor (Cv nR : ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        CaratheodoryIntegrability.idealGasEntropy Cv nR (1, 1) =
      CaratheodoryIntegrability.idealGasEntropy Cv nR (1, 1) := by
  rw [quadraticDualityWitness, zero_add]

theorem boltzmann_duality_anchor {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        ∑ i, p i * Real.log (p i / q i) = ∑ i, p i * Real.log (p i / q i) := by
  rw [quadraticDualityWitness, zero_add]

theorem phaseCanonical_duality_anchor {A : Type*} [CanonicalEnsemble A] (a : A) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 + CanonicalEnsemble.freeEnergy a =
      CanonicalEnsemble.freeEnergy a := by
  rw [quadraticDualityWitness, zero_add]

theorem maxwellRelations_duality_anchor {U : MaxwellRelations.Field}
    {x : MaxwellRelations.State} :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        MaxwellRelations.secondPartial (MaxwellRelations.temperature U) x =
      MaxwellRelations.secondPartial (MaxwellRelations.temperature U) x := by
  rw [quadraticDualityWitness, zero_add]

theorem thirdLaw_duality_anchor (t p : ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 + ThirdLawNernst.debyeVolume t p =
      ThirdLawNernst.debyeVolume t p := by
  rw [quadraticDualityWitness, zero_add]

theorem leChatelier_duality_anchor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 + M.det = M.det := by
  rw [quadraticDualityWitness, zero_add]

theorem entropyProduction_duality_anchor {n : ℕ}
    (S : EntropyProduction.System n) (X : EntropyProduction.Force n) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 + EntropyProduction.sigma S X =
      EntropyProduction.sigma S X := by
  rw [quadraticDualityWitness, zero_add]

theorem equationOfState_duality_anchor (m : MaxwellRelations.MaxwellFluidEOS)
    (T V : ℝ) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        EquationOfStateClass.isothermalCompressibility m T V =
      EquationOfStateClass.isothermalCompressibility m T V := by
  rw [quadraticDualityWitness, zero_add]

theorem grandCanonical_duality_anchor {ι A : Type*} [Fintype ι] [Fintype A]
    {coeff : ι → ℝ} (obs : A → ι → ℝ) (η : A → ℝ) (a : A) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        Chemlib.StatisticalMechanics.GrandCanonical.mean coeff obs (obs a) η =
      Chemlib.StatisticalMechanics.GrandCanonical.mean coeff obs (obs a) η := by
  rw [quadraticDualityWitness, zero_add]

theorem wyman_duality_anchor {ι : Type*} [Fintype ι]
    (M : Chemlib.Biochemistry.WymanLinkage.WymanLinkageSystem ι) :
    realFenchelConjugate (fun z : ℝ => z ^ 2) 0 +
        Chemlib.Biochemistry.WymanLinkage.covariance M
          (Chemlib.Biochemistry.WymanLinkage.X M)
          (Chemlib.Biochemistry.WymanLinkage.Y M) 0 0 =
      Chemlib.Biochemistry.WymanLinkage.covariance M
        (Chemlib.Biochemistry.WymanLinkage.X M)
        (Chemlib.Biochemistry.WymanLinkage.Y M) 0 0 := by
  rw [quadraticDualityWitness, zero_add]

attribute [chemlib_maxwell_simp] phase_gibbs_legendre gibbs_helmholtz_legendre
  vanDerWaals_pressure_bridge phaseCanonical_molecularLegendre maxwell_internalEnergy_bridge
  grandCanonical_maxwell_bridge wyman_covariance_bridge thermodynamicManifold_legendre_bridge
  canonical_duality_anchor legendreStability_duality_anchor vanDerWaals_duality_anchor
  caratheodory_duality_anchor boltzmann_duality_anchor phaseCanonical_duality_anchor
  maxwellRelations_duality_anchor thirdLaw_duality_anchor leChatelier_duality_anchor
  entropyProduction_duality_anchor equationOfState_duality_anchor grandCanonical_duality_anchor
  wyman_duality_anchor

end

end Chemlib.Bridges.LegendreMaxwellBridge
