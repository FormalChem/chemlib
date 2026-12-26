/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.GibbsHelmholtz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Chemical equilibrium: mass action and the van 't Hoff equation

Reference: Atkins & de Paula, *Physical Chemistry*, 10th ed. (2014), Ch. 6.

The reaction quotient determines the sign of the reaction Gibbs energy. For a finite
network, the Gibbs–Duhem relation identifies stationarity with mass action in each
reaction direction. The van 't Hoff equation describes the temperature dependence
of the equilibrium constant.

## ModelAssumptions

- **Premise structure**: The scalar laws use explicit hypotheses or a `ThermalState`.
- **Physical idealizations**: Chemical potentials obey `μ_i = μ°_i + R T ln a_i`.
- **Validity regime**: Activities are positive. The sign law requires positive `R` and `T`.
  The network differential assumes Gibbs–Duhem in every extent direction.
- **Failure modes**: A vanishing `R * T` invalidates logarithmic inversion. Dependent
  reaction directions can prevent uniqueness of stationary extents.
- **Regime-independent results**: The reaction quotient is positive for positive activities.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.ChemicalEquilibrium

open Chemlib.Thermodynamics.MaxwellRelations
open Chemlib.Thermodynamics.GibbsHelmholtz
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## Part 1. Reaction Gibbs energy and reaction quotient -/

/-- The reaction quotient `Q = ∏ a_i^{ν_i}` with real exponents. -/
def reactionQuotient (a ν : ι → ℝ) : ℝ := ∏ i, a i ^ ν i

theorem reactionQuotient_pos (a ν : ι → ℝ) (ha : ∀ i, 0 < a i) :
    0 < reactionQuotient a ν :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _

theorem log_reactionQuotient (a ν : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Real.log (reactionQuotient a ν) = ∑ i, ν i * Real.log (a i) := by
  rw [reactionQuotient, Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha i) (ν i)).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (ha i) (ν i)

/-- Reaction Gibbs energy `Δ_r G = ∑ ν_i μ_i` with `μ_i = μ°_i + R T ln a_i`. -/
def reactionGibbs (ν μ0 a : ι → ℝ) (R T : ℝ) : ℝ :=
  ∑ i, ν i * (μ0 i + R * T * Real.log (a i))

/-- Standard reaction Gibbs energy `Δ_r G° = ∑ ν_i μ°_i`. -/
def standardReactionGibbs (ν μ0 : ι → ℝ) : ℝ := ∑ i, ν i * μ0 i

/-- `Δ_r G = Δ_r G° + R T ln Q`. -/
theorem reactionGibbs_eq (ν μ0 a : ι → ℝ) (R T : ℝ) (ha : ∀ i, 0 < a i) :
    reactionGibbs ν μ0 a R T
      = standardReactionGibbs ν μ0 + R * T * Real.log (reactionQuotient a ν) := by
  rw [reactionGibbs, standardReactionGibbs, log_reactionQuotient a ν ha, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Part 2. Equilibrium constant and the sign law -/

/-- The equilibrium constant `K = exp(−Δ_r G°/(R T))`. -/
def equilibriumConstant (ΔG0 R T : ℝ) : ℝ := Real.exp (-ΔG0 / (R * T))

theorem equilibriumConstant_pos (ΔG0 R T : ℝ) : 0 < equilibriumConstant ΔG0 R T :=
  Real.exp_pos _

theorem log_equilibriumConstant (ΔG0 R T : ℝ) :
    Real.log (equilibriumConstant ΔG0 R T) = -ΔG0 / (R * T) := by
  rw [equilibriumConstant, Real.log_exp]

/-- `Δ_r G° = −R T ln K`. -/
theorem standardReactionGibbs_eq_neg_RT_mul_log_K (ν μ0 : ι → ℝ) (R T : ℝ) (hRT : R * T ≠ 0) :
    standardReactionGibbs ν μ0
      = -(R * T) * Real.log (equilibriumConstant (standardReactionGibbs ν μ0) R T) := by
  rw [log_equilibriumConstant, mul_comm, div_mul_eq_mul_div, neg_mul_neg, mul_div_assoc,
    div_self hRT, mul_one]

/-- `Δ_r G = R T (ln Q − ln K)`, the master identity behind the sign law. -/
theorem reactionGibbs_eq_RT_mul_log_ratio (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hRT : R * T ≠ 0) :
    reactionGibbs ν μ0 a R T
      = R * T * (Real.log (reactionQuotient a ν)
          - Real.log (equilibriumConstant (standardReactionGibbs ν μ0) R T)) := by
  rw [reactionGibbs_eq ν μ0 a R T ha, log_equilibriumConstant, mul_sub, ← mul_div_assoc,
    mul_comm (R * T) (-standardReactionGibbs ν μ0), mul_div_assoc, div_self hRT, mul_one,
    sub_neg_eq_add, add_comm]

/-- Equilibrium condition: `Δ_r G = 0 ↔ Q = K`. -/
theorem reactionGibbs_eq_zero_iff (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    reactionGibbs ν μ0 a R T = 0 ↔
      reactionQuotient a ν = equilibriumConstant (standardReactionGibbs ν μ0) R T := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  rw [reactionGibbs_eq_RT_mul_log_ratio ν μ0 a R T ha hRT, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hRT
    · exact Real.log_injOn_pos (Set.mem_Ioi.2 (reactionQuotient_pos a ν ha))
        (Set.mem_Ioi.2 (equilibriumConstant_pos _ R T)) (sub_eq_zero.1 h)
  · intro h; right; rw [h, sub_self]

/-- Forward spontaneity: `Δ_r G < 0 ↔ Q < K`. -/
theorem reactionGibbs_neg_iff (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    reactionGibbs ν μ0 a R T < 0 ↔
      reactionQuotient a ν < equilibriumConstant (standardReactionGibbs ν μ0) R T := by
  have hRTpos : 0 < R * T := mul_pos hR hT
  rw [reactionGibbs_eq_RT_mul_log_ratio ν μ0 a R T ha hRTpos.ne',
    ← Real.log_lt_log_iff (reactionQuotient_pos a ν ha) (equilibriumConstant_pos _ R T)]
  constructor
  · intro h; by_contra hc; rw [not_lt] at hc
    nlinarith [mul_nonneg hRTpos.le (sub_nonneg.2 hc)]
  · intro h; nlinarith [mul_pos hRTpos (sub_pos.2 h)]

/-- Reverse spontaneity: `Δ_r G > 0 ↔ Q > K`. -/
theorem reactionGibbs_pos_iff (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    0 < reactionGibbs ν μ0 a R T ↔
      equilibriumConstant (standardReactionGibbs ν μ0) R T < reactionQuotient a ν := by
  have hRTpos : 0 < R * T := mul_pos hR hT
  rw [reactionGibbs_eq_RT_mul_log_ratio ν μ0 a R T ha hRTpos.ne',
    ← Real.log_lt_log_iff (equilibriumConstant_pos _ R T) (reactionQuotient_pos a ν ha)]
  constructor
  · intro h; by_contra hc; rw [not_lt] at hc
    nlinarith [mul_nonneg hRTpos.le (sub_nonneg.2 hc)]
  · intro h; nlinarith [mul_pos hRTpos (sub_pos.2 h)]

/-! ## Finite reaction networks at fixed temperature and pressure -/

section Network

variable {m : ℕ}

/-- The inventory of species i after advancing every reaction by its extent. -/
def networkMoles (n0 : ι → ℝ) (ν : ι → Fin m → ℝ) (i : ι) (ξ : Fin m → ℝ) : ℝ :=
  n0 i + ∑ r, ν i r * ξ r

/-- Total Gibbs energy for activities that may depend on the whole extent vector. -/
def networkGibbs (n0 μ0 : ι → ℝ) (ν : ι → Fin m → ℝ) (a : ι → (Fin m → ℝ) → ℝ)
    (R T : ℝ) (ξ : Fin m → ℝ) : ℝ :=
  ∑ i, networkMoles n0 ν i ξ * (μ0 i + R * T * Real.log (a i ξ))

/-- The Gibbs–Duhem relation cancels the composition derivative of the potentials.
The remaining differential pairs each reaction Gibbs energy with its extent increment. -/
theorem networkGibbs_fderiv (n0 μ0 : ι → ℝ) (ν : ι → Fin m → ℝ)
    (a : ι → (Fin m → ℝ) → ℝ) (R T : ℝ) (ξ : Fin m → ℝ)
    (ha : ∀ i, 0 < a i ξ) (hd : ∀ i, DifferentiableAt ℝ (a i) ξ)
    (hGD : ∀ v, ∑ i, networkMoles n0 ν i ξ *
      fderiv ℝ (fun x => Real.log (a i x)) ξ v = 0) (v : Fin m → ℝ) :
    fderiv ℝ (networkGibbs n0 μ0 ν a R T) ξ v =
      ∑ r, reactionGibbs (fun i => ν i r) μ0 (fun i => a i ξ) R T * v r := by
  have hn (i : ι) : HasFDerivAt (networkMoles n0 ν i)
      (∑ r, ν i r • (ContinuousLinearMap.proj r : (Fin m → ℝ) →L[ℝ] ℝ)) ξ := by
    apply HasFDerivAt.const_add
    exact HasFDerivAt.fun_sum fun r _ => (hasFDerivAt_apply r ξ).const_mul (ν i r)
  have hl (i : ι) := ((hd i).hasFDerivAt.log (ha i).ne').differentiableAt.hasFDerivAt
  have hG := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hn i).fun_mul (((hl i).const_mul (R * T)).const_add (μ0 i))
  unfold networkGibbs
  rw [hG.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Finset.sum_add_distrib]
  conv_rhs =>
    unfold reactionGibbs
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  calc
    _ = R * T * (∑ i, networkMoles n0 ν i ξ * fderiv ℝ (fun x => Real.log (a i x)) ξ v) +
        ∑ i, ∑ r, ν i r * (μ0 i + R * T * Real.log (a i ξ)) * v r := by
      rw [Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by rw [hGD v, mul_zero, zero_add]

/-- Vanishing of the full differential is equivalent to zero reaction Gibbs
energy for each column of the stoichiometric matrix, in turn equivalent to
simultaneous mass action. No independence of the columns is needed. -/
theorem network_stationary_iff_mass_action (n0 μ0 : ι → ℝ) (ν : ι → Fin m → ℝ)
    (a : ι → (Fin m → ℝ) → ℝ) {R T : ℝ} (ξ : Fin m → ℝ)
    (hR : 0 < R) (hT : 0 < T) (ha : ∀ i, 0 < a i ξ)
    (hd : ∀ i, DifferentiableAt ℝ (a i) ξ)
    (hGD : ∀ v, ∑ i, networkMoles n0 ν i ξ *
      fderiv ℝ (fun x => Real.log (a i x)) ξ v = 0) :
    (fderiv ℝ (networkGibbs n0 μ0 ν a R T) ξ = 0 ↔
      ∀ r, reactionGibbs (fun i => ν i r) μ0 (fun i => a i ξ) R T = 0) ∧
    ((∀ r, reactionGibbs (fun i => ν i r) μ0 (fun i => a i ξ) R T = 0) ↔
      ∀ r, reactionQuotient (fun i => a i ξ) (fun i => ν i r) =
        equilibriumConstant (standardReactionGibbs (fun i => ν i r) μ0) R T) := by
  have df := networkGibbs_fderiv n0 μ0 ν a R T ξ ha hd hGD
  refine ⟨⟨?_, ?_⟩, forall_congr' fun r => reactionGibbs_eq_zero_iff _ _ _ _ _ ha hR hT⟩
  · intro h r
    have he := df (Pi.single r 1)
    rw [h] at he
    simpa [Pi.single_apply] using he.symm
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    rw [df]
    simp [h]

end Network

/-! ## van 't Hoff equation, reusing `GibbsHelmholtz` -/

/-- The equilibrium constant along a temperature path at fixed pressure `P`,
`K(t) = exp(−(G_products(t) − G_reactants(t))/(R t))`, where `G_•` are the standard-state Gibbs
inventories of the products and reactants. -/
def vanTHoffConstant (Up Ur : Field) (qp qr : State → State) (R P t : ℝ) : ℝ :=
  equilibriumConstant (gibbs Up qp (t, P) - gibbs Ur qr (t, P)) R t

/-- **van 't Hoff equation** `d(ln K)/dT = Δ_r H°/(R T²)`, obtained by genuinely reusing the
Gibbs–Helmholtz law `GibbsHelmholtz.van_t_hoff`. The reaction enthalpy is the difference of the
product and reactant enthalpies `enthalpyTP`. -/
theorem vanTHoff {Up Ur : Field} {qp qr : State → State} {z : State}
    (hp : GibbsAt Up qp z) (hr : GibbsAt Ur qr z) (hT : z.1 ≠ 0) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun t => Real.log (vanTHoffConstant Up Ur qp qr R z.2 t))
      ((enthalpyTP Up qp z - enthalpyTP Ur qr z) / (R * z.1 ^ 2)) z.1 := by
  have heq : ∀ᶠ t in 𝓝 z.1, gibbs Up qp (t, z.2) - gibbs Ur qr (t, z.2)
      = -R * t * Real.log (vanTHoffConstant Up Ur qp qr R z.2 t) := by
    filter_upwards [eventually_ne_nhds hT] with t ht
    rw [vanTHoffConstant, log_equilibriumConstant]
    field_simp
  exact van_t_hoff hp hr hT hR
    (K := fun t => ⟨vanTHoffConstant Up Ur qp qr R z.2 t, Real.exp_pos _⟩) heq

/-- Sign of van 't Hoff: an endothermic reaction (`Δ_r H° > 0`) has `ln K` increasing in `T`. -/
theorem vanTHoff_pos {Up Ur : Field} {qp qr : State → State} {z : State}
    (hT : z.1 ≠ 0) {R : ℝ} (hR : 0 < R)
    (hendo : 0 < enthalpyTP Up qp z - enthalpyTP Ur qr z) :
    0 < (enthalpyTP Up qp z - enthalpyTP Ur qr z) / (R * z.1 ^ 2) :=
  div_pos hendo (by positivity)

open Chemlib.Foundations.Premises

/-- Mass action at a prescribed positive thermal state. -/
theorem reactionGibbs_eq_zero_iff_at (s : ThermalState) (ν μ0 a : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    reactionGibbs ν μ0 a s.R s.T = 0 ↔
      reactionQuotient a ν = equilibriumConstant (standardReactionGibbs ν μ0) s.R s.T :=
  reactionGibbs_eq_zero_iff ν μ0 a s.R s.T ha s.R_pos s.T_pos

/-- Zero standard reaction energy gives unit equilibrium constant. -/
@[chemlib_simp]
theorem equilibriumConstant_zero (s : ThermalState) : equilibriumConstant 0 s.R s.T = 1 := by
  simp [equilibriumConstant]

end

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Reduced reaction Gibbs energy, equal to the logarithm of Q/K under the activity law. -/
noncomputable def reducedGibbs
    (dg : Quantity MolarEnergy) (rt : Quantity MolarEnergy) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (dg / rt)

/-- Evaluate the ratio in SI coordinates. -/
@[chemlib_simp] theorem reducedGibbs_value
    (dg : Quantity MolarEnergy) (rt : Quantity MolarEnergy) :
    (reducedGibbs dg rt).value = dg.value / rt.value := by
  unfold reducedGibbs
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_reducedGibbs (u : UnitScale)
    (dg : Quantity MolarEnergy) (rt : Quantity MolarEnergy) :
    toUnits u (reducedGibbs dg rt) = toUnits u dg / toUnits u rt := by
  unfold reducedGibbs
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem reducedGibbs_recover
    (dg : Quantity MolarEnergy) (rt : Quantity MolarEnergy)
    (h : 0 < rt.value) :
    (reducedGibbs dg rt).value * rt.value = dg.value := by
  rw [reducedGibbs_value]
  have hn : rt.value ≠ 0 := by chemlib_pos
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hn).2
  chemlib_thermo

end ThermoUnits

end Chemlib.Thermodynamics.ChemicalEquilibrium

namespace Chemlib.Thermodynamics.ChemicalEquilibrium

open Chemlib.Foundations

/-- A positive-activity mixture satisfies mass action exactly at zero reaction Gibbs energy. -/
theorem mixture_mass_action {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M)
    (ν : S → ℝ) :
    let b := ChemicalMixture.thermalState m
    reactionGibbs ν (ChemicalMixture.stdChemPot m) (ChemicalMixture.activity m) b.R b.T = 0 ↔
      ChemicalMixture.reactionQuotient m ν =
        equilibriumConstant (ChemicalMixture.standardReactionGibbs m ν) b.R b.T :=
  reactionGibbs_eq_zero_iff _ _ _ _ _ (ChemicalMixture.activity_pos m)
    (ChemicalMixture.thermalState m).R_pos (ChemicalMixture.thermalState m).T_pos

open Chemlib.Meta.MaxwellTactics

variable {G S V μ : Potential} {t p n : ℝ}

/-- Pressure sensitivity of the affinity for a single extent coordinate. -/
theorem affinity_pressure (c : Gibbs G S V μ) (h : MixedPartials (yAmount G) p n t) :
    dY (-μ) t p n = -dN V t p n := by chemlib_maxwell

/-- Thermal sensitivity of affinity equals the reaction entropy. -/
theorem affinity_temperature (c : Gibbs G S V μ) (h : MixedPartials (xAmount G) t n p) :
    dX (-μ) t p n = dN S t p n := by chemlib_maxwell

end Chemlib.Thermodynamics.ChemicalEquilibrium
