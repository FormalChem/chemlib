/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Kinetics.ReversibleFirstOrder
public import Chemlib.Kinetics.MassAction
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Bridges.StoichiometricSystemInterface

/-!
# Equilibrium constants from reversible elementary kinetics

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; `RatePair` abbreviates the upstream
  first-order assumptions, so each step supplies one positive forward and one positive reverse
  coefficient.
- **Physical idealizations**: Elementary steps obey mass action at fixed temperature, and
  concentrations are measured relative to the standard concentration, so the equilibrium constant
  entering the logarithm is dimensionless.
- **Validity regime**: Positive concentrations and positive coefficients; a cycle that repeats a
  step or traverses it in reverse is indexed occurrence by occurrence.
- **Failure modes**: A vanishing forward coefficient makes the quotient well defined and equal to
  `0`, so only its positivity and its reading as a standard Gibbs energy through a logarithm fail;
  a vanishing reverse coefficient puts zero in the denominator and leaves the quotient undefined.
  Without detailed balance the quotient identity supplies no thermodynamic potential.
- **Regime-independent results**: `detailed_balance_iff_quotient` is an algebraic equivalence
  between flux equality and the quotient identity for any positive composition.

Reference: K. J. Laidler, *Chemical Kinetics*, 3rd ed. (1987), Ch. 1–2.
-/

@[expose] public section

namespace Chemlib.Kinetics.EquilibriumFromKinetics

noncomputable section
open Filter Topology Thermodynamics
open scoped BigOperators

/-- The upstream first-order model supplies precisely the two positive coefficients. -/
abbrev RatePair := ReversibleFirstOrder.ModelAssumptions

/-- Forward rate coefficient divided by the reverse rate coefficient. -/
def equilibriumConstant (k : RatePair) : ℝ := k.kf / k.kr

private theorem constant_pos (k : RatePair) : 0 < equilibriumConstant k :=
  div_pos k.forward_pos k.reverse_pos

variable {S : Type*} [Fintype S]

private theorem monomial_pos (α : S → ℕ) {c : S → ℝ} (hc : IsPos c) : 0 < monomial α c :=
  Finset.prod_pos fun i _ => pow_pos (hc i) _

/-- The two opposing elementary fluxes agree exactly at the kinetic equilibrium quotient. -/
theorem detailed_balance_iff_quotient (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c) :
    k.kf * monomial α c = k.kr * monomial β c ↔
      ChemicalPotential.reactionQuotientNatRatio c β α = equilibriumConstant k := by
  change _ ↔ monomial β c / monomial α c = equilibriumConstant k
  rw [equilibriumConstant,
      div_eq_div_iff (monomial_pos α hc).ne' k.reverse_pos.ne']
  constructor <;> intro h <;> linarith only [h]

/-- Standard Gibbs energy inferred from a dimensionless equilibrium constant. -/
def standardGibbs (R T K : ℝ) : ℝ := -(R * T) * Real.log K

/-- At kinetic equilibrium, vanishing reaction Gibbs energy determines its standard value. -/
theorem gibbs_at_detailed_balance (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c)
    (h : k.kf * monomial α c = k.kr * monomial β c) (g R T : ℝ) :
    g + R * T * Real.log (ChemicalPotential.reactionQuotientNatRatio c β α) = 0 ↔
      g = -(R * T) * Real.log (k.kf / k.kr) := by
  rw [(detailed_balance_iff_quotient k α β hc).mp h, equilibriumConstant]
  constructor <;> intro he <;> linarith only [he]

/-- With the kinetic standard energy, zero reaction Gibbs energy characterizes balanced fluxes. -/
theorem zero_gibbs_iff_detailed_balance (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    standardGibbs R T (equilibriumConstant k) +
        R * T * Real.log (ChemicalPotential.reactionQuotientNatRatio c β α) = 0 ↔
      k.kf * monomial α c = k.kr * monomial β c := by
  have hQ : 0 < ChemicalPotential.reactionQuotientNatRatio c β α :=
    div_pos (monomial_pos β hc) (monomial_pos α hc)
  rw [detailed_balance_iff_quotient k α β hc, standardGibbs, neg_mul, neg_add_eq_zero,
    mul_right_inj' (mul_pos hR hT).ne']
  constructor
  · intro h
    simpa [Real.exp_log hQ, Real.exp_log (constant_pos k)] using congrArg Real.exp h.symm
  · intro h
    rw [h]

/-- All three comparisons of the rates, the equilibrium constant, and the Gibbs energy. -/
theorem gibbs_sign_trichotomy (k : RatePair) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    let K := equilibriumConstant k
    let g := standardGibbs R T K
    ((k.kr < k.kf ↔ 1 < K) ∧ (1 < K ↔ g < 0)) ∧
    ((k.kf = k.kr ↔ K = 1) ∧ (K = 1 ↔ g = 0)) ∧
    ((k.kf < k.kr ↔ K < 1) ∧ (K < 1 ↔ 0 < g)) := by
  dsimp only
  have hp := constant_pos k
  have hRT := mul_pos hR hT
  have hz : Real.log (equilibriumConstant k) = 0 ↔ equilibriumConstant k = 1 :=
    ⟨Real.eq_one_of_pos_of_log_eq_zero hp, fun h => by rw [h, Real.log_one]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [equilibriumConstant, lt_div_iff₀ k.reverse_pos]
  · simp [standardGibbs, neg_mul, mul_pos_iff_of_pos_left hRT, Real.log_pos_iff hp.le]
  · simp [equilibriumConstant, div_eq_iff k.reverse_pos.ne']
  · simp [standardGibbs, hRT.ne', hz]
  · simp [equilibriumConstant, div_lt_iff₀ k.reverse_pos]
  · simp [standardGibbs, neg_mul, mul_neg_iff, hRT, hRT.not_gt, Real.log_neg_iff hp]

/-- Reorient a step by swapping both rate coefficients. -/
def reversed (k : RatePair) : RatePair := ⟨k.kr, k.kf, k.reverse_pos, k.forward_pos⟩

/-- Reversal inverts the equilibrium constant and negates standard Gibbs energy. -/
theorem reversal (k : RatePair) (R T : ℝ) :
    equilibriumConstant (reversed k) = (equilibriumConstant k)⁻¹ ∧
    standardGibbs R T (equilibriumConstant (reversed k)) = -standardGibbs R T
        (equilibriumConstant k) := by
  have hk : equilibriumConstant (reversed k) = (equilibriumConstant k)⁻¹ := by
    simp [equilibriumConstant, reversed]
  exact ⟨hk, by rw [hk, standardGibbs, standardGibbs, Real.log_inv]; ring⟩

variable {M : Type*} [Fintype M]

private theorem product_monomials (α : M → S → ℕ) (c : S → ℝ) :
    ∏ m, ∏ i, c i ^ α m i = ∏ i, c i ^ (∑ m, α m i) := by
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]

/-- The quotient of the summed reaction is the product of its step quotients. -/
theorem composite_quotient (α β : M → S → ℕ) (c : S → ℝ) :
    ChemicalPotential.reactionQuotientNatRatio c (fun i => ∑ m, β m i) (fun i => ∑ m, α m i) =
      ∏ m, ChemicalPotential.reactionQuotientNatRatio c (β m) (α m) := by
  simp only [ChemicalPotential.reactionQuotientNatRatio, Finset.prod_div_distrib,
    product_monomials]

/-- At common detailed balance the composite constant multiplies and standard energies add. -/
theorem composite_equilibrium (k : M → RatePair) (α β : M → S → ℕ) {c : S → ℝ} (hc : IsPos c)
    (h : ∀ m, (k m).kf * monomial (α m) c = (k m).kr * monomial (β m) c) (R T : ℝ) :
    let K := ChemicalPotential.reactionQuotientNatRatio c
      (fun i => ∑ m, β m i) (fun i => ∑ m, α m i)
    K = ∏ m, equilibriumConstant (k m) ∧
      standardGibbs R T K = ∑ m, standardGibbs R T (equilibriumConstant (k m)) := by
  dsimp only
  have hk m := (detailed_balance_iff_quotient (k m) (α m) (β m) hc).mp (h m)
  rw [composite_quotient]
  simp only [hk, true_and, standardGibbs]
  rw [Real.log_prod (fun m _ => (constant_pos (k m)).ne'), Finset.mul_sum]

/-- Stoichiometric closure cancels all concentration factors in the product of balanced fluxes. -/
theorem wegscheider_lewis (k : M → RatePair) (α β : M → S → ℕ) {c : S → ℝ} (hc : IsPos c)
    (h : ∀ m, (k m).kf * monomial (α m) c = (k m).kr * monomial (β m) c)
    (closed : ∀ i, ∑ m, α m i = ∑ m, β m i) :
    (∏ m, (k m).kf) = (∏ m, (k m).kr) ∧ (∏ m, equilibriumConstant (k m)) = 1 := by
  have hk m := (detailed_balance_iff_quotient (k m) (α m) (β m) hc).mp (h m)
  have hp : (∏ m, equilibriumConstant (k m)) = 1 := by
    apply Real.eq_one_of_pos_of_log_eq_zero (Finset.prod_pos fun m _ => constant_pos (k m))
    simp_rw [← hk, ← composite_quotient]
    rw [ChemicalPotential.log_reactionQuotientNatRatio _ _ _ hc]
    simp [closed]
  refine ⟨?_, hp⟩
  simpa only [equilibriumConstant, Finset.prod_div_distrib,
    div_eq_iff (Finset.prod_ne_zero_iff.mpr fun m _ => (k m).reverse_pos.ne'), one_mul] using hp

/-- A positive detailed-balanced triangle exists precisely under the oriented product condition.
The constructive direction chooses the concentration of A as the unit of concentration. -/
theorem triangle_detailed_balance_iff (ab bc ca : RatePair) :
    (∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      ab.kf * a = ab.kr * b ∧ bc.kf * b = bc.kr * c ∧ ca.kf * c = ca.kr * a) ↔
      ab.kf * bc.kf * ca.kf = ab.kr * bc.kr * ca.kr := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩
    apply mul_right_cancel₀ (mul_pos (mul_pos ha hb) hc).ne'
    calc
      _ = (ab.kf * a) * (bc.kf * b) * (ca.kf * c) := by ring
      _ = _ := by rw [hab, hbc, hca]; ring
  · intro h
    refine ⟨1, equilibriumConstant ab, equilibriumConstant ab * equilibriumConstant bc,
      zero_lt_one, constant_pos ab, mul_pos (constant_pos ab) (constant_pos bc), ?_, ?_, ?_⟩ <;>
      unfold equilibriumConstant <;> field_simp [ab.reverse_pos.ne', bc.reverse_pos.ne']
    linarith only [h]

/-- The signed deviation from the line B = K A decays at the upstream relaxation rate. -/
theorem first_order_balance_decay (k : RatePair) {A B : ℝ → ℝ}
    (h : ReversibleFirstOrder.IsSolution k A B) (t : ℝ) :
    B t - equilibriumConstant k * A t =
      (B 0 - equilibriumConstant k * A 0) * Real.exp (-(k.kf + k.kr) * t) := by
  let e := ReversibleFirstOrder.equilibrium k (A 0 + B 0)
  have he : e.2 = equilibriumConstant k * e.1 := by
    dsimp [e, ReversibleFirstOrder.equilibrium, equilibriumConstant]
    field_simp [k.reverse_pos.ne', (add_pos k.forward_pos k.reverse_pos).ne']
  obtain ⟨hA, hB⟩ := ReversibleFirstOrder.deviation_decay h t
  change A t - e.1 = (A 0 - e.1) * _ at hA
  change B t - e.2 = (B 0 - e.2) * _ at hB
  rw [he] at hB
  linear_combination hB - equilibriumConstant k * hA

/-- At positive conserved total, the first-order solution approaches the kinetic rate ratio. -/
theorem first_order_ratio_tendsto (k : RatePair) {A B : ℝ → ℝ}
    (h : ReversibleFirstOrder.IsSolution k A B) (hC : 0 < A 0 + B 0) :
    Tendsto (fun t => B t / A t) atTop (𝓝 (equilibriumConstant k)) := by
  let e := ReversibleFirstOrder.equilibrium k (A 0 + B 0)
  have he : ReversibleFirstOrder.IsEquilibrium k e.1 e.2 ∧ e.1 + e.2 = A 0 + B 0 :=
    ReversibleFirstOrder.equilibrium_iff.mpr rfl
  have heA : 0 < e.1 := div_pos (mul_pos k.reverse_pos hC) (add_pos k.forward_pos k.reverse_pos)
  obtain ⟨hA, hB⟩ := ReversibleFirstOrder.concentrations_tendsto_equilibrium h
  rw [equilibriumConstant, ← ReversibleFirstOrder.equilibrium_ratio he.1 he.2 hC]
  exact hB.div hA heA.ne'

/-- Reversing an elementary step inverts its equilibrium constant. -/
@[chemlib_simp]
theorem equilibriumConstant_reversed (k : RatePair) :
    equilibriumConstant (reversed k) = (equilibriumConstant k)⁻¹ := by
  rw [equilibriumConstant, equilibriumConstant, inv_div]
  rfl

/-- A faster forward step gives a negative standard Gibbs energy and conversely. -/
theorem standardGibbs_neg_iff (s : Chemlib.Foundations.Premises.ThermalState) (k : RatePair) :
    standardGibbs s.R s.T (equilibriumConstant k) < 0 ↔ k.kr < k.kf := by
  have h := (gibbs_sign_trichotomy k s.R_pos s.T_pos).1
  exact (h.1.trans h.2).symm

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge

/-- Equal-order forward and reverse frequencies give a unit-independent equilibrium ratio. -/
theorem equilibriumConstant_in_units (k : RatePair)
    (u : Chemlib.Foundations.UnitSystems.UnitScale) :
    equilibriumConstant k =
      Chemlib.Foundations.UnitSystems.toUnits u (⟨k.kf⟩ : Quantity Frequency) /
        Chemlib.Foundations.UnitSystems.toUnits u (⟨k.kr⟩ : Quantity Frequency) :=
  sameDimRatio_in_units u (⟨k.kf⟩ : Quantity Frequency) ⟨k.kr⟩

/-- Positive standard activities make the logarithmic equilibrium criterion unambiguous. -/
theorem log_quotient_eq_iff_balance (k : RatePair) (α β : S → ℕ) {c : S → ℝ}
    (hc : IsPos c) :
    Real.log (ChemicalPotential.reactionQuotientNatRatio c β α) =
      Real.log (equilibriumConstant k) ↔ k.kf * monomial α c = k.kr * monomial β c := by
  rw [detailed_balance_iff_quotient k α β hc]
  exact Real.log_injOn_pos.eq_iff (div_pos (monomial_pos β hc) (monomial_pos α hc))
    (constant_pos k)

open Chemlib.Foundations

/-- If each kinetic standard Gibbs energy is a sum of formation potentials, then
the log equilibrium constants cancel around every real stoichiometric cycle. -/
theorem cycle_logConstant_zero {A : Type*} [StoichiometricSystem A S M] (a : A)
    (k : M → RatePair) (s : Premises.ThermalState) (μ : S → ℝ)
    (hg : ∀ r, standardGibbs s.R s.T (equilibriumConstant (k r)) =
      dotProduct (fun i => (StoichiometricSystem.ν a i r : ℝ)) μ)
    (v : M → ℝ) (hv : StoichiometricSystem.change a v = 0) :
    dotProduct (fun r => Real.log (equilibriumConstant (k r))) v = 0 := by
  rw [StoichiometricSystem.balance] at hv
  have h := StoichiometricSystem.cycle_enthalpy_zero a μ hv
  rw [← funext hg] at h
  change dotProduct ((-(s.R * s.T)) •
    (fun r => Real.log (equilibriumConstant (k r)))) v = 0 at h
  rw [smul_dotProduct, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (mul_pos s.R_pos s.T_pos).ne')

/-- Evaluating the pair on activity monomials gives zero affinity exactly at K. -/
theorem affinity_zero_iff_quotient (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c) :
    ReversibleInterface.affinity k (monomial α c, monomial β c) = 0 ↔
      ChemicalPotential.reactionQuotientNatRatio c β α = equilibriumConstant k := by
  rw [← ReversibleInterface.netFlux_eq_zero_iff k (monomial α c, monomial β c)
    (And.intro (monomial_pos α hc) (monomial_pos β hc)),
    ReversibleInterface.netFlux, sub_eq_zero]
  exact detailed_balance_iff_quotient k α β hc

/-- Reversing the two branches twice recovers the original rate pair. -/
@[chemlib_simp] theorem reversed_reversed (k : RatePair) : reversed (reversed k) = k := rfl

end
end Chemlib.Kinetics.EquilibriumFromKinetics
