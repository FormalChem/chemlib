/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Meta.CRNTactics

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Chemlib.Kinetics.Network
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.QuantityBridge

/-!
# Mass-action rates and balance conditions

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; each statement carries a finite
  reaction network `N : ReactionNetwork S C R` and real rate coefficients `k : R → ℝ`, with
  positivity supplied separately by `PosRates`, `IsPos` or the hypotheses of the statement.
- **Physical idealizations**: Mass action assigns each reaction its rate coefficient times the
  product of the source concentrations raised to the complex multiplicities, and all reactions
  share one species set and one signed complex map.
- **Validity regime**: Finite species, complex and reaction types with decidable equality;
  concentrations are positive wherever equilibrium or a flux comparison is asserted, and the
  monomial exponents are natural multiplicities.
- **Failure modes**: Without positivity the flux comparisons lose their ordering, and vanishing
  rate coefficients collapse the laplacian so that a stationary state need not be isolated.
- **Regime-independent results**: `sum_laplacian` gives a zero total rate-weighted incidence for
  every state, `massActionVF_eq_sum` expands the velocity reaction by reaction, and
  `IsComplexBalanced.isPosEquilibrium` holds for arbitrary coefficients.
-/

@[expose] public section

namespace Chemlib.Kinetics

open scoped BigOperators
noncomputable section

/-- Real rate coefficient assigned to each reaction. -/
abbrev Rates (R : Type*) := R → ℝ

/-- All reaction coefficients are strictly positive. -/
def PosRates {R : Type*} (k : Rates R) : Prop := ∀ r, 0 < k r

/-- Product of species concentrations raised to complex multiplicities. -/
def monomial {S : Type*} [Fintype S] (y : S → ℕ) (x : S → ℝ) : ℝ := ∏ i, x i ^ y i

@[chemlib_simp] theorem monomial_zero {S : Type*} [Fintype S] (x : S → ℝ) :
    monomial (0 : S → ℕ) x = 1 := by
  simp [monomial]

@[chemlib_simp] theorem monomial_one {S : Type*} [Fintype S] (y : S → ℕ) :
    monomial y (fun _ => 1) = 1 := by
  simp [monomial]

@[chemlib_simp] theorem monomial_single {S : Type*} [Fintype S] [DecidableEq S]
    (s : S) (n : ℕ) (x : S → ℝ) : monomial (Pi.single s n) x = x s ^ n := by
  rw [monomial, Finset.prod_eq_single s]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, pow_zero]
  · simp

namespace ReactionNetwork

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Linear map multiplying source values by the corresponding rate coefficients. -/
def sourceFluxMap (k : Rates R) : (C → ℝ) →ₗ[ℝ] (R → ℝ) :=
  LinearMap.pi (fun r => k r • LinearMap.proj (φ := fun _ : C => ℝ) (N.source r))

@[chemlib_simp] theorem sourceFluxMap_apply (k : Rates R) (z : C → ℝ) (r : R) :
    N.sourceFluxMap k z r = k r * z (N.source r) := rfl

/-- Incidence map applied to rate-weighted source values. -/
def laplacian (k : Rates R) := N.incidenceMap.comp (N.sourceFluxMap k)

theorem sum_laplacian (k : Rates R) (z : C → ℝ) : ∑ c, N.laplacian k z c = 0 :=
  N.sum_incidenceMap (N.sourceFluxMap k z)

/-- Species velocity obtained by applying the complex map to net complex fluxes. -/
def massActionVF (k : Rates R) (x : S → ℝ) :=
  N.complexMap (N.laplacian k (fun c => monomial (N.complexVec c) x))

theorem massActionVF_eq_sum (k : Rates R) (x : S → ℝ) :
    N.massActionVF k x = ∑ r, (k r * monomial (N.complexVec (N.source r)) x) • N.rxnVec r := by
  change N.complexMap (∑ r, (k r * monomial (N.complexVec (N.source r)) x) •
    N.incidenceColumn r) = _
  simp

theorem massActionVF_apply (k : Rates R) (x : S → ℝ) (i : S) :
    N.massActionVF k x i = ∑ r, k r * monomial (N.complexVec (N.source r)) x * N.rxnVec r i := by
  simp [massActionVF_eq_sum, Finset.sum_apply]

/-- Positive state with zero species velocity. -/
def IsPosEquilibrium (k : Rates R) (x : S → ℝ) : Prop := IsPos x ∧ N.massActionVF k x = 0

/-- Positive state with zero net flux at every complex. -/
def IsComplexBalanced (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ N.laplacian k (fun c => monomial (N.complexVec c) x) = 0

theorem IsComplexBalanced.isPosEquilibrium {k : Rates R} {x : S → ℝ}
    (h : N.IsComplexBalanced k x) : N.IsPosEquilibrium k x :=
  ⟨h.1, by simp [massActionVF, h.2]⟩

/-- Total mass-action flux from complex `a` to complex `b`. -/
def pairFlux (k : Rates R) (x : S → ℝ) (a b : C) :=
  ∑ r : R, if N.source r = a ∧ N.target r = b then k r * monomial (N.complexVec a) x else 0

/-- Detailed balance of the induced complex-pair fluxes (parallel channels add). -/
def IsDetailedBalanced (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ ∀ a b, N.pairFlux k x a b = N.pairFlux k x b a

/-- Microscopic detailed balance when reverse channels have specified labels. -/
def IsChannelDetailedBalanced (rev : R → R) (k : Rates R) (x : S → ℝ) : Prop :=
  IsPos x ∧ Function.Involutive rev ∧ ∀ r, N.source (rev r) = N.target r ∧
    N.target (rev r) = N.source r ∧ k r * monomial (N.complexVec (N.source r)) x =
      k (rev r) * monomial (N.complexVec (N.target r)) x

/-- Freeze the surviving species before evaluating mass action in the embedded network. -/
def embeddedRates (σ : Finset S) (k : Rates R) (b : {i : S // i ∉ σ} → ℝ) : Rates R :=
  fun r => k r * ∏ i, b i ^ N.complexVec (N.source r) i.val

/-- Product activities divided by reactant activities for one oriented channel. -/
def channelQuotient (x : S → ℝ) (r : R) : ℝ :=
  monomial (N.complexVec (N.target r)) x / monomial (N.complexVec (N.source r)) x

/-- Forward minus reverse flux for an elementary step with reverse coefficient kr. -/
def channelNetFlux (x : S → ℝ) (r : R) (kf kr : ℝ) : ℝ :=
  kf * monomial (N.complexVec (N.source r)) x -
    kr * monomial (N.complexVec (N.target r)) x

private theorem activity_pos {x : S → ℝ} (hx : IsPos x) (c : C) :
    0 < monomial (N.complexVec c) x :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

/-- The kinetic imbalance factors into a positive scale and the displacement K − Q. -/
theorem channelNetFlux_factor {x : S → ℝ} (hx : IsPos x) (r : R) (kf : ℝ)
    {kr : ℝ} (hr : 0 < kr) :
    N.channelNetFlux x r kf kr =
      kr * monomial (N.complexVec (N.source r)) x * (kf / kr - N.channelQuotient x r) := by
  unfold channelNetFlux channelQuotient
  field_simp [(N.activity_pos hx (N.source r)).ne']

/-- A reversible elementary step stops precisely at the kinetic equilibrium constant. -/
@[chemlib_simp] theorem channelNetFlux_zero_iff {x : S → ℝ} (hx : IsPos x) (r : R)
    (kf : ℝ) {kr : ℝ} (hr : 0 < kr) :
    N.channelNetFlux x r kf kr = 0 ↔ N.channelQuotient x r = kf / kr := by
  rw [N.channelNetFlux_factor hx r kf hr, mul_eq_zero,
    or_iff_right (mul_pos hr (N.activity_pos hx _)).ne', sub_eq_zero, eq_comm]

/-- For a specified reversal involution, microscopic balance imposes Q = K on every step. -/
theorem channelDetailedBalanced_iff_quotient {x : S → ℝ} (hx : IsPos x)
    {k : Rates R} (hk : PosRates k) {rev : R → R} (hi : Function.Involutive rev)
    (hs : ∀ r, N.source (rev r) = N.target r) :
    N.IsChannelDetailedBalanced rev k x ↔
      ∀ r, N.channelQuotient x r = k r / k (rev r) := by
  constructor
  · intro h r
    exact (N.channelNetFlux_zero_iff hx r _ (hk _)).mp (sub_eq_zero.mpr (h.2.2 r).2.2)
  · intro h
    refine ⟨hx, hi, fun r => ⟨hs r, (hs (rev r)).symm.trans (congrArg N.source (hi r)), ?_⟩⟩
    exact sub_eq_zero.mp ((N.channelNetFlux_zero_iff hx r _ (hk _)).mpr (h r))

/-- Net forward flux and ideal Gibbs affinity RT ln(K/Q) have the same positive direction. -/
theorem channelNetFlux_pos_iff_affinity {x : S → ℝ} (hx : IsPos x) (r : R)
    {kf kr RT : ℝ} (hf : 0 < kf) (hr : 0 < kr) (ht : 0 < RT) :
    0 < N.channelNetFlux x r kf kr ↔
      0 < RT * Real.log (kf / kr / N.channelQuotient x r) := by
  have hq : 0 < N.channelQuotient x r :=
    div_pos (N.activity_pos hx _) (N.activity_pos hx _)
  rw [N.channelNetFlux_factor hx r kf hr,
    mul_pos_iff_of_pos_left (mul_pos hr (N.activity_pos hx _)), sub_pos,
    mul_pos_iff_of_pos_left ht, Real.log_pos_iff (div_pos (div_pos hf hr) hq).le,
    one_lt_div hq]

/-- The flux times the dimensionless affinity is nonnegative even for reverse turnover. -/
theorem channelDissipation_nonneg {x : S → ℝ} (hx : IsPos x) (r : R)
    {kf kr : ℝ} (hf : 0 < kf) (hr : 0 < kr) :
    0 ≤ N.channelNetFlux x r kf kr * Real.log (kf / kr / N.channelQuotient x r) := by
  have h := N.channelNetFlux_pos_iff_affinity hx r hf hr zero_lt_one
  rw [one_mul] at h
  by_cases hp : 0 < N.channelNetFlux x r kf kr
  · exact (mul_pos hp (h.mp hp)).le
  exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hp) (le_of_not_gt (mt h.mpr hp))

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge

/-- Normalizing concentrations by a positive standard gives positive source activities. -/
theorem channelQuotient_pos (c : S → Quantity Concentration) (c₀ : Quantity Concentration)
    (hc : ∀ i, 0 < (c i).value) (h₀ : 0 < c₀.value) (r : R) :
    0 < N.channelQuotient (fun i => (sameDimRatio (c i) c₀).value) r := by
  have hx : IsPos (fun i => (sameDimRatio (c i) c₀).value) := fun i => div_pos (hc i) h₀
  exact div_pos (N.activity_pos hx _) (N.activity_pos hx _)

/-- A first-order source monomial converts a frequency into a volumetric rate. -/
@[chemlib_simp] theorem firstOrderFlux_value (k : Quantity Frequency)
    (c : S → Quantity Concentration) (i : S) :
    (Quantity.cast (e := ReactionRate) (by dim_eq) (k * c i)).value =
      k.value * monomial (Pi.single i 1) (fun j => (c j).value) := by
  rw [monomial_single, pow_one]
  rfl

end ReactionNetwork
end
end Chemlib.Kinetics

namespace Chemlib.Kinetics.MassAction

/-- Reversible dimerization, 2A ⇌ A₂. -/
def dimerMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![-2, 2;
     1, -1]

/-- A strictly positive conserved weighting of the dimer coordinates. -/
theorem dimer_conserved_weights :
    ∃ w : Fin 2 → ℚ, (∀ i, 0 < w i) ∧ ∀ j : Fin 2,
      ∑ i, w i * dimerMatrix i j = 0 := by
  chemlib_crn

/-- A steady flux that uses every dimer channel. -/
theorem dimer_steady_flux :
    ∃ v : Fin 2 → ℚ, (∀ j, 0 < v j) ∧ ∀ i : Fin 2,
      ∑ j, dimerMatrix i j * v j = 0 := by
  chemlib_crn

end Chemlib.Kinetics.MassAction

namespace Chemlib.Kinetics.ReactionNetworkSystem

/-- The class balance is the concrete mass-action velocity, including at the boundary. -/
theorem netFlux_eq_massActionVF {M S : Type*} [Fintype S] [DecidableEq S]
    [ReactionNetworkSystem M S] (m : M) (x : S → ℝ) :
    netFlux m x = (toNetwork m).massActionVF (rateConst m) x := rfl

/-- A balanced model supplies a positive equilibrium of the concrete network. -/
theorem equilibrium_of_balance {M S : Type*} [Fintype S] [DecidableEq S]
    [ReactionNetworkSystem M S] (m : M) {x : S → ℝ} (h : IsComplexBalanced m x) :
    (toNetwork m).IsPosEquilibrium (rateConst m) x :=
  ⟨h.1, (netFlux_eq_massActionVF m x).symm.trans (steady_of_complexBalanced m h)⟩

end Chemlib.Kinetics.ReactionNetworkSystem

noncomputable section

namespace Chemlib.Kinetics

/-- A network with fixed label counts and strictly positive rate coefficients. -/
structure RatedNetwork (S : Type*) [Fintype S] [DecidableEq S] (c r : ℕ) where
  /-- Complexes and reaction endpoints. -/
  network : ReactionNetwork S (Fin c) (Fin r)
  /-- Rate coefficient of each channel. -/
  rates : Rates (Fin r)
  /-- Every channel is active in the positive orthant. -/
  positive : PosRates rates

instance ratedSystem {S : Type*} [Fintype S] [DecidableEq S] {c r : ℕ} :
    ReactionNetworkSystem (RatedNetwork S c r) S where
  complexCount _ := c
  reactionCount _ := r
  toNetwork := RatedNetwork.network
  rateConst := RatedNetwork.rates
  rateConst_pos := RatedNetwork.positive

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S]

/-- The positivity field provides the mass-action positivity predicate. -/
theorem positiveRates [ReactionNetworkSystem N S] (n : N) :
    PosRates (rateConst n) := rateConst_pos n

/-- Channel flux is the rate coefficient times the upstream source monomial. -/
theorem flux_monomial [ReactionNetworkSystem N S] (n : N) (x : S → ℝ)
    (r : Fin (reactionCount n)) :
    massActionFlux n x r =
      rateConst n r * monomial ((toNetwork n).complexVec ((toNetwork n).source r)) x := rfl

/-- Species velocity agrees with the Laplacian formulation. -/
theorem netFlux_massAction [ReactionNetworkSystem N S] (n : N) (x : S → ℝ) :
    netFlux n x = (toNetwork n).massActionVF (rateConst n) x := rfl

/-- Incidence balance is equivalent to vanishing of the complex Laplacian. -/
theorem balanced_iff [ReactionNetworkSystem N S] (n : N) (x : S → ℝ) :
    IsComplexBalanced n x ↔ (toNetwork n).IsComplexBalanced (rateConst n) x := Iff.rfl

end ReactionNetworkSystem

end Chemlib.Kinetics

end
