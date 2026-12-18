/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Kinetics.Network
import Chemlib.Meta.Attributes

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

end ReactionNetwork
end
end Chemlib.Kinetics
