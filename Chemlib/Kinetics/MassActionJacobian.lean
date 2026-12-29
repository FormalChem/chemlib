module

public import Chemlib.Meta.Basic
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Kinetics.RealReactionNetwork
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mass-action Jacobian on the positive orthant

A logarithmic perturbation multiplies just one concentration by exp(t).
The derivative of the logarithm of a positive flux along this path is its order.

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

noncomputable section

namespace Chemlib.Kinetics

open Finset Chemlib.Foundations.Units

variable {S C R : Type*} [Fintype S] {x : S → ℝ}

namespace ReactionNetworkR

variable (N : ReactionNetworkR S C R) (k : Rates R)

/-- Derivative of one channel in concentration coordinates. -/
def fluxDerivative (x : S → ℝ) (r : R) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ j, (N.complexVecR (N.source r) j / x j * N.massActionFluxR k x r) •
    ContinuousLinearMap.proj j

/-- The finite product rule for real powers, including negative orders. -/
theorem hasFDerivAt_massActionFluxR (hx : IsPos x) (r : R) :
    HasFDerivAt (fun z => N.massActionFluxR k z r) (N.fluxDerivative k x r) x := by
  classical
  let y := N.complexVecR (N.source r)
  have h := HasFDerivAt.finsetProd (u := univ) (g := fun i (z : S → ℝ) => z i ^ y i)
    (g' := fun i => (y i * x i ^ (y i - 1)) • ContinuousLinearMap.proj i)
    (x := x) (𝕜 := ℝ) (fun i _ =>
      (hasFDerivAt_apply i x).rpow_const (Or.inl (hx i).ne'))
  apply (h.const_smul (k r)).congr_fderiv
  rw [smul_sum, fluxDerivative]
  apply sum_congr rfl
  intro i _
  rw [smul_smul, smul_smul, Real.rpow_sub_one (hx i).ne']
  congr 1
  change _ = y i / x i * (k r * ∏ j, x j ^ y j)
  rw [← mul_prod_erase _ (fun j => x j ^ y j) (mem_univ i)]
  ring

/-- Partial derivative of a single reaction flux. -/
theorem fluxDerivative_single [DecidableEq S] (x : S → ℝ) (r : R) (j : S) :
    N.fluxDerivative k x r (Pi.single j 1) =
      N.complexVecR (N.source r) j / x j * N.massActionFluxR k x r := by
  simp [fluxDerivative, Pi.single_apply]

/-- Logarithmic flux elasticity is the exact source order. -/
theorem logFlux_elasticity [DecidableEq S] (hx : IsPos x) (r : R)
    (hv : 0 < N.massActionFluxR k x r) (j : S) :
    HasDerivAt (fun t : ℝ => Real.log (N.massActionFluxR k
      (x + (Real.exp t - 1) • (x j • Pi.single j 1)) r)) (N.complexVecR (N.source r) j) 0 := by
  let d : S → ℝ := x j • Pi.single j 1
  let path := fun t : ℝ => x + (Real.exp t - 1) • d
  have hpath : HasDerivAt path d 0 := by
    simpa [path] using (((Real.hasDerivAt_exp 0).sub_const 1).smul_const d).const_add x
  have h := (N.hasFDerivAt_massActionFluxR k hx r).log hv.ne'
  have hp : path 0 = x := by simp [path]
  rw [← hp] at h
  have hd := h.comp_hasDerivAt 0 hpath
  unfold d at hd
  rw [hp, smul_apply, map_smul,
    N.fluxDerivative_single, smul_eq_mul, smul_eq_mul] at hd
  convert hd using 1
  · rfl
  field_simp [(hx j).ne', hv.ne']

variable [Fintype R]

/-- Sum of the rank-one derivatives of the reaction contributions. -/
def massActionJacobian (x : S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ∑ r, (N.fluxDerivative k x r).smulRight (N.rxnVec r)

/-- Exact Fréchet derivative of the generalized velocity field. -/
theorem hasFDerivAt_massActionVFR (hx : IsPos x) :
    HasFDerivAt (N.massActionVFR k) (N.massActionJacobian k x) x :=
  HasFDerivAt.fun_sum (A := fun r z => N.massActionFluxR k z r • N.rxnVec r)
    (fun r _ => (N.hasFDerivAt_massActionFluxR k hx r).smul_const _)

/-- The entry in row i and column j of the actual Fréchet derivative. -/
theorem jacobian_entry [DecidableEq S] (hx : IsPos x) (i j : S) :
    fderiv ℝ (N.massActionVFR k) x (Pi.single j 1) i =
      ∑ r, N.rxnVec r i * (N.complexVecR (N.source r) j / x j) * N.massActionFluxR k x r := by
  rw [(N.hasFDerivAt_massActionVFR k hx).fderiv]
  simp only [massActionJacobian, _root_.sum_apply, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul, fluxDerivative_single]
  exact sum_congr rfl fun r _ => by ring

end ReactionNetworkR

namespace ReactionNetwork

variable [Fintype R] [Fintype C] [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R) (k : Rates R)

/-- Exact derivative of the original polynomial mass-action field. -/
theorem hasFDerivAt_massActionVF (hx : IsPos x) :
    HasFDerivAt (N.massActionVF k) (N.toRealNetwork.massActionJacobian k x) x := by
  rw [← N.massActionVFR_eq_massActionVF]
  exact N.toRealNetwork.hasFDerivAt_massActionVFR k hx

/-- Natural multiplicities in the Jacobian of the original vector field. -/
theorem massActionVF_jacobian_entry (hx : IsPos x) (i j : S) :
    fderiv ℝ (N.massActionVF k) x (Pi.single j 1) i =
      ∑ r, N.rxnVec r i * ((N.complexVec (N.source r) j : ℝ) / x j) *
        (k r * monomial (N.complexVec (N.source r)) x) := by
  rw [← N.massActionVFR_eq_massActionVF, N.toRealNetwork.jacobian_entry k hx]
  simp only [N.massActionFluxR_ofNatNetwork, N.toRealNetwork_rxnVec]
  rfl

/-- The logarithmic elasticity of a positive polynomial channel is its multiplicity. -/
theorem logFlux_elasticity (hx : IsPos x) (r : R)
    (hv : 0 < k r * monomial (N.complexVec (N.source r)) x) (j : S) :
    HasDerivAt (fun t : ℝ => Real.log (k r * monomial (N.complexVec (N.source r))
      (x + (Real.exp t - 1) • (x j • Pi.single j 1)))) (N.complexVec (N.source r) j : ℝ) 0 := by
  have pos : 0 < N.toRealNetwork.massActionFluxR k x r := by
    rwa [N.massActionFluxR_ofNatNetwork]
  have h := N.toRealNetwork.logFlux_elasticity k hx r pos j
  simp only [N.massActionFluxR_ofNatNetwork] at h
  exact h

end ReactionNetwork

/-- Sensitivity per unit concentration equals the activity derivative divided by the
reference concentration. The physical rate is evaluated at the same standard state. -/
theorem ReactionNetworkR.rate_sensitivity [DecidableEq S] (N : ReactionNetworkR S C R)
    (k : R → Quantity ReactionRate) (c : S → Quantity Concentration)
    (ref : Quantity Concentration) (hc : ∀ i, 0 < c i) (hr : 0 < ref) (r : R) (j : S) :
    fderiv ℝ (fun z => N.massActionFluxR (fun e => (k e).value) z r)
        (fun i => (c i).value / ref.value) (Pi.single j 1) / ref.value =
      N.complexVecR (N.source r) j * (N.channelRate k c ref r / c j).value := by
  have hx : IsPos (fun i => (c i).value / ref.value) := fun i => div_pos (hc i) hr
  rw [(N.hasFDerivAt_massActionFluxR _ hx r).fderiv, N.fluxDerivative_single,
    Quantity.div_value, N.channelRate_value]
  have h : 0 < ref.value := hr
  field_simp

end Chemlib.Kinetics

end

noncomputable section

namespace Chemlib.Kinetics.ReactionNetwork

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics.ReactionNetworkSystem

variable {M S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem M S] (m : M)

/-- Every positive state has well-defined logarithmic channel elasticities. -/
theorem system_elasticity {x : S → ℝ} (hx : IsPos x) (r : ReactionLabel m) (j : S) :
    HasDerivAt (fun t : ℝ => Real.log (massActionFlux m
      (x + (Real.exp t - 1) • (x j • Pi.single j 1)) r))
      ((toNetwork m).complexVec ((toNetwork m).source r) j : ℝ) 0 :=
  (toNetwork m).logFlux_elasticity (rateConst m) hx r (massActionFlux_pos m hx r) j

/-- Frequency multiplying the reaction order in a Jacobian entry. -/
def specificFlux
    (v : Quantity ReactionRate) (c : Quantity Concentration) :
    Quantity Frequency :=
  Quantity.cast (by dim_eq) (v / c)

/-- SI value of the frequency multiplying the reaction order in a jacobian entry. -/
@[chemlib_simp] theorem specificFlux_value
    (v : Quantity ReactionRate) (c : Quantity Concentration) :
    (specificFlux v c).value =
      v.value / c.value := rfl

/-- The formula commutes with coherent unit conversion. -/
@[chemlib_simp] theorem toUnits_specificFlux (u : UnitScale)
    (v : Quantity ReactionRate) (c : Quantity Concentration) :
    toUnits u (specificFlux v c) =
      toUnits u v / toUnits u c := by
  unfold specificFlux
  chemlib_units

end Chemlib.Kinetics.ReactionNetwork

end

set_option linter.hashCommand false in
#lint only docBlame
