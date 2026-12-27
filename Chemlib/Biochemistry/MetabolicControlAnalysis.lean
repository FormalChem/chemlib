module
public import Chemlib.Biochemistry.DegreeOfReductionBalance
public import Chemlib.Biochemistry.ProtonMotiveForce
public import Chemlib.Biochemistry.WymanLinkage
public import Chemlib.Biochemistry.PathwayThermodynamicFeasibility
public import Chemlib.Biochemistry.ZeroOrderUltrasensitivity
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.StoichTactics
public import Chemlib.Kinetics.MassAction
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
/-!
# Metabolic control at a regular steady state

Activities, independent concentrations and reaction fluxes are expressed as ratios to
their nonzero reference values. Thus all reference coordinates are one, and ordinary
partial derivatives there are the scaled MCA coefficients. The balance map includes the
reference reaction fluxes in its columns. Conservation laws must first be eliminated.

Each reaction rate is its own activity times a concentration-dependent rate. Under
uniform activity scaling its balance scales by the same factor. Local isolation of the
reference root gives the corresponding degree-zero concentration and degree-one flux
laws. Differentiating those laws gives the two Euler sums. Differentiating the balance
in arbitrary directions gives both connectivity laws and the parameter response rule.

Qualification: differentiability and regularity alone do not specify the
activity law. For inflow a² and outflow b x, the steady flux is a² and its two scaled
activity derivatives sum to two at a = b = x = 1. The reduced Jacobian is −1 there.
Only local branch regularity is used; stability and global uniqueness are unnecessary.

## Physical Scope

- **Premise structure**: `Pathway` supplies a linear balance map, kinetics and a state response.
  `SteadyPathwayProfile` normalizes state and kinetics at unity, requires both derivatives there,
  local steady balance and injectivity of the balance map composed with the elasticity map.
- **Physical idealizations**: Activities scale individual rates multiplicatively along a
  differentiable steady branch.
- **Validity regime**: Control coefficients describe infinitesimal changes in dimensionless
  activities near one.
- **Failure modes**: A singular reduced Jacobian can leave multiple state responses to the same
  perturbation.
- **Independent scope**: `massAction_balance` rewrites the scaled mass-action vector field
  without branch regularity.
-/
@[expose] public section
namespace Chemlib.Biochemistry.MetabolicControlAnalysis

open Filter Chemlib.Kinetics
open scoped Topology BigOperators
noncomputable section

/-- Dimensionless coordinates indexed by reactions or independent metabolites. -/
abbrev Coordinates (I : Type*) := I → ℝ

/-- Normalized activities and rates have reaction index R; independent metabolites have index S. -/
structure Pathway (R S : Type*) [Fintype R] [Fintype S] where
  /-- Linear map from normalized fluxes to metabolite production. -/
  balance : Coordinates R →L[ℝ] Coordinates S
  /-- Normalized rates at unit activity as functions of concentrations. -/
  kinetics : Coordinates S → Coordinates R
  /-- Selected concentration branch as a function of activities. -/
  state : Coordinates R → Coordinates S

variable {R S : Type*} [Fintype R] [Fintype S]

/-- Steady reaction rates along the selected concentration branch. -/
def flux (P : Pathway R S) (a : Coordinates R) := a * P.kinetics (P.state a)

/-- Derivative of normalized kinetics at the reference concentrations. -/
def elasticityMap (P : Pathway R S) := fderiv ℝ P.kinetics 1

/-- Derivative of steady concentrations at the reference activities. -/
def concentrationMap (P : Pathway R S) := fderiv ℝ P.state 1

/-- Derivative of steady fluxes at the reference activities. -/
def fluxMap (P : Pathway R S) := fderiv ℝ (flux P) 1

/-- Entry of a scaled derivative, with output index first. -/
def coefficient {I O : Type*} [_inputs : Fintype I] [_outputs : Fintype O] [DecidableEq I]
    (L : Coordinates I →L[ℝ] Coordinates O) (j : O) (i : I) : ℝ :=
  L (Pi.single i 1) j

/-- A differentiable local steady branch with nonsingular reduced concentration Jacobian. -/
structure SteadyPathwayProfile (P : Pathway R S) : Prop where
  state_one : P.state 1 = 1
  kinetics_one : P.kinetics 1 = 1
  state_diff : DifferentiableAt ℝ P.state 1
  kinetics_diff : DifferentiableAt ℝ P.kinetics 1
  steady : ∀ᶠ a in 𝓝 1, P.balance (flux P a) = 0
  regular : Function.Injective (P.balance.comp (elasticityMap P))

/-- In a mass-action network with reference concentrations x and rate constants k,
the stoichiometric columns weighted by reference rates send the reaction fold changes
to the physical mass-action vector field at activities a and concentration ratios s. -/
theorem massAction_balance {C : Type*} [Fintype C] [DecidableEq C] [DecidableEq S]
    [DecidableEq R] (N : ReactionNetwork S C R) (k a : Rates R) (x s : Coordinates S) :
    N.massActionVF (a * k) (x * s) =
      ReactionNetwork.columnMap
        (fun r => (k r * monomial (N.complexVec (N.source r)) x) • N.rxnVec r)
        (fun r => a r * monomial (N.complexVec (N.source r)) s) := by
  rw [N.massActionVF_eq_sum]
  unfold ReactionNetwork.columnMap
  apply Finset.sum_congr rfl
  intro r _
  simp [monomial, mul_pow, Finset.prod_mul_distrib, smul_smul, mul_assoc, mul_left_comm, mul_comm]

variable {P : Pathway R S} (h : SteadyPathwayProfile P)

private def ray (I : Type*) : ℝ →L[ℝ] Coordinates I :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ


include h

/-- The reference concentration solves the balance for every uniform activity scaling. -/
theorem uniform_activity_balance (t : ℝ) :
    P.balance (t • P.kinetics 1) = 0 := by
  have hb := h.steady.self_of_nhds
  simp [map_smul, show P.balance (P.kinetics 1) = 0 by
    simpa [flux, h.state_one] using hb]

/-- Degree-zero homogeneity along the reference activity ray, locally at scale one. -/
theorem concentration_homogeneous :
    (fun t : ℝ => P.state (fun _ => t)) =ᶠ[𝓝 1] fun _ => 1 := by
  have hd := P.balance.hasFDerivAt.comp (1 : Coordinates S) h.kinetics_diff.hasFDerivAt
  obtain ⟨K, -, hK⟩ := (P.balance.comp (elasticityMap P)).toLinearMap.injective_iff_antilipschitz.mp
    h.regular
  have hi : ∀ᶠ x in 𝓝[≠] (1 : Coordinates S), P.balance (P.kinetics x) ≠ 0 :=
    hd.eventually_ne ⟨K, hK⟩
  have hr : Tendsto (ray R) (𝓝 1) (𝓝 1) := (ray R).continuous.continuousAt
  have hs : Tendsto P.state (𝓝 1) (𝓝 1) := h.state_one ▸ h.state_diff.continuousAt
  filter_upwards [((hs.comp hr).eventually (eventually_nhdsWithin_iff.mp hi)),
    hr.eventually h.steady, eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t his hb ht
  by_contra hn
  apply his hn
  change P.balance (t • P.kinetics (P.state (ray R t))) = 0 at hb
  rw [map_smul, smul_eq_zero] at hb
  exact hb.resolve_left ht

/-- Degree-one homogeneity of every steady reaction flux on the same ray. -/
theorem flux_homogeneous :
    (fun t : ℝ => flux P (fun _ => t)) =ᶠ[𝓝 1] fun t _ => t := by
  filter_upwards [concentration_homogeneous h] with t ht
  simp only [flux, ht, h.kinetics_one, mul_one]

private lemma flux_hasFDerivAt :
    HasFDerivAt (flux P)
      (ContinuousLinearMap.id ℝ _ + (elasticityMap P).comp (concentrationMap P)) 1 := by
  have hq := h.kinetics_diff.hasFDerivAt
  have hc := (h.state_one.symm ▸ hq : HasFDerivAt P.kinetics (elasticityMap P) (P.state 1))
  simpa [flux, Function.comp_def, h.state_one, h.kinetics_one, add_comm, concentrationMap] using
    (hasFDerivAt_id (𝕜 := ℝ) (1 : Coordinates R)).mul (hc.comp 1 h.state_diff.hasFDerivAt)

/-- Product rule: direct activity sensitivity plus the concentration-mediated term. -/
theorem flux_derivative (u : Coordinates R) :
    fluxMap P u = u + elasticityMap P (concentrationMap P u) := by
  rw [fluxMap, (flux_hasFDerivAt h).fderiv]
  rfl

/-- Implicit differentiation of the steady-state balance in any activity direction. -/
theorem differentiated_balance (u : Coordinates R) :
    P.balance (u + elasticityMap P (concentrationMap P u)) = 0 := by
  have hd := P.balance.hasFDerivAt.comp (1 : Coordinates R) (flux_hasFDerivAt h)
  have hz := (hasFDerivAt_const (𝕜 := ℝ) (0 : Coordinates S) (1 : Coordinates R))
    |>.congr_of_eventuallyEq h.steady
  exact DFunLike.congr_fun (hd.unique hz) u

/-- Euler identity for concentrations, obtained by differentiating the degree-zero law. -/
theorem concentration_euler : concentrationMap P 1 = 0 := by
  have hd := h.state_diff.hasFDerivAt.comp (1 : ℝ) (ray R).hasFDerivAt
  have hz := (hasFDerivAt_const (𝕜 := ℝ) (1 : Coordinates S) (1 : ℝ))
    |>.congr_of_eventuallyEq (concentration_homogeneous h)
  exact DFunLike.congr_fun (hd.unique hz) 1

/-- Euler identity for fluxes, obtained by differentiating the degree-one law. -/
theorem flux_euler : fluxMap P 1 = 1 := by
  have hd := (flux_hasFDerivAt h).differentiableAt.hasFDerivAt.comp (1 : ℝ) (ray R).hasFDerivAt
  have hr := (ray R).hasFDerivAt (x := (1 : ℝ)) |>.congr_of_eventuallyEq (flux_homogeneous h)
  exact DFunLike.congr_fun (hd.unique hr) 1

omit h in
private lemma expand {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I]
    (L : Coordinates I →L[ℝ] Coordinates O) (u : Coordinates I) (j : O) :
    ∑ i, coefficient L j i * u i = L u j := by
  conv_rhs => rw [pi_eq_sum_univ' u, map_sum]
  simp [Finset.sum_apply, coefficient, mul_comm]

variable [DecidableEq R]

/-- Kacser–Burns flux summation theorem. -/
theorem flux_summation (r : R) : ∑ i, coefficient (fluxMap P) r i = 1 := by
  simpa [flux_euler h] using expand (fluxMap P) 1 r

/-- Concentration summation theorem for each independent metabolite. -/
theorem concentration_summation (j : S) : ∑ i, coefficient (concentrationMap P) j i = 0 := by
  simpa [concentration_euler h] using expand (concentrationMap P) 1 j

omit [DecidableEq R] in
private lemma state_elasticity (v : Coordinates S) :
    concentrationMap P (elasticityMap P v) = -v := by
  apply h.regular
  have hb := differentiated_balance h (elasticityMap P v)
  simpa [ContinuousLinearMap.comp_apply, map_neg, map_add, eq_neg_iff_add_eq_zero,
    add_comm] using hb

variable [DecidableEq S]

/-- Flux connectivity: compensation of a metabolite perturbation preserves each flux. -/
theorem flux_connectivity (r : R) (k : S) :
    ∑ i, coefficient (fluxMap P) r i * coefficient (elasticityMap P) i k = 0 := by
  change ∑ i, coefficient (fluxMap P) r i * elasticityMap P (Pi.single k 1) i = 0
  rw [expand, flux_derivative h, state_elasticity h, map_neg, add_neg_cancel]
  rfl

/-- Concentration connectivity, with the negative Kronecker delta on reduced coordinates. -/
theorem concentration_connectivity (j k : S) :
    ∑ i, coefficient (concentrationMap P) j i * coefficient (elasticityMap P) i k =
      -(if j = k then 1 else 0) := by
  change ∑ i, coefficient (concentrationMap P) j i * elasticityMap P (Pi.single k 1) i = _
  rw [expand, state_elasticity h]
  simp [Pi.single_apply]

omit [DecidableEq S] in
/-- For an external parameter p (reference one), G(1,0) is its vector of direct
rate elasticities at fixed concentrations. Along any differentiable steady branch with
the same reference kinetics, both systemic responses factor through these elasticities. -/
theorem response_factorization (g : ℝ × Coordinates S → Coordinates R)
    (s : ℝ → Coordinates S) (hs : DifferentiableAt ℝ s 1) (hs₁ : s 1 = 1)
    (hg₁ : g (1, 1) = 1) (G : (ℝ × Coordinates S) →L[ℝ] Coordinates R)
    (hg : HasFDerivAt g G (1, 1)) (hx : ∀ v, G (0, v) = elasticityMap P v)
    (hb : ∀ᶠ p in 𝓝 (1 : ℝ), P.balance (g (p, s p)) = 0) :
    (∀ j, deriv s 1 j / s 1 j = ∑ i, coefficient (concentrationMap P) j i * G (1, 0) i) ∧
    (∀ r, deriv (fun p => g (p, s p)) 1 r / g (1, s 1) r =
      ∑ i, coefficient (fluxMap P) r i * G (1, 0) i) := by
  have hg' : HasFDerivAt g G (1, s 1) := hs₁.symm ▸ hg
  have hd := hg'.comp (1 : ℝ) ((hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)).prodMk hs.hasFDerivAt)
  have hrate : deriv (fun p => g (p, s p)) 1 = G (1, 0) + elasticityMap P (deriv s 1) := by
    calc
      _ = G (1, deriv s 1) := hd.hasDerivAt.deriv
      _ = G ((1, 0) + (0, deriv s 1)) := by simp
      _ = _ := by rw [map_add, hx]
  have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : Coordinates S) (1 : ℝ)).congr_of_eventuallyEq hb
  have hb' : P.balance (G (1, 0) + elasticityMap P (deriv s 1)) = 0 := by
    have he : deriv (fun p => g (p, s p)) 1 = G (1, deriv s 1) := hd.hasDerivAt.deriv
    rw [← hrate, he]
    exact DFunLike.congr_fun ((P.balance.hasFDerivAt.comp (1 : ℝ) hd).unique hzero) 1
  have hm := differentiated_balance h (G (1, 0))
  have hstate : deriv s 1 = concentrationMap P (G (1, 0)) := by
    apply h.regular
    rw [map_add] at hb' hm
    exact add_left_cancel (hb'.trans hm.symm)
  constructor
  · intro j
    simp [expand, hstate, hs₁]
  · intro r
    simp [expand, hrate, hstate, flux_derivative h, hs₁, hg₁]

/-- All four MCA identities under the common model assumptions. -/
theorem steadyPathwayProfile_bridge :
    (∀ r, ∑ i, coefficient (fluxMap P) r i = 1) ∧
    (∀ j, ∑ i, coefficient (concentrationMap P) j i = 0) ∧
    (∀ r k, ∑ i, coefficient (fluxMap P) r i * coefficient (elasticityMap P) i k = 0) ∧
    (∀ j k, ∑ i, coefficient (concentrationMap P) j i * coefficient (elasticityMap P) i k =
      -(if j = k then 1 else 0)) :=
  ⟨flux_summation h, concentration_summation h, flux_connectivity h, concentration_connectivity h⟩

omit h
/-- Unit inflow and first-order outflow, with independently variable activities. -/
private def flowExample : Pathway Bool Unit where
  balance := ContinuousLinearMap.pi fun _ =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true
  kinetics x i := if i then x () else 1
  state a _ := a false / a true

/-- An open two-reaction pathway with one internal metabolite satisfies every hypothesis. -/
theorem steadyPathwayProfile_satisfiable : ∃ P : Pathway Bool Unit, SteadyPathwayProfile P := by
  let D : Coordinates Unit →L[ℝ] Coordinates Bool := ContinuousLinearMap.pi fun i =>
    if i then ContinuousLinearMap.proj () else 0
  have hd : HasFDerivAt flowExample.kinetics D 1 := by
    apply hasFDerivAt_pi.mpr
    intro i
    cases i
    · exact hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (1 : Coordinates Unit)
    · exact hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Unit => ℝ) () 1
  refine ⟨flowExample, ?_, ?_, ?_, hd.differentiableAt, ?_, ?_⟩
  · ext
    simp [flowExample]
  · ext i
    cases i <;> rfl
  · apply differentiableAt_pi.mpr
    intro j
    change DifferentiableAt ℝ (fun a : Coordinates Bool => a false / a true) 1
    simp only [div_eq_mul_inv]
    exact (hasFDerivAt_apply false _).differentiableAt.mul
      ((hasFDerivAt_apply true _).differentiableAt.inv one_ne_zero)
  · have ht : ∀ᶠ a : Coordinates Bool in 𝓝 1, a true ≠ 0 :=
      (continuous_apply (A := fun _ : Bool => ℝ) true).continuousAt
        (eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0))
    filter_upwards [ht] with a ha
    ext
    change a false * 1 - a true * (a false / a true) = 0
    field_simp [ha]
    ring
  · rw [elasticityMap, hd.fderiv]
    intro x y he
    have he' := congrFun he ()
    change 0 - x () = 0 - y () at he'
    funext j
    cases j
    simpa using he'

/-- With v₁ = a² and v₂ = b x, x = a²/b solves the balance for b ≠ 0.
At the unit reference point the reduced balance derivative is −1, but the sum of
scaled flux derivatives is two. This witnesses the missing activity-linearity condition. -/
theorem quadratic_activity_counterexample :
    (∀ a b : ℝ, b ≠ 0 → a ^ 2 - b * (a ^ 2 / b) = 0) ∧
    HasDerivAt (fun x : ℝ => 1 ^ 2 - 1 * x) (-1) 1 ∧
    (∑ i : Bool, fderiv ℝ (fun a : Coordinates Bool => a false ^ 2) 1 (Pi.single i 1)) = 2 := by
  refine ⟨fun a b hb => by field_simp; ring, ?_, ?_⟩
  · simpa only [one_pow, one_mul, zero_sub] using
      (show HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) 1 from
        HasDerivAt.sub (hasDerivAt_const _ _) (hasDerivAt_id _))
  · have hd := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Bool => ℝ) false (1 : Coordinates Bool)
    simp only [pow_two]
    rw [(hd.fun_mul hd).fderiv]
    norm_num [Pi.single_apply]

end
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

section

variable {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]

/-- Flux response to a unit relative activity perturbation at enzyme `i`. -/
noncomputable def controlShare (P : Pathway R S) (r i : R)
    (baseline : Quantity ReactionRate) : Quantity ReactionRate :=
  Quantity.cast (by dim_eq) ((⟨coefficient (fluxMap P) r i⟩ : Quantity Dimensionless) * baseline)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem controlShare_value (P : Pathway R S) (r i : R)
    (baseline : Quantity ReactionRate) :
    (controlShare P r i baseline).value = (coefficient (fluxMap P) r i) * baseline.value := by
  simp only [controlShare, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem controlShare_toUnits (u : UnitScale) (P : Pathway R S) (r i : R)
    (baseline : Quantity ReactionRate) :
    toUnits u (controlShare P r i baseline) =
      (coefficient (fluxMap P) r i) * toUnits u baseline := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [controlShare_value]
  chemlib_units

/-- Control shares sum to the baseline flux under uniform activity scaling. -/
theorem controlShare_sum (P : Pathway R S) (h : SteadyPathwayProfile P)
    (r : R) (q : Quantity ReactionRate) :
    ∑ i, (controlShare P r i q).value = q.value := by
  simp only [controlShare_value, ← Finset.sum_mul, flux_summation h, one_mul]

end

open Chemlib.Foundations

/-- Flux summation is preserved under a common linear readout of each control share. -/
theorem readout_sum {R S M : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    [LinearTransportLaw M] (m : M) (P : Pathway R S) (h : SteadyPathwayProfile P)
    (r : R) (q : Quantity ReactionRate) :
    ∑ i, LinearTransportLaw.J m (controlShare P r i q).value = LinearTransportLaw.J m q.value := by
  simp only [LinearTransportLaw.linear, ← Finset.mul_sum, controlShare_sum P h]

/-- Control shares of the switch's forward capacity sum to the activity-weighted
reverse rate. -/
theorem switch_sum {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    (P : Pathway R S) (h : SteadyPathwayProfile P) (r : R) (q : Quantity ReactionRate) (a b w : ℝ) :
    ∑ i, (controlShare P r i (ZeroOrderUltrasensitivity.forwardCapacity a b w q)).value =
      ZeroOrderUltrasensitivity.activity a b w * q.value := by
  rw [controlShare_sum P h, ZeroOrderUltrasensitivity.forwardCapacity_value]

/-- At fixed free energy, summing the power density of the control shares
reproduces the dissipation density of the whole flux. -/
theorem dissipation_sum {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    (P : Pathway R S) (h : SteadyPathwayProfile P) (r : R)
    (q : Quantity ReactionRate) (g : Quantity MolarEnergy) :
    ∑ i, (controlShare P r i q).value * -g.value =
      (Quantity.cast (e := Power - Volume) (by dim_eq) (q * -g)).value := by
  rw [← Finset.sum_mul, controlShare_sum P h,
    PathwayThermodynamicFeasibility.dissipationDensity_value]

/-- Power density for a flux coupled to a change in binding sector. -/
theorem linkage_power {ι : Type*} [Fintype ι] (m : WymanLinkage.WymanLinkageSystem ι)
    (k l : ℕ) (v : ℝ) (RT : Quantity MolarEnergy) (q : Quantity ReactionRate) :
    (Quantity.cast (e := Power - Volume) (by dim_eq)
      (q * -(WymanLinkage.linkageEnergy m k l v RT))).value =
        q.value * (Real.log (WymanLinkage.association m k l v) * RT.value) := by
  rw [PathwayThermodynamicFeasibility.dissipationDensity_value, WymanLinkage.linkageEnergy_value,
    neg_mul, neg_neg]

/-- At zero proton motive force the ATP cost alone sets the power requirement. -/
theorem uncoupled_power (q : Quantity ReactionRate) (cost n : ℝ)
    (state : Premises.ThermalState) (f : Premises.FaradayConstant) (v i o : ℝ)
    (h : ProtonMotiveForce.protonMotiveForce state.R state.T f.F v i o = 0) :
    q.value * ProtonMotiveForce.synthesisEnergy cost n
      (ProtonMotiveForce.transferEnergy state.R state.T f.F 1 v i o) = q.value * cost := by
  rw [ProtonMotiveForce.synthesisEnergy_at_zero_pmf f.F_pos h]

/-- Multiplication by the substrate reduction degree converts the sum of flux
control shares into the corresponding electron-equivalent rate. -/
theorem electron_sum {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R]
    (P : Pathway R S) (h : SteadyPathwayProfile P) (r : R)
    (q : Quantity ReactionRate) (x : DegreeOfReductionBalance.Composition) :
    ∑ i, DegreeOfReductionBalance.degree x * (controlShare P r i q).value =
      (4 * x 0 + x 1 - 2 * x 2 - 3 * x 3 - x 4) * q.value := by
  rw [← Finset.mul_sum, controlShare_sum P h, DegreeOfReductionBalance.degree_formula]

end Chemlib.Biochemistry.MetabolicControlAnalysis
