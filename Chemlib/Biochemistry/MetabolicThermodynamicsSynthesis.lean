module

public import Chemlib.Biochemistry.AllostericMWCModel
public import Chemlib.Biochemistry.DegreeOfReductionBalance
public import Chemlib.Biochemistry.EnergyChargeCoupling
public import Chemlib.Biochemistry.EnzymeTemperatureOptimum
public import Chemlib.Biochemistry.FBA
public import Chemlib.Biochemistry.FluxCone
public import Chemlib.Biochemistry.KineticProofreading
public import Chemlib.Biochemistry.MetabolicControlAnalysis
public import Chemlib.Biochemistry.PHRateProfile
public import Chemlib.Biochemistry.PathwayThermodynamicFeasibility
public import Chemlib.Biochemistry.ProteinChargeIsoelectricPoint
public import Chemlib.Biochemistry.ProtonMotiveForce
public import Chemlib.Biochemistry.TwoStateProteinFolding
public import Chemlib.Biochemistry.WymanLinkage
public import Chemlib.Biochemistry.ZeroOrderUltrasensitivity
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Foundations.QuantityBridge

/-!
# Metabolic flux, energetic constraints and enzyme regulation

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

namespace Chemlib.Biochemistry.MetabolicThermodynamicsSynthesis

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Chemlib.Kinetics Chemlib.Kinetics.ReactionNetworkSystem
open scoped Matrix

/-- Complex-balanced mass action lies in both the bounded FBA region and the flux cone. -/
theorem balanced_flux {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
    (n : N) {c : S → ℝ} (hc : IsComplexBalanced n c)
    (u : ReactionLabel n → ℝ) (hu : ∀ r, massActionFlux n c r ≤ u r) :
    let A := Matrix.of fun i r => (toNetwork n).rxnVec r i
    massActionFlux n c ∈ FBA.fluxPolytope A 0 u ∩ (FluxCone.fluxCone A : Set _) :=
  ⟨FBA.feasible_of_complexBalanced n hc u hu,
    (FluxCone.massAction_mem_iff n (fun i => (hc.1 i).le)).mpr (steady_of_complexBalanced n hc)⟩

/-- A nonnegative stationary flux makes no net Gibbs contribution around a closed cycle. -/
theorem cone_cycle_energy {M I J : Type*} [Fintype I] [Fintype J]
    [StoichiometricSystem M I J] (m : M) (μ c : I → ℝ) (rt : Quantity MolarEnergy)
    (v : J → ℝ)
    (hv : v ∈ FluxCone.fluxCone (Stoichiometry.castReal (StoichiometricSystem.ν m))) :
    let a := fun j i => (StoichiometricSystem.ν m i j : ℝ)
    (∑ j, v j * PathwayThermodynamicFeasibility.gibbs (a j) (μ ⬝ᵥ a j) rt.value c) = 0 :=
  PathwayThermodynamicFeasibility.pathway_cycle_gibbs m μ c rt.value v
    (FluxCone.cone_change_zero m v hv)

/-- Positive net affinity characterizes a forward-feasible coupled pathway. -/
theorem downhill_iff {M S I : Type*} [Fintype S] [Fintype I] [ChemicalMixture M S]
    (m : M) (ν : I → S → ℝ) :
    EnergyChargeCoupling.ForwardFeasible
      (ChemicalMixture.reactionGibbs m (fun s => ∑ i, ν i s)) ↔
      0 < ChemicalMixture.reactionAffinity m (fun s => ∑ i, ν i s) := by
  rw [ChemicalMixture.reactionAffinity_pos_iff]
  exact (EnergyChargeCoupling.pathway_forward_iff ν (ChemicalMixture.chemPot m)).trans
    (by rw [← EnergyChargeCoupling.pathway_gibbs_eq_sum]; rfl)

open DegreeOfReductionBalance MetabolicControlAnalysis

/-- The sum of control contributions inherits the electron budget at unit substrate input. -/
theorem controlled_yield {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S]
    (P : Pathway R S) (h : MetabolicControlAnalysis.SteadyPathwayProfile P) (j : R)
    (s : Organic) (p : R → Organic) (v : R → ℝ) (hf : Feasible s p v)
    (hg : ∀ i, 0 ≤ gamma (p i)) (hx : 0 < gamma (p j)) (q : Quantity ReactionRate)
    (hq : 0 ≤ q.value) :
    (∑ i, coefficient (fluxMap P) j i * (v j * q.value)) ≤ gamma s / gamma (p j) * q.value := by
  rw [← Finset.sum_mul, flux_summation h, one_mul]
  exact mul_le_mul_of_nonneg_right (biomass_yield_le hf j hg hx) hq

open PHRateProfile Chemlib.AnalyticalChemistry.AcidBase ProteinChargeIsoelectricPoint

/-- Matching ionization constants make the two-site enzyme neutral at its rate optimum. -/
theorem neutral_at_optimum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    netCharge [pKa a] [pKa b] (pH (optimum a b)) = 0 :=
  (twoSite_isoelectricPoint_iff _ _ _).mpr (optimum_pH ha hb)

open Chemlib.Foundations.Premises ProtonMotiveForce

/-- A compartment at optimal activity contributes a midpoint pH term to the membrane drop. -/
theorem optimum_voltage (s : ThermalState) (f : FaradayConstant) (v : Quantity ElectricPotential)
    {a b o : ℝ} (ha : 0 < a) (hb : 0 < b) (ho : 0 < o) :
    protonMotiveForce s.R s.T f.F v.value (optimum a b) o =
      (v - ((pKa a + pKa b) / 2 - pH o) • pHCoefficient s f).value := by
  have hi : 0 < optimum a b := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [protonMotiveForce_quantity s f v hi ho, optimum_pH ha hb]

open EnzymeTemperatureOptimum

/-- Even the pH optimum falls below the initial intrinsic rate after irreversible decay. -/
theorem surviving_peak {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) (hV : 0 < V)
    (k : Quantity Frequency) (t : Quantity (base .time)) (hk : 0 ≤ k.value) (ht : 0 ≤ t.value) :
    PHRateProfile.rate a b (V * survival k.value t.value) (optimum a b) < V := by
  have h0 := (survival_initial_and_hasDerivAt k.value t.value).1
  have hs : survival k.value t.value ≤ survival k.value 0 := by
    rw [h0, survival]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hk)
  rw [h0] at hs
  exact (peak_lt_intrinsic ha hb (mul_pos hV (Real.exp_pos _))).trans_le
    (mul_le_of_le_one_right hV.le hs)

open WymanLinkage TwoStateProteinFolding

/-- The reduced linkage energy change integrates the negative uptake difference. -/
theorem reduced_linkage {I : Type*} [Fintype I] (m : WymanLinkage.WymanLinkageSystem I)
    {k l : ℕ} (hk : Occupied m k) (hl : Occupied m l) (a b : ℝ) (rt : Quantity MolarEnergy)
    (ht : 0 < rt.value) (u : UnitScale) :
    let Δ : Quantity MolarEnergy :=
      ⟨linkageFreeEnergy m k l rt.value b - linkageFreeEnergy m k l rt.value a⟩
    toUnits u Δ / toUnits u rt = -(∫ v in a..b, uptakeDifference m k l v) := by
  intro Δ
  rw [← sameDimRatio_in_units, sameDimRatio_value]
  dsimp only [Δ]
  rw [linkageFreeEnergy_integral m hk hl, neg_mul, neg_div, mul_div_cancel_left₀ _ ht.ne']

/-- A folded active fraction remains strictly below unity when weighted by MWC occupancy. -/
theorem active_fraction (k : ℕ) {c L a : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a)
    (g rt : Quantity MolarEnergy) (ht : 0 < rt.value) :
    let f := foldedFraction g.value rt.value * AllostericMWCModel.saturation (k + 1) c L a
    0 < f ∧ f < 1 := by
  obtain ⟨hp, hu⟩ := AllostericMWCModel.saturation_mem_unitInterval k hc hL ha
  exact ⟨mul_pos (foldedFraction_pos _ _ ht) hp,
    (mul_le_of_le_one_right (foldedFraction_pos _ _ ht).le hu.le).trans_lt
      (foldedFraction_lt_one _ _ ht)⟩

/-- When the discrimination factor equals the active fraction, proofreading reduces it. -/
theorem active_proofreading (k : ℕ) {c L a r : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a)
    (g rt : Quantity MolarEnergy) (ht : 0 < rt.value) (hr : 0 < r) :
    let f := foldedFraction g.value rt.value * AllostericMWCModel.saturation (k + 1) c L a
    KineticProofreading.odds f r 1 < f := by
  obtain ⟨hp, hu⟩ := active_fraction k hc hL ha g rt ht
  exact (KineticProofreading.single_trial_bounds hp hu hr).2

/-- A switch whose Hill coefficient exceeds the site count beats any MWC slope there. -/
theorem switch_gain (k : ℕ) {c L x a b : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b)
    (h : a / (1 + 2 * a) + b / (1 + 2 * b) < ((k : ℝ) + 1)⁻¹) :
    AllostericMWCModel.hillSlope (k + 1) c L x < ZeroOrderUltrasensitivity.hillCoefficient a b := by
  rw [ZeroOrderUltrasensitivity.hillCoefficient_formula ha hb]
  refine (AllostericMWCModel.hillSlope_bounds k hc hL hx).2.trans_lt ?_
  simpa using (one_div_lt_one_div_of_lt (by chemlib_pos) h)

end Chemlib.Biochemistry.MetabolicThermodynamicsSynthesis
