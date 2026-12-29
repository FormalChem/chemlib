module

public import Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability
public import Chemlib.OrganicAndInorganic.CurtinHammettPrinciple
public import Chemlib.OrganicAndInorganic.E2AntiPeriplanarElimination
public import Chemlib.OrganicAndInorganic.FrontierOrbitalPerturbation
public import Chemlib.OrganicAndInorganic.HSABHardness
public import Chemlib.OrganicAndInorganic.HammettEquation
public import Chemlib.OrganicAndInorganic.KineticIsotopeEffect
public import Chemlib.OrganicAndInorganic.LigandSubstitutionMechanisms
public import Chemlib.OrganicAndInorganic.OrganometallicCatalyticCycle
public import Chemlib.OrganicAndInorganic.WadeMingosClusterRules
public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.Basic

/-!
# Orbital stabilization and selectivity of activated channels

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

namespace Chemlib.OrganicAndInorganic.PhysicalOrganicSynthesis

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Chemlib.Foundations.Premises Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw
open CurtinHammettPrinciple HammettEquation

/-- A smaller barrier selects the faster channel at equal frequency factors. -/
theorem barrier_selectivity {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (b : β) (rt : Quantity MolarEnergy) (ht : 0 < rt.value)
    (hp : prefactor a = prefactor b) (h : barrier a < barrier b) :
    1 < selectivityRatio a b rt.value := by
  rw [matched_selectivity a b ht hp]
  exact lowerTS_dominates ht h

/-- A ratio of measured frequencies can be used directly in the Hammett criterion. -/
theorem measured_hammett {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (b : β) (s : ThermalState) (u : UnitScale) (x y : Quantity Frequency)
    (hx : x.value = rate a (s.R * s.T)) (hy : y.value = rate b (s.R * s.T)) (ρ σ : ℝ) :
    log10 (toUnits u x / toUnits u y) = ρ * σ ↔
      freeEnergyDifference s.R s.T x.value y.value = deltaG s.R s.T ρ σ := by
  rw [← sameDimRatio_in_units, sameDimRatio_value, hx, hy]
  exact activated_hammett_iff a b s ρ σ

/-- Arrhenius measurements obey the same free-energy criterion. -/
theorem arrhenius_hammett (a b : ArrheniusProcess) (s : ThermalState) (ρ σ : ℝ) :
    let k := fun m : ArrheniusProcess => Chemlib.Kinetics.ArrheniusLaw.arrhenius m.A m.Ea s.R s.T
    log10 (k a / k b) = ρ * σ ↔
      freeEnergyDifference s.R s.T (k a) (k b) = deltaG s.R s.T ρ σ := by
  simp only [← rate_eq_arrhenius]
  exact activated_hammett_iff a b s ρ σ

open KineticIsotopeEffect

/-- Isotope substitution retains the electronic prefactor, leaving only a barrier ratio. -/
theorem isotope_ratio (m : GroundChannel) (t : PositiveTemperature) {D : ℝ} (hd : 0 < D) :
    zpeKIE m.reactant m.saddle m.mass D t.T =
      productRatioFromTS (barrier m) (barrier { m with mass := D, mass_pos := hd }) t.T := by
  rw [← m.selectivity_eq t hd]
  exact matched_selectivity _ _ t.T_pos rfl

open CarbocationHyperconjugationStability (secondOrderShift secondOrderShift_formula)
open E2AntiPeriplanarElimination
open FrontierOrbitalPerturbation

/-- The signed donor shift overestimates the exact lowering by the secular remainder. -/
theorem donor_remainder {g : ℝ} (hg : 0 < g) (v : ℝ) :
    -secondOrderShift g v - lowering g v = lowering g v ^ 2 / g := by
  rw [secondOrderShift_formula, neg_div, neg_neg]
  exact perturbation_error hg v

/-- Anti alignment minimizes the second-order shift for the two overlap channels. -/
theorem anti_donor_shift {s p g θ : ℝ} (hs : 0 < s) (hp : 0 < p) (hg : 0 < g)
    (h : ¬ IsAnti θ) :
    secondOrderShift g (orbitalOverlap (donor 0) (acceptor s p Real.pi)) <
      secondOrderShift g (orbitalOverlap (donor 0) (acceptor s p θ)) := by
  rw [secondOrderShift_formula, secondOrderShift_formula]
  exact anti_energy_shift_strict hs hp hg h

/-- With the hardness gap as denominator, larger ionization gaps weaken mixing. -/
theorem hardness_mixing (a b : HSABHardness.Species) (ha : 0 < a.eta) (h : a.eta < b.eta)
    {v : ℝ} (hv : v ≠ 0) :
    stabilization (HSABHardness.ionization b - HSABHardness.affinity b) v <
      stabilization (HSABHardness.ionization a - HSABHardness.affinity a) v := by
  rw [HSABHardness.pearson_hardness a] at ha h
  rw [HSABHardness.pearson_hardness b] at h
  exact stabilization_strictAnti_gap (by linarith) (by linarith) hv

open LigandSubstitutionMechanisms
open scoped Fin.CommRing

/-- The capture ratio is the transition-state ratio in the opposite profile order. -/
theorem capture_selectivity {ν rt : ℝ} (hν : 0 < ν) (p q : Profile) :
    capture ν rt q / capture ν rt p =
      productRatioFromTS (LigandSubstitutionMechanisms.barrier q)
        (LigandSubstitutionMechanisms.barrier p) rt := by
  rw [trans_capture_ratio hν, productRatioFromTS, ← neg_div, neg_sub]

/-- An affine ligand-dependent forward rate determines the adjacent catalyst ratio. -/
theorem ligand_step {n : ℕ} [NeZero n] (f b a z : Fin n → ℝ)
    (hb : Chemlib.Kinetics.PosRates b)
    (hz : Chemlib.Kinetics.IsPos z) (i : Fin n) {c : ℝ} (hc : 0 < c)
    (d k y : ℝ) (hf : f i = observed d k c y)
    (h : f i * z i = b i * a i * z (i + 1)) :
    (d + k * y) / b i = a i * (z (i + 1) / z i) := by
  rw [← observed_affine hc, ← hf]
  exact OrganometallicCatalyticCycle.step_equilibrium_ratio f b a z hb hz i h

open WadeMingosClusterRules

/-- Each additional vertex of a closo cluster adds fourteen valence electrons. -/
theorem closo_increment (a b : WadeMingosClusterRules.WadeMingosClusterModel)
    (ha : a.holes.card = 0) (hb : b.holes.card = 0) (h : vertexCount b = vertexCount a + 1) :
    metalValence b = metalValence a + 14 := by
  rw [(closo_rule b hb).2, (closo_rule a ha).2, h]
  ring

/-- The typed substitution law preserves positivity of the reference frequency. -/
theorem substituted_positive (ρ σ : ℝ) (x : Quantity Frequency) (hx : 0 < x.value) :
    0 < (substitutedRate ρ σ x).value := by
  rw [substitutedRate_value]
  have hr := rateRatio_pos ρ σ
  chemlib_pos

end Chemlib.OrganicAndInorganic.PhysicalOrganicSynthesis
