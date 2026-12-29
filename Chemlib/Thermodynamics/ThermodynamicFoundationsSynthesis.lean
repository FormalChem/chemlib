module

public import Chemlib.Thermodynamics.FluidPhases
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Thermodynamics.CaratheodoryIntegrability
public import Chemlib.Thermodynamics.DeDonderAffinity
public import Chemlib.Thermodynamics.FirstLawCycle
public import Chemlib.Thermodynamics.LeChatelierBraun
public import Chemlib.Thermodynamics.LiebYngvason
public import Chemlib.Thermodynamics.NonidealOpenThermodynamics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.ThirdLawNernst
public import Chemlib.Thermodynamics.VanDerWaalsCounterexample

/-! # Heat, mechanical work and chemical power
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

namespace Chemlib.Thermodynamics.ThermodynamicFoundationsSynthesis

open Chemlib.Foundations Premises Chemlib.Foundations.Units UnitSystems QuantityBridge

open ThermodynamicPhase
open NonidealOpenThermodynamics ActivityCoefficients
open LiebYngvason LiebYngvason.ScaledProduct HeatCapacityRelations

/-- Vanishing Clausius integral makes the endpoints mutually adiabatically accessible. -/
theorem cycleAccessibility {Γ : Type*} {A : AdiabaticSystem Γ} (R : References A)
    (x : ℝ → Γ) (p : ClausiusInequality.HeatPath)
    (hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r => canonicalEntropy R (x r))
      (p.heatRate t / (p.temperature t).val) t)
    (hz : (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) = 0) :
    A.prec (state (x 0)) (state (x 1)) ∧ A.prec (state (x 1)) (state (x 0)) := by
  have he := (CaratheodoryIntegrability.clausius_cycle_zero_iff_entropy_closed p _ hd).mp hz
  rw [canonicalEntropy_iff_prec R, canonicalEntropy_iff_prec R]
  exact ⟨he.ge, he.le⟩

/-- Positive isochoric capacity and stable volume response imply increasing isobaric entropy. -/
theorem entropyAlongBranch (F v : MaxwellRelations.Field) (w S : ℝ → ℝ) (s : ℝ)
    (h : ThirdLawNernst.EntropyIntegral S (fun t => cp F v (t, w t)) s)
    (hs : ∀ t > 0, ContDiffAt ℝ 2 F (t, w t) ∧ VolumeBranch F v (t, w t) ∧
      0 < w t ∧ 0 < cv F (t, w t) ∧ 0 < HeatCapacityRelations.isothermalCompressibility F v
        (t, w t)) :
    StrictMonoOn S (Set.Ici 0) := by
  apply ThirdLawNernst.entropy_strictMono h
  intro t ht
  obtain ⟨hf, hb, hw, hc, hk⟩ := hs t ht
  exact hc.trans_le (sub_nonneg.mp
    (LeChatelierBraun.heatCapacity_difference_nonneg hf hb ht hw hc hk))

/-- Cycle work for a fixed swept volume is lower at the attraction-only pressure. -/
theorem cycleWorkComparison {X : Type*} (d : FirstLawCycle.ProcessData X)
    (h : FirstLawCycle.CyclicProcessLaw d) {x : X} (a b : d.Path x x)
    (v : Quantity Volume) (hv : 0 < v.value)
    (ha : d.workBy a = VanDerWaals.pressure 1 0 1 1 2 * v.value)
    (hb : d.workBy b = VanDerWaals.pressure 0 1 1 1 2 * v.value) :
    d.heat a < d.heat b := by
  have h₁ := FirstLawCycle.cycle_heat_add_workOn d h a
  have h₂ := FirstLawCycle.cycle_heat_add_workOn d h b
  unfold FirstLawCycle.workOn at h₁ h₂
  have hp := mul_lt_mul_of_pos_right (VanDerWaalsCounterexample.attraction_below_ideal.2.trans
    VanDerWaalsCounterexample.excluded_volume_above_ideal.2) hv
  rw [← ha, ← hb] at hp
  chemlib_thermo

variable {M S : Type*} [Fintype S] [ChemicalMixture M S]

/-- The excess over a molar reference is the weighted potential reading minus that reference. -/
theorem gibbsExcess [ThermodynamicPhase M S] (p : M) (u : UnitScale)
    (ref : Quantity MolarEnergy) :
    toUnits u (gibbsQuantity p - ref) =
      (∑ i, ChemicalMixture.moleFraction p i * toUnits u (ChemicalMixture.chemPotQuantity p i)) -
        toUnits u ref := by
  rw [QuantityBridge.toUnits_sub, gibbs_reading]

/-- Extensive Gibbs energy lies strictly above the extensive Helmholtz energy. -/
theorem totalGibbs_gt [ThermodynamicPhase M S] (p : M) :
    ChemicalMixture.totalMoles p * molarHelmholtz p < ChemicalMixture.totalGibbs p := by
  rw [← ChemicalMixture.totalMoles_mul_molarGibbs, ← mixture_eq]
  exact mul_lt_mul_of_pos_left (helmholtz_lt_gibbs p) (ChemicalMixture.totalMoles_pos p)

/-- Multiplying reduced electrical power by RT restores the sum of electrical affinity powers. -/
theorem electricalAffinityPower {k : ℕ} (θ : ThermalState) (f : FaradayConstant)
    (z : Amounts k) (φ : Quantity ElectricPotential)
    (v : Fin k → Quantity (base .amount - base .time)) :
    (reducedElectricalPower θ f z φ v).value * (θ.R * θ.T) =
      -∑ i, (Quantity.cast (e := Power) (by dim_eq)
        ((⟨z i * f.F * φ.value⟩ : Quantity MolarEnergy) * v i)).value := by
  rw [reducedElectricalPower_value, electricalPower,
    div_mul_cancel₀ _ (mul_pos θ.R_pos θ.T_pos).ne']
  simp only [DeDonderAffinity.chemicalPower_value]

section

variable {P : Type*} [ChemicalMixture P S] [ThermodynamicPhase P S]

/-- A pressure threshold can be tested using free energies alone. -/
theorem pressureThreshold (p : P) (b : ℝ) :
    b < (pressure p).P ↔ b * molarVolume p < molarGibbs p - molarHelmholtz p := by
  rw [pressure_of_free_energies, lt_div_iff₀ (volume_pos p)]

/-- Entropy is positive exactly when the Gibbs energy lies below enthalpy. -/
theorem entropyCriterion (p : P) :
    0 < molarEntropy p ↔ molarGibbs p < molarEnthalpy p := by
  rw [entropy_of_gibbs, lt_div_iff₀ (temperature p).T_pos, zero_mul, sub_pos]

open ChemicalMixture

/-- A downhill forward reaction is uphill in reverse. -/
theorem reverseUphill (p : M) (ν : S → ℝ) :
    0 < reactionGibbs p (-ν) ↔ reactionGibbs p ν < 0 := by
  rw [reverse_reaction_energy, neg_pos]

end

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.Thermodynamics.ThermodynamicFoundationsSynthesis
