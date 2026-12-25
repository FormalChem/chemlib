module

public import Chemlib.Bridges.DomainMixtureInstances
public import Chemlib.Thermodynamics.SolutionMixtureInstances
public import Chemlib.Electrochemistry.LiquidJunction
public import Chemlib.Electrochemistry.NernstQuantityBridge
public import Chemlib.Electrochemistry.TafelIdentifiability.Main
public import Chemlib.Electrochemistry.TafelKinetics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Electrochemistry.BatteryThermodynamics
public import Chemlib.Electrochemistry.RotatingDisk
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.ChemTacticsCore

/-! # Reversible voltage, junction corrections and limiting currents -/

@[expose] public section

namespace Chemlib.Electrochemistry.ElectrochemicalSystemsSynthesis

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge
open Chemlib.Foundations.UnitSystems
open Chemlib.Foundations Chemlib.Thermodynamics BatteryThermodynamics
open LiquidJunction NernstQuantityBridge RotatingDisk TafelKinetics

/-- Interchanging the junction endpoints cancels its contribution to the mean reading. -/
theorem junctionMean {ι : Type*} [Fintype ι] [Nonempty ι] (m : LiquidJunction.ModelAssumptions ι)
    (s : NernstState) {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ((s.nernstPotentialQ.value + henderson m a b) +
      (s.nernstPotentialQ.value + henderson m b a)) / 2 =
      NernstEquation.nernst s.E0.value s.R.value s.T.value s.n s.F.value s.Q.value := by
  rw [henderson_swap m ha hb, s.nernstPotentialQ_value]
  ring

/-- The same downhill reaction supplies positive voltage on either coexisting phase. -/
theorem coexistenceVoltage_pos {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] {p r : P} (h : ThermodynamicPhase.InPhaseCoexistence p r)
    (ν : S → ℝ) (hg : ChemicalMixture.reactionGibbs p ν < 0)
    (q : Quantity MolarCharge) (hq : 0 < q.value) :
    0 < (cellVoltage ⟨ChemicalMixture.reactionAffinity r ν⟩ q).value := by
  rw [← h.affinity_eq ν]
  exact downhill_voltage_pos p ν hg q hq

/-- At fixed reversible voltage the Levich power density increases with rotation. -/
theorem diskPower_lt {M S : Type*} [Fintype S] [ChemicalMixture M S]
    (m : M) (ν : S → ℝ) (hg : ChemicalMixture.reactionGibbs m ν < 0)
    (q : Quantity MolarCharge) (hq : 0 < q.value)
    (f : Premises.FaradayConstant) {a D v n c u w : ℝ}
    (ha : 0 < a) (hd : 0 < D) (hv : 0 < v) (hn : 0 < n)
    (hc : 0 < c) (hu : 0 < u) (hw : u < w) :
    let E := cellVoltage ⟨ChemicalMixture.reactionAffinity m ν⟩ q
    E.value * currentDensity a n f.F D v u c < E.value * currentDensity a n f.F D v w c :=
  mul_lt_mul_of_pos_left (current_strictMono_rotation ha hd hv hn f.F_pos hc hu (hu.trans hw) hw)
    (cellVoltage_pos _ q ((ChemicalMixture.reactionAffinity_pos_iff m ν).2 hg) hq)

/-- Relative to a positive reference voltage, a downhill cell gives a positive reading. -/
theorem relativeVoltage_pos {M S : Type*} [Fintype S] [ChemicalMixture M S]
    (m : M) (ν : S → ℝ) (hg : ChemicalMixture.reactionGibbs m ν < 0)
    (q : Quantity MolarCharge) (hq : 0 < q.value)
    (u : UnitScale) (v : Quantity ElectricPotential) (hv : 0 < v.value) :
    0 < toUnits u (sameDimRatio (cellVoltage ⟨ChemicalMixture.reactionAffinity m ν⟩ q) v) := by
  rw [toUnits_dimensionless, sameDimRatio_value]
  exact div_pos (downhill_voltage_pos m ν hg q hq) (by chemlib_pos)

open TafelIdentifiability

/-- Two distinguishable regimes predict the same positive voltage shift per decade. -/
theorem ambiguousSlope (m : TafelIdentifiability.ModelAssumptions) {f : ℝ} (hf : 0 < f) :
    let o := benchmarkObservables m
    o .volmerRDSLow ≠ o .heyrovskySat ∧
    tafelSlope (o .volmerRDSLow).nominalAlpha f = tafelSlope (o .heyrovskySat).nominalAlpha f ∧
    0 < tafelSlope (o .volmerRDSLow).nominalAlpha f := by
  refine ⟨benchmark_five_observable_separation m _ _ (by intro h; cases h), ?_, ?_⟩
  · exact congrArg (fun a => tafelSlope a f) (benchmark_minimal_separating_observable m).1
  · exact tafelSlope_pos (by norm_num [benchmarkObservables]) hf

section

open Chemlib.Foundations ChemicalMixture Chemlib.Bridges Chemlib.Thermodynamics
variable {M S : Type*} [Fintype S] [ChemicalMixture M S]

/-- Subtracting half reactions subtracts their Gibbs energies. -/
theorem cellEnergy (m : M) (ν ξ : S → ℝ) :
    reactionGibbs m (ν - ξ) = reactionGibbs m ν - reactionGibbs m ξ := by
  rw [sub_eq_add_neg, coupled_energy, reverse_reaction_energy, sub_eq_add_neg]

/-- Subtraction of half reactions divides the activity quotients. -/
theorem cellQuotient (m : M) (ν ξ : S → ℝ) :
    reactionQuotient m (ν - ξ) = reactionQuotient m ν / reactionQuotient m ξ := by
  rw [eq_div_iff (reactionQuotient_pos m ξ).ne', ← coupled_quotient, sub_add_cancel]

end

end Chemlib.Electrochemistry.ElectrochemicalSystemsSynthesis
