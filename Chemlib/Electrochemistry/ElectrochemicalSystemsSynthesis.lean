module

public import Chemlib.Electrochemistry.TafelIdentifiability.UnconstrainedObserver
public import Chemlib.Kinetics.ReversibleClass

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

/-- Equal transferred charges turn a difference of half reactions into a voltage difference. -/
theorem voltageDifference (m : M) (ν ξ : S → ℝ) (q : Quantity MolarCharge) :
    cellVoltage ⟨reactionAffinity m (ν - ξ)⟩ q =
      cellVoltage ⟨reactionAffinity m ν⟩ q - cellVoltage ⟨reactionAffinity m ξ⟩ q := by
  apply Quantity.ext
  change -reactionGibbs m (ν - ξ) / q.value =
    -reactionGibbs m ν / q.value - -reactionGibbs m ξ / q.value
  rw [cellEnergy, ← sub_div]
  ring

/-- The concentration correction to a half-cell difference separates into two log terms. -/
theorem cellActivityCorrection (m : M) (ν ξ : S → ℝ)
    (h : ∀ i, chemPot m i = stdChemPot m i +
      (thermalState m).R * (thermalState m).T * Real.log (activity m i)) :
    reactionGibbs m (ν - ξ) - standardReactionGibbs m (ν - ξ) =
      (thermalState m).R * (thermalState m).T *
        (Real.log (reactionQuotient m ν) - Real.log (reactionQuotient m ξ)) := by
  rw [reactionGibbs_eq_standard_add_log m _ h, cellQuotient,
    Real.log_div (reactionQuotient_pos m ν).ne' (reactionQuotient_pos m ξ).ne', add_sub_cancel_left]

/-- A downhill cell delivers positive power at positive current. -/
theorem dischargePower (m : M) (ν : S → ℝ) (hg : reactionGibbs m ν < 0)
    (q : Quantity MolarCharge) (hq : 0 < q.value) {I : ℝ} (hi : 0 < I) :
    0 < (cellVoltage ⟨reactionAffinity m ν⟩ q).value * I :=
  mul_pos (downhill_voltage_pos m ν hg q hq) hi

open UnconstrainedObserver

/-- At fixed useful discharge power, switching losses lower pulse efficiency. -/
theorem dischargeEfficiency (m : M) (ν : S → ℝ) (hg : reactionGibbs m ν < 0)
    (q : Quantity MolarCharge) (hq : 0 < q.value) {I Rohm d E : ℝ}
    (hi : 0 < I) (hr : 0 ≤ Rohm) (hd : 0 ≤ d) (he : 0 < E) :
    StrictAntiOn (fun f => pulsedEnergyEfficiency
      ((cellVoltage ⟨reactionAffinity m ν⟩ q).value * I) Rohm I d f E) (Set.Ici 0) :=
  pulsedEnergyEfficiency_strictAnti (dischargePower m ν hg q hq hi) hr hd he

end

section

open Chemlib.Kinetics ReversibleInterface UnconstrainedObserver
noncomputable section

/-- The intrinsic branch ratio excludes concentrations and surface occupancies. -/
@[instance_reducible] def transferBranches {M : Type*} (kp km β f : M → ℝ)
    (hp : ∀ p, 0 < kp p) (hm : ∀ p, 0 < km p) : ReversibleInterface M ℝ where
  domain _ := Set.univ
  fwd p := bvForward (kp p) (β p) (f p)
  rev p := bvReverse (km p) (β p) (f p)
  affinity p η := Real.log (kp p / km p) + f p * η
  fwd_pos p η _ := bvForward_pos (hp p) _ _ η
  rev_pos p η _ := bvReverse_pos (hm p) _ _ η
  ratio p η _ := by rw [bv_ratio, Real.exp_add, Real.exp_log (div_pos (hp p) (hm p))]

/-- Electron transfer preceding chemical removal. -/
instance : ReversibleInterface UnconstrainedECParams ℝ :=
  transferBranches (·.k1p0) (·.k1m0) (·.β1) (·.f) (·.k1p0_pos) (·.k1m0_pos)

/-- The Heyrovsky step with its own transfer coefficient. -/
instance : ReversibleInterface UnconstrainedVHParams ℝ :=
  transferBranches (·.k2p0) (·.k2m0) (·.β2) (·.f) (·.k2p0_pos) (·.k2m0_pos)

/-- The Volmer step preceding recombination. -/
instance : ReversibleInterface UnconstrainedVTParams ℝ :=
  transferBranches (·.k1p0) (·.k1m0) (·.β1) (·.f) (·.k1p0_pos) (·.k1m0_pos)

variable {A X : Type*} [ReversibleInterface A X] (a : A) (x : X) (hx : x ∈ domain a)
    (e : Quantity MolarEnergy) (q : Quantity MolarCharge)

include hx in
/-- Voltage inferred from the ratio of intrinsic branch rates. -/
theorem branchVoltage :
    (cellVoltage (affinityWork a x e) q).value =
      Real.log (fwd a x / rev a x) * e.value / q.value := by
  rw [cellVoltage_value, affinityWork_value, affinity_eq_log_ratio a x hx]

include hx in
/-- At positive thermal energy and charge, the voltage has the sign of the branch imbalance. -/
theorem branchVoltage_pos (he : 0 < e.value) (hq : 0 < q.value) :
    0 < (cellVoltage (affinityWork a x e) q).value ↔ 0 < netFlux a x := by
  rw [cellVoltage_value, affinityWork_value, div_pos_iff_of_pos_right hq,
    mul_pos_iff_of_pos_right he, netFlux_pos_iff a x hx]

include hx in
/-- A zero intrinsic voltage characterizes detailed balance. -/
theorem branchVoltage_zero (he : e.value ≠ 0) (hq : q.value ≠ 0) :
    (cellVoltage (affinityWork a x e) q).value = 0 ↔ netFlux a x = 0 := by
  rw [cellVoltage_value, affinityWork_value, div_eq_zero_iff, or_iff_left hq,
    mul_eq_zero, or_iff_left he, netFlux_eq_zero_iff a x hx]

include hx in
/-- Electrical work associated with the branch imbalance is nonnegative. -/
theorem branchDissipation (he : 0 ≤ e.value) (hq : 0 ≤ q.value) :
    0 ≤ netFlux a x * (cellVoltage (affinityWork a x e) q).value := by
  rw [cellVoltage_value, affinityWork_value, ← mul_div_assoc, ← mul_assoc]
  exact div_nonneg (mul_nonneg (dissipation_nonneg a x hx) he) hq

end

end

end Chemlib.Electrochemistry.ElectrochemicalSystemsSynthesis
