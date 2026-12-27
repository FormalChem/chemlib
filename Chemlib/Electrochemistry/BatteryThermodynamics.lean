/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Electrochemistry.TafelIdentifiability.UnconstrainedObserver
public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Electrochemistry.TafelKinetics
public import Chemlib.Electrochemistry.RotatingDisk
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Electrochemistry.NernstQuantityBridge
public import Chemlib.Electrochemistry.LiquidJunction
public import Chemlib.Electrochemistry.DimensionalElectrochemistry
public import Chemlib.Electrochemistry.TafelIdentifiability.Main

public import Chemlib.Meta.Basic
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Chemlib.Electrochemistry.NernstEquation
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Reversible cell thermodynamics

At fixed pressure and composition, H and S are molar reaction differences.
The electrical work delivered per mole is n F E. Heat is positive into the
cell. A virtual reversible reaction at open circuit gives molar quantities;
actual heat flow also depends on the reaction rate. For insertion the host
energy is measured relative to the reference electrode chemical potential.

## Physical Scope

- **Dimensions and positivity**: Absolute temperature `T` (K) and the Faraday constant `F`
  (C·mol⁻¹) are positive. The model uses molar enthalpy, entropy and reversible cell potential
  `H S E : ℝ → ℝ` (`J·mol⁻¹`, `J·mol⁻¹·K⁻¹`, `V`), stoichiometric electron number `n`
  (dimensionless, positive), local entropy derivative `s` (J·mol⁻¹·K⁻²) and reversible molar
  heat `q` (J·mol⁻¹). The isobaric derivatives satisfy `HasDerivAt S s T` and
  `HasDerivAt H (T * s) T`. The work balance is `∀ t, (H t - t * S t) + n * F * E t = 0`,
  and the first law gives `H T = q - n * F * E T`.
- **Model choices**: Models an isobaric, fixed-composition reversible electrochemical cell
  delivering molar electrical work `n * F * E` with heat taken positive into the cell
  (`voltage_of_work_balance`, `reversible_molar_heat`), plus local thermodynamic equilibrium for
  reversible host insertion (`insertion_voltage_per_mole`, `insertion_voltage_per_charge`).
  Irreversible polarization heat, side reactions, hysteresis, and coupled composition or pressure
  shifts along the temperature sweep are excluded.
- **Validity window**: Reversible open-circuit or quasi-static equilibrium at any `T > 0` with
  `n * F ≠ 0`, yielding `HasDerivAt E (S T / (n * F)) T`, `q = T * S T`, and the exact equivalence
  `q = 0 ↔ deriv E T = 0` (`heat_zero_iff_stationary`). A local voltage
  extremum is sufficient for `q = 0` (`heat_at_voltage_extremum`) and an entropy sign change across
  `T` is sufficient for a local extremum (`maximum_of_entropy_sign_change`,
  `minimum_of_entropy_sign_change`), whereas a flat voltage plateau exhibits local extrema without
  any strict slope sign (`plateau_counterexample`).
- **Failure modes**: Setting `n * F = 0` removes the
  hypothesis `hq : n * F ≠ 0` of `voltage_of_work_balance`, `voltage_temperature_derivative`,
  `entropy_zero_iff_stationary`, `heat_zero_iff_stationary`, `heat_at_voltage_extremum`, and
  `insertion_voltage_per_mole` (where Lean's `x / 0 = 0` collapses `S T / (n * F)` to `0`); taking
  `T = 0` breaks `heat_zero_iff_stationary` (since `q = 0` even when `deriv E 0 ≠ 0`).
  Irreversible overpotentials or pressure drift can invalidate the reversible work balance
  or the isobaric derivative relation.
  `plateau_counterexample` holds unconditionally; without requiring positivity of `T`, `n`, or `F`,
  `gibbs_temperature_derivative` requires the two derivative hypotheses (`HasDerivAt H (T * s) T`
  and `HasDerivAt S s T`), `reversible_molar_heat` and `reversible_heat_rate` require both
  energy-balance equations (`H = q - w` and `H - T * S + w = 0`), and
  `voltage_temperature_derivative` requires `n * F ≠ 0`, both `HasDerivAt` hypotheses, and
  all-temperature electrical work balance (`∀ t, (H t - t * S t) + n * F * E t = 0`); similarly,
  without `T > 0`, `n > 0`, or `F > 0`, `voltage_of_work_balance`, `heat_rate_at_open_circuit`,
  `entropy_zero_iff_stationary`, `heat_at_voltage_extremum`, and `insertion_voltage_per_mole` each
  require `n * F ≠ 0` together with their respective work-balance, zero-current, derivative,
  extremum, energy-balance, or local-minimality hypotheses; `insertion_voltage_per_charge` requires
  only local differentiability and minimality; and `maximum_of_entropy_sign_change` /
  `minimum_of_entropy_sign_change` hold for any `0 < q` under their continuity, derivative, and
  entropy sign-change hypotheses without invoking `H` or the first law.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.BatteryThermodynamics

noncomputable section

open Set
open Chemlib.Electrochemistry.NernstEquation

/-- Reversible electrical work against the Gibbs energy of reaction. -/
theorem voltage_of_work_balance {g E n F : ℝ} (hq : n * F ≠ 0)
    (hw : g + n * F * E = 0) : E = cellPotentialOfGibbs g n F := by
  apply (eq_div_iff hq).2
  linarith only [hw, mul_comm E (n * F)]

open Chemlib.Foundations.Premises in
/-- A positive electron count and Faraday constant determine the voltage from work balance. -/
theorem voltage_of_faraday_balance (f : FaradayConstant) {g E n : ℝ} (hn : 0 < n)
    (hw : g + n * f.F * E = 0) : E = cellPotentialOfGibbs g n f.F :=
  voltage_of_work_balance (mul_pos hn f.F_pos).ne' hw

/-- Differentiate the Legendre transform using dH = T dS at fixed pressure. -/
theorem gibbs_temperature_derivative {H S : ℝ → ℝ} {T s : ℝ}
    (he : HasDerivAt H (T * s) T) (hs : HasDerivAt S s T) :
    HasDerivAt (fun t => H t - t * S t) (-S T) T := by
  apply (he.sub ((hasDerivAt_id T).mul hs)).congr_deriv
  simp

theorem voltage_temperature_derivative {H S E : ℝ → ℝ} {T s n F : ℝ}
    (hq : n * F ≠ 0) (hw : ∀ t, (H t - t * S t) + n * F * E t = 0)
    (he : HasDerivAt H (T * s) T) (hs : HasDerivAt S s T) :
    HasDerivAt E (S T / (n * F)) T :=
  nernst_temperatureCoefficient_of_gibbs (E := fun t _ => E t)
    (dG := fun t _ => H t - t * S t) (p := 0) hq
    (fun t _ => voltage_of_work_balance hq (hw t)) (gibbs_temperature_derivative he hs)

/-- Eliminate electrical work between the first law and the Gibbs balance. -/
theorem reversible_molar_heat {H S T q w : ℝ} (hH : H = q - w)
    (hG : H - T * S + w = 0) : q = T * S := by linarith

/-- Signed reaction rate converts heat per mole to heat per unit time. -/
theorem reversible_heat_rate {H S T q w v : ℝ} (hH : H = q - w)
    (hG : H - T * S + w = 0) : v * q = v * T * S := by
  rw [reversible_molar_heat hH hG, mul_assoc]

/-- For a single reaction, zero current forces zero reversible heat flow. -/
theorem heat_rate_at_open_circuit {v n F q : ℝ} (hq : n * F ≠ 0)
    (hi : n * F * v = 0) : v * q = 0 := by
  rw [((mul_eq_zero.mp hi).resolve_left hq), zero_mul]

theorem entropy_zero_iff_stationary {E : ℝ → ℝ} {S n F T : ℝ} (hq : n * F ≠ 0)
    (hd : HasDerivAt E (S / (n * F)) T) : S = 0 ↔ deriv E T = 0 := by
  simp [hd.deriv, hq]

theorem heat_zero_iff_stationary {E : ℝ → ℝ} {H S T q w n F : ℝ}
    (hT : T ≠ 0) (hq : n * F ≠ 0) (hd : HasDerivAt E (S / (n * F)) T)
    (hH : H = q - w) (hG : H - T * S + w = 0) : q = 0 ↔ deriv E T = 0 := by
  rw [reversible_molar_heat hH hG, ← entropy_zero_iff_stationary hq hd]
  simp [hT]

theorem heat_at_voltage_extremum {E : ℝ → ℝ} {H S T q w n F : ℝ}
    (hq : n * F ≠ 0) (hd : HasDerivAt E (S / (n * F)) T) (hx : IsLocalExtr E T)
    (hH : H = q - w) (hG : H - T * S + w = 0) : q = 0 := by
  rw [reversible_molar_heat hH hG, (entropy_zero_iff_stationary hq hd).2 hx.deriv_eq_zero,
    mul_zero]

/-- Equilibrium minimizes host plus electrical reservoir energy under insertion. -/
theorem insertion_voltage_per_mole {G : ℝ → ℝ} {x E n F : ℝ} (hq : n * F ≠ 0)
    (hg : DifferentiableAt ℝ G x)
    (he : IsLocalMin (fun y => G y + (n * F * E) * y) x) :
    E = -deriv G x / (n * F) := by
  have hz := he.hasDerivAt_eq_zero (hg.hasDerivAt.add ((hasDerivAt_id x).const_mul (n * F * E)))
  apply (eq_div_iff hq).2
  simp only [mul_one] at hz
  linarith only [hz, mul_comm E (n * F)]

/-- Charge as insertion coordinate absorbs the Faraday conversion. -/
theorem insertion_voltage_per_charge {G : ℝ → ℝ} {x E : ℝ}
    (hg : DifferentiableAt ℝ G x) (he : IsLocalMin (fun y => G y + E * y) x) :
    E = -deriv G x := by
  simpa using insertion_voltage_per_mole (n := 1) (F := 1) (E := E) (by norm_num)
    hg (by simpa using he)

theorem maximum_of_entropy_sign_change {E S : ℝ → ℝ} {a T b q : ℝ}
    (ha : a < T) (hb : T < b) (hq : 0 < q) (hc : ContinuousAt E T)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt E (S x / q) x)
    (hl : ∀ x ∈ Ioo a T, 0 ≤ S x) (hr : ∀ x ∈ Ioo T b, S x ≤ 0) : IsLocalMax E T := by
  have L x (hx : x ∈ Ioo a T) := hd x ⟨hx.1, hx.2.trans hb⟩
  have R x (hx : x ∈ Ioo T b) := hd x ⟨ha.trans hx.1, hx.2⟩
  exact isLocalMax_of_deriv_Ioo ha hb hc
    (fun x hx => (L x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (R x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (L x hx).deriv ▸ div_nonneg (hl x hx) hq.le)
    (fun x hx => (R x hx).deriv ▸ div_nonpos_of_nonpos_of_nonneg (hr x hx) hq.le)

theorem minimum_of_entropy_sign_change {E S : ℝ → ℝ} {a T b q : ℝ}
    (ha : a < T) (hb : T < b) (hq : 0 < q) (hc : ContinuousAt E T)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt E (S x / q) x)
    (hl : ∀ x ∈ Ioo a T, S x ≤ 0) (hr : ∀ x ∈ Ioo T b, 0 ≤ S x) : IsLocalMin E T := by
  have h := maximum_of_entropy_sign_change (E := -E) (S := fun x => -S x)
    ha hb hq hc.neg (fun x hx => by simpa [neg_div] using (hd x hx).neg)
    (fun x hx => neg_nonneg.mpr (hl x hx)) (fun x hx => neg_nonpos.mpr (hr x hx))
  simpa using h.neg

/-- A voltage plateau has interior extrema and nowhere has either strict slope sign. -/
theorem plateau_counterexample (C T : ℝ) :
    IsLocalMax (fun _ : ℝ => C) T ∧ IsLocalMin (fun _ : ℝ => C) T ∧
    ∀ t : ℝ, deriv (fun _ : ℝ => C) t = 0 := by
  exact ⟨Filter.Eventually.of_forall (fun _ => le_rfl),
    Filter.Eventually.of_forall (fun _ => le_rfl), fun _ => deriv_const ..⟩

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Reversible voltage from reaction affinity and transferred molar charge. -/
def cellVoltage (A : Quantity MolarEnergy) (q : Quantity MolarCharge) :
    Quantity ElectricPotential :=
  Quantity.cast (by dim_eq) (A / q)

/-- SI formula for reversible voltage from reaction affinity and transferred molar charge. -/
@[chemlib_simp] theorem cellVoltage_value (A : Quantity MolarEnergy) (q : Quantity MolarCharge) :
    (cellVoltage A q).value = A.value / q.value := by
  unfold cellVoltage
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_cellVoltage (u : UnitScale)
    (A : Quantity MolarEnergy) (q : Quantity MolarCharge) :
    toUnits u (cellVoltage A q) =
      toUnits u A / toUnits u q := by
  unfold cellVoltage
  chemlib_units

/-- Positive affinity and charge magnitude yield a positive cell voltage. -/
theorem cellVoltage_pos (A : Quantity MolarEnergy) (q : Quantity MolarCharge)
    (hA : 0 < A.value) (hq : 0 < q.value) : 0 < (cellVoltage A q).value := by
  rw [cellVoltage_value]
  exact div_pos (by chemlib_pos) (by chemlib_thermo)

open Chemlib.Foundations Chemlib.Thermodynamics

/-- Coexisting phases predict the same reversible voltage for the same reaction. -/
theorem cellVoltage_coexistence {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] {p r : P} (h : ThermodynamicPhase.InPhaseCoexistence p r)
    (ν : S → ℝ) (q : Quantity MolarCharge) :
    cellVoltage ⟨ChemicalMixture.reactionAffinity p ν⟩ q =
      cellVoltage ⟨ChemicalMixture.reactionAffinity r ν⟩ q := by
  rw [h.affinity_eq ν]

end

open Chemlib.Foundations Chemlib.Foundations.Units

/-- A downhill mixture reaction supplies positive voltage for positive charge transfer. -/
theorem downhill_voltage_pos {M S : Type*} [Fintype S] [ChemicalMixture M S]
    (m : M) (ν : S → ℝ) (hg : ChemicalMixture.reactionGibbs m ν < 0)
    (q : Quantity MolarCharge) (hq : 0 < q.value) :
    0 < (cellVoltage ⟨ChemicalMixture.reactionAffinity m ν⟩ q).value :=
  cellVoltage_pos _ q ((ChemicalMixture.reactionAffinity_pos_iff m ν).2 hg) hq

open TafelIdentifiability DimensionalElectrochemistry Chemlib.Foundations.Units

/-- At the cell temperature, the two nominal slopes coincide and exceed RT ln(10)/F. -/
theorem dual_thermal_reading (m : TafelIdentifiability.TafelIdentifiabilityModel)
    (t : Quantity (base .temperature)) (ht : 0 < t.value) :
    let v := Real.log 10 • thermalVoltage t
    (benchmarkSlope m .volmerRDSLow v).value = (benchmarkSlope m .heyrovskySat v).value ∧
      v.value < (benchmarkSlope m .volmerRDSLow v).value :=
  benchmark_dual_slopes m _ (mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 10))
    (DimensionalElectrochemistry.thermalVoltage_pos t ht))

/-- A spatially uniform electrolyte introduces no junction correction to the cell voltage. -/
theorem uniform_cell_positive {ι : Type*} [Fintype ι] (m : LiquidJunction.LiquidJunctionSystem ι)
    (c : ι → ℝ) (a b : ℝ) (A : Quantity MolarEnergy) (q : Quantity MolarCharge)
    (hA : 0 < A.value) (hq : 0 < q.value) :
    0 < (BatteryThermodynamics.cellVoltage A q).value +
      LiquidJunction.junction m (fun i _ => c i) a b := by
  rw [LiquidJunction.junction_uniform, add_zero]
  exact BatteryThermodynamics.cellVoltage_pos A q hA hq

end Chemlib.Electrochemistry.BatteryThermodynamics

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.Electrochemistry

/-- A redox pair with the quotient measured by a Nernst cell. -/
structure RedoxNernstMixture extends ActivityMixtureState (Fin 2) where
  amount_pos : ∀ i, 0 < amount i
  /-- Quantity-valued cell state. -/
  cell : NernstQuantityBridge.NernstState
  temperature_eq : thermal.T = cell.T.value
  gas_eq : thermal.R = cell.R.value
  quotient_eq : cell.Q.value = a 1 / a 0

/-- Oxidized and reduced species retain their measured activities. -/
instance : ChemicalMixture RedoxNernstMixture (Fin 2) :=
  ChemicalMixture.comap RedoxNernstMixture.toActivityMixtureState

/-- Reduction consumes one oxidant and produces one reductant. -/
theorem RedoxNernstMixture.quotient (m : RedoxNernstMixture) :
    reactionQuotient m ![-1, 1] = m.cell.Q.value := by
  rw [m.quotient_eq, reactionQuotient, Fin.prod_univ_two]
  change m.a 0 ^ (-1 : ℝ) * m.a 1 ^ (1 : ℝ) = _
  rw [Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, mul_comm]

end Chemlib.Bridges

end

/-! # Reversible voltage, junction corrections and limiting currents -/

@[expose] public section

namespace Chemlib.Electrochemistry.ElectrochemicalSystemsSynthesis

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge
open Chemlib.Foundations.UnitSystems
open Chemlib.Foundations Chemlib.Thermodynamics BatteryThermodynamics
open LiquidJunction NernstQuantityBridge RotatingDisk TafelKinetics

/-- Interchanging the junction endpoints cancels its contribution to the mean reading. -/
theorem junctionMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : LiquidJunction.LiquidJunctionSystem ι)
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
theorem ambiguousSlope (m : TafelIdentifiability.TafelIdentifiabilityModel) {f : ℝ} (hf : 0 < f) :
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
