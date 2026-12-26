/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Electrochemistry.LiquidJunction
public import Chemlib.Electrochemistry.DimensionalElectrochemistry
public import Chemlib.Electrochemistry.TafelIdentifiability.Main

public import Chemlib.Meta.ChemTacticsCore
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

## Physical scope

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
theorem dual_thermal_reading (m : TafelIdentifiability.ModelAssumptions)
    (t : Quantity (base .temperature)) (ht : 0 < t.value) :
    let v := Real.log 10 • thermalVoltage t
    (benchmarkSlope m .volmerRDSLow v).value = (benchmarkSlope m .heyrovskySat v).value ∧
      v.value < (benchmarkSlope m .volmerRDSLow v).value :=
  benchmark_dual_slopes m _ (mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 10))
    (DimensionalElectrochemistry.thermalVoltage_pos t ht))

/-- A spatially uniform electrolyte introduces no junction correction to the cell voltage. -/
theorem uniform_cell_positive {ι : Type*} [Fintype ι] (m : LiquidJunction.ModelAssumptions ι)
    (c : ι → ℝ) (a b : ℝ) (A : Quantity MolarEnergy) (q : Quantity MolarCharge)
    (hA : 0 < A.value) (hq : 0 < q.value) :
    0 < (BatteryThermodynamics.cellVoltage A q).value +
      LiquidJunction.junction m (fun i _ => c i) a b := by
  rw [LiquidJunction.junction_uniform, add_zero]
  exact BatteryThermodynamics.cellVoltage_pos A q hA hq

end Chemlib.Electrochemistry.BatteryThermodynamics
