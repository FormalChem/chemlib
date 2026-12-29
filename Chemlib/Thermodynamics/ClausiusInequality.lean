/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.Units
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Meta.Basic
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.Premises
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# Clausius inequality

Heat is positive into the system. A ledger tested against a continuous weight
records heat by reservoir temperature. Unit weight gives total heat. Carnot
auxiliaries cancel each contact of a cycle, leaving only the reference bath.
Kelvin-Planck then bounds heat uptake from that bath (the cyclic work output).

States belong to one reversibly connected equilibrium component. Entropy is
constructed from reversible access to each state from an origin. Reversibility
means that a return process restores the system and cancels every bath exchange.
Continuous histories on a normalized time interval are quasi-static limits of
finite operations with the same endpoints, tested against every continuous weight.

## Physical Scope

- **Premise structure**: `ClausiusCycleModel (State : Type*)` (no parent; 7 local fields: positive
  reference bath temperature `reference : Temperature` with `Temperature = {t : ℝ // 0 < t}` in `K`,
  base state `origin : State`, process admissibility `possible : State → State → Ledger → Prop` with
  heat in `J` and `Ledger = C(Temperature, ℝ) → ℝ`, path composition `compose`, single-bath
  `kelvinPlanck`, reversible two-bath `carnot`, and bidirectional reference-bath `access`);
  `HeatPath` (2 fields: continuous `temperature` and `heatRate`) separately represents continuous
  heat histories on `[0, 1]`.
- **Physical idealizations**: Models equilibrium states on one reversibly connected component
  (`access`) exchanging heat (positive into the system) with positive-temperature thermal reservoirs
  recorded as continuous-weight ledgers (`bath`, `ledger`, `HeatPath.exchange`), assuming the
  Kelvin–Planck second law (`kelvinPlanck`), ideal reversible Carnot auxiliaries (`carnot`), and
  continuous histories realized as weak limits of finite-contact processes (`Attainable`,
  `LimitReversible`); negative absolute temperatures and disconnected state components are excluded.
- **Validity regime**: Equation-of-state-independent and free of dimensionless cutoffs: applies to
  any state type `State` and positive bath temperatures `0 < t.val` (`K`) satisfying the seven
  axioms of `ClausiusCycleModel`, covering both finite-contact sums (`reducedHeat`, `J·K⁻¹`) and
  continuous attainable paths on `[0, 1]` (`HeatPath`, `Attainable`).
- **Failure modes**: Violating `kelvinPlanck` breaks `finite_cycle_clausius`,
  `finite_reversible_cycle_eq_zero`, `finite_path_clausius`, `finite_reversible_iff_entropy_eq`,
  `finite_isolated_entropy_nondecreasing`, `integral_path_clausius`, `integral_cycle_clausius`, and
  `clausiusCycleModel_bridge`; violating `carnot` or `compose` breaks `carnot_reference_heat` and
  `reference_compensation`, preventing reduction of multi-bath exchanges to the reference bath;
  violating `access` removes the `entropy` construction and `entropy_difference_reference`; dropping
  `Attainable M a b p.exchange` removes the reachability hypothesis of `integral_path_clausius`,
  `isolated_entropy_nondecreasing`, `isolated_entropy_eq_iff_reversible`, and
  `clausiusCycleModel_bridge`, while dropping adiabaticity (`∀ t ∈ Set.Icc 0 1, p.heatRate t = 0`)
  removes the hypothesis of `isolated_entropy_nondecreasing` and
  `isolated_entropy_eq_iff_reversible` (and makes the second conjunct of
  `clausiusCycleModel_bridge`,
  which places adiabaticity as an implication hypothesis, vacuous).
- **Regime-independent results**: Although every theorem after `ClausiusCycleModel`
  accepts `M : ClausiusCycleModel State` as a bundled parameter, `carnot_reference_heat` uses only
  `M.carnot`,
  `reference_compensation` uses only `M.carnot` and `M.compose`, `entropy_difference_reference` uses
  only `M.access` and `M.compose`, `isothermal_path_of_single_exchange` uses only the
  isothermal-path hypothesis `ht` and the supplied single-bath `M.possible` hypothesis,
  `finite_cycle_clausius` and `finite_reversible_cycle_eq_zero` do not use `M.access` or continuous
  limits, and `finite_path_clausius`, `finite_reversible_iff_entropy_eq`,
  `finite_isolated_entropy_nondecreasing`, and `finite_isolated_entropy_eq_iff_reversible` hold
  without continuous `HeatPath` or quasi-static limit assumptions.
-/
@[expose] public section
namespace Chemlib.Thermodynamics.ClausiusInequality

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Positive absolute reservoir temperature. -/
abbrev Temperature := {t : ℝ // 0 < t}

/-- Convert a positive-temperature premise to the subtype used by this module. -/
def Temperature.toPositiveTemperature (t : Temperature) :
    Chemlib.Foundations.Premises.PositiveTemperature :=
  ⟨t.val, t.property⟩

/-- Convert a positive-temperature premise to the subtype used by this module. -/
def Temperature.ofPositiveTemperature
    (t : Chemlib.Foundations.Premises.PositiveTemperature) : Temperature :=
  ⟨t.T, t.T_pos⟩

@[simp] theorem Temperature.ofPositiveTemperature_toPositiveTemperature (t : Temperature) :
    Temperature.ofPositiveTemperature (Temperature.toPositiveTemperature t) = t := by
  rfl

@[simp] theorem Temperature.toPositiveTemperature_ofPositiveTemperature
    (t : Chemlib.Foundations.Premises.PositiveTemperature) :
    Temperature.toPositiveTemperature (Temperature.ofPositiveTemperature t) = t := by
  rfl
/-- Continuous function used to weight heat exchanges by reservoir temperature. -/
abbrev Weight := C(Temperature, ℝ)
/-- Heat exchange evaluated against each continuous temperature weight. -/
abbrev Ledger := Weight → ℝ
/-- Reservoir temperature paired with signed heat absorbed by the system. -/
abbrev Contact := Temperature × ℝ

/-- Weighted heat exchange with one reservoir. -/
def bath (t : Temperature) (q : ℝ) : Ledger := fun w => q * w t

/-- Total weighted heat exchange over a finite list of contacts. -/
def ledger (c : List Contact) : Ledger := (c.map fun p => bath p.1 p.2).sum

/-- Sum of signed heats divided by their respective reservoir temperatures. -/
def reducedHeat (c : List Contact) : ℝ := (c.map fun p => p.2 / p.1.val).sum

open Chemlib.Foundations.Premises in
/-- A single bath contributes the exchanged heat divided by its absolute temperature. -/
@[chemlib_simp]
theorem reducedHeat_singleton (t : PositiveTemperature) (q : ℝ) :
    reducedHeat [(⟨t.T, t.T_pos⟩, q)] = q / t.T := by simp [reducedHeat]

/-- The Carnot field specifies the signed heat ratio of a reversible auxiliary.
The last field supplies reference-bath access in both directions. -/
structure ClausiusCycleModel (State : Type*) where
  /-- Positive temperature of the reference thermal reservoir. -/
  reference : Temperature
  /-- Reference equilibrium state where entropy is anchored to zero. -/
  origin : State
  /-- Accessibility relation for a transition carrying a given heat ledger. -/
  possible : State → State → Ledger → Prop
  compose {a b d : State} {e f : Ledger} :
    possible a b e → possible b d f → possible a d (e + f)
  kelvinPlanck {a : State} {q : ℝ} : possible a a (bath reference q) → q ≤ 0
  carnot (a : State) (t : Temperature) (q : ℝ) :
    ∃ r : ℝ, r * t.val = -q * reference.val ∧ possible a a (bath t q + bath reference r)
  access (x : State) : ∃ q : ℝ,
    possible origin x (bath reference q) ∧ possible x origin (bath reference (-q))

variable {State : Type*} (M : ClausiusCycleModel State)

/-- A possible process with a possible return that cancels its heat exchanges. -/
def Reversible (a b : State) (e : Ledger) : Prop :=
  M.possible a b e ∧ M.possible b a (-e)

/-- Entropy relative to the origin computed from reversible reference-bath heat. -/
def entropy (x : State) : ℝ := (M.access x).choose / M.reference.val

private theorem bath_add (t : Temperature) (q r : ℝ) :
    bath t (q + r) = bath t q + bath t r := by
  ext w
  exact add_mul _ _ _

private theorem bath_neg (t : Temperature) (q : ℝ) : bath t (-q) = -bath t q := by
  ext w
  exact neg_mul _ _

private theorem bath_zero (t : Temperature) : bath t 0 = 0 := by
  ext w
  simp [bath]

/-- Heat at the reference port after cancelling one contact. -/
theorem carnot_reference_heat (a : State) (t : Temperature) (q : ℝ) :
    M.possible a a (bath t (-q) + bath M.reference (M.reference.val * (q / t.val))) := by
  obtain ⟨r, hr, hop⟩ := M.carnot a t (-q)
  have he : r = M.reference.val * (q / t.val) := by
    apply (mul_right_cancel₀ t.property.ne')
    calc
      r * t.val = q * M.reference.val := by simpa using hr
      _ = M.reference.val * (q / t.val) * t.val := by
        rw [mul_assoc, div_mul_cancel₀ _ t.property.ne', mul_comm]
  rwa [← he]

private theorem idle (a : State) : M.possible a a 0 := by
  simpa [bath_zero] using carnot_reference_heat M a M.reference 0

private theorem reversible_add {a : State} {e f : Ledger}
    (he : Reversible M a a e) (hf : Reversible M a a f) : Reversible M a a (e + f) :=
  ⟨M.compose he.1 hf.1, by simpa only [neg_add] using M.compose he.2 hf.2⟩

/-- A finite bank of reversible auxiliaries transfers all contacts to one bath. -/
theorem reference_compensation (a : State) (c : List Contact) :
    Reversible M a a (bath M.reference (M.reference.val * reducedHeat c) - ledger c) := by
  induction c with
  | nil =>
    simpa [Reversible, ledger, reducedHeat, bath_zero] using And.intro (idle M a) (idle M a)
  | cons p c ih =>
    let t := p.1
    let q := p.2
    have h : Reversible M a a (bath M.reference (M.reference.val * (q / t.val)) - bath t q) := by
      constructor
      · simpa only [bath_neg, sub_eq_add_neg, add_comm] using carnot_reference_heat M a t q
      · rw [neg_sub]
        simpa only [neg_neg, neg_div, mul_neg, bath_neg, sub_eq_add_neg] using
          carnot_reference_heat M a t (-q)
    convert reversible_add M h ih using 1
    simp only [ledger, reducedHeat, List.map_cons, List.sum_cons, mul_add, bath_add, t, q]
    abel

private theorem reference_bound {a b : State} {q r : ℝ}
    (hf : M.possible a b (bath M.reference q)) (hb : M.possible b a (bath M.reference (-r))) :
    q ≤ r := by
  have hc := M.compose hf hb
  rw [← bath_add] at hc
  linarith [M.kelvinPlanck hc]

theorem finite_cycle_clausius {a : State} {c : List Contact} (h : M.possible a a (ledger c)) :
    reducedHeat c ≤ 0 := by
  have hc := M.compose h (reference_compensation M a c).1
  rw [add_sub_cancel] at hc
  exact nonpos_of_mul_nonpos_right (M.kelvinPlanck hc) M.reference.property

private theorem to_reference {a b : State} {c : List Contact}
    (h : Reversible M a b (ledger c)) :
    Reversible M a b (bath M.reference (M.reference.val * reducedHeat c)) := by
  constructor
  · simpa only [add_sub_cancel] using M.compose h.1 (reference_compensation M b c).1
  · have hs := M.compose h.2 (reference_compensation M a c).2
    convert hs using 1
    abel

theorem finite_reversible_cycle_eq_zero {a : State} {c : List Contact}
    (h : Reversible M a a (ledger c)) : reducedHeat c = 0 := by
  have hr := (to_reference M h).2
  rw [← bath_neg] at hr
  have hb := M.kelvinPlanck hr
  have hp := M.reference.property
  nlinarith [finite_cycle_clausius M h.1]

/-- Reversible reference-bath heat depends only on the endpoints. -/
theorem entropy_difference_reference (a b : State) :
    Reversible M a b (bath M.reference (M.reference.val * (entropy M b - entropy M a))) := by
  have ha := (M.access a).choose_spec
  have hb := (M.access b).choose_spec
  have he : M.reference.val * (entropy M b - entropy M a) =
      -(M.access a).choose + (M.access b).choose := by
    unfold entropy
    field_simp [M.reference.property.ne']
    ring
  rw [he]
  constructor
  · rw [bath_add]
    exact M.compose ha.2 hb.1
  · rw [← bath_neg, neg_add_rev, neg_neg, bath_add]
    exact M.compose hb.2 ha.1

theorem finite_path_clausius {a b : State} {c : List Contact} (h : M.possible a b (ledger c)) :
    reducedHeat c ≤ entropy M b - entropy M a := by
  have hf := M.compose h (reference_compensation M b c).1
  rw [add_sub_cancel] at hf
  have hb := (entropy_difference_reference M a b).2
  rw [← bath_neg] at hb
  exact le_of_mul_le_mul_left (reference_bound M hf hb) M.reference.property

theorem finite_reversible_iff_entropy_eq {a b : State} {c : List Contact}
    (h : M.possible a b (ledger c)) :
    Reversible M a b (ledger c) ↔ entropy M b - entropy M a = reducedHeat c := by
  constructor
  · intro hrev
    have hb := (to_reference M hrev).2
    rw [← bath_neg] at hb
    exact le_antisymm (le_of_mul_le_mul_left
      (reference_bound M (entropy_difference_reference M a b).1 hb) M.reference.property)
      (finite_path_clausius M h)
  · intro he
    have hb := (entropy_difference_reference M a b).2
    rw [he] at hb
    refine ⟨h, ?_⟩
    convert M.compose hb (reference_compensation M a c).1 using 1
    abel

theorem finite_isolated_entropy_nondecreasing {a b : State} (h : M.possible a b 0) :
    entropy M a ≤ entropy M b := by
  have hl := finite_path_clausius (c := []) M (by simpa [ledger] using h)
  simpa [reducedHeat] using hl

theorem finite_isolated_entropy_eq_iff_reversible {a b : State} (h : M.possible a b 0) :
    entropy M b = entropy M a ↔ Reversible M a b 0 := by
  simpa [ledger, reducedHeat, sub_eq_zero] using
    (finite_reversible_iff_entropy_eq (c := []) M (by simpa [ledger] using h)).symm

/-- Endpoint-preserving finite approximations recover the heat at every
continuous test weight. The same sequence must work for all weights. -/
def Attainable (a b : State) (e : Ledger) : Prop :=
  ∃ c : ℕ → List Contact, (∀ n, M.possible a b (ledger (c n))) ∧
    ∀ w, Tendsto (fun n => ledger (c n) w) atTop (𝓝 (e w))

/-- Continuous reservoir temperature and heat rate along a process. -/
structure HeatPath where
  /-- Continuous reservoir temperature along the normalized parameter interval. -/
  temperature : C(ℝ, Temperature)
  /-- Continuous heat-absorption rate along the normalized parameter interval. -/
  heatRate : C(ℝ, ℝ)

/-- Weighted heat integrated over the normalized time interval. -/
def HeatPath.exchange (p : HeatPath) : Ledger := fun w =>
  ∫ t in (0 : ℝ)..1, p.heatRate t * w (p.temperature t)

/-- Attainability in both directions with opposite heat exchanges. -/
def LimitReversible (a b : State) (e : Ledger) : Prop :=
  Attainable M a b e ∧ Attainable M b a (-e)

private theorem attainable_finite {a b : State} {c : List Contact} (h : M.possible a b (ledger c)) :
    Attainable M a b (ledger c) :=
  ⟨fun _ => c, fun _ => h, fun _ => tendsto_const_nhds⟩

/-- A feasible isothermal contact realizes any continuous heat rate of the same total heat. -/
theorem isothermal_path_of_single_exchange {a b : State} (p : HeatPath) (t : Temperature)
    (ht : ∀ u ∈ Set.Icc (0 : ℝ) 1, p.temperature u = t)
    (h : M.possible a b (bath t (∫ u in (0 : ℝ)..1, p.heatRate u))) :
    Attainable M a b p.exchange := by
  let c : List Contact := [(t, ∫ u in (0 : ℝ)..1, p.heatRate u)]
  have he : ledger c = p.exchange := by
    ext w
    simp only [c, ledger, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bath, HeatPath.exchange, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro u hu
    change p.heatRate u * w t = p.heatRate u * w (p.temperature u)
    rw [ht u (by simpa using hu)]
  rw [← he]
  apply attainable_finite
  simpa [ledger, c] using h

private def inverseTemperature : Weight :=
  ⟨fun t => 1 / t.val, continuous_const.div continuous_subtypeVal (fun t => t.property.ne')⟩

/-- With entropy as state coordinate, admissible ledgers satisfy the reduced-heat bound. -/
theorem clausiusCycleModel_nonempty : Nonempty (ClausiusCycleModel ℝ) := by
  refine ⟨{
    reference := ⟨1, one_pos⟩
    origin := 0
    possible := fun a b e => e inverseTemperature ≤ b - a
    compose := ?_
    kelvinPlanck := ?_
    carnot := ?_
    access := ?_ }⟩
  · intro a b d e f he hf
    change e inverseTemperature + f inverseTemperature ≤ d - a
    linarith
  · intro a q h
    simpa [bath, inverseTemperature] using h
  · intro a t q
    refine ⟨-q / t.val, by field_simp [t.property.ne'], ?_⟩
    simp [bath, inverseTemperature, div_eq_mul_inv]
  · intro x
    exact ⟨x, by simp [bath, inverseTemperature], by simp [bath, inverseTemperature]⟩

private theorem ledger_inverse (c : List Contact) :
    ledger c inverseTemperature = reducedHeat c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    change p.2 * (1 / p.1.val) + ledger c inverseTemperature = p.2 / p.1.val + reducedHeat c
    rw [ih, div_eq_mul_inv, one_mul, div_eq_mul_inv]

private theorem attainable_bound {a b : State} {e : Ledger} (h : Attainable M a b e) :
    e inverseTemperature ≤ entropy M b - entropy M a := by
  obtain ⟨c, hc, hlim⟩ := h
  apply le_of_tendsto (hlim inverseTemperature)
  exact Filter.Eventually.of_forall fun n => (ledger_inverse (c n)) ▸ finite_path_clausius M (hc n)

private theorem integral_inverse (p : HeatPath) :
    p.exchange inverseTemperature = ∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val := by
  simp [HeatPath.exchange, inverseTemperature, div_eq_mul_inv]

theorem integral_path_clausius {a b : State} (p : HeatPath) (h : Attainable M a b p.exchange) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) ≤ entropy M b - entropy M a := by
  rw [← integral_inverse]
  exact attainable_bound M h

theorem integral_cycle_clausius {a : State} (p : HeatPath) (h : Attainable M a a p.exchange) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) ≤ 0 := by
  simpa using integral_path_clausius M p h

theorem integral_reversible_cycle_eq_zero {a : State} (p : HeatPath)
    (h : LimitReversible M a a p.exchange) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) = 0 := by
  apply le_antisymm (integral_cycle_clausius M p h.1)
  simpa [integral_inverse] using attainable_bound M h.2

private theorem isolated_exchange (p : HeatPath) (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.heatRate t = 0) :
    p.exchange = 0 := by
  ext w
  change (∫ t in (0 : ℝ)..1, p.heatRate t * w (p.temperature t)) = 0
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [hi t (by simpa using ht)]
    _ = 0 := by simp

theorem isolated_entropy_nondecreasing {a b : State} (p : HeatPath)
    (h : Attainable M a b p.exchange) (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.heatRate t = 0) :
    entropy M a ≤ entropy M b := by
  simpa [isolated_exchange p hi] using attainable_bound M h

theorem isolated_entropy_eq_iff_reversible {a b : State} (p : HeatPath)
    (h : Attainable M a b p.exchange) (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.heatRate t = 0) :
    entropy M b = entropy M a ↔ LimitReversible M a b p.exchange := by
  have hz := isolated_exchange p hi
  constructor
  · intro he
    refine ⟨h, ?_⟩
    have hb := (entropy_difference_reference M a b).2
    rw [he, sub_self, mul_zero, bath_zero, neg_zero] at hb
    rw [hz, neg_zero]
    exact attainable_finite (c := []) M (by simpa [ledger] using hb)
  · intro hr
    exact le_antisymm (by simpa [hz] using attainable_bound M hr.2)
      (isolated_entropy_nondecreasing M p h hi)

theorem clausiusCycleModel_bridge {a b : State} (p : HeatPath) (h : Attainable M a b p.exchange) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) ≤ entropy M b - entropy M a ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, p.heatRate t = 0) →
      (entropy M b = entropy M a ↔ LimitReversible M a b p.exchange)) :=
  ⟨integral_path_clausius M p h, isolated_entropy_eq_iff_reversible M p h⟩

end

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Reduced heat for a single reservoir contact. -/
noncomputable def contactEntropy
    (heat : Quantity Energy) (bathT : Quantity (base .temperature)) :
    Quantity Entropy :=
  Quantity.cast (by dim_eq) (heat / bathT)

/-- Evaluate the ratio in SI coordinates. -/
@[chemlib_simp] theorem contactEntropy_value
    (heat : Quantity Energy) (bathT : Quantity (base .temperature)) :
    (contactEntropy heat bathT).value = heat.value / bathT.value := by
  unfold contactEntropy
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_contactEntropy (u : UnitScale)
    (heat : Quantity Energy) (bathT : Quantity (base .temperature)) :
    toUnits u (contactEntropy heat bathT) = toUnits u heat / toUnits u bathT := by
  unfold contactEntropy
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem contactEntropy_recover
    (heat : Quantity Energy) (bathT : Quantity (base .temperature))
    (h : 0 < bathT.value) :
    (contactEntropy heat bathT).value * bathT.value = heat.value := by
  rw [contactEntropy_value]
  have hn : bathT.value ≠ 0 := by chemlib_pos
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- A single entry in the heat ledger gives exactly the contact entropy. -/
theorem ledger_entry (q : Quantity Energy) (t : Premises.PositiveTemperature) :
    reducedHeat [(⟨t.T, t.T_pos⟩, q.value)] = (contactEntropy q (temperatureQuantity t)).value :=
  reducedHeat_singleton t q.value
end ThermoUnits


open Chemlib.Foundations Chemlib.Foundations.Units ThermodynamicPhase

/-- Reversible heat equal to the enthalpy–Gibbs gap transfers the molar entropy. -/
theorem phase_reduced_heat {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) :
    reducedHeat [(⟨(temperature p).T, (temperature p).T_pos⟩,
      molarEnthalpy p - molarGibbs p)] = molarEntropy p := by
  rw [reducedHeat_singleton, gibbs_eq, sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (temperature p).T_pos.ne'

/-- The amount-scaled enthalpy gap equals reversible heat at the phase temperature. -/
theorem extensive_heat {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) (n : Quantity (base .amount)) :
    n.value * (molarEnthalpy p - molarGibbs p) =
      (temperature p).T * (n.value * molarEntropy p) := by
  rw [mul_sub, ← Chemlib.Thermodynamics.Units.phase_gibbs p n]
  exact sub_sub_cancel _ _

open Chemlib.Meta.MaxwellTactics

variable {U H F G t s p v : ℝ}

/-- In a reversible isotherm the entropy term equals heat inferred from internal energy. -/
theorem reversible_heat (l : Legendre U H F G t s p v) : U - F = t * s := by
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; chemlib_maxwell)

/-- At a common temperature the two heat evaluations cancel on a return leg. -/
theorem return_heat (l : Legendre U H F G t s p v) : U - F + (G - H) = 0 := by
  have hh : H = G + t * s := by chemlib_maxwell
  rw [reversible_heat l, hh]
  ring

end Chemlib.Thermodynamics.ClausiusInequality
