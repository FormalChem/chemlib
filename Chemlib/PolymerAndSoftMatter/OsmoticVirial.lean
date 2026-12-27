/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Thermodynamics.FluidPhases
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Chemlib.Foundations.Premises
public import Chemlib.PolymerAndSoftMatter.FloryHuggins
public import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Osmotic virial expansion of a binary polymer solution

The incompressible Flory-Huggins lattice uses one solvent molar volume per
site. At fixed polymer content the derivative of the extensive mixing free
energy with respect to solvent content is f - phi * f'. Solvent equilibrium
balances this chemical potential against the pressure work V1 * Pi.

Mass concentration c gives phi = vBar * c, with constant partial specific
volume vBar. The number of sites per chain is based on the number-average
molar mass Mn. The model has one constant binary interaction parameter and
excludes ternary interactions and polyelectrolyte effects. In the mass concentration
expansion `Π / (R T) = c / Mn + A₂ c² + …`, `secondVirial` is
`A₂ = (1/2 - χ) vBar² / V1` (m³·mol·kg⁻² for c in kg·m⁻³).

Reference: P. J. Flory, Principles of Polymer Chemistry (1953), Ch. XII.

## Physical Scope

- **Dimensions and positivity:** `R` (J·mol⁻¹·K⁻¹) and `T` (K) are positive inherited constants.
  `Mn` (kg·mol⁻¹), solvent molar volume `V1` (m³·mol⁻¹), and partial specific volume `vBar`
  (m³·kg⁻¹) are strictly positive, while `χ` is dimensionless.
- **Model choices:** Incompressible binary Flory–Huggins lattice with φ = vBar · c, constant
  vBar, and constant χ, excluding ternary and polyelectrolyte effects.
- **Validity window:** For dimensionless volume fraction 0 ≤ φ < 1,
  `osmoticPressure_remainder_bound` controls the cubic tail. χ > 1/2 corresponds to a negative
  second virial coefficient (`secondVirial_neg_iff`).
  The free-energy derivatives require 0 < φ < 1. The dilute limits approach zero from
  positive c. The analytic estimate `logTail_abs_le` holds on the larger interval |φ| < 1.
- **Failure modes:** At φ ≥ 1 the solvent fraction is nonpositive. Lean's total `Real.log`
  still gives algebraic identities for pressure balance and expansion, including the factored
  identity for c > 0. Physical predictions require 0 ≤ vBar · c < 1.
- **Premise structure:** `OsmoticVirialModel` has seven local fields (`Mn`, `V1`, `vBar`, `χ`,
  `Mn_pos`, `V1_pos`, `vBar_pos`), plus four inherited fields from `ThermalState`.
-/
@[expose] public section
namespace Chemlib.PolymerAndSoftMatter.OsmoticVirial

open Chemlib.Foundations.Premises (ThermalState)

open Filter Set
open scoped Topology

noncomputable section

/-- Positive molar mass and volume scales with a Flory–Huggins interaction parameter. -/
structure OsmoticVirialModel extends ThermalState where
  /-- Number-average polymer molar mass. -/
  Mn : ℝ
  /-- Solvent molar volume. -/
  V1 : ℝ
  /-- Polymer specific volume. -/
  vBar : ℝ
  /-- Polymer–solvent interaction parameter. -/
  χ : ℝ
  Mn_pos : 0 < Mn
  V1_pos : 0 < V1
  vBar_pos : 0 < vBar

/-- Molar polymer volume divided by molar solvent volume. -/
def chainSites (m : OsmoticVirialModel) : ℝ := m.vBar * m.Mn / m.V1

/-- Solvent chemical potential of mixing in units of R*T. -/
def solventPotential (N χ φ : ℝ) : ℝ :=
  Real.log (1 - φ) + (1 - 1 / N) * φ + χ * φ ^ 2

/-- Pressure obtained by balancing solvent mixing and pressure work. -/
def osmoticPressure (m : OsmoticVirialModel) (c : ℝ) : ℝ :=
  -(m.R * m.T / m.V1) * solventPotential (chainSites m) m.χ (m.vBar * c)

/-- Coefficient A₂ of c² in Π/(R T) for polymer mass concentration c. -/
def secondVirial (m : OsmoticVirialModel) : ℝ :=
  m.vBar ^ 2 / m.V1 * (1 / 2 - m.χ)

/-- Pressure of independent chains at mass concentration c (van 't Hoff law). -/
def idealPressure (m : OsmoticVirialModel) (c : ℝ) : ℝ := m.R * m.T * c / m.Mn

/-- Tail of -log(1 - phi) after retaining the linear and quadratic terms. -/
def logTail (φ : ℝ) : ℝ := -Real.log (1 - φ) - φ - φ ^ 2 / 2

variable (m : OsmoticVirialModel)

theorem solventPotential_eq_freeEnergy_sub {N χ φ : ℝ} (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    solventPotential N χ φ = FloryHuggins.mixingFreeEnergy N χ φ -
      φ * deriv (FloryHuggins.mixingFreeEnergy N χ) φ := by
  rw [(FloryHuggins.hasDerivAt_fhFreeEnergy (χ := χ) hN hφ).deriv]
  unfold solventPotential FloryHuggins.mixingFreeEnergy FloryHuggins.fhDeriv1
    FloryHuggins.mixingFreeEnergyDeriv1
  ring

/-- At fixed polymer content, adding solvent changes total lattice volume x one-for-one.
The reference volume is one mole of sites. -/
theorem solventPotential_hasDerivAt_totalFreeEnergy {N χ φ : ℝ} (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fun x => x * FloryHuggins.mixingFreeEnergy N χ (φ / x))
      (solventPotential N χ φ) 1 := by
  have hfrac : HasDerivAt (fun x : ℝ => φ / x) (-φ) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) φ).fun_div (hasDerivAt_id 1) one_ne_zero
  have hf := FloryHuggins.hasDerivAt_fhFreeEnergy (χ := χ) hN hφ
  have hf' : HasDerivAt (FloryHuggins.mixingFreeEnergy N χ) (FloryHuggins.fhDeriv1 N χ φ)
      (φ / 1) := by simpa using hf
  have hcomp := hf'.comp 1 hfrac
  apply ((hasDerivAt_id (1 : ℝ)).mul hcomp).congr_deriv
  rw [solventPotential_eq_freeEnergy_sub hN hφ, hf.deriv]
  simp
  ring

/-- Algebraic pressure balance. Its physical use requires `0 ≤ vBar * c < 1`. -/
theorem osmoticPressure_eq_iff_equilibrium (c p : ℝ) :
    p = osmoticPressure m c ↔
      m.V1 * p + m.R * m.T * solventPotential (chainSites m) m.χ (m.vBar * c) = 0 := by
  unfold osmoticPressure
  field_simp [m.V1_pos.ne']
  constructor <;> intro h <;> linarith

theorem osmoticPressure_zero : osmoticPressure m 0 = 0 := by
  simp [osmoticPressure, solventPotential]

theorem logTail_abs_le {φ : ℝ} (hφ : |φ| < 1) :
    |logTail φ| ≤ |φ| ^ 3 / (1 - |φ|) := by
  have h := Real.abs_log_sub_add_sum_range_le hφ 2
  norm_num [Finset.sum_range_succ] at h
  rw [show logTail φ = -(φ + φ ^ 2 / 2 + Real.log (1 - φ)) by unfold logTail; ring, abs_neg]
  exact h

/-- Algebraic expansion with the same total logarithm on both sides. For a positive
solvent fraction and the physical error estimate use `osmoticPressure_physical`. -/
theorem osmoticPressure_virial (c : ℝ) :
    osmoticPressure m c = idealPressure m c + m.R * m.T * secondVirial m * c ^ 2 +
      (m.R * m.T / m.V1) * logTail (m.vBar * c) := by
  unfold osmoticPressure solventPotential chainSites idealPressure secondVirial logTail
  field_simp [m.vBar_pos.ne', m.Mn_pos.ne', m.V1_pos.ne']
  ring

/-- Factoring requires nonzero concentration. Interpret this physically for
`0 < vBar * c < 1`. -/
theorem osmoticPressure_virial_factored {c : ℝ} (hc : 0 < c) :
    osmoticPressure m c = idealPressure m c *
      (1 + secondVirial m * m.Mn * c + m.Mn * logTail (m.vBar * c) / (m.V1 * c)) := by
  rw [osmoticPressure_virial, idealPressure]
  field_simp [hc.ne', m.Mn_pos.ne', m.V1_pos.ne']

theorem osmoticPressure_remainder_bound {c : ℝ} (hc : 0 ≤ c) (hφ : m.vBar * c < 1) :
    |osmoticPressure m c - idealPressure m c - m.R * m.T * secondVirial m * c ^ 2| ≤
      (m.R * m.T / m.V1) * (m.vBar * c) ^ 3 / (1 - m.vBar * c) := by
  have hnn := mul_nonneg m.vBar_pos.le hc
  have hscale := div_pos (mul_pos m.R_pos m.T_pos) m.V1_pos
  have h := logTail_abs_le (show |m.vBar * c| < 1 by rwa [abs_of_nonneg hnn])
  rw [abs_of_nonneg hnn] at h
  rw [osmoticPressure_virial, show ∀ a b d : ℝ, a + b + d - a - b = d by intros; ring,
    abs_mul, abs_of_pos hscale, mul_div_assoc (m.R * m.T / m.V1)]
  exact mul_le_mul_of_nonneg_left h hscale.le

/-- On the physical interval the solvent fraction is positive, and solving the
pressure balance gives the mass concentration expansion with a controlled remainder. -/
theorem osmoticPressure_physical {c p : ℝ} (hφ : m.vBar * c ∈ Ico 0 1)
    (heq : m.V1 * p + m.R * m.T * solventPotential (chainSites m) m.χ (m.vBar * c) = 0) :
    0 < 1 - m.vBar * c ∧
    p = idealPressure m c + m.R * m.T * secondVirial m * c ^ 2 +
      (m.R * m.T / m.V1) * logTail (m.vBar * c) ∧
    |p - idealPressure m c - m.R * m.T * secondVirial m * c ^ 2| ≤
      (m.R * m.T / m.V1) * (m.vBar * c) ^ 3 / (1 - m.vBar * c) := by
  rw [(osmoticPressure_eq_iff_equilibrium m c p).mpr heq]
  exact ⟨sub_pos.mpr hφ.2, osmoticPressure_virial m c,
    osmoticPressure_remainder_bound m (nonneg_of_mul_nonneg_right hφ.1 m.vBar_pos) hφ.2⟩

theorem secondVirial_pos_iff : 0 < secondVirial m ↔ m.χ < 1 / 2 := by
  simp [secondVirial, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_pos m.vBar_pos) m.V1_pos)]

theorem secondVirial_zero_iff : secondVirial m = 0 ↔ m.χ = 1 / 2 := by
  rw [secondVirial, mul_eq_zero, or_iff_right (div_pos (sq_pos_of_pos m.vBar_pos) m.V1_pos).ne',
    sub_eq_zero, eq_comm]

theorem secondVirial_neg_iff : secondVirial m < 0 ↔ 1 / 2 < m.χ := by
  have h := div_pos (sq_pos_of_pos m.vBar_pos) m.V1_pos
  rw [secondVirial, mul_neg_iff]
  simp [h, h.not_gt]

theorem idealPressure_strictMono : StrictMono (idealPressure m) := by
  intro a b hab
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (mul_pos m.R_pos m.T_pos)) m.Mn_pos

theorem osmoticPressure_hasDerivAt_zero :
    HasDerivAt (osmoticPressure m) (m.R * m.T / m.Mn) 0 := by
  have hx := (hasDerivAt_id (0 : ℝ)).const_mul m.vBar
  have hlog := (hx.const_sub 1).log (by simp : (1 : ℝ) - m.vBar * 0 ≠ 0)
  apply (((hlog.add (hx.const_mul (1 - 1 / chainSites m))).add
    ((hx.pow 2).const_mul m.χ)).const_mul (-(m.R * m.T / m.V1))).congr_deriv
  simp [chainSites]
  field_simp [m.V1_pos.ne', m.Mn_pos.ne', m.vBar_pos.ne']
  ring

/-- The zero-concentration intercept of the reduced pressure gives reciprocal Mn. -/
theorem reducedPressure_tendsto_inv_molarMass :
    Tendsto (fun c => osmoticPressure m c / (m.R * m.T * c)) (𝓝[>] 0) (𝓝 (1 / m.Mn)) := by
  have h := (osmoticPressure_hasDerivAt_zero m).tendsto_slope_zero_right.div_const (m.R * m.T)
  rw [show m.R * m.T / m.Mn / (m.R * m.T) = 1 / m.Mn by
    field_simp [m.R_pos.ne', m.T_pos.ne']] at h
  simpa [osmoticPressure_zero, smul_eq_mul, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- The exact lattice pressure is asymptotic to the ideal pressure on dilution. -/
theorem osmoticPressure_div_ideal_tendsto_one :
    Tendsto (fun c => osmoticPressure m c / idealPressure m c) (𝓝[>] 0) (𝓝 1) := by
  have h := (reducedPressure_tendsto_inv_molarMass m).mul_const m.Mn
  simpa [idealPressure, div_eq_mul_inv, m.Mn_pos.ne', mul_comm, mul_left_comm, mul_assoc] using h

theorem osmoticVirialModel_bridge :
    (∀ c, 0 ≤ c → m.vBar * c < 1 →
      |osmoticPressure m c - idealPressure m c - m.R * m.T * secondVirial m * c ^ 2| ≤
        (m.R * m.T / m.V1) * (m.vBar * c) ^ 3 / (1 - m.vBar * c)) ∧
    (0 < secondVirial m ↔ m.χ < 1 / 2) ∧ (secondVirial m = 0 ↔ m.χ = 1 / 2) ∧
    (secondVirial m < 0 ↔ 1 / 2 < m.χ) ∧ StrictMono (idealPressure m) ∧
    Tendsto (fun c => osmoticPressure m c / (m.R * m.T * c)) (𝓝[>] 0) (𝓝 (1 / m.Mn)) :=
  ⟨fun _ => osmoticPressure_remainder_bound m, secondVirial_pos_iff m, secondVirial_zero_iff m,
    secondVirial_neg_iff m, idealPressure_strictMono m, reducedPressure_tendsto_inv_molarMass m⟩

end

theorem osmoticVirialModel_nonempty : Nonempty OsmoticVirialModel :=
  ⟨{
    R := 1
    T := 1
    Mn := 1
    V1 := 1
    vBar := 1
    χ := 0
    R_pos := zero_lt_one
    T_pos := zero_lt_one
    Mn_pos := zero_lt_one
    V1_pos := zero_lt_one
    vBar_pos := zero_lt_one }⟩

/-! ### Dimensional bridge -/

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

variable (m : OsmoticVirialModel) (c : Quantity Density)

/-- Ideal polymer pressure from mass concentration and number-average molar mass. -/
def idealPressureQuantity (m : OsmoticVirialModel) (c : Quantity Density) : Quantity Pressure :=
  Quantity.cast (by dim_eq)
    (molarThermalEnergyQuantity m.toThermalState * c / (⟨m.Mn⟩ : Quantity MolarMass))

/-- The mass concentration convention reproduces the ideal virial term. -/
theorem idealPressureQuantity_si (_hc : 0 < c.value) :
    (idealPressureQuantity m c).value = idealPressure m c.value := rfl

/-- The ideal term is positive at positive mass concentration. -/
theorem idealPressureQuantity_pos (hc : 0 < c.value) :
    0 < (idealPressureQuantity m c).value :=
  div_pos (mul_pos (molarThermalEnergyQuantity_pos m.toThermalState) hc) m.Mn_pos

end


open Chemlib.Foundations.Premises Chemlib.Thermodynamics.EquationOfStateClass

/-- Dilute chains with a constant second molar virial coefficient. -/
structure OsmoticVirialEOS extends GasConstant where
  /-- Second virial coefficient in volume per mole of chains. -/
  B₂ : ℝ

/-- Unit scales give an admissible carrier. -/
theorem OsmoticVirialEOS.nonempty : Nonempty OsmoticVirialEOS :=
  ⟨⟨⟨1, one_pos⟩, 0⟩⟩

noncomputable instance : EquationOfState OsmoticVirialEOS where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.R * T / V * (1 + m.B₂ / V)

/-- The osmotic factor is affine in chain molarity. -/
theorem OsmoticVirialEOS.factor (m : OsmoticVirialEOS) {T V : ℝ}
    (ht : 0 < T) (hv : 0 < V) : compressibilityFactor m T V = 1 + m.B₂ / V := by
  apply mul_right_cancel₀ (mul_pos m.R_pos ht).ne'
  refine (pressure_mul_volume m ht hv).symm.trans ?_
  change m.R * T / V * (1 + m.B₂ / V) * V = _
  rw [mul_comm (m.R * T / V), mul_assoc, div_mul_cancel₀ _ hv.ne']

/-- A zero second coefficient recovers the van 't Hoff pressure. -/
theorem OsmoticVirialEOS.vanthoff (m : OsmoticVirialEOS) {T V : ℝ}
    (ht : 0 < T) (hv : 0 < V) (hb : m.B₂ = 0) :
    EquationOfState.pressure m T V = m.R * T / V :=
  pressure_eq_ideal_of_compressibility_eq_one m ht hv (by simp [m.factor ht hv, hb])

open Chemlib.Foundations Chemlib.Thermodynamics

/-- Solvent balance determines the pressure difference across a semipermeable membrane. -/
theorem phase_pressure_gap {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p q : P) (m : OsmoticVirialModel) (c : ℝ) :
    (ThermodynamicPhase.pressure p).P - (ThermodynamicPhase.pressure q).P =
      osmoticPressure m c ↔
    m.V1 * ((ThermodynamicPhase.pressure p).P - (ThermodynamicPhase.pressure q).P) +
      m.R * m.T * solventPotential (chainSites m) m.χ (m.vBar * c) = 0 :=
  osmoticPressure_eq_iff_equilibrium m c _

end Chemlib.PolymerAndSoftMatter.OsmoticVirial

noncomputable section

namespace Chemlib.Bridges

section OsmoticVirialSolutionBridge

open Chemlib.Foundations Premises Chemlib.Thermodynamics ThermodynamicPhase
open EquationOfStateClass Chemlib.PolymerAndSoftMatter

/-- Solution in mechanical contact with a solvent bath. -/
structure OsmoticVirialSolutionPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : OsmoticVirial.OsmoticVirialEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  /-- Solvent bath pressure. -/
  bath : PositivePressure
  total_pos : 0 < bath.P + EquationOfState.pressure eos thermal.T v
  stable : 0 < 1 + 2 * eos.B₂ / v

/-- One mole at unit activity. -/
instance : ChemicalMixture OsmoticVirialSolutionPhase Unit :=
  PurePhasePoint.mixture OsmoticVirialSolutionPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase OsmoticVirialSolutionPhase Unit :=
  PurePhasePoint.phase OsmoticVirialSolutionPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v,
      p.total_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      p.v / (p.eos.R * p.thermal.T * (1 + 2 * p.eos.B₂ / p.v)),
      div_pos p.v_pos (mul_pos (mul_pos p.eos.R_pos p.thermal.T_pos) p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem OsmoticVirialSolutionPhase.pressure_eq (p : OsmoticVirialSolutionPhase) :
    (pressure p).P = p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The excess over the bath pressure is the virial law in chain concentration. -/
theorem OsmoticVirialSolutionPhase.virial (p : OsmoticVirialSolutionPhase) :
    (pressure p).P - p.bath.P =
      p.eos.R * p.thermal.T * (1 / p.v) * (1 + p.eos.B₂ * (1 / p.v)) := by
  rw [pressure_eq, add_sub_cancel_left, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one]
  rfl

end OsmoticVirialSolutionBridge

end

noncomputable section

section OsmoticDiluteBridge

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.PolymerAndSoftMatter

/-- Dilute polymer sample on a unit-volume basis. -/
structure OsmoticDiluteMixture extends OsmoticVirial.OsmoticVirialModel where
  /-- Pure solvent and dilute solute standard potentials. -/
  standard : Fin 2 → ℝ
  /-- Polymer mass concentration. -/
  c : ℝ
  c_pos : 0 < c
  dilute : vBar * c < 1

namespace OsmoticDiluteMixture

open OsmoticVirial

/-- Solvent mixing activity and ideal dilute chain activity. -/
instance : ChemicalMixture OsmoticDiluteMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    binarySample m.toThermalState m.standard ((1 - m.vBar * m.c) / m.V1) (m.c / m.Mn)
      (Real.exp (solventPotential (chainSites m.toOsmoticVirialModel) m.χ (m.vBar * m.c)))
      (m.c / m.Mn) (div_pos (sub_pos.mpr m.dilute) m.V1_pos) (div_pos m.c_pos m.Mn_pos)
      (Real.exp_pos _) (div_pos m.c_pos m.Mn_pos)

/-- Solvent activity balances the osmotic pressure work. -/
theorem balance (m : OsmoticDiluteMixture) :
    m.V1 * osmoticPressure m.toOsmoticVirialModel m.c +
      m.R * m.T * Real.log (activity m 0) = 0 := by
  change _ + m.R * m.T * Real.log (Real.exp
    (solventPotential (chainSites m.toOsmoticVirialModel) m.χ (m.vBar * m.c))) = 0
  rw [Real.log_exp]
  exact (osmoticPressure_eq_iff_equilibrium m.toOsmoticVirialModel m.c _).mp rfl

end OsmoticDiluteMixture

end OsmoticDiluteBridge

end Chemlib.Bridges

end
