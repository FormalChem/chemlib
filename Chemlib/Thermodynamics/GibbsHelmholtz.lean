/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.Basic
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Thermodynamics.MaxwellRelations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
/-!
# Gibbs-Helmholtz equations for the Helmholtz and Gibbs potentials

At fixed composition, the two temperature derivatives are taken along different
coordinate lines: constant pressure for Gibbs and constant volume for Helmholtz.
All energies refer to the same internal-energy representation in entropy and volume.

Reference: Denbigh, *The Principles of Chemical Equilibrium*, 4th ed. (1981), Ch. 5.

## Physical Scope

- **Premise structure**: `GibbsAt` (4 local fields — `energy`, `state`, `temp_eq`, `pressure_eq`;
  no parent). `HelmholtzAt` (3 local fields — `energy`, `entropy`, `temp_eq`; no parent).
- **Physical idealizations**: The same internal energy supplies Gibbs and Helmholtz potentials in
  locally consistent charts.
- **Validity regime**: Temperature differentiation holds pressure or volume fixed in the
  corresponding chart. Quotient identities use nonzero temperature.
- **Failure modes**: At zero temperature the energy-to-temperature ratios no longer support the
  usual quotient argument.
- **Regime-independent results**: The Legendre identities follow from substitution without
  differentiating either chart.
-/
@[expose] public section
namespace Chemlib.Thermodynamics.GibbsHelmholtz

open MaxwellRelations Filter Set
open scoped Topology

noncomputable section

/-- Enthalpy expressed in temperature-pressure coordinates via the state (S,V) = q(T,P). -/
def enthalpyTP (U : Field) (q : State → State) (z : State) : ℝ :=
  U (q z) + z.2 * (q z).2

/-- The regularity and equations of state used by the Gibbs differential at a single point. -/
structure GibbsAt (U : Field) (q : State → State) (z : State) : Prop where
  energy : DifferentiableAt ℝ U (q z)
  state : DifferentiableAt ℝ q z
  temp_eq : temperature U (q z) = z.1
  pressure_eq : pressure U (q z) = z.2

/-- The corresponding local hypotheses on an entropy branch in (T,V) coordinates. -/
structure HelmholtzAt (U s : Field) (z : State) : Prop where
  energy : DifferentiableAt ℝ U (fromTV s z)
  entropy : DifferentiableAt ℝ s z
  temp_eq : temperature U (fromTV s z) = z.1

/-- All four Legendre identities, evaluated in the natural charts at one physical state. -/
theorem legendre_identities {U s v : Field} {q : State → State} {x : State}
    (_hU : ContDiffAt ℝ 2 U x) (ctv : ChartAt (tv U) (fromTV s) x)
    (csp : ChartAt (sp U) (fromSP v) x) (ctp : ChartAt (tp U) q x) :
    helmholtz U s (tv U x) = U x - temperature U x * x.1 ∧
    enthalpy U v (sp U x) = U x + pressure U x * x.2 ∧
    gibbs U q (tp U x) = helmholtz U s (tv U x) + pressure U x * x.2 ∧
    gibbs U q (tp U x) = enthalpy U v (sp U x) - temperature U x * x.1 := by
  have hs := ctv.through
  have hv := csp.through
  have hA : helmholtz U s (tv U x) = U x - temperature U x * x.1 := by
    unfold helmholtz
    rw [hs, show s (tv U x) = x.1 from congrArg Prod.fst hs]
    rfl
  have hH : enthalpy U v (sp U x) = U x + pressure U x * x.2 := by
    unfold enthalpy
    rw [hv, show v (sp U x) = x.2 from congrArg Prod.snd hv]
    rfl
  have hG : gibbs U q (tp U x) = helmholtz U s (tv U x) + pressure U x * x.2 := by
    rw [gibbs, ctp.through, hA]; rfl
  exact ⟨hA, hH, hG, by rw [hG, hA, hH]; ring⟩

/-- The enthalpy in the quotient derivative equals the Maxwell enthalpy in (S,P)
at the corresponding state. -/
theorem enthalpyTP_eq_enthalpy {U s v : Field} {q : State → State} {x : State}
    (hU : ContDiffAt ℝ 2 U x) (ctv : ChartAt (tv U) (fromTV s) x)
    (csp : ChartAt (sp U) (fromSP v) x) (ctp : ChartAt (tp U) q x) :
    enthalpyTP U q (tp U x) = enthalpy U v (sp U x) := by
  rw [enthalpyTP, ctp.through, (legendre_identities hU ctv csp ctp).2.1]
  rfl

private theorem temperature_slice {f : Field} {a b : ℝ} {z : State}
    (hf : HasFDerivAt f (oneForm a b) z) :
    HasDerivAt (fun t => f (t, z.2)) a z.1 := by
  have h := hf.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  simpa [oneForm, Function.comp_def] using h

variable {U s : Field} {q : State → State} {z : State}

/-- The Gibbs temperature and pressure slices have slopes −S and V respectively. -/
theorem gibbs_coordinate_derivatives (h : GibbsAt U q z) :
    HasDerivAt (fun t => gibbs U q (t, z.2)) (-(q z).1) z.1 ∧
    HasDerivAt (fun p => gibbs U q (z.1, p)) (q z).2 z.2 := by
  have hd := gibbs_differential h.energy h.state h.temp_eq h.pressure_eq
  refine ⟨temperature_slice hd, ?_⟩
  have hp := hd.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  simpa [oneForm, Function.comp_def] using hp

/-- The Helmholtz temperature slice at fixed volume has slope −S. -/
theorem helmholtz_temperature_derivative (h : HelmholtzAt U s z) :
    HasDerivAt (fun t => helmholtz U s (t, z.2)) (-s z) z.1 :=
  temperature_slice (helmholtz_differential h.energy h.entropy h.temp_eq)

private theorem quotient_temperature {f : ℝ → ℝ} {S E T : ℝ}
    (hf : HasDerivAt f (-S) T) (hE : E = f T + T * S) (hT : T ≠ 0) :
    HasDerivAt (fun t => f t / t) (-E / T ^ 2) T := by
  convert hf.div (hasDerivAt_id T) hT using 1
  · rfl
  · rw [hE]; simp only [id_eq]; ring

/-- Gibbs-Helmholtz equation at fixed pressure. -/
theorem gibbs_div_temperature (h : GibbsAt U q z) (hT : z.1 ≠ 0) :
    HasDerivAt (fun t => gibbs U q (t, z.2) / t) (-enthalpyTP U q z / z.1 ^ 2) z.1 :=
  quotient_temperature (gibbs_coordinate_derivatives h).1
    (by unfold enthalpyTP gibbs; ring) hT

/-- Gibbs-Helmholtz equation at fixed volume. -/
theorem helmholtz_div_temperature (h : HelmholtzAt U s z) (hT : z.1 ≠ 0) :
    HasDerivAt (fun t => helmholtz U s (t, z.2) / t) (-U (fromTV s z) / z.1 ^ 2) z.1 :=
  quotient_temperature (helmholtz_temperature_derivative h) (by simp [helmholtz]) hT

private theorem reciprocal_coordinate {f : ℝ → ℝ} {E T : ℝ}
    (hf : HasDerivAt f (-E / T ^ 2) T) (hT : T ≠ 0) :
    HasDerivAt (fun β => f β⁻¹) E T⁻¹ := by
  have h : HasDerivAt f (-E / T ^ 2) (T⁻¹)⁻¹ := by simpa using hf
  convert h.comp T⁻¹ (hasDerivAt_inv (inv_ne_zero hT)) using 1
  · rfl
  · simp [inv_pow]; field_simp

/-- Using inverse temperature as the coordinate gives enthalpy at fixed pressure. -/
theorem gibbs_inverse_temperature (h : GibbsAt U q z) (hT : z.1 ≠ 0) :
    HasDerivAt (fun β => gibbs U q (β⁻¹, z.2) / β⁻¹) (enthalpyTP U q z) z.1⁻¹ :=
  reciprocal_coordinate (gibbs_div_temperature h hT) hT

/-- Using inverse temperature as the coordinate gives internal energy at fixed volume. -/
theorem helmholtz_inverse_temperature (h : HelmholtzAt U s z) (hT : z.1 ≠ 0) :
    HasDerivAt (fun β => helmholtz U s (β⁻¹, z.2) / β⁻¹) (U (fromTV s z)) z.1⁻¹ :=
  reciprocal_coordinate (helmholtz_div_temperature h hT) hT

variable {Ur Up : Field} {qr qp : State → State}

/-- Product and reactant inventories at the same (T,P) give the reaction equation by subtraction. -/
theorem reaction_gibbs_div_temperature (hp : GibbsAt Up qp z) (hr : GibbsAt Ur qr z)
    (hT : z.1 ≠ 0) :
    HasDerivAt (fun t => (gibbs Up qp (t, z.2) - gibbs Ur qr (t, z.2)) / t)
      (-(enthalpyTP Up qp z - enthalpyTP Ur qr z) / z.1 ^ 2) z.1 := by
  simpa only [Pi.sub_def, sub_div, neg_sub, neg_div, neg_sub_neg] using
    (gibbs_div_temperature hp hT).sub (gibbs_div_temperature hr hT)

/-- The local standard-state equilibrium identity yields the differential van 't Hoff law. -/
theorem van_t_hoff (hp : GibbsAt Up qp z) (hr : GibbsAt Ur qr z)
    (hT : z.1 ≠ 0) {R : ℝ} (hR : R ≠ 0) {K : ℝ → Ioi (0 : ℝ)}
    (heq : ∀ᶠ t in 𝓝 z.1, gibbs Up qp (t, z.2) - gibbs Ur qr (t, z.2) =
      -R * t * Real.log (K t)) :
    HasDerivAt (fun t => Real.log (K t))
      ((enthalpyTP Up qp z - enthalpyTP Ur qr z) / (R * z.1 ^ 2)) z.1 := by
  have hd := (reaction_gibbs_div_temperature hp hr hT).div_const (-R)
  have he : (fun t => Real.log (K t)) =ᶠ[𝓝 z.1]
      (fun t => ((gibbs Up qp (t, z.2) - gibbs Ur qr (t, z.2)) / t) / (-R)) := by
    filter_upwards [heq, eventually_ne_nhds hT] with t ht ht0
    rw [ht]
    field_simp
  convert hd.congr_of_eventuallyEq he using 1
  ring

/-- Finite-temperature form on an oriented interval that excludes zero. -/
theorem gibbs_integrated {a b P : ℝ} (h : ∀ t ∈ uIcc a b, GibbsAt U q (t, P))
    (hn : ∀ t ∈ uIcc a b, t ≠ 0) :
    gibbs U q (b, P) / b - gibbs U q (a, P) / a =
      -(∫ t in a..b, enthalpyTP U q (t, P) / t ^ 2) := by
  have hc : ContinuousOn (fun t => enthalpyTP U q (t, P) / t ^ 2) (uIcc a b) := by
    intro t ht
    have line : ContinuousAt (fun u : ℝ => (u, P)) t := continuousAt_id.prodMk continuousAt_const
    have hq := (h t ht).state.continuousAt.comp (f := fun u => (u, P)) line
    apply ContinuousAt.continuousWithinAt
    exact (((h t ht).energy.continuousAt.comp (f := fun u => q (u, P)) hq).add
      (continuousAt_const.mul hq.snd)).div (continuousAt_id.pow 2) (pow_ne_zero _ (hn t ht))
  rw [← intervalIntegral.integral_neg]
  apply Eq.symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    simpa only [neg_div] using gibbs_div_temperature (h t ht) (hn t ht)
  · exact hc.neg.intervalIntegrable

theorem quadratic_helmholtzAt :
    HelmholtzAt (fun x => (x.1 ^ 2 + (2 - x.2) ^ 2) / 2) Prod.fst (2, 1) := by
  let E : Field := fun x => (x.1 ^ 2 + (2 - x.2) ^ 2) / 2
  let x : State := (2, 1)
  have he : DifferentiableAt ℝ E x := by dsimp [E]; fun_prop
  have ht : temperature E x = 2 := by
    rw [temperature, firstPartial_eq_deriv _ _ he]
    have hd := ((((hasDerivAt_id (2 : ℝ)).pow 2).add_const ((2 - 1 : ℝ) ^ 2)).div_const 2).deriv
    norm_num [E, x, id, Pi.pow_apply] at hd ⊢
  exact ⟨he, differentiableAt_fst, ht⟩

theorem quadratic_gibbsAt :
    GibbsAt (fun x => (x.1 ^ 2 + (2 - x.2) ^ 2) / 2) (fun z => (z.1, 2 - z.2)) (2, 1) := by
  let E : Field := fun x => (x.1 ^ 2 + (2 - x.2) ^ 2) / 2
  let q₀ : State → State := fun z => (z.1, 2 - z.2)
  let x : State := (2, 1)
  have he : DifferentiableAt ℝ E x := quadratic_helmholtzAt.energy
  have ht : temperature E x = 2 := quadratic_helmholtzAt.temp_eq
  have hp : pressure E x = 1 := by
    change -secondPartial E x = 1
    rw [secondPartial_eq_deriv _ _ he]
    have hd := (((((hasDerivAt_id (1 : ℝ)).const_sub 2).pow 2).const_add (2 ^ 2)).div_const 2).deriv
    norm_num [E, x, id, Pi.pow_apply] at hd ⊢
    linarith
  have hx : q₀ x = x := by norm_num [q₀, x]
  change GibbsAt E q₀ x
  exact ⟨hx.symm ▸ he, by dsimp [q₀]; fun_prop, hx.symm ▸ ht, hx.symm ▸ hp⟩

/-- A quadratic internal energy with T = S and P = 2 − V. At T = 2, P = V = 1
the two quotient derivatives differ by the contribution from pressure-volume work. -/
theorem quadratic_energy_example :
    let E : Field := fun x => (x.1 ^ 2 + (2 - x.2) ^ 2) / 2
    let q₀ : State → State := fun z => (z.1, 2 - z.2)
    HasDerivAt (fun t => gibbs E q₀ (t, 1) / t) (-(7 / 8)) 2 ∧
    HasDerivAt (fun t => helmholtz E Prod.fst (t, 1) / t) (-(5 / 8)) 2 := by
  intro E q₀
  let x : State := (2, 1)
  have hg : GibbsAt E q₀ x := quadratic_gibbsAt
  have ha : HelmholtzAt E Prod.fst x := quadratic_helmholtzAt
  have hT : x.1 ≠ 0 := by norm_num [x]
  constructor
  · convert gibbs_div_temperature hg hT using 1
    norm_num [enthalpyTP, E, q₀, x]
  · convert helmholtz_div_temperature ha hT using 1
    norm_num [E, fromTV, x]

open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations.Premises

variable {α : Type*} [EquationOfState α]

/-- At a state consistent with the pressure law, molar enthalpy differs from energy by ZRT. -/
theorem enthalpyTP_eq_energy_add_compressibility (m : α) (t : PositiveTemperature)
    {P : ℝ} (hv : EquationOfState.minVolume m < (q (t.T, P)).2)
    (hp : EquationOfState.pressure m t.T (q (t.T, P)).2 = P) :
    enthalpyTP U q (t.T, P) = U (q (t.T, P)) +
      compressibilityFactor m t.T (q (t.T, P)).2 * (EquationOfState.gasConstant m * t.T) := by
  rw [← pressure_mul_volume m t.T_pos hv, hp]
  rfl

/-- The inverse-temperature derivative of G/T contains the real-fluid work term ZRT. -/
theorem gibbs_inverse_temperature_eos (m : α) (t : PositiveTemperature)
    {P : ℝ} (h : GibbsAt U q (t.T, P)) (hv : EquationOfState.minVolume m < (q (t.T, P)).2)
    (hp : EquationOfState.pressure m t.T (q (t.T, P)).2 = P) :
    HasDerivAt (fun β => gibbs U q (β⁻¹, P) / β⁻¹)
      (U (q (t.T, P)) + compressibilityFactor m t.T (q (t.T, P)).2 *
        (EquationOfState.gasConstant m * t.T)) t.T⁻¹ := by
  rw [← enthalpyTP_eq_energy_add_compressibility m t hv hp]
  exact gibbs_inverse_temperature h t.T_pos.ne'

end

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Negative logarithmic temperature derivative of molar G/T at fixed pressure. -/
noncomputable def reducedEnthalpy
    (enthalpy : Quantity MolarEnergy) (temp : Quantity (base .temperature)) :
    Quantity MolarEntropy :=
  Quantity.cast (by dim_eq) (enthalpy / temp)

/-- Evaluate the ratio in SI coordinates. -/
@[chemlib_simp] theorem reducedEnthalpy_value
    (enthalpy : Quantity MolarEnergy) (temp : Quantity (base .temperature)) :
    (reducedEnthalpy enthalpy temp).value = enthalpy.value / temp.value := by
  unfold reducedEnthalpy
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_reducedEnthalpy (u : UnitScale)
    (enthalpy : Quantity MolarEnergy) (temp : Quantity (base .temperature)) :
    toUnits u (reducedEnthalpy enthalpy temp) = toUnits u enthalpy / toUnits u temp := by
  unfold reducedEnthalpy
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem reducedEnthalpy_recover
    (enthalpy : Quantity MolarEnergy) (temp : Quantity (base .temperature))
    (h : 0 < temp.value) :
    (reducedEnthalpy enthalpy temp).value * temp.value = enthalpy.value := by
  rw [reducedEnthalpy_value]
  have hn : temp.value ≠ 0 := by chemlib_pos
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- Gibbs energy and entropy reconstruct the enthalpy numerator. -/
theorem phase_numerator {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) :
    ThermodynamicPhase.molarGibbs p + (ThermodynamicPhase.temperature p).T *
      ThermodynamicPhase.molarEntropy p = ThermodynamicPhase.molarEnthalpy p := by
  rw [ThermodynamicPhase.gibbs_eq]
  chemlib_thermo
end ThermoUnits

end Chemlib.Thermodynamics.GibbsHelmholtz
