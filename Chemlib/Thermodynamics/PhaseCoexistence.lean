/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Thermodynamics.GibbsPhaseRule
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Local coexistence of two phases of a pure substance

The coordinates of each molar Gibbs potential are temperature and pressure.
Jumps are measured from the first phase to the second.

## ModelAssumptions

- **Premise structure**: `Phases` holds the two potentials `first` and `second`.
  `CoexistenceAt` has four fields (`first_diff`, `second_diff`, `pressure_diff`,
  `equilibrium`) and no parent.
- **Physical idealizations**: The two differentiable molar Gibbs potentials agree locally
  along a differentiable pressure graph for a single component.
- **Validity regime**: The entropy slope requires a nonzero volume jump. The enthalpy
  slope also requires nonzero temperature. The reduced vapour laws assume positive
  temperature, pressure and gas constant, ideal vapour and zero liquid volume.
- **Failure modes**: At zero volume jump the tangent identity forces zero entropy jump
  and leaves the pressure slope undetermined.
- **Regime-independent results**: Equality of the potentials at a single state gives
  the enthalpy jump identity without division or a local coexistence graph.
-/
@[expose] public section
namespace Chemlib.Thermodynamics.PhaseCoexistence

open Filter
open scoped Topology

noncomputable section

/-- Molar Gibbs potential as a function of temperature and pressure. -/
abbrev Potential := ℝ × ℝ → ℝ

/-- Ordered phases defining the direction of the transition. -/
structure Phases where
  /-- Gibbs potential of the initial phase. -/
  first : Potential
  /-- Gibbs potential of the final phase. -/
  second : Potential

/-- Negative temperature derivative of the Gibbs potential. -/
def molarEntropy (g : Potential) (z : ℝ × ℝ) : ℝ := -(fderiv ℝ g z (1, 0))

/-- Pressure derivative of the Gibbs potential. -/
def molarVolume (g : Potential) (z : ℝ × ℝ) : ℝ := fderiv ℝ g z (0, 1)

/-- Molar Gibbs potential plus temperature times molar entropy. -/
def molarEnthalpy (g : Potential) (z : ℝ × ℝ) : ℝ := g z + z.1 * molarEntropy g z

/-- Final minus initial value at a common thermodynamic state. -/
def jump (q : Potential → ℝ × ℝ → ℝ) (ph : Phases) (z : ℝ × ℝ) : ℝ :=
  q ph.second z - q ph.first z

/-- The two chemical potentials agree along a differentiable local pressure graph. -/
structure CoexistenceAt (ph : Phases) (P : ℝ → ℝ) (T : ℝ) : Prop where
  first_diff : DifferentiableAt ℝ ph.first (T, P T)
  second_diff : DifferentiableAt ℝ ph.second (T, P T)
  pressure_diff : DifferentiableAt ℝ P T
  equilibrium : (fun t => ph.first (t, P t)) =ᶠ[𝓝 T] (fun t => ph.second (t, P t))

/-- The regular single-component, two-phase, nonreacting system is univariant. -/
theorem twoPhase_degreesOfFreedom
    (D : GibbsDuhem.State Unit →L[ℝ] (Bool → ℝ)) (S : Matrix Unit Empty ℝ)
    (h : Function.Surjective (GibbsPhaseRule.jointDeriv D S)) :
    GibbsPhaseRule.degreesOfFreedom D S = 1 := by
  have hS := S.rank_le_card_width
  have hzero : S.rank = 0 := by simpa using hS
  have hd := GibbsPhaseRule.gibbs_phase_rule_nonreactive D S h hzero
  simp at hd
  omega

variable {ph : Phases} {P : ℝ → ℝ} {T R : ℝ}

/-- Chain rule for the molar chemical potential along a pressure graph. -/
theorem chemicalPotential_hasDerivAt {g : Potential} {p' : ℝ}
    (hg : DifferentiableAt ℝ g (T, P T)) (hp : HasDerivAt P p' T) :
    HasDerivAt (fun t => g (t, P t))
      (-molarEntropy g (T, P T) + molarVolume g (T, P T) * p') T := by
  have hpath := HasDerivAt.prodMk (hasDerivAt_id' T) hp
  have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq T hpath rfl
  apply hc.congr_deriv
  have hv : ((1, p') : ℝ × ℝ) = (1, 0) + p' • (0, 1) := by simp
  change fderiv ℝ g (T, P T) (1, p') = _
  rw [hv, map_add, map_smul]
  simp [molarEntropy, molarVolume, mul_comm]

/-- Differentiated equality of chemical potentials, valid even at zero volume jump. -/
theorem coexistence_tangent (h : CoexistenceAt ph P T) :
    deriv P T * jump molarVolume ph (T, P T) = jump molarEntropy ph (T, P T) := by
  have ha := chemicalPotential_hasDerivAt h.first_diff h.pressure_diff.hasDerivAt
  have hb := chemicalPotential_hasDerivAt h.second_diff h.pressure_diff.hasDerivAt
  have he := ha.unique (hb.congr_of_eventuallyEq h.equilibrium)
  unfold jump
  linear_combination -he

theorem coexistence_enthalpy_jump
    (heq : ph.first (T, P T) = ph.second (T, P T)) :
    jump molarEnthalpy ph (T, P T) = T * jump molarEntropy ph (T, P T) := by
  simp only [jump, molarEnthalpy, heq]
  ring

theorem zero_volume_jump_forces_zero_entropy_jump (h : CoexistenceAt ph P T)
    (hv : jump molarVolume ph (T, P T) = 0) : jump molarEntropy ph (T, P T) = 0 := by
  simpa [hv] using (coexistence_tangent h).symm

theorem clapeyron_entropy_slope (h : CoexistenceAt ph P T)
    (hv : jump molarVolume ph (T, P T) ≠ 0) :
    deriv P T = jump molarEntropy ph (T, P T) / jump molarVolume ph (T, P T) :=
  (eq_div_iff hv).mpr (coexistence_tangent h)

theorem clapeyron_enthalpy_slope (h : CoexistenceAt ph P T) (hT : T ≠ 0)
    (hv : jump molarVolume ph (T, P T) ≠ 0) :
    deriv P T = jump molarEnthalpy ph (T, P T) / (T * jump molarVolume ph (T, P T)) := by
  apply (eq_div_iff (mul_ne_zero hT hv)).mpr
  rw [coexistence_enthalpy_jump h.equilibrium.eq_of_nhds, ← coexistence_tangent h]
  ring

/-- The ideal gas equation with a finite liquid volume determines the pressure-volume jump. -/
theorem idealVapour_volume_jump (hgas : P T * molarVolume ph.second (T, P T) = R * T) :
    P T * jump molarVolume ph (T, P T) = R * T - P T * molarVolume ph.first (T, P T) := by
  rw [jump, mul_sub, hgas]

/-- Neglecting the liquid volume turns the volume jump into the ideal gas molar volume. -/
theorem clausiusClapeyron_pressure_hasDerivAt (h : CoexistenceAt ph P T)
    (hT : 0 < T) (hp : 0 < P T) (hR : 0 < R)
    (hgas : P T * molarVolume ph.second (T, P T) = R * T)
    (hliquid : molarVolume ph.first (T, P T) = 0) :
    HasDerivAt P (P T * jump molarEnthalpy ph (T, P T) / (R * T ^ 2)) T := by
  have hv := idealVapour_volume_jump hgas
  rw [hliquid, mul_zero, sub_zero] at hv
  have hpos : 0 < jump molarVolume ph (T, P T) :=
    (mul_pos_iff_of_pos_left hp).mp (hv.symm ▸ mul_pos hR hT)
  apply h.pressure_diff.hasDerivAt.congr_deriv
  rw [clapeyron_enthalpy_slope h hT.ne' hpos.ne']
  field_simp
  linear_combination -jump molarEnthalpy ph (T, P T) * hv

theorem clausiusClapeyron_log_hasDerivAt (h : CoexistenceAt ph P T)
    (hT : 0 < T) (hp : 0 < P T) (hR : 0 < R)
    (hgas : P T * molarVolume ph.second (T, P T) = R * T)
    (hliquid : molarVolume ph.first (T, P T) = 0) :
    HasDerivAt (fun t => Real.log (P t)) (jump molarEnthalpy ph (T, P T) / (R * T ^ 2)) T := by
  apply ((clausiusClapeyron_pressure_hasDerivAt h hT hp hR hgas hliquid).log hp.ne').congr_deriv
  field_simp

open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations.Premises

variable {α : Type*} [EquationOfState α]

/-- Exact pressure-volume jump for a real vapour above a finite-volume liquid. -/
theorem eos_volume_jump (m : α) (t : PositiveTemperature)
    (hv : EquationOfState.minVolume m < molarVolume ph.second (t.T, P t.T))
    (hp : EquationOfState.pressure m t.T (molarVolume ph.second (t.T, P t.T)) = P t.T) :
    P t.T * jump molarVolume ph (t.T, P t.T) =
      compressibilityFactor m t.T (molarVolume ph.second (t.T, P t.T)) *
        (EquationOfState.gasConstant m * t.T) - P t.T * molarVolume ph.first (t.T, P t.T) := by
  rw [← pressure_mul_volume m t.T_pos hv, hp, jump, mul_sub]

/-- At a Boyle point the pressure-volume jump has the ideal-vapour form. -/
theorem boyle_volume_jump (m : α) (t : PositiveTemperature)
    (hv : EquationOfState.minVolume m < molarVolume ph.second (t.T, P t.T))
    (hp : EquationOfState.pressure m t.T (molarVolume ph.second (t.T, P t.T)) = P t.T)
    (hz : compressibilityDeparture m t.T (molarVolume ph.second (t.T, P t.T)) = 0) :
    P t.T * jump molarVolume ph (t.T, P t.T) =
      EquationOfState.gasConstant m * t.T - P t.T * molarVolume ph.first (t.T, P t.T) := by
  rw [eos_volume_jump m t hv hp, sub_eq_zero.mp hz, one_mul]

end

theorem coexistenceAt_witness : CoexistenceAt ⟨Prod.snd, fun z => z.2 + z.2 - z.1⟩ id 1 := by
  let A := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := A + A - ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨A.differentiableAt, B.differentiableAt, differentiableAt_id, ?_⟩
  exact Filter.Eventually.of_forall fun t => by simp


open Chemlib.Foundations.Premises Chemlib.Thermodynamics.EquationOfStateClass

/-- Vapour with constant positive compressibility along the coexistence curve. -/
structure CoexistingVaporEOS extends GasConstant where
  /-- Constant vapour compressibility factor. -/
  Z : ℝ
  Z_pos : 0 < Z

/-- Unit scales give an admissible carrier. -/
theorem CoexistingVaporEOS.nonempty : Nonempty CoexistingVaporEOS :=
  ⟨⟨⟨1, one_pos⟩, 1, one_pos⟩⟩

noncomputable instance : EquationOfState CoexistingVaporEOS where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V := m.Z * (m.R * T) / V

/-- The measured factor recovers the vapour parameter. -/
theorem CoexistingVaporEOS.factor (m : CoexistingVaporEOS) {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) : compressibilityFactor m T V = m.Z := by
  apply mul_right_cancel₀ (mul_pos m.R_pos hT).ne'
  exact (pressure_mul_volume m hT hV).symm.trans (div_mul_cancel₀ _ hV.ne')

/-- Pressure work on vaporization retains the liquid volume correction. -/
theorem CoexistingVaporEOS.volumeJump (m : CoexistingVaporEOS) (t : PositiveTemperature)
    {ph : Phases} {P : ℝ → ℝ} (hv : 0 < molarVolume ph.second (t.T, P t.T))
    (hp : EquationOfState.pressure m t.T (molarVolume ph.second (t.T, P t.T)) = P t.T) :
    P t.T * jump molarVolume ph (t.T, P t.T) =
      m.Z * (m.R * t.T) - P t.T * molarVolume ph.first (t.T, P t.T) := by
  have hw := pressure_mul_volume m t.T_pos hv
  rw [hp, m.factor t.T_pos hv] at hw
  rw [jump, mul_sub, hw]
  rfl

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Molar latent heat at a common coexistence temperature. -/
noncomputable def latentHeat
    (temp : Quantity (base .temperature)) (jumpS : Quantity MolarEntropy) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (temp * jumpS)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem latentHeat_value
    (temp : Quantity (base .temperature)) (jumpS : Quantity MolarEntropy) :
    (latentHeat temp jumpS).value = temp.value * jumpS.value := by
  unfold latentHeat
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_latentHeat (u : UnitScale)
    (temp : Quantity (base .temperature)) (jumpS : Quantity MolarEntropy) :
    toUnits u (latentHeat temp jumpS) = toUnits u temp * toUnits u jumpS := by
  unfold latentHeat
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem latentHeat_recover
    (temp : Quantity (base .temperature)) (jumpS : Quantity MolarEntropy)
    (h : 0 < jumpS.value) :
    (latentHeat temp jumpS).value / jumpS.value = temp.value := by
  rw [latentHeat_value]
  have hn : jumpS.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- Coexisting phases exchange a species without a chemical potential difference. -/
theorem transfer_eq {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] {p q : P} (h : ThermodynamicPhase.InPhaseCoexistence p q)
    (i : S) : ChemicalMixture.chemPotQuantity p i = ChemicalMixture.chemPotQuantity q i :=
  Quantity.ext (h.2.2 i)
end ThermoUnits

end Chemlib.Thermodynamics.PhaseCoexistence
