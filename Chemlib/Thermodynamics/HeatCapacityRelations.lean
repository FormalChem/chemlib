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
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Chemlib.Thermodynamics.MaxwellRelations
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Heat capacity relations and the isothermal compressibility identity

At fixed composition the Helmholtz potential lives in temperature-volume coordinates.
A local volume branch changes the independent variables to temperature and pressure.
Both differentiations of the pressure equation below use the same branch.

Reference: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd ed. (1985), Chapter 3.

## Physical scope

- **Physical idealizations**: Fixed-composition Helmholtz potential `F(T, V)` in
  temperature–volume coordinates with a local volume branch `v(T, p)`; entropy
  `S = -∂F/∂T`, pressure `p = -∂F/∂V`, internal energy `U = F + T S`, heat capacities
  `cv` and `cp`, thermal expansion, isothermal and adiabatic compressibility, and the
  ideal-gas Helmholtz potential.
- **Validity regime**: Twice continuously differentiable Helmholtz potential; a local
  `VolumeBranch` chart around the state; positive temperature, volume and isothermal
  compressibility where stated, and positive `cv` for heat-capacity ratio statements.
- **Failure modes**: Phase boundaries or branch points where the local volume chart fails,
  nonsmooth potentials, negative volume or compressibility, and general non-ideal equations
  of state away from the stated branch lie outside the model.
- **Regime-independent results**: `entropy_volume_eq_pressure_temperature`,
  `entropy_isobar_chainRule`, `pressure_implicit_partials`,
  `isothermalCompressibility_eq_inverse_slope`,
  `pressure_temperature_eq_expansion_div_compressibility`, `mayer_identity`,
  `cv_eq_internalEnergy_partial`, `cv_eq_neg_temperature_mul_curvature`,
  `thermal_stability_iff`, `mechanical_stability_iff`, `cv_le_cp`,
  `one_le_heatCapacityRatio`, `one_lt_heatCapacityRatio`,
  `cp_mul_adiabaticCompressibility`, `idealGas_pressure`, `idealGas_volumeBranch` and
  `idealGas_cp_sub_cv`.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.HeatCapacityRelations

open Chemlib.Thermodynamics.MaxwellRelations Filter
open scoped Topology
noncomputable section

/-- Entropy is the negative temperature derivative of the Helmholtz potential. -/
def entropy (F : Field) : Field := -firstPartial F

/-- Keep temperature and replace volume by the pressure obtained from the potential. -/
abbrev toTP (F : Field) (x : State) : State := (x.1, pressure F x)

/-- Evaluate the volume branch at the specified temperature and pressure. -/
abbrev fromTP (v : Field) (z : State) : State := (z.1, v z)

/-- A local inverse chart recovering volume from temperature and pressure. -/
abbrev VolumeBranch (F v : Field) (x : State) := ChartAt (toTP F) (fromTP v) x

/-- Internal energy equals Helmholtz energy plus temperature times entropy. -/
def internalEnergy (F : Field) (x : State) : ℝ := F x + x.1 * entropy F x

/-- Heat capacity at constant volume. -/
def cv (F : Field) (x : State) : ℝ := x.1 * firstPartial (entropy F) x

/-- Heat capacity at constant pressure along the chosen volume branch. -/
def cp (F v : Field) (x : State) : ℝ :=
  x.1 * firstPartial (entropy F ∘ fromTP v) (toTP F x)

/-- Fractional change in volume per unit temperature at constant pressure. -/
def expansion (F v : Field) (x : State) : ℝ := firstPartial v (toTP F x) / x.2

/-- Negative fractional volume response to pressure at constant temperature. -/
def isothermalCompressibility (F v : Field) (x : State) : ℝ :=
  -secondPartial v (toTP F x) / x.2

/-- Ratio of isobaric to isochoric heat capacity. -/
def heatCapacityRatio (F v : Field) (x : State) : ℝ := cp F v x / cv F x

variable {F v : Field} {x : State}

private theorem partials_differentiable (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (entropy F) x ∧ DifferentiableAt ℝ (pressure F) x := by
  have hd := (hF.fderiv_right (m := 1) (by decide)).differentiableAt_one
  exact ⟨(((ContinuousLinearMap.apply ℝ ℝ (1, 0)).differentiableAt).comp x hd).neg,
    (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).differentiableAt).comp x hd).neg⟩

/-- Maxwell's relation in the Helmholtz coordinates, by symmetry of its mixed partials. -/
theorem entropy_volume_eq_pressure_temperature (hF : ContDiffAt ℝ 2 F x) :
    secondPartial (entropy F) x = firstPartial (pressure F) x := by
  simpa [entropy, pressure, firstPartial, secondPartial, fderiv_neg] using
    congrArg Neg.neg (mixedPartials_commute hF)

private theorem branch_partials {f : Field} (c : VolumeBranch F v x)
    (hf : DifferentiableAt ℝ f x) :
    firstPartial (f ∘ fromTP v) (toTP F x) =
        firstPartial f x + secondPartial f x * firstPartial v (toTP F x) ∧
    secondPartial (f ∘ fromTP v) (toTP F x) =
        secondPartial f x * secondPartial v (toTP F x) := by
  have hv := (c.smooth.snd.differentiableAt (by decide)).hasFDerivAt
  have hq := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := toTP F x)).prodMk hv
  have hd := internalEnergy_differential hf
  rw [← c.through] at hd
  have h := (hd.comp (toTP F x) hq).fderiv
  change fderiv ℝ (f ∘ fromTP v) (toTP F x) = _ at h
  constructor <;> simp [firstPartial, secondPartial, h, oneForm, temperature, pressure, c.through]

/-- The temperature derivative of entropy along the isobar. -/
theorem entropy_isobar_chainRule (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x) :
    firstPartial (entropy F ∘ fromTP v) (toTP F x) =
      firstPartial (entropy F) x + secondPartial (entropy F) x * firstPartial v (toTP F x) :=
  (branch_partials c (partials_differentiable hF).1).1

/-- Differentiate the same local equation of state along both independent coordinates. -/
theorem pressure_implicit_partials (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x) :
    firstPartial (pressure F) x = -secondPartial (pressure F) x * firstPartial v (toTP F x) ∧
    secondPartial (pressure F) x * secondPartial v (toTP F x) = 1 := by
  have he : pressure F ∘ fromTP v =ᶠ[𝓝 (toTP F x)] Prod.snd := by
    filter_upwards [c.solves] with z hz using congrArg Prod.snd hz
  obtain ⟨ht, hp⟩ := branch_partials c (partials_differentiable hF).2
  have hd := he.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (pressure F ∘ fromTP v) (toTP F x) (1, 0) = _ at ht
  change fderiv ℝ (pressure F ∘ fromTP v) (toTP F x) (0, 1) = _ at hp
  rw [hd, fderiv_snd] at ht hp
  exact ⟨by change 0 = _ at ht; linarith only [ht], hp.symm⟩

/-- Compressibility is the negative reciprocal of volume times the isothermal pressure slope. -/
theorem isothermalCompressibility_eq_inverse_slope (hF : ContDiffAt ℝ 2 F x)
    (c : VolumeBranch F v x) (_hV : 0 < x.2) :
    isothermalCompressibility F v x = -1 / (x.2 * secondPartial (pressure F) x) := by
  have hp := (pressure_implicit_partials hF c).2
  have hn := left_ne_zero_of_mul (hp.trans_ne one_ne_zero)
  have he : secondPartial v (toTP F x) = 1 / secondPartial (pressure F) x :=
    (eq_div_iff hn).2 (by rwa [mul_comm])
  rw [isothermalCompressibility, he]
  ring

/-- The pressure derivative at fixed volume equals expansion divided by compressibility. -/
theorem pressure_temperature_eq_expansion_div_compressibility (hF : ContDiffAt ℝ 2 F x)
    (c : VolumeBranch F v x) (hV : 0 < x.2) :
    firstPartial (pressure F) x = expansion F v x / isothermalCompressibility F v x := by
  rw [(pressure_implicit_partials hF c).1, expansion,
    isothermalCompressibility_eq_inverse_slope hF c hV]
  field_simp

/-- Mayer's general relation for a regular pressure chart at positive volume. -/
theorem mayer_identity (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x) (hV : 0 < x.2) :
    cp F v x - cv F x = x.1 * x.2 * expansion F v x ^ 2 / isothermalCompressibility F v x := by
  have hv : firstPartial v (toTP F x) = x.2 * expansion F v x := by
    unfold expansion
    field_simp
  rw [cp, cv, entropy_isobar_chainRule hF c, entropy_volume_eq_pressure_temperature hF,
    pressure_temperature_eq_expansion_div_compressibility hF c hV, hv]
  ring

/-- The Legendre transform cancels the two first-derivative terms in the energy derivative. -/
theorem cv_eq_internalEnergy_partial (hF : ContDiffAt ℝ 2 F x) :
    cv F x = firstPartial (internalEnergy F) x := by
  have hd := (hF.differentiableAt (by decide)).hasFDerivAt.add
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).mul
      (partials_differentiable hF).1.hasFDerivAt)
  change HasFDerivAt (internalEnergy F) _ x at hd
  simp [cv, firstPartial, hd.fderiv, entropy]

/-- Isochoric heat capacity is minus temperature times the thermal curvature of the potential. -/
theorem cv_eq_neg_temperature_mul_curvature (_hF : ContDiffAt ℝ 2 F x) :
    cv F x = -x.1 * firstPartial (firstPartial F) x := by
  simp [cv, entropy, firstPartial, fderiv_neg]

/-- At positive temperature, nonpositive thermal curvature is equivalent to nonnegative `cv`. -/
theorem thermal_stability_iff (hT : 0 < x.1) (_hF : ContDiffAt ℝ 2 F x) :
    firstPartial (firstPartial F) x ≤ 0 ↔ 0 ≤ cv F x := by
  rw [cv_eq_neg_temperature_mul_curvature _hF, neg_mul, neg_nonneg]
  simpa only [mul_zero] using
    (mul_le_mul_iff_right₀ hT (b := firstPartial (firstPartial F) x) (c := 0)).symm

/-- At positive volume, positive volume curvature is equivalent to positive compressibility. -/
theorem mechanical_stability_iff (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hV : 0 < x.2) :
    0 < secondPartial (secondPartial F) x ↔ 0 < isothermalCompressibility F v x := by
  have hp : secondPartial (pressure F) x = -secondPartial (secondPartial F) x := by
    simp [pressure, secondPartial, fderiv_neg]
  rw [isothermalCompressibility_eq_inverse_slope hF c hV, hp, mul_neg, neg_div_neg_eq,
    one_div_pos, mul_pos_iff_of_pos_left hV]

/-- For positive temperature, volume and compressibility, `cv` is at most `cp`. -/
theorem cv_le_cp (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hκ : 0 < isothermalCompressibility F v x) :
    cv F x ≤ cp F v x := by
  apply sub_nonneg.mp
  rw [mayer_identity hF c hV]
  positivity

/-- With positive temperature, volume, compressibility and `cv`, the ratio is at least one. -/
theorem one_le_heatCapacityRatio (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hCv : 0 < cv F x)
    (hκ : 0 < isothermalCompressibility F v x) :
    1 ≤ heatCapacityRatio F v x :=
  (one_le_div hCv).2 (cv_le_cp hF c hT hV hκ)

/-- Under the positivity hypotheses, nonzero expansion makes the ratio exceed one. -/
theorem one_lt_heatCapacityRatio (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hCv : 0 < cv F x)
    (hκ : 0 < isothermalCompressibility F v x) (hα : expansion F v x ≠ 0) :
    1 < heatCapacityRatio F v x := by
  apply (one_lt_div hCv).2
  apply sub_pos.mp
  rw [mayer_identity hF c hV]
  exact div_pos (mul_pos (mul_pos hT hV) (sq_pos_of_ne_zero hα)) hκ

/-- Fractional volume response along an isentrope parametrized by pressure, with
temperature `t p` and volume `v (t p, p)`. -/
def adiabaticCompressibility (F v : Field) (t : ℝ → ℝ) (x : State) : ℝ :=
  -deriv (fun p => v (t p, p)) (pressure F x) / x.2

private theorem along_pressure_curve {f : Field} {z : State} {t : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f z) (ht : DifferentiableAt ℝ t z.2) (h₀ : t z.2 = z.1) :
    HasDerivAt (fun p => f (t p, p))
      (firstPartial f z * deriv t z.2 + secondPartial f z) z.2 := by
  have hb : (t z.2, z.2) = z := Prod.ext h₀ rfl
  have hd := internalEnergy_differential hf
  have h := hd.comp_hasDerivAt_of_eq z.2 (ht.hasDerivAt.prodMk (hasDerivAt_id z.2)) hb.symm
  simpa [Function.comp_def, oneForm, temperature, pressure] using h

/-- Differentiating the constant-entropy condition gives the heat capacity ratio
in its compressibility form, including the case of vanishing thermal expansion. -/
theorem cp_mul_adiabaticCompressibility {t : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (ht : DifferentiableAt ℝ t (pressure F x)) (h₀ : t (pressure F x) = x.1)
    (hs : (fun p => entropy F (fromTP v (t p, p))) =ᶠ[𝓝 (pressure F x)] fun _ => entropy F x)
    (_hV : 0 < x.2) :
    cp F v x * adiabaticCompressibility F v t x =
      cv F x * isothermalCompressibility F v x := by
  let z := toTP F x
  have hv : DifferentiableAt ℝ v z := c.smooth.snd.differentiableAt (by decide)
  have hS : DifferentiableAt ℝ (entropy F ∘ fromTP v) z :=
    (show DifferentiableAt ℝ (entropy F) (fromTP v z) from
      c.through.symm ▸ (partials_differentiable hF).1).comp z
        (c.smooth.differentiableAt (by decide))
  have he := (along_pressure_curve hS ht h₀).deriv
  have hzero : deriv (fun p => (entropy F ∘ fromTP v) (t p, p)) z.2 = 0 :=
    hs.deriv_eq.trans (deriv_const _ _)
  obtain ⟨h₁, h₂⟩ := branch_partials c (partials_differentiable hF).1
  rw [hzero, h₁, h₂] at he
  rw [cp, h₁, adiabaticCompressibility, (along_pressure_curve hv ht h₀).deriv,
    cv, isothermalCompressibility]
  linear_combination (x.1 * firstPartial v z / x.2) * he

/-- The temperature-only part of the ideal-gas free energy can be chosen independently. -/
def idealGasHelmholtz (A : ℝ → ℝ) (n R : ℝ) (x : State) : ℝ :=
  A x.1 - n * R * x.1 * Real.log x.2

/-- Ideal gas volume as a function of temperature and pressure. -/
def idealGasVolume (n R : ℝ) (z : State) : ℝ := n * R * z.1 / z.2

private theorem idealGas_smooth {A : ℝ → ℝ} {n R : ℝ} (hA : ContDiffAt ℝ 2 A x.1) (hV : x.2 ≠ 0) :
    ContDiffAt ℝ 2 (idealGasHelmholtz A n R) x := by
  unfold idealGasHelmholtz
  fun_prop (disch := assumption)

/-- The ideal gas Helmholtz potential yields pressure `nRT/V`. -/
theorem idealGas_pressure {A : ℝ → ℝ} {n R : ℝ} (hA : ContDiffAt ℝ 2 A x.1) (hV : x.2 ≠ 0) :
    pressure (idealGasHelmholtz A n R) x = n * R * x.1 / x.2 := by
  have hd := (hasDerivAt_const x.2 (A x.1)).sub
    ((Real.hasDerivAt_log hV).const_mul (n * R * x.1))
  change -secondPartial (idealGasHelmholtz A n R) x = _
  rw [secondPartial_eq_deriv _ _ ((idealGas_smooth hA hV).differentiableAt (by decide))]
  change -deriv (fun w => A x.1 - n * R * x.1 * Real.log w) x.2 = _
  change HasDerivAt (fun w => A x.1 - n * R * x.1 * Real.log w) _ _ at hd
  rw [hd.deriv]
  ring

/-- The ideal gas volume gives a local inverse on the positive physical domain. -/
theorem idealGas_volumeBranch {A : ℝ → ℝ} {n R : ℝ} (hA : ContDiffAt ℝ 2 A x.1)
    (hn : 0 < n) (hR : 0 < R) (hT : 0 < x.1) (hV : 0 < x.2) :
    VolumeBranch (idealGasHelmholtz A n R) (idealGasVolume n R) x := by
  let F := idealGasHelmholtz A n R
  have he : pressure F x = n * R * x.1 / x.2 := idealGas_pressure hA hV.ne'
  have hp : 0 < pressure F x := he ▸ div_pos (mul_pos (mul_pos hn hR) hT) hV
  change ChartAt (toTP F) (fromTP (idealGasVolume n R)) x
  constructor
  · refine Prod.ext ?_ ?_
    · rfl
    change n * R * x.1 / pressure F x = x.2
    rw [he]
    field_simp
  · apply contDiffAt_fst.prodMk
    change ContDiffAt ℝ 2 (fun z : State => n * R * z.1 / z.2) (toTP F x)
    fun_prop (disch := exact hp.ne')
  · have hnearT : ∀ᶠ z : State in 𝓝 (toTP F x), 0 < z.1 :=
      continuousAt_fst.eventually (lt_mem_nhds hT)
    have hnearP : ∀ᶠ z : State in 𝓝 (toTP F x), 0 < z.2 :=
      continuousAt_snd.eventually (lt_mem_nhds hp)
    have hnearA : ∀ᶠ z : State in 𝓝 (toTP F x), ContDiffAt ℝ 2 A z.1 :=
      continuousAt_fst.eventually (hA.eventually (by decide))
    filter_upwards [hnearT, hnearP, hnearA] with z hzT hzP hzA
    refine Prod.ext ?_ ?_
    · rfl
    have hv : 0 < idealGasVolume n R z := div_pos (mul_pos (mul_pos hn hR) hzT) hzP
    change pressure F (fromTP (idealGasVolume n R) z) = z.2
    rw [idealGas_pressure (x := fromTP (idealGasVolume n R) z) hzA hv.ne']
    change n * R * z.1 / (n * R * z.1 / z.2) = z.2
    field_simp

/-- Mayer's relation for an ideal gas with arbitrary smooth caloric free energy. -/
theorem idealGas_cp_sub_cv {A : ℝ → ℝ} {n R : ℝ} (hA : ContDiffAt ℝ 2 A x.1)
    (hn : 0 < n) (hR : 0 < R) (hT : 0 < x.1) (hV : 0 < x.2) :
    cp (idealGasHelmholtz A n R) (idealGasVolume n R) x - cv (idealGasHelmholtz A n R) x =
      n * R := by
  let F := idealGasHelmholtz A n R
  let z := toTP F x
  have he : z.2 = n * R * x.1 / x.2 := idealGas_pressure hA hV.ne'
  have hp : z.2 ≠ 0 := he ▸ (div_pos (mul_pos (mul_pos hn hR) hT) hV).ne'
  have hv : DifferentiableAt ℝ (idealGasVolume n R) z := by
    unfold idealGasVolume
    fun_prop (disch := exact hp)
  have ht := ((hasDerivAt_id z.1).const_mul (n * R)).div_const z.2
  have hq := (hasDerivAt_const z.2 (n * R * z.1)).div (hasDerivAt_id z.2) hp
  change HasDerivAt (fun t => n * R * t / z.2) _ _ at ht
  change HasDerivAt (fun p => n * R * z.1 / p) ((0 * z.2 - n * R * x.1 * 1) / z.2 ^ 2) _ at hq
  have hα : expansion F (idealGasVolume n R) x = 1 / x.1 := by
    rw [expansion, firstPartial_eq_deriv _ _ hv]
    change deriv (fun t => n * R * t / z.2) z.1 / x.2 = _
    rw [ht.deriv, he]
    field_simp
  have hκ : isothermalCompressibility F (idealGasVolume n R) x = 1 / z.2 := by
    rw [isothermalCompressibility, secondPartial_eq_deriv _ _ hv]
    change -deriv (fun p => n * R * z.1 / p) z.2 / x.2 = _
    rw [hq.deriv, he]
    field_simp
    ring
  rw [mayer_identity (idealGas_smooth hA hV.ne') (idealGas_volumeBranch hA hn hR hT hV) hV,
    hα, hκ, he]
  field_simp

open Chemlib.Foundations.Premises

/-- Mayer's relation for a positive amount of gas at a fixed thermal state. -/
@[chemlib_simp]
theorem idealGas_cp_sub_cv_at (s : ThermalState) {A : ℝ → ℝ} {n V : ℝ}
    (hA : ContDiffAt ℝ 2 A s.T) (hn : 0 < n) (hV : 0 < V) :
    cp (idealGasHelmholtz A n s.R) (idealGasVolume n s.R) (s.T, V) -
      cv (idealGasHelmholtz A n s.R) (s.T, V) = n * s.R :=
  idealGas_cp_sub_cv (x := (s.T, V)) hA hn s.R_pos s.T_pos hV

open Chemlib.Thermodynamics.EquationOfStateClass

variable {α : Type*} [EquationOfState α]

/-- The inverse pressure chart and the pressure law give the same volume response. -/
theorem compressibility_eq_eos (m : α) (t : PositiveTemperature) {V : ℝ}
    (hv : EquationOfState.minVolume m < V) (hF : ContDiffAt ℝ 2 F (t.T, V))
    (c : VolumeBranch F v (t.T, V))
    (hp : (fun w => pressure F (t.T, w)) =ᶠ[𝓝 V] EquationOfState.pressure m t.T) :
    isothermalCompressibility F v (t.T, V) =
      EquationOfStateClass.isothermalCompressibility m t.T V := by
  rw [isothermalCompressibility_eq_inverse_slope hF c
    ((EquationOfState.minVolume_nonneg m).trans_lt hv),
    secondPartial_eq_deriv _ _ (partials_differentiable hF).2]
  exact congrArg (fun d => -1 / (V * d)) hp.deriv_eq

/-- Mayer's heat-capacity difference expressed through the isothermal bulk modulus. -/
theorem mayer_identity_bulkModulus (m : α) (t : PositiveTemperature) {V : ℝ}
    (hv : EquationOfState.minVolume m < V) (hF : ContDiffAt ℝ 2 F (t.T, V))
    (c : VolumeBranch F v (t.T, V))
    (hp : (fun w => pressure F (t.T, w)) =ᶠ[𝓝 V] EquationOfState.pressure m t.T) :
    cp F v (t.T, V) - cv F (t.T, V) =
      t.T * V * expansion F v (t.T, V) ^ 2 * isothermalBulkModulus m t.T V := by
  rw [mayer_identity hF c ((EquationOfState.minVolume_nonneg m).trans_lt hv),
    compressibility_eq_eos m t hv hF c hp, EquationOfStateClass.isothermalCompressibility,
    isothermalBulkModulus, div_div_eq_mul_div]
  ring

end
namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Molar heat differential along an isobar. -/
noncomputable def isobaricHeat
    (cp : Quantity MolarEntropy) (dt : Quantity (base .temperature)) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (cp * dt)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem isobaricHeat_value
    (cp : Quantity MolarEntropy) (dt : Quantity (base .temperature)) :
    (isobaricHeat cp dt).value = cp.value * dt.value := by
  unfold isobaricHeat
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_isobaricHeat (u : UnitScale)
    (cp : Quantity MolarEntropy) (dt : Quantity (base .temperature)) :
    toUnits u (isobaricHeat cp dt) = toUnits u cp * toUnits u dt := by
  unfold isobaricHeat
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem isobaricHeat_recover
    (cp : Quantity MolarEntropy) (dt : Quantity (base .temperature))
    (h : 0 < dt.value) :
    (isobaricHeat cp dt).value / dt.value = cp.value := by
  rw [isobaricHeat_value]
  have hn : dt.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- Heating a stable phase at constant pressure takes nonnegative heat. -/
theorem heating_nonneg {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) (dt : Quantity (base .temperature))
    (h : 0 ≤ dt.value) : 0 ≤ (isobaricHeat ⟨ThermodynamicPhase.heatCapacityP p⟩ dt).value :=
  mul_nonneg (ThermodynamicPhase.cp_nonneg p) h
end ThermoUnits

end Chemlib.Thermodynamics.HeatCapacityRelations
