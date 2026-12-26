/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.VanDerWaalsCounterexample
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Equilibrium states and the Helmholtz chart

## Physical scope

At fixed particle number the first law annihilates tangent vectors to the equilibrium
manifold. The Legendre transform exchanges entropy and temperature in this differential.
The gas example uses dimensionless units with heat capacity and gas constant both one,
entropy reference fixed by S = log T + log V, and strictly positive T and V.

## ModelAssumptions

- **Premise structure**: `Equilibrium` is a smooth field on a manifold `M` with smooth `U`, `S`,
  `V`, `T`, `P` whose pulled-back contact form `dU - T dS + P dV` vanishes everywhere.
- **Physical idealizations**: Fixed particle number closes the first law on the equilibrium
  manifold; the ideal gas sets heat capacity and gas constant both one, `S = log T + log V`,
  and strictly positive `T` and `V`.
- **Validity regime**: The Helmholtz differential `dF = -S dT - P dV` holds at every point of
  `M`; the entropy-volume and temperature-volume charts and the Legendre inverse require
  positive volume, and the latter also positive temperature.
- **Failure modes**: Without the contact condition the Legendre transform would not exchange
  `S` for `T`; a nonpositive volume or temperature lies outside the physical chart.
- **Independent scope**: `helmholtz_differential` uses only smoothness and the contact
  condition, while `idealGas_law` holds on all of `Plane` for the exponential definitions.
-/
@[expose] public section
noncomputable section

namespace Chemlib.Thermodynamics.ThermodynamicManifold

open scoped Manifold ContDiff
open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Smooth equilibrium fields satisfying the fixed-composition contact condition. -/
structure Equilibrium [IsManifold 𝓘(ℝ, E) ∞ M] where
  /-- Fundamental energy. -/
  U : M → ℝ
  /-- Entropy. -/
  S : M → ℝ
  /-- Volume. -/
  V : M → ℝ
  /-- Absolute temperature. -/
  T : M → ℝ
  /-- Pressure. -/
  P : M → ℝ
  /-- Smooth energy. -/
  energy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ U
  /-- Smooth entropy. -/
  entropy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ S
  /-- Smooth volume. -/
  volume : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ V
  /-- Smooth temperature. -/
  temperature : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T
  /-- Smooth pressure. -/
  pressure : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ P
  /-- Vanishing of the pulled-back contact one-form. -/
  contact : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) U x v - T x * mvfderiv 𝓘(ℝ, E) S x v +
      P x * mvfderiv 𝓘(ℝ, E) V x v = 0

namespace Equilibrium

variable {M} (q : Equilibrium (E := E) M)

/-- Helmholtz free energy on the same equilibrium states. -/
def helmholtz : M → ℝ := q.U - q.T * q.S

/-- The transformed potential has temperature and volume as natural variables. -/
theorem helmholtz_differential (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) q.helmholtz x v =
      -q.S x * mvfderiv 𝓘(ℝ, E) q.T x v - q.P x * mvfderiv 𝓘(ℝ, E) q.V x v := by
  have ht := q.temperature.mdifferentiable (by simp) x
  have hs := q.entropy.mdifferentiable (by simp) x
  rw [helmholtz, mvfderiv_sub (q.energy.mdifferentiable (by simp) x) (ht.mul hs),
    mvfderiv_mul ht hs]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul]
  linarith [q.contact x v]

end Equilibrium

/-- Global coordinates (entropy, log volume) covering the physical gas states. -/
abbrev Plane := ℝ × ℝ

/-- Ideal gas with U = T, V = exp v, T = exp (S - v) and P = T / V. -/
def idealGas : Equilibrium (E := Plane) Plane where
  U x := Real.exp (x.1 - x.2)
  S := Prod.fst
  V x := Real.exp x.2
  T x := Real.exp (x.1 - x.2)
  P x := Real.exp (x.1 - x.2) / Real.exp x.2
  energy := (contDiff_fst.sub contDiff_snd).exp.contMDiff
  entropy := contDiff_fst.contMDiff
  volume := contDiff_snd.exp.contMDiff
  temperature := (contDiff_fst.sub contDiff_snd).exp.contMDiff
  pressure := ((contDiff_fst.sub contDiff_snd).exp.div contDiff_snd.exp
    (fun _ => Real.exp_ne_zero _)).contMDiff
  contact := by
    intro x v
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
    have hu := (h₁.sub h₂).exp.fderiv
    simp only [Pi.sub_apply] at hu
    simp only [mvfderiv_eq_fderiv, hu, h₁.fderiv, h₂.exp.fderiv,
      ContinuousLinearMap.comp_apply, smul_apply,
      sub_apply, smul_eq_mul]
    field_simp
    ring

/-- The ideal gas satisfies the thermal equation of state everywhere. -/
theorem idealGas_law (x : Plane) : idealGas.P x * idealGas.V x = idealGas.T x :=
  div_mul_cancel₀ _ (Real.exp_ne_zero _)

/-- Physical entropy-volume chart, with unrestricted entropy. -/
def entropyChart : Opens Plane :=
  ⟨{x | 0 < x.2}, isOpen_lt continuous_const continuous_snd⟩

/-- Physical temperature-volume chart. -/
def thermalChart : Opens Plane :=
  ⟨{x | 0 < x.1 ∧ 0 < x.2}, by
    change IsOpen ({x : Plane | 0 < x.1} ∩ {x : Plane | 0 < x.2})
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const
      continuous_snd)⟩

/-- Exchange S for its conjugate T, retaining V. The inverse uses both positive coordinates. -/
def legendre : Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) entropyChart thermalChart ∞ where
  toFun x := ⟨(Real.exp (x.val.1 - Real.log x.val.2), x.val.2),
    Real.exp_pos _, x.property⟩
  invFun y := ⟨(Real.log y.val.1 + Real.log y.val.2, y.val.2), y.property.2⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (by simp) rfl
  right_inv y := by
    apply Subtype.ext
    exact Prod.ext (by simp [Real.exp_log y.property.1]) rfl
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff thermalChart _).mp
    intro x
    apply (contMDiffAt_subtype_iff
      (f := fun p : Plane => (Real.exp (p.1 - Real.log p.2), p.2))).mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    exact (contDiff_fst.contDiffAt.sub
      (contDiff_snd.contDiffAt.log (ne_of_gt x.property))).exp.prodMk contDiff_snd.contDiffAt
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff entropyChart _).mp
    intro y
    apply (contMDiffAt_subtype_iff
      (f := fun p : Plane => (Real.log p.1 + Real.log p.2, p.2))).mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    exact ((contDiff_fst.contDiffAt.log (ne_of_gt y.property.1)).add
      (contDiff_snd.contDiffAt.log (ne_of_gt y.property.2))).prodMk contDiff_snd.contDiffAt

/-- The chart diffeomorphism uses the same temperature as the fundamental relation. -/
theorem legendre_idealGas (x : Plane) :
    (legendre ⟨(idealGas.S x, idealGas.V x), Real.exp_pos _⟩).val =
      (idealGas.T x, idealGas.V x) := by
  change (Real.exp (x.1 - Real.log (Real.exp x.2)), Real.exp x.2) = _
  rw [Real.log_exp]
  rfl

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Entropy term removed in the Helmholtz chart. -/
noncomputable def thermalTerm
    (temp : Quantity (base .temperature)) (entropy : Quantity Entropy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (temp * entropy)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem thermalTerm_value
    (temp : Quantity (base .temperature)) (entropy : Quantity Entropy) :
    (thermalTerm temp entropy).value = temp.value * entropy.value := by
  unfold thermalTerm
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_thermalTerm (u : UnitScale)
    (temp : Quantity (base .temperature)) (entropy : Quantity Entropy) :
    toUnits u (thermalTerm temp entropy) = toUnits u temp * toUnits u entropy := by
  unfold thermalTerm
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem thermalTerm_recover
    (temp : Quantity (base .temperature)) (entropy : Quantity Entropy)
    (h : 0 < entropy.value) :
    (thermalTerm temp entropy).value / entropy.value = temp.value := by
  rw [thermalTerm_value]
  have hn : entropy.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

end ThermoUnits

end Chemlib.Thermodynamics.ThermodynamicManifold

noncomputable section

namespace Chemlib.Thermodynamics.ThermodynamicManifold

open EquationOfStateClass

/-- The normalized ideal chart agrees with the zero-interaction limit. -/
@[chemlib_simp] theorem chart_pressure (x : Plane) :
    VanDerWaals.pressure 0 0 1 (idealGas.T x) (idealGas.V x) = idealGas.P x := by
  rw [VanDerWaalsCounterexample.pressure_zero_zero, one_mul]
  rfl

/-- Any fluid obeying the normalized chart law has unit compressibility there. -/
theorem chart_compressibility {A : Type*} [EquationOfState A] (a : A) (x : Plane)
    (hr : EquationOfState.gasConstant a = 1)
    (hp : EquationOfState.pressure a (idealGas.T x) (idealGas.V x) = idealGas.P x)
    (hv : EquationOfState.minVolume a < idealGas.V x) :
    compressibilityFactor a (idealGas.T x) (idealGas.V x) = 1 := by
  apply (compressibilityFactor_eq_one_iff a (show 0 < idealGas.T x from Real.exp_pos _) hv).mpr
  rw [hp, hr, one_mul, idealGas_law]

end Chemlib.Thermodynamics.ThermodynamicManifold

end
