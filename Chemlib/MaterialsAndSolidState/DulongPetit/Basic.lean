/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.StatisticalMechanics.Equipartition

/-!
# Classical equipartition and the quantum harmonic mode

Classical equipartition assigns mean energy `k_B T / 2` to every quadratic term of
the phase-space Hamiltonian. A three-dimensional harmonic oscillator carries three
kinetic and three potential quadratic terms, so one oscillator has mean energy
`3 k_B T` and a mole of independent oscillators has mean molar energy
`3 N_A k_B T`. Differentiating with respect to temperature gives the Dulong-Petit
molar heat capacity `3 N_A k_B = 3 R`, independent of temperature
(`oscillatorEnergy_eq`, `classicalMolarEnergy_gasConstant`,
`dulongPetit_molar_heat_capacity`). The Gaussian phase-space integrals behind
equipartition are `gaussZ` and `gaussMoment2` from the equipartition module;
neither `3 N_A k_B` nor `3 R` is assumed here, both are derived.

The quantum mode is built from its canonical partition function, not from the
heat-capacity factor. The partition function of one mode of characteristic
temperature `theta` is the geometric series `sum_n exp (-(n + 1/2) theta / T)`,
whose closed value is `modePartition (theta / T)`; `modePartition_eq_tsum`
identifies the two. Differentiating the logarithm of the partition function with
respect to `theta / T` gives the mean energy
`kB * theta * (1/2 + 1 / (exp (theta / T) - 1))` (`modeMeanEnergy`), and
`modeMeanEnergy_eq_neg_deriv_log_partition` records that identity. The heat
capacity is then the temperature derivative of the mean energy, derived in
`hasDerivAt_modeMeanEnergy` and written in closed form as `modeHeatCapacity`. The
Einstein factor is the dimensionless form of that derivative.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

namespace Chemlib.MaterialsAndSolidState.DulongPetit

noncomputable section

open Filter

open scoped Topology

open Chemlib.Foundations.Units (avogadroConstant avogadroConstant_pos boltzmannConstant
  boltzmannConstant_pos gasConstant gasConstant_value_eq)

/-- Number of quadratic phase-space terms of a classical three-dimensional oscillator:
three kinetic terms and three potential terms. -/
def oscillatorDegrees : ℕ := 6

/-- Mean energy of one classical three-dimensional harmonic oscillator with Boltzmann
constant `kB` at temperature `T`, from the six quadratic phase-space terms. -/
def classicalOscillatorEnergy (kB T : ℝ) : ℝ :=
  Chemlib.StatisticalMechanics.Equipartition.dofSumEnergy kB T oscillatorDegrees
    (fun _ => 1)

/-- Mean energy of `n` independent classical oscillators at temperature `T`. -/
def classicalEnergy (n kB T : ℝ) : ℝ := n * classicalOscillatorEnergy kB T

/-- Mean molar energy of a classical harmonic crystal: one mole of oscillators. -/
def classicalMolarEnergy (kB T : ℝ) : ℝ := classicalEnergy avogadroConstant.value kB T

/-- Canonical partition function of one quantum harmonic mode of characteristic
temperature `theta` at temperature `T`, written in the dimensionless variable
`x = theta / T`. It is the sum of the geometric series `sum_n exp (-(n + 1/2) x)` for
`x > 0`. -/
def modePartition (x : ℝ) : ℝ := Real.exp (-(x / 2)) / (1 - Real.exp (-x))

/-- Mean energy of one quantum harmonic mode, obtained by differentiating the logarithm
of `modePartition` with respect to `x = theta / T`. -/
def modeMeanEnergy (kB theta T : ℝ) : ℝ :=
  kB * theta * (1 / 2 + (Real.exp (theta / T) - 1)⁻¹)

/-- Einstein heat-capacity factor `x ^ 2 * exp x / (exp x - 1) ^ 2` of one mode with
`x = theta / T`. -/
def einsteinFactor (x : ℝ) : ℝ := x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2

/-- Heat capacity of one quantum harmonic mode with characteristic temperature `theta`:
the temperature derivative of `modeMeanEnergy`. -/
def modeHeatCapacity (kB theta T : ℝ) : ℝ :=
  kB * (theta / T) ^ 2 * Real.exp (theta / T) / (Real.exp (theta / T) - 1) ^ 2

/-! ## The classical value from the phase-space integral -/

private theorem oscillatorEnergy_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    classicalOscillatorEnergy kB T = 3 * kB * T := by
  have h := Chemlib.StatisticalMechanics.Equipartition.equipartition_dofSum
    (n := oscillatorDegrees) (fun _ => (1 : ℝ)) hk hT (fun _ => zero_lt_one)
  unfold classicalOscillatorEnergy oscillatorDegrees at *
  rw [h, show ((6 : ℕ) : ℝ) = 6 by norm_num]
  ring

private theorem classicalMolarEnergy_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    classicalMolarEnergy kB T = 3 * avogadroConstant.value * kB * T := by
  unfold classicalMolarEnergy classicalEnergy
  rw [oscillatorEnergy_eq hk hT]
  ring

/-- The classical molar energy uses the SI gas constant. -/
theorem classicalMolarEnergy_gasConstant {T : ℝ} (hT : 0 < T) :
    classicalMolarEnergy boltzmannConstant.value T = 3 * gasConstant.value * T := by
  rw [classicalMolarEnergy_eq boltzmannConstant_pos hT, gasConstant_value_eq]
  ring

/-- The Dulong-Petit law: the molar heat capacity of a classical harmonic crystal is
`3 N_A k_B = 3 R`, obtained by differentiating the molar energy in temperature. -/
theorem dulongPetit_molar_heat_capacity {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s => classicalMolarEnergy boltzmannConstant.value s)
      (3 * gasConstant.value) T := by
  have hlin : HasDerivAt (fun s : ℝ => 3 * gasConstant.value * s)
      (3 * gasConstant.value) T := by
    simpa using HasDerivAt.const_mul (3 * gasConstant.value) (hasDerivAt_id T)
  refine HasDerivAt.congr_of_eventuallyEq hlin ?_
  filter_upwards [lt_mem_nhds hT] with s hs
  rw [classicalMolarEnergy_gasConstant hs]

private theorem classical_heat_capacity_independent_of_temperature {T₁ T₂ : ℝ}
    (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    HasDerivAt (fun s => classicalMolarEnergy boltzmannConstant.value s)
        (3 * gasConstant.value) T₁ ∧
      HasDerivAt (fun s => classicalMolarEnergy boltzmannConstant.value s)
        (3 * gasConstant.value) T₂ :=
  ⟨dulongPetit_molar_heat_capacity h₁, dulongPetit_molar_heat_capacity h₂⟩

/-! ## The quantum mode from its partition function -/

/-- The canonical partition function of one mode is the sum of its geometric series. -/
private theorem modePartition_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-(((n : ℝ) + 1 / 2) * x))) (modePartition x) := by
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hlt
  have hgeo : HasSum (fun n : ℕ => (Real.exp (-x)) ^ n) (1 - Real.exp (-x))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hmul := hgeo.mul_left (Real.exp (-(x / 2)))
  have hfun : (fun n : ℕ => Real.exp (-(x / 2)) * (Real.exp (-x)) ^ n) =
      fun n : ℕ => Real.exp (-(((n : ℝ) + 1 / 2) * x)) := by
    funext n
    rw [show -(((n : ℝ) + 1 / 2) * x) = -(x / 2) + (n : ℝ) * -x by ring]
    rw [Real.exp_add, Real.exp_natCast_mul]
  rw [hfun] at hmul
  rwa [modePartition, div_eq_mul_inv]

/-- The partition function of one mode equals the geometric series
`sum_n exp (-(n + 1/2) theta / T)` at `x = theta / T`. -/
theorem modePartition_eq_tsum {x : ℝ} (hx : 0 < x) :
    modePartition x = ∑' n : ℕ, Real.exp (-(((n : ℝ) + 1 / 2) * x)) :=
  (modePartition_hasSum hx).tsum_eq.symm

/-- Differentiating the logarithm of the partition function in `x = theta / T` gives
`-(1/2) - 1 / (exp x - 1)`, so the mean energy is minus `kB * theta` times that
derivative. -/
private theorem hasDerivAt_log_modePartition {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (modePartition y)) (-(1 / 2) - (Real.exp x - 1)⁻¹) x := by
  have hlogeq : (fun y : ℝ => Real.log (modePartition y)) =ᶠ[𝓝 x]
      fun y : ℝ => Real.log (Real.exp (-(y / 2))) - Real.log (1 - Real.exp (-y)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hy1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 < 1 - Real.exp (-y) := by linarith
    rw [modePartition, Real.log_div (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.exp (-(y / 2)))) (-(1 / 2)) x := by
    have hfun : (fun y : ℝ => Real.log (Real.exp (-(y / 2)))) = fun y : ℝ => -(1 / 2) * y := by
      funext y
      rw [Real.log_exp]
      ring
    rw [hfun]
    have h := HasDerivAt.const_mul (-(1 / 2)) (hasDerivAt_id x)
    convert h using 1
    · ext y; simp
    · ring
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - Real.exp (-y))) ((Real.exp x - 1)⁻¹) x := by
    have hinner : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have hne : Real.exp x - 1 ≠ 0 := by
      have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      linarith
    have hlog1 := hinner.log hne
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log (Real.exp y - 1) - y)
        (Real.exp x / (Real.exp x - 1) - 1) x := hlog1.sub (hasDerivAt_id x)
    have hderiv : Real.exp x / (Real.exp x - 1) - 1 = (Real.exp x - 1)⁻¹ := by
      field_simp
      ring
    rw [hderiv] at hlog2
    have hfun : (fun y : ℝ => Real.log (1 - Real.exp (-y))) =ᶠ[𝓝 x]
        fun y : ℝ => Real.log (Real.exp y - 1) - y := by
      filter_upwards [lt_mem_nhds hx] with y hy
      have hepos : 0 < Real.exp y := Real.exp_pos y
      have h1pos : 0 < Real.exp y - 1 := by
        have h1 : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
        linarith
      have hquot : 1 - Real.exp (-y) = (Real.exp y - 1) / Real.exp y := by
        rw [Real.exp_neg]
        field_simp
      rw [hquot, Real.log_div h1pos.ne' hepos.ne', Real.log_exp]
    exact hlog2.congr_of_eventuallyEq hfun
  have hsub := h1.sub h2
  exact hsub.congr_of_eventuallyEq hlogeq

/-- The mean energy of a mode is minus `kB * theta` times the derivative of the logarithm
of its partition function: the energy is read off from the partition function, not
postulated. -/
theorem modeMeanEnergy_eq_neg_deriv_log_partition {kB theta T : ℝ} (hθ : 0 < theta)
    (hT : 0 < T) :
    modeMeanEnergy kB theta T =
      -(kB * theta) * deriv (fun x : ℝ => Real.log (modePartition x)) (theta / T) := by
  have hx : 0 < theta / T := div_pos hθ hT
  rw [(hasDerivAt_log_modePartition hx).deriv]
  unfold modeMeanEnergy
  have he : Real.exp (theta / T) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (theta / T) := Real.one_lt_exp_iff.mpr hx
    linarith
  field_simp
  ring

/-- The heat capacity of a mode is the temperature derivative of its mean energy; the
closed form follows from differentiating the partition-function logarithm. -/
theorem hasDerivAt_modeMeanEnergy {kB theta T : ℝ} (hθ : 0 < theta) (hT : 0 < T) :
    HasDerivAt (fun s : ℝ => modeMeanEnergy kB theta s) (modeHeatCapacity kB theta T) T := by
  have hx : 0 < theta / T := div_pos hθ hT
  have hne : Real.exp (theta / T) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (theta / T) := Real.one_lt_exp_iff.mpr hx
    linarith
  have houter : HasDerivAt (fun y : ℝ => kB * theta * (1 / 2 + (Real.exp y - 1)⁻¹))
      (kB * theta * (-(Real.exp (theta / T)) / (Real.exp (theta / T) - 1) ^ 2)) (theta / T) := by
    have hinner : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp (theta / T)) (theta / T) :=
      (Real.hasDerivAt_exp (theta / T)).sub_const 1
    have hinv := (hinner.inv hne).const_add (1 / 2)
    have hmul := hinv.const_mul (kB * theta)
    convert hmul using 1
  have hg : HasDerivAt (fun s : ℝ => theta / s) (-theta / T ^ 2) T := by
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(T ^ 2)⁻¹) T :=
      hasDerivAt_inv (ne_of_gt hT)
    have hmul := hinv.const_mul theta
    convert hmul using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp
  have hcomp := houter.comp T hg
  have hderiv : modeHeatCapacity kB theta T =
      (kB * theta * (-(Real.exp (theta / T)) / (Real.exp (theta / T) - 1) ^ 2)) *
        (-theta / T ^ 2) := by
    unfold modeHeatCapacity
    field_simp
  rw [hderiv]
  convert hcomp using 1
  ext s; simp [modeMeanEnergy, Function.comp]

open Chemlib.Foundations.Premises

/-- With the calibration R = Nₐ kB, the classical molar energy is 3RT. -/
theorem classicalMolarEnergy_at (b : BoltzmannConstant) (s : ThermalState)
    (hR : s.R = avogadroConstant.value * b.kB) :
    classicalMolarEnergy b.kB s.T = 3 * s.R * s.T := by
  rw [classicalMolarEnergy_eq b.kB_pos s.T_pos, hR, mul_assoc 3 avogadroConstant.value]

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

/-- Classical three-dimensional oscillator energy by equipartition. -/
def oscillatorEnergy (k : BoltzmannConstant) (T : Quantity (base .temperature)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq)
    ((3 : ℝ) • (boltzmannQuantity k * T))

/-- Evaluate the oscillator energy in SI units. -/
@[chemlib_simp] theorem oscillatorEnergy_value
    (k : BoltzmannConstant) (T : Quantity (base .temperature)) :
    (oscillatorEnergy k T).value =
      3 * k.kB * T.value := by
  unfold oscillatorEnergy
  chemlib_units

/-- The oscillator energy transforms coherently under a change of units. -/
@[chemlib_simp] theorem oscillatorEnergy_toUnits
    (u : UnitScale) (k : BoltzmannConstant) (T : Quantity (base .temperature)) :
    toUnits u (oscillatorEnergy k T) =
      3 * (toUnits u (boltzmannQuantity k) * toUnits u T) := by
  simp only [oscillatorEnergy, toUnits_cast, toUnits_smul, toUnits_mul]

end

end Chemlib.MaterialsAndSolidState.DulongPetit
