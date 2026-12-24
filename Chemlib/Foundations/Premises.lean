/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Mathlib.Basic.Real.Basic
/-!
# Symbolic parameters for thermodynamic models

Each primitive record pairs a real parameter with a proof of strict positivity.
Models can extend these records without assuming numerical values or physical laws.
The concrete, dimensioned constants have type `Quantity` in `Chemlib.Foundations.Units`.
This module introduces no physical axioms, typeclasses, or `@[simp]` lemmas.

## ModelAssumptions

- **Premise structure**: `PositiveTemperature` (2 local fields — `T`, `T_pos`; no parent).
  `GasConstant` (2 local fields — `R`, `R_pos`; no parent). `BoltzmannConstant` (2 local fields —
  `kB`, `kB_pos`; no parent). `FaradayConstant` (2 local fields — `F`, `F_pos`; no parent).
  `PlanckConstant` (2 local fields — `h`, `h_pos`; no parent). `ThermalState` (0 local fields;
  extends `PositiveTemperature`, `GasConstant` with 4 inherited fields — `T`, `T_pos`, `R`,
  `R_pos`).
  `PositiveVolume` (2 local fields — `V`, `V_pos`; no parent).
  `PositivePressure` (2 local fields — `P`, `P_pos`; no parent).
  `PositiveAmount` (2 local fields — `n`, `n_pos`; no parent).
  `PositiveConcentration` (2 local fields — `c`, `c_pos`; no parent).
  `PositiveActivity` (2 local fields — `a`, `a_pos`; no parent).
  `FluidState` (0 local fields; extends `ThermalState`, `PositiveVolume` with 6 inherited fields
  — `T`, `T_pos`, `R`, `R_pos`, `V`, `V_pos`).
  `SolutionState` (0 local fields; extends `ThermalState`, `PositiveConcentration` with 6 inherited
  fields — `T`, `T_pos`, `R`, `R_pos`, `c`, `c_pos`).
- **Physical idealizations**: Each physical scale is a symbolic positive real with no prescribed
  numerical calibration.
- **Validity regime**: The records require strict positivity only and impose no dimensionless
  approximation window.
- **Failure modes**: Zero temperature cannot supply a positive thermal scale for division by
  `R * T`. Zero volume invalidates division by `V`. Zero concentration and zero activity are
  excluded even in models that allow a species to be absent.
- **Regime-independent results**: Each record admits a unit-valued witness independently of any
  constitutive law. In a fluid state, `R * T / V` is positive by arithmetic alone.
-/
@[expose] public section
namespace Chemlib.Foundations.Premises

/-- Absolute temperature in kelvins. -/
structure PositiveTemperature where
  /-- Absolute temperature. -/
  T : ℝ
  T_pos : 0 < T

/-- Molar gas constant. -/
structure GasConstant where
  /-- Molar gas constant. -/
  R : ℝ
  R_pos : 0 < R

/-- Boltzmann constant. -/
structure BoltzmannConstant where
  /-- Boltzmann constant. -/
  kB : ℝ
  kB_pos : 0 < kB

/-- Faraday constant. -/
structure FaradayConstant where
  /-- Faraday constant. -/
  F : ℝ
  F_pos : 0 < F

/-- Planck constant. -/
structure PlanckConstant where
  /-- Planck constant. -/
  h : ℝ
  h_pos : 0 < h

/-- Absolute temperature together with the molar gas constant. -/
structure ThermalState extends PositiveTemperature, GasConstant

theorem positiveTemperature_nonempty : Nonempty PositiveTemperature :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem gasConstant_nonempty : Nonempty GasConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem boltzmannConstant_nonempty : Nonempty BoltzmannConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem faradayConstant_nonempty : Nonempty FaradayConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem planckConstant_nonempty : Nonempty PlanckConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem thermalState_nonempty : Nonempty ThermalState :=
  ⟨{ T := 1, T_pos := zero_lt_one, R := 1, R_pos := zero_lt_one }⟩

/-- Volume. -/
structure PositiveVolume where
  /-- Volume. -/
  V : ℝ
  V_pos : 0 < V

/-- Absolute pressure. -/
structure PositivePressure where
  /-- Absolute pressure. -/
  P : ℝ
  P_pos : 0 < P

/-- Amount of substance. -/
structure PositiveAmount where
  /-- Amount of substance. -/
  n : ℝ
  n_pos : 0 < n

/-- Concentration. -/
structure PositiveConcentration where
  /-- Concentration. -/
  c : ℝ
  c_pos : 0 < c

/-- Thermodynamic activity. -/
structure PositiveActivity where
  /-- Thermodynamic activity. -/
  a : ℝ
  a_pos : 0 < a

/-- A thermal state with positive volume. -/
structure FluidState extends ThermalState, PositiveVolume

/-- A thermal state with positive concentration. -/
structure SolutionState extends ThermalState, PositiveConcentration

theorem positiveVolume_nonempty : Nonempty PositiveVolume :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem positivePressure_nonempty : Nonempty PositivePressure :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem positiveAmount_nonempty : Nonempty PositiveAmount :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem positiveConcentration_nonempty : Nonempty PositiveConcentration :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem positiveActivity_nonempty : Nonempty PositiveActivity :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem fluidState_nonempty : Nonempty FluidState :=
  ⟨{ T := 1, T_pos := zero_lt_one, R := 1, R_pos := zero_lt_one, V := 1, V_pos := zero_lt_one }⟩

theorem solutionState_nonempty : Nonempty SolutionState :=
  ⟨{ T := 1, T_pos := zero_lt_one, R := 1, R_pos := zero_lt_one, c := 1, c_pos := zero_lt_one }⟩

theorem FluidState.idealPressure_pos (s : FluidState) : 0 < s.R * s.T / s.V :=
  div_pos (mul_pos s.R_pos s.T_pos) s.V_pos

end Chemlib.Foundations.Premises
