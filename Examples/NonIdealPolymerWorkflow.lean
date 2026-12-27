/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.PolymerAndSoftMatter.FloryHuggins
public import Chemlib.PolymerAndSoftMatter.OsmoticVirial
public import Chemlib.PolymerAndSoftMatter.FloryExponent
public import Chemlib.Thermodynamics.EquationOfStateClass

/-!
# Osmotic pressure and coil swelling in a good solvent
-/

@[expose] public section

namespace Examples.NonIdealPolymerWorkflow
open Chemlib.PolymerAndSoftMatter OsmoticVirial FloryHuggins
open Chemlib.Thermodynamics.EquationOfStateClass

variable (m : OsmoticVirial.OsmoticVirialModel)

-- The ideal reference uses the volume per mole of chains, Mn/c.
example {c : ℝ} (_hc : 0 < c) :
    osmoticPressure m c =
      EquationOfState.pressure (IdealGasEOS.ofGasConstant m.toGasConstant) m.T (m.Mn / c) +
      m.R * m.T * secondVirial m * c ^ 2 + (m.R * m.T / m.V1) * logTail (m.vBar * c) := by
  rw [osmoticPressure_virial, idealGas_pressure_ofGasConstant, div_div_eq_mul_div, idealPressure]

-- Check local mixing stability and the sign of the first nonideal correction.
example {c : ℝ} (hχ : m.χ < 1 / 2)
    (hφ0 : 0 < m.vBar * c) (hφ1 : m.vBar * c < 1)
    (h : m.χ < chiSpinodal (chainSites m) (m.vBar * c)) :
    0 < fhDeriv2 (chainSites m) m.χ (m.vBar * c) ∧ 0 < secondVirial m := by
  have _hφ : m.vBar * c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hφ0, hφ1⟩
  exact ⟨fhDeriv2_pos_iff.mpr h, (secondVirial_pos_iff m).mpr hχ⟩

-- A positive calibration factor converts the virial coefficient to segment excluded volume.
example (kT b a : ℝ) (ht : 0 < kT) (hb : 0 < b) (ha : 0 < a) (hχ : m.χ < 1 / 2) :
    let coil : FloryExponent.FloryExponentModel :=
      ⟨kT, b, a * secondVirial m, ht, hb, mul_pos ha ((secondVirial_pos_iff m).mpr hχ)⟩
    FloryExponent.swellingRatio coil (chainSites m) =
      FloryExponent.fixmanParameter coil (chainSites m) ^ (1 / 5 : ℝ) :=
  FloryExponent.swelling_eq_fixman _
    (div_pos (mul_pos m.vBar_pos m.Mn_pos) m.V1_pos)

end Examples.NonIdealPolymerWorkflow
