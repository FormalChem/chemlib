/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Meta.Automation

namespace ChemlibTest.Automation
open Chemlib.Foundations.Units Chemlib.Kinetics.ArrheniusLaw
open Chemlib.Electrochemistry.InterfaceKinetics

example (a b : Quantity MolarEnergy) (x : ℝ) :
    (x • (a - b)).value = x * (a.value - b.value) := by simp only [chemlib_simp]

example : Pressure + MolarVolume = MolarEnergy := by dim_eq
example : Action + Frequency = Energy := by chemlib_dim

example {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (E g R T : ℝ) :
    0 < arrhenius A E R T / activatedRate B g (R * T) := by positivity

example (A R T : ℝ) : Continuous (fun E => arrhenius A E R T) := by fun_prop

example (A B R T : ℝ) :
    Differentiable ℝ (fun E => arrhenius A E R T + activatedRate B E (R * T)) := by
  fun_prop

example {A E₁ E₂ R T : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R) (ht : 0 ≤ T) (he : E₁ ≤ E₂) :
    arrhenius A E₂ R T ≤ arrhenius A E₁ R T := by gcongr

/--
error: incompatible dimensions
⊢ Pressure = Energy
-/
#guard_msgs in
example : Pressure = Energy := by
  first | solve | dim_eq
        | fail "incompatible dimensions"

/-- error: failed to prove positivity/nonnegativity/nonzeroness -/
#guard_msgs in
example (A E R T : ℝ) : 0 < arrhenius A E R T := by positivity

end ChemlibTest.Automation
