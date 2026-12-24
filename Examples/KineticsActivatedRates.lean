/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.ActivatedRateClass
public import Chemlib.Meta.Automation

/-!
# Comparing activated rates
-/

@[expose] public section

namespace Examples.KineticsActivatedRates
open Chemlib.Kinetics.ArrheniusLaw Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Electrochemistry.InterfaceKinetics
open ActivatedRateLaw

-- Compare two positive rates at the same molar thermal energy.
example {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (Ea g R T : ℝ) :
    0 < arrhenius A Ea R T / activatedRate B g (R * T) := by chemlib_auto

example (A B R T : ℝ) :
    Differentiable ℝ (fun g => arrhenius A g R T - activatedRate B g (R * T)) := by fun_prop

-- For nonnegative barriers the prefactor bounds either rate from above.
example (a : ArrheniusProcess) (b : InterfacialProcess) (ha : 0 ≤ a.Ea) (hb : 0 ≤ b.g)
    {R T : ℝ} (h : 0 < R * T) :
    arrhenius a.A a.Ea R T ≤ a.A ∧ activatedRate b.A b.g (R * T) ≤ b.A := by
  rw [← rate_eq_arrhenius a]
  exact ⟨rate_le_prefactor_of_barrier_nonneg a ha h, rate_le_prefactor_of_barrier_nonneg b hb h⟩

-- A positive anodic shift gives a negative effective barrier at fixed k₀.
example (m : ButlerVolmerAnodic) (h : 0 < m.α * m.n * m.F * m.η) :
    StrictAntiOn (rate m) (Set.Ioi 0) :=
  rate_strictAntiOn_of_barrier_neg m (neg_neg_of_pos h)

end Examples.KineticsActivatedRates
