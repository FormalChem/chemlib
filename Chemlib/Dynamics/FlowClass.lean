/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.DimensionalChemistry

public import Mathlib.Logic.Function.Iterate

/-!
# Forward flows with a nonincreasing energy

The laws constrain only nonnegative times and states in the specified invariant set.
No continuity, strict dissipation or backward evolution is assumed.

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

namespace Chemlib.Dynamics

/-- A semiflow with a Lyapunov function on its admissible states. -/
structure DynamicalFlow (State : Type*) where
  /-- Evolution for a given elapsed time. -/
  flow : ℝ → State → State
  /-- Admissible initial states. -/
  invariantSet : Set State
  /-- Scalar energy of a state. -/
  energy : State → ℝ
  /-- Zero elapsed time leaves admissible states unchanged. -/
  flow_zero : ∀ x, x ∈ invariantSet → flow 0 x = x
  /-- Two successive forward steps compose by adding times. -/
  flow_add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, x ∈ invariantSet →
    flow (s + t) x = flow s (flow t x)
  /-- Forward motion preserves admissibility. -/
  forward_invariant : ∀ t, 0 ≤ t → ∀ x, x ∈ invariantSet → flow t x ∈ invariantSet
  /-- Energy cannot increase along a forward trajectory. -/
  energy_nonincreasing : ∀ s t, 0 ≤ s → s ≤ t → ∀ x, x ∈ invariantSet →
    energy (flow t x) ≤ energy (flow s x)

namespace DynamicalFlow

variable {State : Type*} (m : DynamicalFlow State) {x : State} {s t : ℝ}

/-- Energy along an admissible orbit is antitone on the forward time axis. -/
theorem energy_monotone_antitoneOn (hx : x ∈ m.invariantSet) :
    AntitoneOn (fun r ↦ m.energy (m.flow r x)) (Set.Ici 0) :=
  fun _ hs _ _ h ↦ m.energy_nonincreasing _ _ hs h x hx

/-- Initial energy bounds every later observation. -/
theorem energy_le_initial (hx : x ∈ m.invariantSet) (ht : 0 ≤ t) :
    m.energy (m.flow t x) ≤ m.energy x := by
  simpa only [m.flow_zero x hx] using m.energy_nonincreasing 0 t le_rfl ht x hx

/-- Taking another step can only reduce the energy at the intermediate point. -/
theorem semiflow_comp_le (hx : x ∈ m.invariantSet) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    m.energy (m.flow s (m.flow t x)) ≤ m.energy (m.flow t x) :=
  m.energy_le_initial (m.forward_invariant t ht x hx) hs

/-- The whole forward orbit is admissible. -/
theorem positive_orbit_contained (hx : x ∈ m.invariantSet) :
    (fun t ↦ m.flow t x) '' Set.Ici 0 ⊆ m.invariantSet := by
  rintro _ ⟨t, ht, rfl⟩
  exact m.forward_invariant t ht x hx

/-- An energy cutoff remains valid at all later times. -/
theorem sublevel_forward_invariant (hx : x ∈ m.invariantSet) {c : ℝ}
    (hc : m.energy x ≤ c) (ht : 0 ≤ t) : m.energy (m.flow t x) ≤ c :=
  (m.energy_le_initial hx ht).trans hc

/-- Intersecting the admissible set with an energy sublevel gives another invariant set. -/
theorem invariant_inter_sublevel (c : ℝ) (ht : 0 ≤ t) :
    Set.MapsTo (m.flow t) (m.invariantSet ∩ {y | m.energy y ≤ c})
      (m.invariantSet ∩ {y | m.energy y ≤ c}) :=
  fun y hy ↦ ⟨m.forward_invariant t ht y hy.1, m.sublevel_forward_invariant hy.1 hy.2 ht⟩

/-- Iteration with a fixed step agrees with evolution over the total elapsed time. -/
theorem flow_iterate (hx : x ∈ m.invariantSet) (ht : 0 ≤ t) (n : ℕ) :
    (m.flow t)^[n] x = m.flow (n * t) x := by
  induction n with
  | zero => simp [m.flow_zero x hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul, add_comm,
      m.flow_add t _ ht (mul_nonneg (Nat.cast_nonneg n) ht) x hx]

/-- Every discrete sample of a forward orbit is admissible. -/
theorem flow_iterate_mem_invariantSet (hx : x ∈ m.invariantSet) (ht : 0 ≤ t) (n : ℕ) :
    (m.flow t)^[n] x ∈ m.invariantSet := by
  rw [m.flow_iterate hx ht]
  exact m.forward_invariant _ (mul_nonneg (Nat.cast_nonneg n) ht) x hx

/-- A fixed point of one forward step recurs at each multiple of that step. -/
theorem fixed_point_invariant (hx : x ∈ m.invariantSet) (ht : 0 ≤ t)
    (h : m.flow t x = x) (n : ℕ) : m.flow (n * t) x = x := by
  rw [← m.flow_iterate hx ht]
  exact Function.iterate_fixed h n

/-- A return to the initial state forces constant energy until the return. -/
theorem energy_constant_of_orbit_return (hx : x ∈ m.invariantSet) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : m.flow t x = x) : m.energy (m.flow s x) = m.energy x := by
  refine le_antisymm (m.energy_le_initial hx hs) ?_
  simpa only [h] using m.energy_nonincreasing s t hs hst x hx

/-- A positive period forces constant energy on the entire forward orbit. -/
theorem energy_eq_of_periodic (hx : x ∈ m.invariantSet) (ht : 0 < t)
    (h : m.flow t x = x) (hs : 0 ≤ s) : m.energy (m.flow s x) = m.energy x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s / t)
  exact m.energy_constant_of_orbit_return hx hs ((div_lt_iff₀ ht).mp hn).le
    (m.fixed_point_invariant hx ht.le h n)

open Chemlib.Foundations.Units

/-- A physical sampling interval gives an energy bound at every sample. -/
theorem sampled_energy_le (hx : x ∈ m.invariantSet) (dt : Quantity (base .time))
    (ht : 0 ≤ dt.value) (n : ℕ) :
    m.energy ((m.flow dt.value)^[n] x) ≤ m.energy x := by
  rw [m.flow_iterate hx ht]
  exact m.energy_le_initial hx (mul_nonneg (Nat.cast_nonneg n) ht)

end DynamicalFlow

end Chemlib.Dynamics
