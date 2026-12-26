/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.DimensionalChemistry

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Forward flows with a nonincreasing energy

The laws constrain only nonnegative times and states in the specified invariant set.
No continuity, strict dissipation or backward evolution is assumed.
-/

@[expose] public section

namespace Chemlib.Dynamics

/-- A family of semiflows with a Lyapunov function on each admissible state space. -/
class DynamicalFlowSystem (M : Type*) (State : outParam Type*) where
  /-- Evolution for a given elapsed time. -/
  flow : M → ℝ → State → State
  /-- Admissible initial states. -/
  invariantSet : M → Set State
  /-- Scalar energy of a state. -/
  energy : M → State → ℝ
  /-- Zero elapsed time leaves admissible states unchanged. -/
  flow_zero : ∀ m x, x ∈ invariantSet m → flow m 0 x = x
  /-- Two successive forward steps compose by adding times. -/
  flow_add : ∀ m s t, 0 ≤ s → 0 ≤ t → ∀ x, x ∈ invariantSet m →
    flow m (s + t) x = flow m s (flow m t x)
  /-- Forward motion preserves admissibility. -/
  forward_invariant : ∀ m t, 0 ≤ t → ∀ x, x ∈ invariantSet m → flow m t x ∈ invariantSet m
  /-- Energy cannot increase along a forward trajectory. -/
  energy_nonincreasing : ∀ m s t, 0 ≤ s → s ≤ t → ∀ x, x ∈ invariantSet m →
    energy m (flow m t x) ≤ energy m (flow m s x)

namespace DynamicalFlowSystem

variable {M State : Type*} [DynamicalFlowSystem M State] (m : M)
  {x : State} {s t : ℝ}

/-- Energy along an admissible orbit is antitone on the forward time axis. -/
theorem energy_monotone_antitoneOn (hx : x ∈ invariantSet m) :
    AntitoneOn (fun r ↦ energy m (flow m r x)) (Set.Ici 0) :=
  fun _ hs _ _ h ↦ energy_nonincreasing m _ _ hs h x hx

/-- Initial energy bounds every later observation. -/
theorem energy_le_initial (hx : x ∈ invariantSet m) (ht : 0 ≤ t) :
    energy m (flow m t x) ≤ energy m x := by
  simpa only [flow_zero m x hx] using energy_nonincreasing m 0 t le_rfl ht x hx

/-- Taking another step can only reduce the energy at the intermediate point. -/
theorem semiflow_comp_le (hx : x ∈ invariantSet m) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    energy m (flow m s (flow m t x)) ≤ energy m (flow m t x) :=
  energy_le_initial m (forward_invariant m t ht x hx) hs

/-- The whole forward orbit is admissible. -/
theorem positive_orbit_contained (hx : x ∈ invariantSet m) :
    (fun t ↦ flow m t x) '' Set.Ici 0 ⊆ invariantSet m := by
  rintro _ ⟨t, ht, rfl⟩
  exact forward_invariant m t ht x hx

/-- An energy cutoff remains valid at all later times. -/
theorem sublevel_forward_invariant (hx : x ∈ invariantSet m) {c : ℝ}
    (hc : energy m x ≤ c) (ht : 0 ≤ t) : energy m (flow m t x) ≤ c :=
  (energy_le_initial m hx ht).trans hc

/-- Intersecting the admissible set with an energy sublevel gives another invariant set. -/
theorem invariant_inter_sublevel (c : ℝ) (ht : 0 ≤ t) :
    Set.MapsTo (flow m t) (invariantSet m ∩ {y | energy m y ≤ c})
      (invariantSet m ∩ {y | energy m y ≤ c}) :=
  fun y hy ↦ ⟨forward_invariant m t ht y hy.1, sublevel_forward_invariant m hy.1 hy.2 ht⟩

/-- Iteration with a fixed step agrees with evolution over the total elapsed time. -/
theorem flow_iterate (hx : x ∈ invariantSet m) (ht : 0 ≤ t) (n : ℕ) :
    (flow m t)^[n] x = flow m (n * t) x := by
  induction n with
  | zero => simp [flow_zero m x hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul, add_comm,
      flow_add m t _ ht (mul_nonneg (Nat.cast_nonneg n) ht) x hx]

/-- Every discrete sample of a forward orbit is admissible. -/
theorem flow_iterate_mem_invariantSet (hx : x ∈ invariantSet m) (ht : 0 ≤ t) (n : ℕ) :
    (flow m t)^[n] x ∈ invariantSet m := by
  rw [flow_iterate m hx ht]
  exact forward_invariant m _ (mul_nonneg (Nat.cast_nonneg n) ht) x hx

/-- A fixed point of one forward step recurs at each multiple of that step. -/
theorem fixed_point_invariant (hx : x ∈ invariantSet m) (ht : 0 ≤ t)
    (h : flow m t x = x) (n : ℕ) : flow m (n * t) x = x := by
  rw [← flow_iterate m hx ht]
  exact Function.iterate_fixed h n

/-- A return to the initial state forces constant energy until the return. -/
theorem energy_constant_of_orbit_return (hx : x ∈ invariantSet m) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : flow m t x = x) : energy m (flow m s x) = energy m x := by
  refine le_antisymm (energy_le_initial m hx hs) ?_
  simpa only [h] using energy_nonincreasing m s t hs hst x hx

/-- A positive period forces constant energy on the entire forward orbit. -/
theorem energy_eq_of_periodic (hx : x ∈ invariantSet m) (ht : 0 < t)
    (h : flow m t x = x) (hs : 0 ≤ s) : energy m (flow m s x) = energy m x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s / t)
  exact energy_constant_of_orbit_return m hx hs ((div_lt_iff₀ ht).mp hn).le
    (fixed_point_invariant m hx ht.le h n)

end DynamicalFlowSystem

end Chemlib.Dynamics

namespace Chemlib.Dynamics.DynamicalFlowSystem

open Chemlib.Foundations.Units

/-- A physical sampling interval gives an energy bound at every sample. -/
theorem sampled_energy_le {M X : Type*} [DynamicalFlowSystem M X] (m : M)
    {x : X} (hx : x ∈ invariantSet m) (dt : Quantity (base .time))
    (ht : 0 ≤ dt.value) (n : ℕ) :
    energy m ((flow m dt.value)^[n] x) ≤ energy m x := by
  rw [flow_iterate m hx ht]
  exact energy_le_initial m hx (mul_nonneg (Nat.cast_nonneg n) ht)

end Chemlib.Dynamics.DynamicalFlowSystem
