/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Electrochemistry.ButlerVolmer
import Chemlib.Electrochemistry.Marcus
import Chemlib.Electrochemistry.InterfaceKinetics
import Chemlib.Electrochemistry.ElectrochemicalPotential
import Chemlib.Biochemistry.HaldaneRelationReversibleKinetics
import Chemlib.SurfaceAndCatalysis.CatalyticCycle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reversible branches and dimensionless affinity

## Physical scope

Detailed balance constrains the ratio of positive branches on the stated domain.
It leaves room for inverted Marcus kinetics. Donnan branches compare activities
at equilibrium and carry no transport time scale.
-/

namespace Chemlib.Kinetics

noncomputable section

/-- A pair of positive branches related by a dimensionless thermodynamic force. -/
class ReversibleInterface (M X : Type*) where
  /-- States where the branch laws apply. -/
  domain : M → Set X
  /-- Forward branch. -/
  fwd : M → X → ℝ
  /-- Reverse branch. -/
  rev : M → X → ℝ
  /-- Dimensionless affinity in the forward orientation. -/
  affinity : M → X → ℝ
  /-- Forward positivity. -/
  fwd_pos : ∀ m x, x ∈ domain m → 0 < fwd m x
  /-- Reverse positivity. -/
  rev_pos : ∀ m x, x ∈ domain m → 0 < rev m x
  /-- Local detailed balance. -/
  ratio : ∀ m x, x ∈ domain m → fwd m x / rev m x = Real.exp (affinity m x)

namespace ReversibleInterface

open Real Filter Topology

section

variable {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)

/-- Signed flux in the forward orientation. -/
def netFlux : ℝ := fwd m x - rev m x

variable (hx : x ∈ domain m)
include hx

/-- The ratio recovers the affinity uniquely. -/
theorem affinity_eq_log_ratio : log (fwd m x / rev m x) = affinity m x := by
  rw [ratio m x hx, log_exp]

/-- Factorization around the reverse branch. -/
theorem netFlux_eq : netFlux m x = rev m x * (exp (affinity m x) - 1) := by
  rw [netFlux, (div_eq_iff (rev_pos m x hx).ne').mp (ratio m x hx)]
  ring

/-- Detailed balance characterizes zero flux. -/
theorem netFlux_eq_zero_iff : netFlux m x = 0 ↔ affinity m x = 0 := by
  rw [netFlux_eq m x hx, mul_eq_zero, or_iff_right (rev_pos m x hx).ne',
    sub_eq_zero, exp_eq_one_iff]

/-- A positive affinity drives forward flux. -/
theorem netFlux_pos_iff : 0 < netFlux m x ↔ 0 < affinity m x := by
  rw [netFlux_eq m x hx, mul_pos_iff_of_pos_left (rev_pos m x hx), sub_pos, one_lt_exp_iff]

/-- A negative affinity drives reverse flux. -/
theorem netFlux_neg_iff : netFlux m x < 0 ↔ affinity m x < 0 := by
  rw [netFlux_eq m x hx, ← mul_zero (rev m x),
    mul_lt_mul_iff_right₀ (rev_pos m x hx), sub_neg, exp_lt_one_iff, mul_zero]

/-- Flux and force have nonnegative product. -/
theorem dissipation_nonneg : 0 ≤ netFlux m x * affinity m x := by
  rcases lt_trichotomy (affinity m x) 0 with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos ((netFlux_neg_iff m x hx).mpr h).le h.le
  · simp [h]
  · exact (mul_pos ((netFlux_pos_iff m x hx).mpr h) h).le

/-- Dissipation vanishes exactly at equilibrium. -/
theorem dissipation_eq_zero_iff : netFlux m x * affinity m x = 0 ↔ affinity m x = 0 := by
  rw [mul_eq_zero, netFlux_eq_zero_iff m x hx, or_self]

/-- Normalized net flux depends only on affinity. -/
theorem relativeNetFlux_eq : netFlux m x / fwd m x = 1 - exp (-affinity m x) := by
  rw [netFlux, sub_div, div_self (fwd_pos m x hx).ne', exp_neg, ← ratio m x hx, inv_div]

end

/-- Linear response at an interior equilibrium. Local balance supplies the forward derivative. -/
theorem hasDerivAt_netFlux_at_eq {M : Type*} [ReversibleInterface M ℝ] (m : M)
    {x r' a' : ℝ} (hd : domain m ∈ 𝓝 x) (hz : affinity m x = 0)
    (hr : HasDerivAt (rev m) r' x) (ha : HasDerivAt (affinity m) a' x) :
    HasDerivAt (netFlux m) (rev m x * a') x := by
  have h := hr.mul (ha.exp.sub_const 1)
  apply (h.congr_of_eventuallyEq (show netFlux m =ᶠ[𝓝 x]
    fun y => rev m y * (exp (affinity m y) - 1) from
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ domain m from hd) fun y hy =>
        netFlux_eq m y hy)).congr_deriv
  simp [hz]

open Chemlib.Electrochemistry InterfaceKinetics

/-- Butler–Volmer branches with a shared positive exchange current. -/
structure ButlerVolmer where
  /-- Exchange current. -/
  i₀ : ℝ
  /-- Transfer coefficient. -/
  α : ℝ
  /-- Inverse voltage scale. -/
  f : ℝ
  positive : 0 < i₀

/-- Butler–Volmer detailed balance. -/
instance ButlerVolmer.interface : ReversibleInterface ButlerVolmer ℝ where
  domain _ := Set.univ
  fwd m := bvForward m.i₀ m.α m.f
  rev m := bvReverse m.i₀ m.α m.f
  affinity m η := m.f * η
  fwd_pos m η _ := bvForward_pos m.positive _ _ η
  rev_pos m η _ := bvReverse_pos m.positive _ _ η
  ratio m η _ := by rw [bv_ratio, div_self m.positive.ne', one_mul]

/-- The net branch reproduces the Butler–Volmer current. -/
theorem bv_netFlux (m : ButlerVolmer) (η : ℝ) :
    netFlux m η = bvCurrent m.i₀ m.α m.f η := rfl

/-- A certified current pair with its exchange and voltage scales. -/
structure CurrentPair where
  /-- Exchange current. -/
  i₀ : ℝ
  /-- Inverse voltage scale. -/
  f : ℝ
  /-- Forward branch function. -/
  forward : ℝ → ℝ
  /-- Reverse current. -/
  reverse : ℝ → ℝ
  law : IsInterfaceKinetics i₀ f forward reverse

/-- Forget the monotonicity assumptions of the stronger current model. -/
instance CurrentPair.interface : ReversibleInterface CurrentPair ℝ where
  domain _ := Set.univ
  fwd m := m.forward
  rev m := m.reverse
  affinity m η := m.f * η
  fwd_pos m η _ := m.law.jFwd_pos η
  rev_pos m η _ := m.law.jRev_pos η
  ratio m η _ := m.law.detailed_balance_ratio η

/-- Current subtraction agrees with the reversible flux. -/
theorem current_netFlux (m : CurrentPair) (η : ℝ) :
    netFlux m η = netCurrent m.forward m.reverse η := rfl

/-- Mirror biases in driving-energy units, with positive reorganization and thermal energies. -/
structure MarcusPair where
  /-- Attempt rate. -/
  A : ℝ
  /-- Reorganization energy. -/
  lam : ℝ
  /-- Thermal energy. -/
  thermal : ℝ
  hA : 0 < A
  hl : 0 < lam
  ht : 0 < thermal

/-- Unit charge and voltage conversion when the bias is already an energy. -/
instance MarcusPair.interface : ReversibleInterface MarcusPair ℝ where
  domain _ := Set.univ
  fwd m := Marcus.marcusRateOfDrivingForce m.A m.lam m.thermal
  rev m := Marcus.marcusRate m.A m.lam m.thermal
  affinity m u := u / m.thermal
  fwd_pos m u _ := Marcus.marcusRate_pos m.hA m.hl m.ht (-u)
  rev_pos m u _ := Marcus.marcusRate_pos m.hA m.hl m.ht u
  ratio m u _ := by
    simpa [Marcus.marcusRateOfDrivingForce, inverseThermalVoltage, div_eq_mul_inv,
      mul_comm] using marcus_electrochemical_ratio m.hl 1 1 m.hA m.thermal 1 u

/-- The reverse branch is the forward rate under bias reversal. -/
theorem marcus_mirror (m : MarcusPair) (u : ℝ) :
    rev m u = fwd m (-u) := by
  change Marcus.marcusRate _ _ _ u = Marcus.marcusRate _ _ _ (- -u)
  rw [neg_neg]

/-- The forward branch still decreases throughout the inverted region. -/
theorem marcus_inverted (m : MarcusPair) :
    StrictAntiOn (fwd m) (Set.Ici m.lam) :=
  Marcus.marcusRate_inverted_strictAnti m.hA m.hl m.ht

open ElectrochemicalPotential

/-- Ideal Donnan partitioning across two fixed potentials. -/
structure Donnan where
  /-- Signed charge number. -/
  z : ℝ
  /-- Faraday constant. -/
  F : ℝ
  /-- Gas constant. -/
  R : ℝ
  /-- Absolute temperature. -/
  T : ℝ
  /-- Potential in compartment one. -/
  φ₁ : ℝ
  /-- Potential in compartment two. -/
  φ₂ : ℝ
  hR : 0 < R
  hT : 0 < T

/-- Compare predicted and observed activities in the second compartment. -/
instance Donnan.interface : ReversibleInterface Donnan (ℝ × ℝ) where
  domain _ := {x | 0 < x.1 ∧ 0 < x.2}
  fwd m x := donnanConcentration x.1 m.z m.F m.R m.T m.φ₁ m.φ₂
  rev _ x := x.2
  affinity m x := log x.1 + m.z * m.F * (m.φ₁ - m.φ₂) / (m.R * m.T) - log x.2
  fwd_pos _ _ h := mul_pos h.1 (exp_pos _)
  rev_pos _ _ h := h.2
  ratio _ _ h := by
    rw [exp_sub, exp_add, exp_log h.1, exp_log h.2]
    rfl

/-- Equilibrium is exactly the Donnan activity ratio. -/
theorem donnan_equilibrium (m : Donnan) (x : ℝ × ℝ) (hx : 0 < x.1) :
    netFlux m x = 0 ↔ x.2 / x.1 = donnanRatio m.z m.F m.R m.T m.φ₁ m.φ₂ := by
  rw [netFlux, sub_eq_zero, div_eq_iff hx.ne', mul_comm, eq_comm]
  rfl

open Chemlib.Biochemistry.HaldaneRelationReversibleKinetics

/-- Saturation constants and limiting velocities for reversible enzyme kinetics. -/
structure Haldane where
  /-- Forward limiting velocity. -/
  Vf : ℝ
  /-- Reverse limiting velocity. -/
  Vr : ℝ
  /-- Substrate saturation constant. -/
  Ks : ℝ
  /-- Product saturation constant. -/
  Kp : ℝ
  hf : 0 < Vf
  hr : 0 < Vr
  hs : 0 < Ks
  hp : 0 < Kp

/-- Common saturation cancels from the substrate-to-product branch ratio. -/
instance Haldane.interface : ReversibleInterface Haldane (ℝ × ℝ) where
  domain _ := {x | 0 < x.1 ∧ 0 < x.2}
  fwd m x := m.Vf * x.1 / m.Ks / denominator m.Ks m.Kp x.1 x.2
  rev m x := m.Vr * x.2 / m.Kp / denominator m.Ks m.Kp x.1 x.2
  affinity m x := log (equilibriumRatio m.Vf m.Vr m.Ks m.Kp * x.1 / x.2)
  fwd_pos m _ h := div_pos (div_pos (mul_pos m.hf h.1) m.hs)
    (denominator_pos m.hs m.hp h.1.le h.2.le)
  rev_pos m _ h := div_pos (div_pos (mul_pos m.hr h.2) m.hp)
    (denominator_pos m.hs m.hp h.1.le h.2.le)
  ratio m x h := by
    rw [exp_log (div_pos (mul_pos (equilibriumRatio_pos m.hf m.hr m.hs m.hp) h.1) h.2)]
    have hd := denominator_pos m.hs m.hp h.1.le h.2.le
    have hr := m.hr
    have hs := m.hs
    have hp := m.hp
    have hx := h.2
    unfold equilibriumRatio
    field_simp

/-- Subtraction recovers the saturated reversible rate law. -/
theorem haldane_netFlux (m : Haldane) (x : ℝ × ℝ) :
    netFlux m x = reversibleRate m.Vf m.Vr m.Ks m.Kp x.1 x.2 := by
  rw [reversibleRate, sub_div]
  rfl

/-- The Haldane equilibrium constant fixes the product-to-substrate ratio. -/
theorem haldane_equilibrium (m : Haldane) (x : ℝ × ℝ) (hx : 0 < x.1) (hy : 0 < x.2) :
    netFlux m x = 0 ↔ x.2 / x.1 = equilibriumRatio m.Vf m.Vr m.Ks m.Kp := by
  rw [haldane_netFlux]
  exact rate_eq_zero_iff_product_ratio m.hf m.hr m.hs m.hp hx hy

open Chemlib.SurfaceAndCatalysis.CatalyticCycle

/-- One oriented step of a catalytic cycle. -/
structure CycleEdge (n : ℕ) where
  /-- Forward edge rates. -/
  forward : Rates (Sites n)
  /-- Backward edge rates. -/
  backward : Rates (Sites n)
  /-- Source site. -/
  i : Sites n
  hf : 0 < forward i
  hb : 0 < backward i

variable {n : ℕ}

/-- Edge affinity includes the occupancy difference in logarithmic units. -/
instance CycleEdge.interface : ReversibleInterface (CycleEdge n) (Rates (Sites n)) where
  domain m := {x | 0 < x m.i ∧ 0 < x (finRotate _ m.i)}
  fwd m x := m.forward m.i * x m.i
  rev m x := m.backward m.i * x (finRotate _ m.i)
  affinity m x :=
    log (m.forward m.i / m.backward m.i) + log (x m.i) - log (x (finRotate _ m.i))
  fwd_pos m _ h := mul_pos m.hf h.1
  rev_pos m _ h := mul_pos m.hb h.2
  ratio m _ h := by
    rw [exp_sub, exp_add, exp_log (div_pos m.hf m.hb), exp_log h.1, exp_log h.2]
    ring

/-- Edge flux uses the same cyclic successor convention as the original balance. -/
theorem cycle_netFlux (m : CycleEdge n) (x : Rates (Sites n)) :
    netFlux m x = edgeFlux m.forward m.backward x m.i := rfl

end ReversibleInterface

end

end Chemlib.Kinetics
