/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.Electrochemistry.Marcus
public import Chemlib.Electrochemistry.InterfaceKinetics
public import Chemlib.Electrochemistry.ElectrochemicalPotential
public import Chemlib.Biochemistry.HaldaneRelationReversibleKinetics
public import Chemlib.SurfaceAndCatalysis.CatalyticCycle

/-!
# Reversible branches and dimensionless affinity

## Physical scope

Detailed balance constrains the ratio of positive branches on the stated domain.
It leaves room for inverted Marcus kinetics. Donnan branches compare activities
at equilibrium and carry no transport time scale.
-/

@[expose] public section

namespace Chemlib.Kinetics

noncomputable section

namespace ReversibleInterface

open Real
open Chemlib.Electrochemistry InterfaceKinetics

/-- Butler–Volmer branches with a shared positive exchange current. -/
structure ButlerVolmer where
  /-- Exchange current. -/
  i₀ : ℝ
  /-- Transfer coefficient. -/
  α : ℝ
  /-- Inverse voltage scale. -/
  f : ℝ
  /-- The exchange current is positive. -/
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
  /-- Both currents obey the interface law. -/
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
  /-- The attempt rate is positive. -/
  hA : 0 < A
  /-- Reorganization energy is positive. -/
  hl : 0 < lam
  /-- Thermal energy is positive. -/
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
  /-- The gas constant is positive. -/
  hR : 0 < R
  /-- Absolute temperature is positive. -/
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
  /-- The forward limiting velocity is positive. -/
  hf : 0 < Vf
  /-- The reverse limiting velocity is positive. -/
  hr : 0 < Vr
  /-- The substrate constant is positive. -/
  hs : 0 < Ks
  /-- The product constant is positive. -/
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
  /-- The forward rate is positive. -/
  hf : 0 < forward i
  /-- The backward edge rate is positive. -/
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

namespace Chemlib.Kinetics.ReversibleInterface

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Frozen net concentration change for a Haldane pair. -/
noncomputable def haldaneStep (p : Haldane) (z : ℝ × ℝ)
    (dt : Quantity (base .time)) :
    Quantity Concentration :=
  Quantity.cast (by dim_eq) ((⟨netFlux p z⟩ : Quantity ReactionRate) * dt)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem haldaneStep_value (p : Haldane) (z : ℝ × ℝ)
    (dt : Quantity (base .time)) :
    (haldaneStep p z dt).value =
      netFlux p z * dt.value := by
  rfl

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_haldaneStep (u : UnitScale)
    (p : Haldane) (z : ℝ × ℝ)
    (dt : Quantity (base .time)) :
    toUnits u (haldaneStep p z dt) =
      toUnits u (⟨netFlux p z⟩ : Quantity ReactionRate) * toUnits u dt := by
  unfold haldaneStep
  chemlib_units

end Chemlib.Kinetics.ReversibleInterface
