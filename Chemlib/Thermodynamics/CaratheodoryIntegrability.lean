/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.ThermodynamicManifold
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.CaratheodoryIntegrabilityCore
public import Chemlib.Thermodynamics.ClausiusInequality

/-!
# Carathéodory integrability: entropy and absolute temperature

## Physical scope

This file formalises the Carathéodory route to the second law. A thermodynamic
system is a smooth manifold of states (here `ℝ²` or `ℝ³`) carrying the Pfaffian
heat one-form `ω = δQ`. An *adiabatic curve* is a piecewise smooth path along
which no heat is exchanged, `ω(γ)(γ') = 0`. A state `q` is *adiabatically
reachable* from `p` inside an open set `V` when a finite chain of adiabatic legs
staying in `V` joins them. Carathéodory's inaccessibility postulate is kept as an
explicit predicate `CaratheodoryInaccessible ω p`.

Main results.
* `inaccessible_of_integratingFactor` — an integrating factor `ω = T · dS`
  (`T ≠ 0`) with `dS p ≠ 0` forces every neighbourhood of `p` to contain
  adiabatically inaccessible states (entropy is conserved along adiabatic
  curves, by the fundamental theorem of calculus).
* `reachable_nhds_of_obstruction_ne_zero` / `frobeniusObstruction_eq_zero_of_inaccessible` —
  for a C¹ one-form in three dimensions a nonzero obstruction gives local
  accessibility inside every neighbourhood, hence inaccessibility forces Ω = 0.
* `darboux_reachable` / `darboux_not_inaccessible` — the contact (Darboux) form
  `dz - y dx` is globally adiabatically connected by an explicit six-leg
  horizontal path, so it is *not* Carathéodory inaccessible, matching its
  non-vanishing Frobenius obstruction `darboux_obstruction : Ω = 1`.
* `idealGas_integratingFactor` — the ideal gas heat form
  `δQ = C_V dT + (nRT/V) dV` has integrating denominator `T` and entropy
  `S = C_V log T + nR log V`.
* `integratingFactor_reparam` — the temperatures of two descriptions are related under a
  reparametrisation `S₂ = φ(S₁)`: then `T₂ · φ'(S₁) = T₁`.
* `composite_obstruction` / `composite_integrable_iff` /
  `composite_separated_integrable` — for a composite system in thermal
  equilibrium the Frobenius obstruction is `T₂ ∂_θ T₁ - T₁ ∂_θ T₂`, which
  vanishes exactly when the `θ`-derivative of `T₁/T₂` vanishes at a nonzero denominator.
* `composite_entropy_affine_unique` — positive universal temperatures differ by a
  constant scale and additive entropies by the reciprocal scale and an offset.
* `clausius_reversible_cycle_zero` — exactness `dS = δQ_rev/T` makes the cyclic
  integral `∮ δQ_rev/T` vanish, linking to
  `Chemlib.Thermodynamics.ClausiusInequality`.

Reference: C. Carathéodory, *Untersuchungen über die Grundlagen der
Thermodynamik*, Math. Ann. 67 (1909), 355–386.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.CaratheodoryIntegrability

open scoped Topology

noncomputable section

open Filter Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Example: the Darboux form is globally adiabatically connected

Along the contact form, a straight segment `t ↦ P + t(Q-P)` is adiabatic whenever
either `y` is held constant with `Δz = y·Δx` (a horizontal lift of an `x`-move) or
`x` and `z` are held constant (a free `y`-move). Six such legs connect any two
states, so no point is Carathéodory inaccessible. -/

/-- A straight horizontal segment is an adiabatic leg of the Darboux form. -/
theorem darboux_affineLeg (P Q : P3)
    (hcoef : (Q.2.1 - P.2.1) * (Q.1 - P.1) = 0)
    (hz : Q.2.2 - P.2.2 - P.2.1 * (Q.1 - P.1) = 0) :
    AdiabaticLeg darboux Set.univ P Q := by
  refine ⟨fun t => P + t • (Q - P), by simp, by simp, fun t _ => Set.mem_univ _, ?_, ?_⟩
  · have h (t : ℝ) : HasDerivAt (fun s : ℝ => P + s • (Q - P)) (Q - P) t := by
      simpa using ((hasDerivAt_id t).smul_const (Q - P)).const_add P
    exact continuousOn_const.congr fun t _ => (h t).deriv
  intro t _
  refine ⟨Q - P, by simpa using ((hasDerivAt_id t).smul_const (Q - P)).const_add P, ?_⟩
  have hpt : (P + t • (Q - P)).2.1 = P.2.1 + t * (Q.2.1 - P.2.1) := by
    simp [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub]
  rw [darboux_apply, hpt]
  have h1 : (Q - P).2.2 = Q.2.2 - P.2.2 := by simp [Prod.snd_sub]
  have h2 : (Q - P).1 = Q.1 - P.1 := by simp [Prod.fst_sub]
  rw [h1, h2]
  linear_combination hz - t * hcoef

/-- Any two states of `ℝ³` are joined by an adiabatic path of the contact form:
two legs set `x` then `y`, and a four-leg holonomy loop adjusts `z` freely. -/
theorem darboux_reachable (p q : P3) : AdiabaticReachable darboux Set.univ p q := by
  obtain ⟨px, py, pz⟩ := p
  obtain ⟨qx, qy, qz⟩ := q
  -- Intermediate states (z closes up because the loop contributes exactly `δ`).
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (px, py, pz)
      (qx, py, pz + py * (qx - px)) (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (qx, py, pz + py * (qx - px))
      (qx, qy, pz + py * (qx - px)) (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (qx, qy, pz + py * (qx - px))
      (qx + 1, qy, pz + py * (qx - px) + qy) (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg (qx + 1, qy, pz + py * (qx - px) + qy)
      (qx + 1, qy - (qz - (pz + py * (qx - px))), pz + py * (qx - px) + qy)
      (by ring) (by ring))) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (darboux_affineLeg
      (qx + 1, qy - (qz - (pz + py * (qx - px))), pz + py * (qx - px) + qy)
      (qx, qy - (qz - (pz + py * (qx - px))), qz) (by ring) (by ring))) ?_
  exact Relation.ReflTransGen.single (darboux_affineLeg
    (qx, qy - (qz - (pz + py * (qx - px))), qz) (qx, qy, qz) (by ring) (by ring))

/-- **Carathéodory converse (contact form).** The Darboux form `dz - y dx` is not
adiabatically inaccessible at any point: the whole space is adiabatically
reachable, matching its non-vanishing Frobenius obstruction. -/
theorem darboux_not_inaccessible (p : P3) : ¬ CaratheodoryInaccessible darboux p := by
  intro h
  obtain ⟨q, _, hnr⟩ := h Set.univ isOpen_univ (Set.mem_univ p)
  exact hnr (darboux_reachable p q)

/-- Component functions of the Darboux form: `(C₁, C₂, C₃) = (-y, 0, 1)`. -/
theorem C1_darboux : C1 darboux = fun x => -x.2.1 := by funext x; simp [C1, e1]
theorem C2_darboux : C2 darboux = fun _ => (0 : ℝ) := by funext x; simp [C2, e2]
theorem C3_darboux : C3 darboux = fun _ => (1 : ℝ) := by funext x; simp [C3, e3]

theorem hasFDerivAt_dY (x : P3) : HasFDerivAt (fun y : P3 => y.2.1) dY x :=
  (hasFDerivAt_fst (p := x.2)).comp x (hasFDerivAt_snd (p := x))

theorem fderiv_C1_darboux (x : P3) : fderiv ℝ (C1 darboux) x = -dY := by
  have h : HasFDerivAt (C1 darboux) (-dY) x := by
    rw [C1_darboux]; exact (hasFDerivAt_dY x).neg
  exact h.fderiv

/-- **Frobenius obstruction of the contact form.** `Ω(dz - y dx) = 1 ≠ 0`,
confirming non-integrability and consistency with `darboux_not_inaccessible`. -/
theorem darboux_obstruction (x : P3) : Obstruction darboux x = 1 := by
  have v1 : C1 darboux x = -x.2.1 := by rw [C1_darboux]
  have v2 : C2 darboux x = 0 := by rw [C2_darboux]
  have v3 : C3 darboux x = 1 := by rw [C3_darboux]
  have hc1 : fderiv ℝ (C1 darboux) x = -dY := fderiv_C1_darboux x
  have hc2 : fderiv ℝ (C2 darboux) x = 0 := by
    rw [C2_darboux]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hc3 : fderiv ℝ (C3 darboux) x = 0 := by
    rw [C3_darboux]; exact (hasFDerivAt_const (1 : ℝ) x).fderiv
  simp only [Obstruction, dxf, dyf, dzf, v1, v2, v3, hc1, hc2, hc3]
  simp [e2]

/-! ## Explicit 2D integrating factor: the ideal gas

For separable planar forms the coordinate primitives supply an entropy. One example is the ideal
gas heat form `δQ = C_V dT + (nRT/V) dV`, integrated by the denominator `T` with
entropy `S = C_V log T + nR log V`. -/

/-- Coordinate differential `dT` (first coordinate) on `ℝ²`. -/
def dX2 : P2 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
/-- Coordinate differential `dV` (second coordinate) on `ℝ²`. -/
def dY2 : P2 →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem dX2_apply (v : P2) : dX2 v = v.1 := rfl
@[simp] theorem dY2_apply (v : P2) : dY2 v = v.2 := rfl

/-- Ideal gas heat one-form `δQ = C_V dT + (nR T / V) dV`, coordinates `(T, V)`. -/
def idealGasHeat (Cv nR : ℝ) : OneForm P2 := fun x => Cv • dX2 + (nR * x.1 / x.2) • dY2
/-- Ideal gas entropy `S = C_V log T + nR log V`. -/
def idealGasEntropy (Cv nR : ℝ) : P2 → ℝ := fun x => Cv * Real.log x.1 + nR * Real.log x.2

/-- Differential of the ideal gas entropy: `dS = (C_V/T) dT + (nR/V) dV`. -/
theorem idealGasEntropy_hasFDerivAt (Cv nR : ℝ) (x : P2) (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    HasFDerivAt (idealGasEntropy Cv nR) ((Cv / x.1) • dX2 + (nR / x.2) • dY2) x := by
  have h1 : HasFDerivAt (fun y : P2 => Cv * Real.log y.1) (Cv • (x.1⁻¹ • dX2)) x :=
    ((Real.hasDerivAt_log hx1).comp_hasFDerivAt x (hasFDerivAt_fst (p := x))).const_mul Cv
  have h2 : HasFDerivAt (fun y : P2 => nR * Real.log y.2) (nR • (x.2⁻¹ • dY2)) x :=
    ((Real.hasDerivAt_log hx2).comp_hasFDerivAt x (hasFDerivAt_snd (p := x))).const_mul nR
  have hsum := h1.add h2
  have heq : Cv • (x.1⁻¹ • dX2) + nR • (x.2⁻¹ • dY2)
      = (Cv / x.1) • dX2 + (nR / x.2) • dY2 := by
    rw [smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
  rwa [heq] at hsum

/-- **Ideal gas integrating factor.** On the positive quadrant the heat form equals
`T · dS`, so `T` is an integrating denominator and `S = C_V log T + nR log V` the
entropy. -/
theorem idealGasHeat_eq_temperature_smul_fderiv (Cv nR : ℝ) (x : P2) (hx1 : 0
    < x.1) (hx2 : 0 < x.2) :
    idealGasHeat Cv nR x = x.1 • fderiv ℝ (idealGasEntropy Cv nR) x := by
  have hx1' := hx1.ne'
  have hx2' := hx2.ne'
  rw [(idealGasEntropy_hasFDerivAt Cv nR x hx1' hx2').fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change Cv * v.1 + nR * x.1 / x.2 * v.2 = x.1 * (Cv / x.1 * v.1 + nR / x.2 * v.2)
  field_simp

/-- The temperature and entropy of the ideal gas on its physical open quadrant. -/
theorem idealGas_integratingFactor (Cv nR : ℝ) :
    HasIntegratingFactor (idealGasHeat Cv nR) Prod.fst (idealGasEntropy Cv nR)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  ⟨fun _ hx => hx.1.ne', fun x hx =>
    (idealGasEntropy_hasFDerivAt Cv nR x hx.1.ne' hx.2.ne').differentiableAt,
    fun x hx => idealGasHeat_eq_temperature_smul_fderiv Cv nR x hx.1 hx.2⟩

/-- An exact form on an open state domain has the unit integrating denominator. -/
theorem exact_integratingFactor {U : Set E} {S : E → ℝ} (hU : IsOpen U)
    (hS : DifferentiableOn ℝ S U) :
    HasIntegratingFactor (fun x => fderiv ℝ S x) (fun _ => 1) S U :=
  ⟨fun _ _ => one_ne_zero, fun x hx => (hS x hx).differentiableAt (hU.mem_nhds hx),
    fun _ _ => (one_smul ℝ _).symm⟩

/-- Coordinate primitives integrate a separable planar heat form with a common
nonvanishing denominator. Setting the denominator to one gives exact forms. -/
theorem separable_integratingFactor {U : Set P2} {T : P2 → ℝ} {f g F G : ℝ → ℝ}
    (hT : ∀ x ∈ U, T x ≠ 0) (hF : ∀ x ∈ U, HasDerivAt F (f x.1) x.1)
    (hG : ∀ x ∈ U, HasDerivAt G (g x.2) x.2) :
    HasIntegratingFactor (fun x => T x • (f x.1 • dX2 + g x.2 • dY2))
      T (fun x => F x.1 + G x.2) U := by
  have hd (x) (hx : x ∈ U) : HasFDerivAt (fun y : P2 => F y.1 + G y.2)
      (f x.1 • dX2 + g x.2 • dY2) x :=
    ((hF x hx).comp_hasFDerivAt x (hasFDerivAt_fst (p := x))).add
      ((hG x hx).comp_hasFDerivAt x (hasFDerivAt_snd (p := x)))
  exact ⟨hT, fun x hx => (hd x hx).differentiableAt, fun x hx => by rw [(hd x hx).fderiv]⟩

/-- Continuous separated coefficients have coordinate primitives given by
interval integrals. This constructs the entropy from the coefficients. -/
theorem exists_integratingFactor_separable {U : Set P2} {T : P2 → ℝ} {f g : ℝ → ℝ}
    (hT : ∀ x ∈ U, T x ≠ 0) (hf : Continuous f) (hg : Continuous g) :
    ∃ S, HasIntegratingFactor (fun x => T x • (f x.1 • dX2 + g x.2 • dY2)) T S U := by
  have prim (a : ℝ → ℝ) (ha : Continuous a) (x : ℝ) :
      HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, a r) (a x) x :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 x)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  exact ⟨_, separable_integratingFactor hT (fun x _ => prim f hf x.1) (fun x _ => prim g hg x.2)⟩

/-! ## Gauge freedom: the integrating factor is unique up to a function of `S`

If `ω = T₁ dS₁ = T₂ dS₂` with `S₂ = φ(S₁)` a reparametrisation (`φ' ≠ 0`), then the
two integrating denominators are related by `T₂ · φ'(S₁) = T₁`; equivalently the
single-system entropy allows general monotone reparametrisations. -/

/-- Reparametrising the entropy by `S₂ = φ(S₁)` rescales the integrating factor by
`φ'`: from `ω = T₁ dS₁ = T₂ d(φ∘S₁)` and `dS₁ ≠ 0` one gets `T₂ · φ'(S₁) = T₁`. -/
theorem integratingFactor_reparam {ω : OneForm E} {T₁ T₂ S₁ : E → ℝ} {φ : ℝ → ℝ} {x : E}
    (hS₁ : Differentiable ℝ S₁)
    (hform₁ : ω x = T₁ x • fderiv ℝ S₁ x)
    (hform₂ : ω x = T₂ x • fderiv ℝ (fun y => φ (S₁ y)) x)
    (hφ : HasDerivAt φ (deriv φ (S₁ x)) (S₁ x))
    (hdS : fderiv ℝ S₁ x ≠ 0) :
    T₂ x * deriv φ (S₁ x) = T₁ x := by
  have hchain : fderiv ℝ (fun y => φ (S₁ y)) x = deriv φ (S₁ x) • fderiv ℝ S₁ x :=
    (hφ.comp_hasFDerivAt x (hS₁ x).hasFDerivAt).fderiv
  have hcombine : T₁ x • fderiv ℝ S₁ x = (T₂ x * deriv φ (S₁ x)) • fderiv ℝ S₁ x := by
    rw [← hform₁, hform₂, hchain, smul_smul]
  have hzero : (T₁ x - T₂ x * deriv φ (S₁ x)) • fderiv ℝ S₁ x = 0 := by
    rw [sub_smul, hcombine, sub_self]
  rcases smul_eq_zero.mp hzero with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hdS

/-! ## Composite systems in thermal equilibrium and absolute temperature

Two systems sharing an empirical temperature `θ` have joint heat form
`δQ = T₁(θ,S₁) dS₁ + T₂(θ,S₂) dS₂` on `ℝ³` with coordinates `(θ, S₁, S₂)`.
Its Frobenius obstruction is `T₂ ∂_θ T₁ - T₁ ∂_θ T₂`, which at points with
`T₂ ≠ 0` vanishes iff `∂_θ (T₁ / T₂) = 0` (`composite_obstruction_zero_iff_ratio_deriv_zero`).
Conversely, supplied common-scale separable factors `Tᵢ = t(θ) fᵢ(Sᵢ)` have
vanishing Frobenius obstruction everywhere (`composite_separated_integrable`;
using the given scale `T = t(θ)` itself as a nowhere-vanishing integrating
factor on a domain additionally requires `t ≠ 0` there). In calibrated additive
entropy coordinates, given two
positive temperature scales `t, u` and differentiable subsystem calibrations
`F, G` satisfying `∀ θ s, u θ * deriv F s = t θ ∧ u θ * deriv G s = t θ`,
the scale ratio is constant and the additive entropies are affine-related
(`composite_entropy_affine_unique`). -/

/-- Projection `(θ, S₁, S₂) ↦ (θ, S₁)`. -/
def projThetaS1 : P3 →L[ℝ] P2 := dX.prod dY
/-- Projection `(θ, S₁, S₂) ↦ (θ, S₂)`. -/
def projThetaS2 : P3 →L[ℝ] P2 := dX.prod dZ

@[simp] theorem projThetaS1_apply (y : P3) : projThetaS1 y = (y.1, y.2.1) := rfl
@[simp] theorem projThetaS2_apply (y : P3) : projThetaS2 y = (y.1, y.2.2) := rfl

/-- The composite heat form `0·dθ + T₁(θ,S₁) dS₁ + T₂(θ,S₂) dS₂`. -/
def compositeForm (T₁ T₂ : P2 → ℝ) : OneForm P3 :=
  fun x => T₁ (x.1, x.2.1) • dY + T₂ (x.1, x.2.2) • dZ

theorem C1_composite (T₁ T₂ : P2 → ℝ) : C1 (compositeForm T₁ T₂) = fun _ => (0 : ℝ) := by
  funext x; simp [C1, compositeForm, e1]
theorem C2_composite (T₁ T₂ : P2 → ℝ) :
    C2 (compositeForm T₁ T₂) = fun x => T₁ (x.1, x.2.1) := by
  funext x; simp [C2, compositeForm, e2]
theorem C3_composite (T₁ T₂ : P2 → ℝ) :
    C3 (compositeForm T₁ T₂) = fun x => T₂ (x.1, x.2.2) := by
  funext x; simp [C3, compositeForm, e3]

/-- The `θ`-partial of the first component is `∂_θ T₁`, by the chain rule. -/
theorem dxf_C2_composite (T₁ T₂ : P2 → ℝ) (hT₁ : Differentiable ℝ T₁) (x : P3) :
    dxf (C2 (compositeForm T₁ T₂)) x = fderiv ℝ T₁ (x.1, x.2.1) (1, 0) := by
  have hfd : HasFDerivAt (fun y : P3 => T₁ (y.1, y.2.1))
      ((fderiv ℝ T₁ (x.1, x.2.1)).comp projThetaS1) x :=
    (hT₁ (x.1, x.2.1)).hasFDerivAt.comp x (projThetaS1.hasFDerivAt (x := x))
  rw [dxf, C2_composite, hfd.fderiv]
  simp [e1]

/-- The `θ`-partial of the second component is `∂_θ T₂`, by the chain rule. -/
theorem dxf_C3_composite (T₁ T₂ : P2 → ℝ) (hT₂ : Differentiable ℝ T₂) (x : P3) :
    dxf (C3 (compositeForm T₁ T₂)) x = fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  have hfd : HasFDerivAt (fun y : P3 => T₂ (y.1, y.2.2))
      ((fderiv ℝ T₂ (x.1, x.2.2)).comp projThetaS2) x :=
    (hT₂ (x.1, x.2.2)).hasFDerivAt.comp x (projThetaS2.hasFDerivAt (x := x))
  rw [dxf, C3_composite, hfd.fderiv]
  simp [e1]

/-- **Frobenius obstruction of the composite form.**
`Ω = T₂ ∂_θ T₁ - T₁ ∂_θ T₂`. -/
theorem composite_obstruction (T₁ T₂ : P2 → ℝ) (hT₁ : Differentiable ℝ T₁)
    (hT₂ : Differentiable ℝ T₂) (x : P3) :
    Obstruction (compositeForm T₁ T₂) x
      = T₂ (x.1, x.2.2) * fderiv ℝ T₁ (x.1, x.2.1) (1, 0)
        - T₁ (x.1, x.2.1) * fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  have hv1 : C1 (compositeForm T₁ T₂) x = 0 := by rw [C1_composite]
  have hv2 : C2 (compositeForm T₁ T₂) x = T₁ (x.1, x.2.1) := by rw [C2_composite]
  have hv3 : C3 (compositeForm T₁ T₂) x = T₂ (x.1, x.2.2) := by rw [C3_composite]
  have hd1y : dyf (C1 (compositeForm T₁ T₂)) x = 0 := by
    rw [dyf, C1_composite, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  have hd1z : dzf (C1 (compositeForm T₁ T₂)) x = 0 := by
    rw [dzf, C1_composite, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  simp only [Obstruction, hv1, hv2, hv3, hd1y, hd1z,
    dxf_C2_composite T₁ T₂ hT₁, dxf_C3_composite T₁ T₂ hT₂]
  ring

/-- **Carathéodory integrability of the composite system.** The joint heat form is
free of the pointwise obstruction at `x` iff its cross products agree.
The quotient interpretation is stated in `composite_ratio_deriv_zero_iff`. -/
theorem composite_integrable_iff (T₁ T₂ : P2 → ℝ) (hT₁ : Differentiable ℝ T₁)
    (hT₂ : Differentiable ℝ T₂) (x : P3) :
    Obstruction (compositeForm T₁ T₂) x = 0 ↔
      T₂ (x.1, x.2.2) * fderiv ℝ T₁ (x.1, x.2.1) (1, 0)
        = T₁ (x.1, x.2.1) * fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  rw [composite_obstruction T₁ T₂ hT₁ hT₂, sub_eq_zero]

/-- At a nonzero denominator the ratio has zero temperature derivative precisely
when the cross products of the two coefficients and their derivatives agree. -/
theorem composite_ratio_deriv_zero_iff (T₁ T₂ : P2 → ℝ) (h₁ : Differentiable ℝ T₁)
    (h₂ : Differentiable ℝ T₂) (x : P3) (hn : T₂ (x.1, x.2.2) ≠ 0) :
    deriv (fun t => T₁ (t, x.2.1) / T₂ (t, x.2.2)) x.1 = 0 ↔
      T₂ (x.1, x.2.2) * fderiv ℝ T₁ (x.1, x.2.1) (1, 0) =
        T₁ (x.1, x.2.1) * fderiv ℝ T₂ (x.1, x.2.2) (1, 0) := by
  have h (f : P2 → ℝ) (hf : Differentiable ℝ f) (s : ℝ) :
      HasDerivAt (fun t => f (t, s)) (fderiv ℝ f (x.1, s) (1, 0)) x.1 :=
    (hf _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  rw [((h _ h₁ x.2.1).fun_div (h _ h₂ x.2.2) hn).deriv, div_eq_zero_iff]
  simp [hn, sub_eq_zero, mul_comm]

/-- Obstruction and quotient-derivative formulations of the composite condition. -/
theorem composite_obstruction_zero_iff_ratio_deriv_zero (T₁ T₂ : P2 → ℝ)
    (h₁ : Differentiable ℝ T₁) (h₂ : Differentiable ℝ T₂) (x : P3) (hn : T₂ (x.1, x.2.2) ≠ 0) :
    Obstruction (compositeForm T₁ T₂) x = 0 ↔
      deriv (fun t => T₁ (t, x.2.1) / T₂ (t, x.2.2)) x.1 = 0 :=
  (composite_integrable_iff T₁ T₂ h₁ h₂ x).trans
      (composite_ratio_deriv_zero_iff T₁ T₂ h₁ h₂ x hn).symm

/-- The `θ`-partial of a separated factor `t(θ) f(S)` is `t'(θ) f(S)`. -/
theorem sep_partial (t f : ℝ → ℝ) (ht : Differentiable ℝ t) (hf : Differentiable ℝ f) (a b : ℝ) :
    fderiv ℝ (fun p : P2 => t p.1 * f p.2) (a, b) (1, 0) = deriv t a * f b := by
  have h1 : HasFDerivAt (fun p : P2 => t p.1) (deriv t a • dX2) (a, b) :=
    (ht a).hasDerivAt.comp_hasFDerivAt (a, b) (hasFDerivAt_fst (p := (a, b)))
  have h2 : HasFDerivAt (fun p : P2 => f p.2) (deriv f b • dY2) (a, b) :=
    (hf b).hasDerivAt.comp_hasFDerivAt (a, b) (hasFDerivAt_snd (p := (a, b)))
  have hmul : HasFDerivAt (fun p : P2 => t p.1 * f p.2)
      (t a • (deriv f b • dY2) + f b • (deriv t a • dX2)) (a, b) := h1.mul h2
  rw [hmul.fderiv]
  change t a * (deriv f b * (0 : ℝ)) + f b * (deriv t a * 1) = deriv t a * f b
  ring

/-- **Separability forces vanishing Frobenius obstruction.** If both factors
separate as `Tᵢ(θ, Sᵢ) = t(θ) fᵢ(Sᵢ)` with a common differentiable `t`, the
composite form's Frobenius obstruction vanishes everywhere (using the given
scale `T = t(θ)` itself as a nowhere-vanishing integrating factor on a domain
additionally requires `t ≠ 0` on that domain). -/
theorem composite_separated_integrable (t f₁ f₂ : ℝ → ℝ)
    (ht : Differentiable ℝ t) (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (x : P3) :
    Obstruction (compositeForm (fun p => t p.1 * f₁ p.2) (fun p => t p.1 * f₂ p.2)) x = 0 := by
  rw [composite_integrable_iff _ _ (by fun_prop) (by fun_prop),
    sep_partial t f₁ ht hf₁, sep_partial t f₂ ht hf₂]
  ring

/-- In calibrated additive entropy coordinates the heat form is
`t(θ) (dS₁ + dS₂)`. A second positive universal temperature and two differentiable
subsystem calibrations giving the same heat coefficients have reciprocal scales.
The additive entropy retains one arbitrary choice of origin. -/
theorem composite_entropy_affine_unique (t u F G : ℝ → ℝ)
    (ht : ∀ θ, 0 < t θ) (hu : ∀ θ, 0 < u θ)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hheat : ∀ θ s, u θ * deriv F s = t θ ∧ u θ * deriv G s = t θ) :
    ∃ c > 0, (∀ θ, u θ = t θ / c) ∧
      ∃ a, ∀ x y, F x + G y = c * (x + y) + a := by
  let c := t 0 / u 0
  have hc : 0 < c := div_pos (ht 0) (hu 0)
  have hs (s) : deriv F s = c ∧ deriv G s = c := by
    constructor <;> apply (eq_div_iff (hu 0).ne').2
    · simpa [mul_comm] using (hheat 0 s).1
    · simpa [mul_comm] using (hheat 0 s).2
  refine ⟨c, hc, fun θ => (eq_div_iff hc.ne').2 ?_, F 0 + G 0, ?_⟩
  · simpa [(hs 0).1] using (hheat θ 0).1
  · have affine (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hd : ∀ s, deriv f s = c) (x : ℝ) :
        f x - c * x = f 0 := by
      have h (s) : HasDerivAt (fun z => f z - c * z) 0 s := by
        simpa [hd] using (hf s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul c)
      simpa using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
        (fun s => (h s).deriv) x 0
    intro x y
    linear_combination affine F hF (fun s => (hs s).1) x + affine G hG (fun s => (hs s).2) y

/-! ## Link to the Clausius inequality

Carathéodory's integrating denominator `T` and entropy `S` reproduce the Clausius
result that reversible cycles carry zero reduced heat: exactness `dS = δQ_rev/T`
makes `∮ δQ_rev/T = ∮ dS = 0` by the fundamental theorem of calculus, consistent
with `ClausiusInequality.integral_reversible_cycle_eq_zero`. -/

open Chemlib.Thermodynamics.ClausiusInequality in
/-- A primitive of reduced heat closes precisely when its cyclic integral vanishes. -/
theorem clausius_cycle_zero_iff_entropy_closed (p : HeatPath) (S : ℝ → ℝ)
    (hS : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (p.heatRate t / (p.temperature t).val) t) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) = 0 ↔ S 1 = S 0 := by
  have hc := p.heatRate.continuous.div (continuous_subtype_val.comp p.temperature.continuous)
    (fun t => (p.temperature t).property.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hS (hc.intervalIntegrable 0 1), sub_eq_zero]

open Chemlib.Thermodynamics.ClausiusInequality in
/-- A closed entropy primitive gives the reversible Clausius equality. -/
theorem clausius_reversible_cycle_zero (p : HeatPath) (S : ℝ → ℝ)
    (hS : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (p.heatRate t / (p.temperature t).val) t)
    (hclosed : S 1 = S 0) :
    (∫ t in (0 : ℝ)..1, p.heatRate t / (p.temperature t).val) = 0 :=
  (clausius_cycle_zero_iff_entropy_closed p S hS).2 hclosed

open Chemlib.Thermodynamics.ClausiusInequality in
/-- For an operationally reversible cycle, a primitive of reduced heat returns
to its initial value. The upstream Clausius equality supplies the integral. -/
theorem clausius_entropy_closed_of_reversible {State : Type*} (M : ModelAssumptions State)
    {a : State} (p : HeatPath) (hr : LimitReversible M a a p.exchange) (S : ℝ → ℝ)
    (hS : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (p.heatRate t / (p.temperature t).val) t) :
    S 1 = S 0 :=
  (clausius_cycle_zero_iff_entropy_closed p S hS).1 (integral_reversible_cycle_eq_zero M p hr)

end

namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Heat form along an isochoric tangent of the ideal gas. -/
noncomputable def isochoricHeat
    (cv : Quantity Entropy) (dt : Quantity (base .temperature)) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (cv * dt)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem isochoricHeat_value
    (cv : Quantity Entropy) (dt : Quantity (base .temperature)) :
    (isochoricHeat cv dt).value = cv.value * dt.value := by
  unfold isochoricHeat
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_isochoricHeat (u : UnitScale)
    (cv : Quantity Entropy) (dt : Quantity (base .temperature)) :
    toUnits u (isochoricHeat cv dt) = toUnits u cv * toUnits u dt := by
  unfold isochoricHeat
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem isochoricHeat_recover
    (cv : Quantity Entropy) (dt : Quantity (base .temperature))
    (h : 0 < dt.value) :
    (isochoricHeat cv dt).value / dt.value = cv.value := by
  rw [isochoricHeat_value]
  have hn : dt.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- Restrict the ideal gas one-form to a tangent with fixed volume. -/
theorem heat_on_isochore (cv : Quantity Entropy) (dt : Quantity (base .temperature))
    (nR : ℝ) (x : P2) :
    idealGasHeat cv.value nR x (dt.value, 0) = (isochoricHeat cv dt).value := by
  simp [idealGasHeat, isochoricHeat]
end ThermoUnits

end Chemlib.Thermodynamics.CaratheodoryIntegrability

noncomputable section

namespace Chemlib.Thermodynamics.CaratheodoryIntegrability

open ThermodynamicManifold EquationOfStateClass

/-- In the normalized manifold chart the integrated heat form recovers the entropy coordinate. -/
@[chemlib_simp] theorem chart_entropy (x : Plane) :
    idealGasEntropy 1 1 (idealGas.T x, idealGas.V x) = idealGas.S x := by
  simp only [idealGasEntropy, idealGas, Real.log_exp, one_mul, sub_add_cancel]

/-- Changing from entropy-volume to temperature-volume coordinates preserves the entropy
reconstructed by integrating the heat form. -/
@[chemlib_simp] theorem entropy_after_legendre (x : Plane) :
    idealGasEntropy 1 1 (legendre ⟨(idealGas.S x, idealGas.V x), Real.exp_pos _⟩).val =
      idealGas.S x := by
  rw [legendre_idealGas, chart_entropy]

/-- Unit compressibility identifies pressure as the coefficient of dV in the heat form. -/
theorem heat_form_at_unit_factor {A : Type*} [EquationOfState A] (a : A) (Cv : ℝ) (x : P2)
    (ht : 0 < x.1) (hv : EquationOfState.minVolume a < x.2)
    (hz : compressibilityFactor a x.1 x.2 = 1) :
    Cv • dX2 + EquationOfState.pressure a x.1 x.2 • dY2 =
      x.1 • fderiv ℝ (idealGasEntropy Cv (EquationOfState.gasConstant a)) x := by
  rw [pressure_eq_ideal_of_compressibility_eq_one a ht hv hz]
  exact idealGasHeat_eq_temperature_smul_fderiv _ _ x ht
    ((EquationOfState.minVolume_nonneg a).trans_lt hv)

end Chemlib.Thermodynamics.CaratheodoryIntegrability

end
