/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.IsingCenteredBox

/-!
# Two DLR states on the square lattice

Cylinder expectations are coordinates in a compact product. All equilibrium
identities are closed conditions on finitely many coordinates. No extraction
of a convergent subsequence is needed.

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

noncomputable section

namespace Chemlib.StatisticalMechanics.IsingGibbsCoexistence

open IsingCenteredBox IsingPhaseTransition Peierls Filter Real
open Finset hiding expect
open scoped Topology
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Product coordinates indexed by all real cylinder functions. -/
abbrev State := CylinderObs → ℝ

/-- Every cylinder attains its maximum absolute value. -/
theorem maximum (f : CylinderObs) : ∃ σ, ∀ τ, |f.val τ| ≤ |f.val σ| := by
  obtain ⟨S, h⟩ := f.property
  let fill (a : Mask S) : Plane := fun x => if hx : x ∈ S then a ⟨x, hx⟩ else false
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun a => |f.val (fill a)|) univ_nonempty
  refine ⟨fill a, fun τ => ?_⟩
  rw [h τ (fill fun x => τ x.val) (by intro x hx; simp [fill, hx])]
  exact ha (fun x => τ x.val) (mem_univ _)

/-- Supremum norm, attained because only finitely many spins are read. -/
def bound (f : CylinderObs) := |f.val (maximum f).choose|

/-- Pointwise bound for cylinder observables. -/
theorem abs_le_bound (f : CylinderObs) (σ : Plane) : |f.val σ| ≤ bound f :=
  (maximum f).choose_spec σ

private theorem positiveZ (β J : ℝ) (L : ℕ) : 0 < ∑ s : SpinConfig L, weight β J s :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- Every finite Gibbs expectation is bounded in the same coordinate interval. -/
theorem expect_mem (β J : ℝ) (b : Bool) (L : ℕ) (f : CylinderObs) :
    expect β J b L f ∈ Set.Icc (-bound f) (bound f) := by
  apply abs_le.mp
  rw [expect, abs_div, abs_of_pos (positiveZ ..), div_le_iff₀ (positiveZ ..), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  have hp : 0 < weight β J s := exp_pos _
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (abs_le_bound ..) hp.le

/-- Compact space containing all the finite-volume states. -/
theorem compact_product :
    IsCompact {μ : State | ∀ f, μ f ∈ Set.Icc (-bound f) (bound f)} :=
  isCompact_pi_infinite fun _ => isCompact_Icc

/-- Existence of a cluster point of the volume filter for each boundary. -/
theorem cluster_exists (β J : ℝ) (b : Bool) :
    ∃ μ : State, (∀ f, |μ f| ≤ bound f) ∧ MapClusterPt μ atTop (expect β J b) := by
  obtain ⟨μ, hμ, h⟩ := compact_product.exists_clusterPt
    (f := map (expect β J b) atTop) (le_principal_iff.mpr
      (mem_map.mpr (Eventually.of_forall fun L f => expect_mem β J b L f)))
  exact ⟨μ, fun f => abs_le.mpr (hμ f), h⟩

/-- An infinite-volume Gibbs state on the algebra of cylinder functions. -/
structure IsGibbs (β J : ℝ) (μ : State) : Prop where
  /-- Unit mass. -/
  normalized : μ unitObs = 1
  /-- Positivity on pointwise nonnegative observables. -/
  positive : ∀ f : CylinderObs, (∀ σ, 0 ≤ f.val σ) → 0 ≤ μ f
  /-- Additivity. -/
  add : ∀ f g, μ (f + g) = μ f + μ g
  /-- Homogeneity over the reals. -/
  smul : ∀ (a : ℝ) f, μ (a • f) = a * μ f
  /-- Consistency with every finite-region Gibbs kernel. -/
  dlr : ∀ Λ f, μ f = μ (dlrKernel β J Λ f)

/-- Linear map associated with a Gibbs state. -/
def IsGibbs.linear {β J : ℝ} {μ : State} (h : IsGibbs β J μ) : CylinderObs →ₗ[ℝ] ℝ where
  toFun := μ
  map_add' := h.add
  map_smul' := h.smul

/-- Any finite region eventually fits strictly inside the centered volumes. -/
theorem eventually_interior (Λ : Finset Point) : ∀ᶠ L in atTop, Interior Λ L := by
  unfold Interior
  apply (eventually_all_finset Λ).mpr
  intro x _
  filter_upwards [eventually_gt_atTop (max x.1.natAbs x.2.natAbs)] with L h
  rw [abs_lt, abs_lt]
  omega

variable {β J : ℝ} {b : Bool} {μ : State}

private theorem closed_limit (h : MapClusterPt μ atTop (expect β J b))
    (P : State → Prop) (hc : IsClosed {ν | P ν}) (he : ∀ᶠ L in atTop, P (expect β J b L)) :
    P μ := by
  by_contra hn
  exact h.frequently (p := fun ν => ¬P ν) (hc.isOpen_compl.mem_nhds hn)
    (he.mono fun _ hp => not_not.mpr hp)

/-- Every cluster point is a normalized positive linear DLR state. -/
theorem gibbs_of_cluster (h : MapClusterPt μ atTop (expect β J b)) : IsGibbs β J μ := by
  constructor
  · refine closed_limit h (fun ν => ν unitObs = 1)
      (isClosed_eq (continuous_apply _) continuous_const) (Eventually.of_forall fun L => ?_)
    simp [expect, unitObs, div_self (positiveZ β J (side L)).ne']
  · intro f hf
    refine closed_limit h (fun ν => 0 ≤ ν f)
      (isClosed_le continuous_const (continuous_apply _)) (Eventually.of_forall fun L => ?_)
    exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (hf _) (exp_pos _).le)
      (positiveZ ..).le
  · intro f g
    refine closed_limit h (fun ν => ν (f + g) = ν f + ν g)
      (isClosed_eq (continuous_apply _) (by fun_prop))
      (Eventually.of_forall fun L => ?_)
    simp [expect, add_mul, sum_add_distrib, add_div]
  · intro a f
    refine closed_limit h (fun ν => ν (a • f) = a * ν f)
      (isClosed_eq (continuous_apply _) (by fun_prop))
      (Eventually.of_forall fun L => ?_)
    simp [expect, mul_assoc, ← mul_sum, mul_div_assoc]
  intro Λ f
  exact closed_limit h (fun ν => ν f = ν (dlrKernel β J Λ f))
    (isClosed_eq (continuous_apply _) (continuous_apply _))
    ((eventually_interior Λ).mono fun _ hi => finite_dlr β J b hi f)

/-- Any pair of opposite-boundary cluster points retains the full Peierls gap. -/
theorem cluster_gap {ν : State} (hc : Cold (β * J))
    (hp : MapClusterPt μ atTop (expectPlus β J))
    (hm : MapClusterPt ν atTop (expectMinus β J)) :
    0 < gap β J ∧ gap β J ≤ μ (spinAt 0) ∧ ν (spinAt 0) ≤ -gap β J :=
  ⟨(separation β J hc 0).1,
    closed_limit (b := false) hp (fun ρ => gap β J ≤ ρ (spinAt 0))
      (isClosed_le continuous_const (continuous_apply _))
      (Eventually.of_forall fun L => (separation β J hc L).2.1),
    closed_limit (b := true) hm (fun ρ => ρ (spinAt 0) ≤ -gap β J)
      (isClosed_le (continuous_apply _) continuous_const)
      (Eventually.of_forall fun L => (separation β J hc L).2.2)⟩

/-- Phase coexistence at sufficiently low temperature, with both limiting filters. -/
theorem coexistence (hc : Cold (β * J)) :
    ∃ μ ν : State, MapClusterPt μ atTop (expectPlus β J) ∧
      MapClusterPt ν atTop (expectMinus β J) ∧ IsGibbs β J μ ∧ IsGibbs β J ν ∧
      0 < μ (spinAt 0) ∧ ν (spinAt 0) < 0 ∧ μ ≠ ν := by
  obtain ⟨μ, _, hp⟩ := cluster_exists β J false
  obtain ⟨ν, _, hm⟩ := cluster_exists β J true
  obtain ⟨hg, h₁, h₂⟩ := cluster_gap hc hp hm
  have p := hg.trans_le h₁
  have m := h₂.trans_lt (neg_neg_of_pos hg)
  exact ⟨μ, ν, hp, hm, gibbs_of_cluster hp, gibbs_of_cluster hm, p, m,
    fun e => (m.trans p).ne (congrFun e.symm _)⟩

/-- Dimensionless order parameter measured at the origin. -/
def orderParameter (μ : State) : Quantity Dimensionless := ⟨μ (spinAt 0)⟩

/-- Exchange relative to thermal energy selects two phases in every coherent unit system. -/
theorem coexistence_units (J : Quantity Energy) (k : BoltzmannConstant)
    (t : PositiveTemperature) (u : UnitScale)
    (hc : Cold (toUnits u J /
      (toUnits u (boltzmannQuantity k) * toUnits u (temperatureQuantity t)))) :
    ∃ μ ν : State, IsGibbs (k.kB * t.T)⁻¹ J.value μ ∧
      IsGibbs (k.kB * t.T)⁻¹ J.value ν ∧
      0 < (orderParameter μ).value ∧ (orderParameter ν).value < 0 ∧ μ ≠ ν := by
  rw [molecular_ratio_unit_invariant, ← inv_mul_eq_div (k.kB * t.T)] at hc
  obtain ⟨μ, ν, _, _, hp, hm, p, m, e⟩ := coexistence hc
  exact ⟨μ, ν, hp, hm, p, m, e⟩

set_option linter.hashCommand false in
#lint only docBlame


noncomputable section


open Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems Premises
open IsingCenteredBox

/-- Free energy of a canonical system with the same pinned local partition sum. -/
theorem patch_free_energy {A : Type*} [CanonicalEnsemble A] (a : A)
    {Λ : Finset Point} (p : Patch Λ) (hb : 0 < p.β)
    (hβ : CanonicalEnsemble.invTemp a = p.β)
    (hz : CanonicalEnsemble.partitionZ a = normalizer p.β p.J Λ p.σ) :
    CanonicalEnsemble.freeEnergy a = CanonicalEnsemble.freeEnergy p := by
  have h := log_partitionZ_eq a (hβ.trans_ne hb.ne')
  rw [hz, hβ, p.normalizer_eq hb] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr hb.ne') h.symm

/-- Energy coupling a local field to the magnetization at the origin. -/
def fieldEnergy (h : Quantity Energy) (μ : State) : Quantity Energy :=
  Quantity.cast (by dim_eq) ((-h) * orderParameter μ)

/-- The field contribution is linear in the order parameter. -/
@[chemlib_simp] theorem fieldEnergy_value (h : Quantity Energy) (μ : State) :
    (fieldEnergy h μ).value = -h.value * μ (spinAt 0) := by
  unfold fieldEnergy orderParameter
  chemlib_units

/-- The energy splitting persists for the two limiting Gibbs states. -/
theorem field_splitting {β J : ℝ} (hc : IsingPhaseTransition.Peierls.Cold (β * J))
    (h : Quantity Energy) (hh : 0 < h.value) :
    ∃ μ ν, IsGibbs β J μ ∧ IsGibbs β J ν ∧ (fieldEnergy h μ).value < (fieldEnergy h ν).value := by
  obtain ⟨μ, ν, _, _, hp, hm, p, m, _⟩ := coexistence hc
  refine ⟨μ, ν, hp, hm, ?_⟩
  rw [fieldEnergy_value, fieldEnergy_value]
  exact mul_lt_mul_of_neg_left (m.trans p) (neg_lt_zero.mpr hh)

end

end Chemlib.StatisticalMechanics.IsingGibbsCoexistence

end
