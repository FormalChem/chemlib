/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Structure.ConfigurationManifold
public import Chemlib.OrganicAndInorganic.FrontierOrbitalPerturbation
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets

/-!
# Anti-periplanar E2 elimination

## Physical scope

Use a common viewing direction along the reacting carbon-carbon bond. In a
three-component orbital basis, the first component is invariant under bond
rotation and the other two form a transverse pair. The acceptor's transverse
lobe has reversed phase. Radial overlap and fixed normalization factors are
absorbed into the two coefficients. This is an angular overlap model.

The chair coordinates describe one adjacent carbon pair up to rotation and
reflection. An axial departure leaves a ring bond and an exocyclic bond at
each end. E/Z refers to the higher-priority surviving ligand at each end,
when both priorities are defined. At a fixed reaction site, the retained ligands
move continuously without crossing the plane of the two breaking bonds during
flattening. Anti alignment uniquely maximizes squared overlap modulo a full
turn when both coefficients are positive. With a zero invariant coefficient,
syn and anti tie.
-/

@[expose] public section

namespace Chemlib.OrganicAndInorganic.E2AntiPeriplanarElimination

noncomputable section

open Real

/-- Coefficients in the invariant channel and the two transverse channels. -/
structure Orbital where
  /-- Component unchanged by rotation about the bond axis. -/
  invariant : ℝ
  /-- Transverse component along the x-axis. -/
  transverseX : ℝ
  /-- Transverse component along the y-axis. -/
  transverseY : ℝ

/-- Donor orbital with a unit transverse component at the given angle. -/
def donor (angle : ℝ) : Orbital := ⟨1, cos angle, sin angle⟩

/-- Acceptor orbital with invariant component s and reversed transverse amplitude p. -/
def acceptor (s p angle : ℝ) : Orbital :=
  ⟨s, -p * cos angle, -p * sin angle⟩

/-- Dot product of the donor and acceptor orbital components. -/
def orbitalOverlap (d a : Orbital) : ℝ :=
  d.invariant * a.invariant + d.transverseX * a.transverseX + d.transverseY * a.transverseY

theorem orbitalOverlap_rotation (s p front back : ℝ) :
    orbitalOverlap (donor front) (acceptor s p back) = s - p * cos (back - front) := by
  unfold orbitalOverlap donor acceptor
  rw [cos_sub]
  ring

theorem orbitalOverlap_anti (s p front : ℝ) :
    orbitalOverlap (donor front) (acceptor s p (front + π)) = s + p := by
  simp [orbitalOverlap_rotation]

/-- Squared coupling at relative angle theta, in the front bond's frame. -/
def overlapStrength (s p theta : ℝ) : ℝ :=
  (orbitalOverlap (donor 0) (acceptor s p theta)) ^ 2

theorem overlapStrength_deficit (s p theta : ℝ) :
    overlapStrength s p π - overlapStrength s p theta =
      p * (1 + cos theta) * (2 * s + p * (1 - cos theta)) := by
  simp [overlapStrength, orbitalOverlap_rotation]
  ring

theorem overlapStrength_globalMaximum {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (theta : ℝ) :
    overlapStrength s p theta ≤ overlapStrength s p π := by
  apply sub_nonneg.mp
  rw [overlapStrength_deficit]
  exact mul_nonneg (mul_nonneg hp (by linarith [neg_one_le_cos theta]))
    (add_nonneg (by linarith) (mul_nonneg hp (sub_nonneg.mpr (cos_le_one theta))))

/-- Anti alignment modulo one full turn. -/
def IsAnti (theta : ℝ) : Prop := ∃ k : ℤ, π + k * (2 * π) = theta

theorem overlapStrength_maximal_iff {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (theta : ℝ) :
    overlapStrength s p theta = overlapStrength s p π ↔ IsAnti theta := by
  have hpos : 0 < 2 * s + p * (1 - cos theta) :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hp.le (sub_nonneg.mpr (cos_le_one theta)))
  change _ ↔ ∃ k : ℤ, π + k * (2 * π) = theta
  rw [← Real.cos_eq_neg_one_iff]
  have h := overlapStrength_deficit s p theta
  constructor
  · intro heq
    have hz : p * (1 + cos theta) * (2 * s + p * (1 - cos theta)) = 0 := by linarith
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne')).resolve_left hp.ne'
    linarith
  · intro hc
    rw [hc] at h
    linarith

/-- With only transverse overlap, syn and anti have the same squared coupling. -/
theorem syn_anti_tie_without_invariant_channel (p : ℝ) :
    overlapStrength 0 p 0 = overlapStrength 0 p π := by
  simp [overlapStrength, orbitalOverlap_rotation]

/-- For a fixed positive orbital gap the second-order energy shift is lowest at anti. -/
theorem anti_energy_shift_strict {s p gap theta : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hg : 0 < gap) (h : ¬ IsAnti theta) :
    -(overlapStrength s p π) / gap < -(overlapStrength s p theta) / gap := by
  apply div_lt_div_of_pos_right _ hg
  exact neg_lt_neg ((overlapStrength_globalMaximum hs.le hp.le theta).lt_of_ne
    (fun heq => h ((overlapStrength_maximal_iff hs hp theta).mp heq)))

/-- Non-ring sites at either end of a chair bond. -/
inductive Site where
  | axial
  | equatorial

/-- Newman azimuths of the front and back non-ring bonds in an ideal chair. -/
def frontAngle : Site → ℝ
  | .axial => 0
  | .equatorial => π - π / 3

/-- Angular position of a site on the back carbon of the chair. -/
def backAngle : Site → ℝ
  | .axial => π
  | .equatorial => π / 3

/-- Signed angle from the front site to the back site. -/
def chairDihedral (front back : Site) : ℝ := backAngle back - frontAngle front

theorem chair_axial_dihedral : chairDihedral .axial .axial = π := by
  simp [chairDihedral, backAngle, frontAngle]

theorem chair_nonaxial_gauche (front back : Site)
    (h : ¬ (front = .axial ∧ back = .axial)) : cos (chairDihedral front back) = 1 / 2 := by
  cases front <;> cases back
  · exact False.elim (h ⟨rfl, rfl⟩)
  · simp [chairDihedral, frontAngle, backAngle, cos_pi_div_three]
  · simp [chairDihedral, frontAngle, backAngle]
  · have ha : π / 3 - (π - π / 3) = -(π / 3) := by ring
    simp [chairDihedral, frontAngle, backAngle, ha, cos_pi_div_three]

theorem chair_anti_iff_transDiaxial (front back : Site) :
    IsAnti (chairDihedral front back) ↔ front = .axial ∧ back = .axial := by
  constructor
  · intro h
    by_contra hn
    have hcos := Real.cos_eq_neg_one_iff.mpr h
    linarith [chair_nonaxial_gauche front back hn]
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp [chair_axial_dihedral]⟩

theorem chair_overlap_maximal_iff_transDiaxial {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (front back : Site) :
    overlapStrength s p (chairDihedral front back) = overlapStrength s p π ↔
      front = .axial ∧ back = .axial :=
  (overlapStrength_maximal_iff hs hp _).trans (chair_anti_iff_transDiaxial front back)

/-- Relative positions of the two higher-priority ligands in the alkene plane. -/
inductive Geometry where
  | Z
  | E

/-- The signs of the two side coordinates give the specified E or Z geometry. -/
def sidesRealize (u v : ℝ) : Geometry → Prop
  | .Z => 0 < u * v
  | .E => u * v < 0

/-- Continuous lateral motions at a fixed site, with neither retained bond
crossing the departure plane. Normal components vanish upon flattening and
do not enter the side assignment. -/
def AntiProduct (frontSide backSide : ℝ) (g : Geometry) : Prop :=
  ∃ f b : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn b (Set.Icc 0 1) ∧
    f 0 = frontSide ∧ b 0 = backSide ∧ (∀ t ∈ Set.Icc 0 1, f t * b t ≠ 0) ∧
    sidesRealize (f 1) (b 1) g

private theorem positive_at_start {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (hn : ∀ t ∈ Set.Icc 0 1, f t ≠ 0) (h : 0 < f 1) : 0 < f 0 := by
  by_contra! hzero
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hc (show 0 ∈ Set.Icc (f 0) (f 1)
    from ⟨hzero, h.le⟩)
  exact hn t ht heq

theorem rigid_product_iff (u v : ℝ) (g : Geometry) :
    AntiProduct u v g ↔ sidesRealize u v g := by
  constructor
  · rintro ⟨f, b, hf, hb, rfl, rfl, hn, h⟩
    cases g with
    | Z => exact positive_at_start (hf.mul hb) hn h
    | E =>
      change f 1 * b 1 < 0 at h
      exact neg_pos.mp (positive_at_start (hf.mul hb).neg
        (fun t ht => neg_ne_zero.mpr (hn t ht)) (neg_pos.mpr h))
  · intro h
    refine ⟨fun _ => u, fun _ => v, continuousOn_const, continuousOn_const, rfl, rfl, ?_, h⟩
    intro _ _
    cases g with
    | Z => exact (show 0 < u * v from h).ne'
    | E => exact (show u * v < 0 from h).ne

/-- Exactly one E/Z outcome at a fixed, nondegenerate reacting bond pair. -/
theorem rigid_product_existsUnique (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃! g, AntiProduct u v g := by
  rcases lt_or_gt_of_ne (mul_ne_zero hu hv) with h | h
  · refine ⟨.E, (rigid_product_iff ..).mpr h, ?_⟩
    intro g hg
    cases g with
    | E => rfl
    | Z => exact False.elim (lt_asymm h ((rigid_product_iff ..).mp hg))
  · refine ⟨.Z, (rigid_product_iff ..).mpr h, ?_⟩
    intro g hg
    cases g with
    | Z => rfl
    | E => exact False.elim (lt_asymm h ((rigid_product_iff ..).mp hg))

/-- Which of the surviving bonds carries higher priority after axial departure. -/
inductive PriorityLigand where
  | ring
  | exocyclic

/-- The ring and equatorial bonds occupy opposite sides of the departure plane. -/
def frontRetainedAngle : PriorityLigand → ℝ
  | .ring => -(π - π / 3)
  | .exocyclic => frontAngle .equatorial

/-- Angle of the retained priority ligand on the back carbon. -/
def backRetainedAngle : PriorityLigand → ℝ
  | .ring => -(π / 3)
  | .exocyclic => backAngle .equatorial

/-- The retained ligands yield geometry g after anti elimination from the chair. -/
def chairProduct (front back : PriorityLigand) (g : Geometry) : Prop :=
  AntiProduct (sin (frontRetainedAngle front)) (sin (backRetainedAngle back)) g

/-- Ring paths stay on the same side. Each change of priority reverses the E/Z label. -/
theorem chair_product_geometry (front back : PriorityLigand) (g : Geometry) :
    chairProduct front back g ↔
      (g = .Z ∧ front = back) ∨ (g = .E ∧ front ≠ back) := by
  unfold chairProduct
  rw [rigid_product_iff]
  cases front <;> cases back <;> cases g <;>
    simp [frontRetainedAngle, backRetainedAngle, frontAngle, backAngle, sidesRealize,
      sin_pi_sub, div_nonneg (sqrt_nonneg 3) (zero_le_two : (0 : ℝ) ≤ 2)]

theorem rigid_product_degenerate_iff (u v : ℝ) :
    (¬ ∃ g, AntiProduct u v g) ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra! hn
    exact h (rigid_product_existsUnique u v hn.1 hn.2).exists
  · rintro (rfl | rfl) ⟨g, hg⟩ <;> cases g <;>
      simp [rigid_product_iff, sidesRealize] at hg

open Chemlib.Foundations.Premises

/-- In molar thermal units the anti geometry retains its strict energy advantage. -/
@[chemlib_simp] theorem anti_shift_lt_thermal (state : ThermalState) {s p gap θ : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hg : 0 < gap) (h : ¬ IsAnti θ) :
    -(overlapStrength s p π) / gap / (state.R * state.T) <
      -(overlapStrength s p θ) / gap / (state.R * state.T) :=
  div_lt_div_of_pos_right (anti_energy_shift_strict hs hp hg h) (mul_pos state.R_pos state.T_pos)

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Barrier lowering proportional to squared orbital overlap. -/
noncomputable def overlapLowering (s p θ : ℝ)
    (scale : Quantity MolarEnergy) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((⟨overlapStrength s p θ⟩ : Quantity Dimensionless) * scale)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem overlapLowering_value (s p θ : ℝ)
    (scale : Quantity MolarEnergy) :
    (overlapLowering s p θ scale).value = (overlapStrength s p θ) * scale.value := by
  simp only [overlapLowering, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem overlapLowering_toUnits (u : UnitScale) (s p θ : ℝ)
    (scale : Quantity MolarEnergy) :
    toUnits u (overlapLowering s p θ scale) =
      (overlapStrength s p θ) * toUnits u scale := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [overlapLowering_value]
  chemlib_units

open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

/-- Exact splitting bounds the error of the squared-overlap approximation. -/
theorem overlap_error (s p θ : ℝ) {g : ℝ} (hg : 0 < g) :
    let v := orbitalOverlap (donor 0) (acceptor s p θ)
    overlapStrength s p θ / g - FrontierOrbitalPerturbation.lowering g v =
      FrontierOrbitalPerturbation.lowering g v ^ 2 / g :=
  FrontierOrbitalPerturbation.perturbation_error hg _

/-- For two activated elimination paths, a strictly more favorable overlap shift
in the anti geometry increases the competing path's relative rate on heating. -/
theorem anti_selectivity {A B : Type*} [ActivatedRateLaw A] [ActivatedRateLaw B]
    (anti : A) (other : B) {s p g θ baseEnergy : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hg : 0 < g) (h : ¬ IsAnti θ)
    (ha : barrier anti = baseEnergy + -(overlapStrength s p Real.pi) / g)
    (hb : barrier other = baseEnergy + -(overlapStrength s p θ) / g) :
    StrictMonoOn (selectivityRatio other anti) (Set.Ioi 0) := by
  apply selectivityRatio_strictMonoOn_of_barrier_lt
  rw [ha, hb]
  exact add_lt_add_right (anti_energy_shift_strict hs hp hg h) _

/-- The anti conformation adds the two amplitudes coherently. -/
@[chemlib_simp] theorem anti_strength (s p : ℝ) : overlapStrength s p Real.pi = (s + p) ^ 2 := by
  simp [overlapStrength, orbitalOverlap_rotation]

end Chemlib.OrganicAndInorganic.E2AntiPeriplanarElimination

namespace Chemlib.OrganicAndInorganic.E2AntiPeriplanarElimination

open Chemlib.Structure.ConfigurationManifold

/-- The anti geometry is a stationary conformation of the threefold torsional potential. -/
theorem anti_stationary (barrier : ℝ) :
    (torsion barrier 3).Critical Real.pi := by
  apply torsion_critical
  exact Real.sin_nat_mul_pi 3

end Chemlib.OrganicAndInorganic.E2AntiPeriplanarElimination
