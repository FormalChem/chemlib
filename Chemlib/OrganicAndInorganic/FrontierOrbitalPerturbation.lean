/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability
public import Chemlib.OrganicAndInorganic.HSABHardness
public import Chemlib.Meta.ChemTacticsCore
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
/-!
# Frontier-orbital perturbation in a single donor–acceptor channel

## Physical scope

Fixed geometry, real orthonormal fragment orbitals, a doubly occupied donor and
an empty acceptor. The one-electron Hamiltonian has diagonal entries E and E+g
and off-diagonal entry v. The closed-shell background is represented by a
nonnegative effective occupied-shell overlap penalty and a screened point-charge
energy (Coulomb units). Both backgrounds are held fixed during orbital mixing.
The single-contact approximation factors v into a contact integral and two
local orbital coefficients. Site rankings concern this interaction energy in
a common series; other contributions to activation barriers are outside the model.

## ModelAssumptions

- **Premise structure**: `FrontierOrbitalModel` packages donor `homo`, acceptor
  `lumo` with `homo < lumo`, coupling `coupling`, nonnegative overlap `penalty`,
  charges, positive `dielectric`, and positive `distance`.
- **Physical idealizations**: Two-level real orthonormal frontier-orbital mixing
  with fixed closed-shell overlap repulsion and screened Coulomb background.
- **Validity regime**: Non-degenerate donor–acceptor gap (`homo < lumo`) where
  second-order Klopman–Salem perturbation captures early interaction energies.
- **Failure modes**: Degenerate or crossing frontier levels, strong charge
  transfer, or solvent reorganization invalidate fixed-background perturbation.
- **Regime-independent results**: Exact quadratic completion of the square and
  two-level eigenvalue bounds hold for all nonzero gaps.

Reference: Fleming, *Frontier Orbitals and Organic Chemical Reactions*, chapter 2.
-/
@[expose] public section
noncomputable section

namespace Chemlib.OrganicAndInorganic.FrontierOrbitalPerturbation

/-- Orbital energies, interactions and geometric constraints for the perturbation model. -/
structure FrontierOrbitalModel where
  /-- Energy of the highest occupied donor orbital. -/
  homo : ℝ
  /-- Energy of the lowest unoccupied acceptor orbital. -/
  lumo : ℝ
  /-- Coupling between the donor and acceptor frontier orbitals. -/
  coupling : ℝ
  /-- Coefficient of the squared occupied-orbital overlap. -/
  penalty : ℝ
  /-- Overlap between occupied orbitals on the two partners. -/
  occupiedOverlap : ℝ
  /-- Charge assigned to the donor. -/
  donorCharge : ℝ
  /-- Charge assigned to the acceptor. -/
  acceptorCharge : ℝ
  /-- Dielectric factor screening the electrostatic interaction. -/
  dielectric : ℝ
  /-- Separation between the donor and acceptor. -/
  distance : ℝ
  /-- The acceptor orbital lies above the donor orbital. -/
  energy_order : homo < lumo
  /-- Overlap cannot lower the closed-shell energy. -/
  penalty_nonneg : 0 ≤ penalty
  /-- Screening has a positive dielectric factor. -/
  dielectric_pos : 0 < dielectric
  /-- The two charge centers are distinct. -/
  distance_pos : 0 < distance

variable (M : FrontierOrbitalModel)

/-- Acceptor LUMO energy minus donor HOMO energy. -/
def gap := M.lumo - M.homo
/-- Repulsive energy due to overlap of occupied orbitals. -/
def repulsion := M.penalty * M.occupiedOverlap ^ 2
/-- Screened Coulomb interaction energy of the two charges. -/
def electrostatic := M.donorCharge * M.acceptorCharge / (M.dielectric * M.distance)

/-- Positive sign denotes an energy gain per electron. -/
def stabilization (g v : ℝ) := v ^ 2 / g

/-- Quadratic mixing functional for the two spin partners, with amplitude t. -/
def trialEnergy (t : ℝ) :=
  repulsion M + electrostatic M + 2 * (gap M * t ^ 2 + 2 * M.coupling * t)

/-- Closed-shell overlap contributes a nonnegative penalty. -/
theorem closedShell_nonneg : 0 ≤ repulsion M :=
  mul_nonneg M.penalty_nonneg (sq_nonneg _)

/-- The screened interaction is attractive exactly for opposite charges. -/
theorem electrostatic_attractive_iff :
    electrostatic M < 0 ↔ M.donorCharge * M.acceptorCharge < 0 := by
  unfold electrostatic
  rw [div_lt_iff₀ (mul_pos M.dielectric_pos M.distance_pos), zero_mul]

private theorem gap_pos : 0 < gap M := sub_pos.mpr M.energy_order

/-- Completing the square separates the minimized energy and its mixing penalty. -/
theorem klopmanSalem_decomposition (t : ℝ) :
    trialEnergy M t = repulsion M + electrostatic M - 2 * stabilization (gap M) M.coupling
      + 2 * gap M * (t + M.coupling / gap M) ^ 2 := by
  unfold trialEnergy stabilization
  field_simp [(gap_pos M).ne']
  ring

/-- Mixing by minus the coupling divided by the gap minimizes the trial energy. -/
theorem mixing_minimum (t : ℝ) :
    trialEnergy M (-(M.coupling / gap M)) =
      repulsion M + electrostatic M - 2 * stabilization (gap M) M.coupling ∧
    trialEnergy M (-(M.coupling / gap M)) ≤ trialEnergy M t := by
  rw [klopmanSalem_decomposition M (-(M.coupling / gap M)), klopmanSalem_decomposition M t]
  simp only [neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact ⟨True.intro, le_add_of_nonneg_right (mul_nonneg (by linarith [gap_pos M]) (sq_nonneg _))⟩

/-- At fixed nonzero coupling a larger gap reduces perturbative stabilization. -/
theorem stabilization_strictAnti_gap {g₁ g₂ v : ℝ} (hg : 0 < g₁) (hlt : g₁ < g₂)
    (hv : v ≠ 0) : stabilization g₂ v < stabilization g₁ v := by
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hv) hg hlt

/-- Orbital control against the magnitude of the electrostatic interaction. -/
theorem orbital_control_iff :
    |electrostatic M| < 2 * stabilization (gap M) M.coupling ↔
      gap M * |electrostatic M| < 2 * M.coupling ^ 2 := by
  unfold stabilization
  rw [← mul_div_assoc, lt_div_iff₀ (gap_pos M), mul_comm]

/-- Splitting and downward shift for the exact two-state Hamiltonian. -/
def splitting (g v : ℝ) := Real.sqrt (g ^ 2 + 4 * v ^ 2)
/-- Half the increase in level splitting due to coupling. -/
def lowering (g v : ℝ) := (splitting g v - g) / 2

private theorem splitting_sq (g v : ℝ) :
    splitting g v ^ 2 = g ^ 2 + 4 * v ^ 2 := Real.sq_sqrt (by positivity)

/-- The secular equation has exactly the two shifted orbital energies as roots. -/
theorem secular_roots (E g v x : ℝ) :
    (E - x) * (E + g - x) - v ^ 2 = 0 ↔
      x = E - lowering g v ∨ x = E + g + lowering g v := by
  have hf : (E - x) * (E + g - x) - v ^ 2 =
      (x - (E - lowering g v)) * (x - (E + g + lowering g v)) := by
    unfold lowering
    nlinarith only [splitting_sq g v]
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The exact splitting combines the bare gap and twice the coupling in quadrature. -/
theorem exact_splitting (E g v : ℝ) :
    (E + g + lowering g v) - (E - lowering g v) = splitting g v := by
  unfold lowering
  ring

/-- At degeneracy the splitting is twice the absolute coupling. -/
theorem degenerate_splitting (v : ℝ) :
    splitting 0 v = 2 * |v| ∧
    Filter.Tendsto (fun g => splitting g v) (nhds 0) (nhds (2 * |v|)) := by
  have hs := splitting_sq 0 v
  have hn : 0 ≤ splitting 0 v := Real.sqrt_nonneg _
  have h : splitting 0 v = 2 * |v| := by nlinarith [sq_abs v, abs_nonneg v]
  refine ⟨h, ?_⟩
  rw [← h]
  exact (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).continuousAt

private theorem lowering_balance (g v : ℝ) :
    lowering g v * (g + lowering g v) = v ^ 2 := by
  unfold lowering
  nlinarith only [splitting_sq g v]

private theorem lowering_nonneg (g v : ℝ) : 0 ≤ lowering g v := by
  have hn : 0 ≤ splitting g v := Real.sqrt_nonneg _
  unfold lowering
  nlinarith [splitting_sq g v, sq_nonneg v]

/-- The excess of second-order stabilization is the squared exact lowering over the gap. -/
theorem perturbation_error {g : ℝ} (hg : 0 < g) (v : ℝ) :
    stabilization g v - lowering g v = lowering g v ^ 2 / g := by
  unfold stabilization
  field_simp [hg.ne']
  nlinarith only [lowering_balance g v]

/-- The fourth-order bound on the second-order approximation error is per electron.
For a doubly occupied donor, the total error is twice the single-electron error. -/
theorem fourth_order_bound {g : ℝ} (hg : 0 < g) (v : ℝ) :
    0 ≤ stabilization g v - lowering g v ∧
      stabilization g v - lowering g v ≤ v ^ 4 / g ^ 3 := by
  have he := perturbation_error hg v
  have h0 : 0 ≤ lowering g v ^ 2 / g := by positivity
  have hle : lowering g v ≤ stabilization g v := by linarith
  have hs := pow_le_pow_left₀ (lowering_nonneg g v) hle 2
  rw [he]
  refine ⟨h0, ?_⟩
  calc
    _ ≤ (stabilization g v) ^ 2 / g := div_le_div_of_nonneg_right hs hg.le
    _ = _ := by unfold stabilization; ring

/-- For nonzero coupling the relative overestimate reaches 100% precisely when
the squared coupling reaches twice the squared unperturbed gap. -/
theorem breakdown_boundary {g v : ℝ} (hg : 0 < g) (hv : v ≠ 0) :
    2 * lowering g v ≤ stabilization g v ↔ 2 * g ^ 2 ≤ v ^ 2 := by
  have hb := lowering_balance g v
  have hp : 0 < lowering g v := by
    refine lt_of_le_of_ne (lowering_nonneg g v) ?_
    intro h
    rw [← h, zero_mul] at hb
    exact (sq_pos_of_ne_zero hv).ne hb
  unfold stabilization
  rw [le_div_iff₀ hg]
  constructor
  · intro h
    have hprod : 0 ≤ lowering g v * (lowering g v - g) := by nlinarith only [h, hb]
    have hdiff := nonneg_of_mul_nonneg_right hprod hp
    nlinarith [mul_nonneg hdiff (show 0 ≤ lowering g v + 2*g by linarith)]
  · intro h
    by_contra! hbad
    have hdiff : 0 < g - lowering g v := by
      by_contra! hn
      nlinarith [mul_nonneg hp.le (show 0 ≤ lowering g v - g by linarith)]
    nlinarith [mul_pos hdiff (show 0 < lowering g v + 2*g by linarith)]

/-- Common contact integral, local coefficients and a site-specific energy gap. -/
def siteScore (a b g : ℝ) := a ^ 2 * b ^ 2 / g

/-- A common contact integral factors out of the site stabilization. -/
theorem site_factorization (k a b g : ℝ) :
    stabilization g (k * a * b) = k ^ 2 * siteScore a b g := by
  unfold stabilization siteScore
  ring

/-- A nonzero common contact integral preserves the maximizing sites. -/
theorem site_maximum_iff {ι : Type*} (a b g : ι → ℝ) (k : ℝ) (hk : k ≠ 0) (i : ι)
    (_hg : ∀ j, 0 < g j) :
    (∀ j, stabilization (g j) (k * a j * b j) ≤ stabilization (g i) (k * a i * b i)) ↔
      ∀ j, siteScore (a j) (b j) (g j) ≤ siteScore (a i) (b i) (g i) := by
  simp only [site_factorization, mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hk)]

/-- An attractive pair can have repulsion and weak but nonzero orbital mixing. -/
theorem model_exists : ∃ M : FrontierOrbitalModel, 0 < repulsion M ∧ electrostatic M < 0 ∧
    0 < stabilization (gap M) M.coupling ∧ |M.coupling| < gap M := by
  refine ⟨⟨0, 4, 1, 1, 1/2, 1, -1, 2, 2, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, ?_⟩
  norm_num [repulsion, electrostatic, stabilization, gap]

/-- The donor–acceptor example gives an inhabited frontier-orbital model. -/
theorem frontierOrbitalModel_nonempty : Nonempty FrontierOrbitalModel :=
  ⟨model_exists.choose⟩

/-- The model bounds the mixing energy and characterizes electrostatic attraction. -/
theorem modelAssumptions_bridge :
    0 < gap M ∧ 0 ≤ repulsion M ∧
    trialEnergy M (-(M.coupling / gap M)) =
      repulsion M + electrostatic M - 2 * stabilization (gap M) M.coupling ∧
    0 ≤ stabilization (gap M) M.coupling - lowering (gap M) M.coupling ∧
    (electrostatic M < 0 ↔ M.donorCharge * M.acceptorCharge < 0) :=
  ⟨gap_pos M, closedShell_nonneg M, (mixing_minimum M 0).1,
    (fourth_order_bound (gap_pos M) M.coupling).1, electrostatic_attractive_iff M⟩

open Chemlib.Foundations.Premises

/-- At fixed coupling a larger gap reduces stabilization measured in units of RT. -/
@[chemlib_simp] theorem thermal_stabilization_lt_of_gap_lt (state : ThermalState)
    {g₁ g₂ v : ℝ} (hg : 0 < g₁) (hlt : g₁ < g₂) (hv : v ≠ 0) :
    stabilization g₂ v / (state.R * state.T) < stabilization g₁ v / (state.R * state.T) :=
  div_lt_div_of_pos_right (stabilization_strictAnti_gap hg hlt hv)
    (mul_pos state.R_pos state.T_pos)

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Second-order stabilization for a donor–acceptor energy gap. -/
noncomputable def orbitalLowering
    (g coupling : Quantity Energy) :
    Quantity Energy :=
  Quantity.cast (by dim_eq) (coupling * coupling / g)

/-- SI coordinate of the predicted quantity. -/
@[chemlib_simp] theorem orbitalLowering_value
    (g coupling : Quantity Energy) :
    (orbitalLowering g coupling).value =
      stabilization g.value coupling.value := by
  unfold orbitalLowering stabilization
  chemlib_units

/-- The same relation holds in any coherent system of units. -/
@[chemlib_simp] theorem orbitalLowering_toUnits (u : UnitScale)
    (g coupling : Quantity Energy) :
    toUnits u (orbitalLowering g coupling) =
      toUnits u coupling * toUnits u coupling / toUnits u g := by
  simp only [orbitalLowering, toUnits_cast, toUnits_mul, toUnits_div]

open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

/-- Model in which orbital stabilization is subtracted from an uncoupled barrier. -/
structure OrbitalChannel where
  /-- Attempt frequency. -/
  attempt : ℝ
  /-- Uncoupled barrier. -/
  initial : ℝ
  /-- Positive orbital gap. -/
  g : ℝ
  /-- Donor–acceptor coupling. -/
  v : ℝ
  /-- The attempt frequency is positive. -/
  positive : 0 < attempt
  /-- The orbital gap is positive. -/
  hg : 0 < g

/-- Second-order stabilization enhances the uncoupled activated rate. -/
noncomputable instance : ActivatedRateLaw OrbitalChannel where
  prefactor := OrbitalChannel.attempt
  prefactor_pos := OrbitalChannel.positive
  barrier m := m.initial - stabilization m.g m.v
  rate m rt := m.attempt * Real.exp (-(m.initial - stabilization m.g m.v) / rt)
  rate_eq _ _ _ := rfl

/-- A single hyperconjugative donor shifts the barrier by the signed perturbation. -/
@[chemlib_simp] theorem OrbitalChannel.shift (m : OrbitalChannel) :
    barrier m - m.initial = CarbocationHyperconjugationStability.secondOrderShift m.g m.v := by
  change m.initial - stabilization m.g m.v - m.initial = _
  rw [CarbocationHyperconjugationStability.secondOrderShift_formula, stabilization]
  ring

/-- With a gap of four times the hardness sum, the quadratic transfer energy
equals the negative of the orbital gain at coupling equal to the electronegativity gap. -/
theorem hardness_correspondence (a b : HSABHardness.Species) (h : 0 < a.eta + b.eta) :
    HSABHardness.stabilization a b =
      -stabilization (4 * (a.eta + b.eta)) (HSABHardness.chi a - HSABHardness.chi b) := by
  rw [(HSABHardness.stabilization_energy a b h).1, stabilization, neg_div]

/-- Turning off the coupling removes the second-order correction. -/
@[chemlib_simp] theorem stabilization_zero (g : ℝ) : stabilization g 0 = 0 := by
  simp [stabilization]

/-- If the stabilization exactly offsets the initial barrier the attempt rate is recovered. -/
@[chemlib_simp] theorem OrbitalChannel.compensated (m : OrbitalChannel) {rt : ℝ} (ht : 0 < rt)
    (h : m.initial = stabilization m.g m.v) : rate m rt = m.attempt :=
  rate_eq_prefactor_of_barrier_zero m (sub_eq_zero.mpr h) ht

end Chemlib.OrganicAndInorganic.FrontierOrbitalPerturbation
