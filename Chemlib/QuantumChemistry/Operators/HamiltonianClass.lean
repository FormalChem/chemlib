/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.QuantumChemistry.Operators.Symmetric
public import Chemlib.QuantumChemistry.Operators.Unbounded
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets

/-!
# Lower-bounded quantum Hamiltonians

## Physical scope

Symmetry on a dense domain suffices for the variational bound. The bound need not
be attained. Frequencies are signed, with positive values for upward transitions.
Only nonzero eigenstates give spectral lines via their Rayleigh quotients.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- A family of symmetric Hamiltonians with a specified lower energy bound. -/
class QuantumHamiltonianSystem (Q : Type*) (H : outParam Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Hamiltonian including its domain of admissible states. -/
  op : Q → DenselyDefinedSymmetricOp H
  /-- Certified lower bound, possibly strictly below the variational infimum. -/
  energyLowerBound : Q → ℝ
  /-- Quadratic form bound on the whole domain. -/
  lowerBound : ∀ q (x : (op q).domain),
    energyLowerBound q * ‖x.val‖ ^ 2 ≤ (⟪(op q).op x, x.val⟫_ℂ).re

namespace QuantumHamiltonianSystem

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- Symmetry makes the energy expectation real. -/
theorem expectation_real : (⟪(op q).op x, x.val⟫_ℂ).im = 0 := by
  rw [(op q).symmetric x x]
  exact (op q).expectation_real x

/-- Rayleigh quotient on admissible trial states. -/
def rayleigh := (⟪x.val, (op q).op x⟫_ℂ).re / ‖x.val‖ ^ 2

/-- Every nonzero trial state has energy at least the supplied lower bound. -/
theorem rayleigh_lower_bound (hx : x.val ≠ 0) : energyLowerBound q ≤ rayleigh q x := by
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
  rw [← (op q).symmetric x x]
  exact lowerBound q x

/-- Normalization removes the denominator. -/
theorem rayleigh_of_unit (hx : ‖x.val‖ = 1) :
    rayleigh q x = (⟪x.val, (op q).op x⟫_ℂ).re := by
  simp [rayleigh, hx]

/-- Eigenvalues of nonzero domain states are real. -/
theorem eigenvalue_real {a : ℂ} (hx : x.val ≠ 0) (ha : (op q).op x = a • x.val) :
    a.im = 0 := (op q).eigenvalue_real hx ha

/-- Different eigenvalues give orthogonal states. -/
theorem orthogonal {a b : ℂ} (ha : (op q).op x = a • x.val)
    (hb : (op q).op y = b • y.val) (hne : a ≠ b) : ⟪x.val, y.val⟫_ℂ = 0 :=
  (op q).orthogonal ha hb hne

/-- A nonzero eigenstate gives its eigenvalue as trial energy. -/
theorem rayleigh_of_eigen {a : ℝ} (hx : x.val ≠ 0) (ha : (op q).op x = (a : ℂ) • x.val) :
    rayleigh q x = a := by
  unfold rayleigh
  rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((a : ℂ) * (↑‖x.val‖ : ℂ) ^ 2).re / ‖x.val‖ ^ 2 = a
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_pow]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

/-- No witnessed eigenvalue lies below the quadratic form bound. -/
theorem energyLowerBound_le_eigen {a : ℝ} (hx : x.val ≠ 0)
    (ha : (op q).op x = (a : ℂ) • x.val) : energyLowerBound q ≤ a :=
  (rayleigh_lower_bound q x hx).trans_eq (rayleigh_of_eigen q x hx ha)

/-- A domain-preserving commuting map carries each eigenspace into itself. -/
theorem eigen_of_commute (U : H →ₗ[ℂ] H)
    (hd : ∀ z : (op q).domain, U z.val ∈ (op q).domain)
    (hc : ∀ z : (op q).domain, (op q).op ⟨U z.val, hd z⟩ = U ((op q).op z))
    {a : ℂ} (ha : (op q).op x = a • x.val) :
    (op q).op ⟨U x.val, hd x⟩ = a • U x.val := by
  rw [hc, ha, map_smul]

/-- Signed energy change from the initial to the final trial state. -/
def transitionEnergy : Quantity Energy := ⟨rayleigh q y - rayleigh q x⟩

/-- On eigenstates the transition energy is the spectral gap with orientation. -/
theorem transitionEnergy_of_eigen {a b : ℝ} (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (ha : (op q).op x = (a : ℂ) • x.val) (hb : (op q).op y = (b : ℂ) • y.val) :
    transitionEnergy q x y = (⟨b - a⟩ : Quantity Energy) := by
  rw [transitionEnergy, rayleigh_of_eigen q x hx ha, rayleigh_of_eigen q y hy hb]

/-- Reversing a transition reverses its energy change. -/
theorem transitionEnergy_reverse : transitionEnergy q y x = -transitionEnergy q x y := by
  apply Quantity.ext
  exact (neg_sub _ _).symm

/-- Energy changes add along successive transitions. -/
theorem transitionEnergy_add (z : (op q).domain) :
    transitionEnergy q x y + transitionEnergy q y z = transitionEnergy q x z := by
  apply Quantity.ext
  change rayleigh q y - rayleigh q x + (rayleigh q z - rayleigh q y) = _
  rw [add_comm, sub_add_sub_cancel]
  rfl

/-- Signed ordinary frequency corresponding to the gap. -/
def bohrFrequency (h : PlanckConstant) : Quantity Frequency :=
  ⟨(transitionEnergy q x y).value / h.h⟩

/-- Planck's constant converts frequency into energy. -/
theorem action_frequency_dim : Chemlib.Foundations.Units.Action + Frequency = Energy := by
  dim_eq

/-- Bohr's relation in coherent physical quantities. -/
theorem bohr_relation (h : PlanckConstant) : transitionEnergy q x y =
    Quantity.cast action_frequency_dim (planckQuantity h * bohrFrequency q x y h) := by
  apply Quantity.ext
  exact (mul_div_cancel₀ _ h.h_pos.ne').symm

/-- Bohr's relation survives a simultaneous change of units. -/
theorem toUnits_bohr (u : UnitScale) (h : PlanckConstant) :
    toUnits u (transitionEnergy q x y) =
      toUnits u (planckQuantity h) * toUnits u (bohrFrequency q x y h) := by
  rw [bohr_relation q x y h, toUnits_cast, toUnits_mul]

/-- Positive frequency corresponds exactly to an upward energy change. -/
theorem bohrFrequency_pos_iff (h : PlanckConstant) :
    0 < (bohrFrequency q x y h).value ↔ rayleigh q x < rayleigh q y :=
  (div_pos_iff_of_pos_right h.h_pos).trans sub_pos

/-- Symmetry identifies the two conventions for placing the Hamiltonian. -/
theorem lowerBound_iff_inner_right (b : ℝ) :
    b * ‖x.val‖ ^ 2 ≤ (⟪(op q).op x, x.val⟫_ℂ).re ↔
    b * ‖x.val‖ ^ 2 ≤ (⟪x.val, (op q).op x⟫_ℂ).re := by
  rw [(op q).symmetric x x]

end QuantumHamiltonianSystem

open QuantumHamiltonianSystem

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [QuantumHamiltonianSystem Q H] (q : Q) (x : (op q).domain)

/-- The form bound specialized to a normalized state. -/
theorem unitBound (hx : ‖x.val‖ = 1) :
    energyLowerBound q ≤ (⟪x.val, (op q).op x⟫_ℂ).re := by
  simpa only [hx, one_pow, mul_one] using
    (lowerBound_iff_inner_right q x _).mp (lowerBound q x)

/-- A nonzero trial state gives an upper bound on the infimum of the normalized form. -/
theorem infimum_le_trial (hx : x.val ≠ 0) :
    groundEnergyInf (op q).toPMap ≤ rayleigh q x :=
  (op q).rayleigh_lower_bound (unitBound q) x hx

namespace QuantumHamiltonianSystem

/-- The variational ground energy, meaningful when the sector admits a unit state. -/
def sectorEnergy : Quantity Energy := ⟨groundEnergyInf (op q).toPMap⟩

/-- A single normalized state supplies nonemptiness for the lower infimum bound. -/
theorem energyLowerBound_le_sectorEnergy (hx : ‖x.val‖ = 1) :
    (⟨energyLowerBound q⟩ : Quantity Energy) ≤ sectorEnergy q := by
  change energyLowerBound q ≤ groundEnergyInf (op q).toPMap
  unfold groundEnergyInf
  refine le_csInf ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact unitBound q y hy

/-- A trial state bounds the actual infimum even without a minimizing eigenstate. -/
theorem sectorEnergy_le_rayleigh (hx : x.val ≠ 0) :
    sectorEnergy q ≤ (⟨rayleigh q x⟩ : Quantity Energy) :=
  infimum_le_trial q x hx

variable {R K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [QuantumHamiltonianSystem R K] (neutral : Q) (ion : R)

/-- Energy required to move from the neutral sector to the ionized sector. -/
def ionizationGap : Quantity Energy :=
  sectorEnergy ion - sectorEnergy neutral

/-- Subtract an upper estimate for the neutral sector from a lower estimate for the ion. -/
theorem ionization_gap_lower_bound (ψ : (op neutral).domain) (hψ : ψ.val ≠ 0)
    {l u : Quantity Energy} (hl : l ≤ sectorEnergy ion)
    (hu : rayleigh neutral ψ ≤ u.value) :
    l - u ≤ ionizationGap neutral ion :=
  sub_le_sub hl ((sectorEnergy_le_rayleigh neutral ψ hψ).trans hu)

/-- Subtract a lower estimate for the neutral sector from an upper estimate for the ion. -/
theorem ionization_gap_upper_bound (ψ : (op ion).domain) (hψ : ψ.val ≠ 0)
    {l u : Quantity Energy} (hl : l ≤ sectorEnergy neutral)
    (hu : rayleigh ion ψ ≤ u.value) :
    ionizationGap neutral ion ≤ u - l :=
  sub_le_sub ((sectorEnergy_le_rayleigh ion ψ hψ).trans hu) hl

/-- Both endpoints of a gap enclosure transform with the energy scale. -/
theorem toUnits_ionization_gap (s : UnitScale) (l u : Quantity Energy) :
    (toUnits s l ≤ toUnits s (ionizationGap neutral ion) ∧
      toUnits s (ionizationGap neutral ion) ≤ toUnits s u) ↔
    l ≤ ionizationGap neutral ion ∧ ionizationGap neutral ion ≤ u := by
  rw [(toUnits_strictMono s Energy).le_iff_le, (toUnits_strictMono s Energy).le_iff_le]

section Sectors

variable {I : Type*} {S V : I → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, QuantumHamiltonianSystem (S i) (V i)] (system : ∀ i, S i) (a b : I)

/-- Two normalized trials and the two form estimates enclose the physical gap in any units. -/
theorem toUnits_ionization_gap_of_trials (s : UnitScale)
    (x : (op (system a)).domain) (y : (op (system b)).domain)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1) :
    toUnits s (⟨energyLowerBound (system b)⟩ - ⟨rayleigh (system a) x⟩ : Quantity Energy) ≤
      toUnits s (ionizationGap (system a) (system b)) ∧
    toUnits s (ionizationGap (system a) (system b)) ≤
      toUnits s (⟨rayleigh (system b) y⟩ - ⟨energyLowerBound (system a)⟩ :
        Quantity Energy) := by
  apply (toUnits_ionization_gap (system a) (system b) s _ _).mpr
  exact ⟨ionization_gap_lower_bound (system a) (system b) x
    (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    (energyLowerBound_le_sectorEnergy (system b) y hy) le_rfl,
    ionization_gap_upper_bound (system a) (system b) y
    (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero))
    (energyLowerBound_le_sectorEnergy (system a) x hx) le_rfl⟩

end Sectors

end QuantumHamiltonianSystem

/-- Spectroscopic threshold of the ionization gap, signed for exothermic removal. -/
noncomputable def thresholdFrequency
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) : Quantity Frequency :=
  Quantity.cast (by dim_eq) (ionizationGap q ion / planckQuantity p)

/-- For sectors attaining their bounds the threshold is their energy difference divided by h. -/
theorem threshold_of_attainment
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) (x : (op q).domain) (y : (op ion).domain)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (ex : rayleigh q x = energyLowerBound q) (ey : rayleigh ion y = energyLowerBound ion) :
    (thresholdFrequency q ion p).value = (energyLowerBound ion - energyLowerBound q) / p.h := by
  have bottom (r : Q) (v : (op r).domain) (hv : ‖v.val‖ = 1)
      (he : rayleigh r v = energyLowerBound r) :
      sectorEnergy r = (⟨energyLowerBound r⟩ : Quantity Energy) := by
    refine le_antisymm ?_ (energyLowerBound_le_sectorEnergy r v hv)
    exact (sectorEnergy_le_rayleigh r v (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))).trans_eq
      (Quantity.ext he)
  unfold thresholdFrequency ionizationGap
  rw [bottom q x hx ex, bottom ion y hy ey]
  rfl

/-- The threshold is an ordinary frequency in any coherent unit system. -/
@[chemlib_simp] theorem threshold_units
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) (u : UnitScale) :
    toUnits u (thresholdFrequency q ion p) =
      toUnits u (ionizationGap q ion) / toUnits u (planckQuantity p) := by
  unfold thresholdFrequency
  chemlib_units

end Chemlib.QuantumChemistry.Operators
