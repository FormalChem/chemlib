/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.HamiltonianInstances
public import Chemlib.QuantumChemistry.Operators.KatoRellich

/-!
# Hamiltonians on different state spaces

A sector can have its own particle number and Hilbert space. The ionization gap uses
the infima over normalized states. The supplied form bounds may be strictly smaller.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- A lower-bounded Hamiltonian in each sector, with a sector-dependent state space. -/
class QuantumHamiltonianSystemFamily (Q : Type*) (H : Q → Type*)
    [∀ q, NormedAddCommGroup (H q)] [∀ q, InnerProductSpace ℂ (H q)]
    [∀ q, CompleteSpace (H q)] where
  /-- Operator and admissible states in the given sector. -/
  op : (q : Q) → DenselyDefinedSymmetricOp (H q)
  /-- Certified lower estimate, possibly unattained. -/
  groundEnergy : Q → ℝ
  /-- Lower bound on the quadratic form throughout the domain. -/
  lowerBound : ∀ q (x : (op q).domain),
    groundEnergy q * ‖x.val‖ ^ 2 ≤ (⟪(op q).op x, x.val⟫_ℂ).re

/-- Regard a system with fixed state space as a constant family of spaces. -/
instance (priority := low) {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] :
    QuantumHamiltonianSystemFamily Q (fun _ => H) where
  op := QuantumHamiltonianSystem.op
  groundEnergy := QuantumHamiltonianSystem.groundEnergy
  lowerBound := QuantumHamiltonianSystem.lowerBound

namespace QuantumHamiltonianSystemFamily

variable {Q : Type*} {H : Q → Type*} [∀ q, NormedAddCommGroup (H q)]
  [∀ q, InnerProductSpace ℂ (H q)] [∀ q, CompleteSpace (H q)]
  [QuantumHamiltonianSystemFamily Q H] (q : Q) (x : (op (H := H) q).domain)

/-- Symmetry identifies the two conventions for placing the Hamiltonian. -/
theorem lowerBound_iff_inner_right (b : ℝ) :
    b * ‖x.val‖ ^ 2 ≤ (⟪(op (H := H) q).op x, x.val⟫_ℂ).re ↔
    b * ‖x.val‖ ^ 2 ≤ (⟪x.val, (op (H := H) q).op x⟫_ℂ).re := by
  rw [(op (H := H) q).symmetric x x]

/-- Trial energy in the convention of the finite-dimensional variational principle. -/
def rayleigh : ℝ := (⟪x.val, (op (H := H) q).op x⟫_ℂ).re / ‖x.val‖ ^ 2

/-- Every nonzero trial state bounds the sector estimate from above. -/
theorem rayleigh_lower_bound (hx : x.val ≠ 0) :
    groundEnergy (H := H) q ≤ rayleigh (H := H) q x :=
  (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
    ((lowerBound_iff_inner_right (H := H) q x _).mp (lowerBound (H := H) q x))

/-- The form estimate bounds every eigenvalue with a nonzero witness. -/
theorem groundEnergy_le_eigen {a : ℝ} (hx : x.val ≠ 0)
    (ha : (op (H := H) q).op x = (a : ℂ) • x.val) : groundEnergy (H := H) q ≤ a := by
  apply (rayleigh_lower_bound (H := H) q x hx).trans_eq
  rw [rayleigh, ha, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((a : ℂ) * (‖x.val‖ : ℂ) ^ 2).re / ‖x.val‖ ^ 2 = a
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

/-- The variational ground energy, meaningful when the sector admits a unit state. -/
def sectorEnergy : Quantity Energy := ⟨groundEnergyInf (op (H := H) q).toPMap⟩

/-- The form bound specialized to a normalized state. -/
theorem unit_bound (hx : ‖x.val‖ = 1) :
    groundEnergy (H := H) q ≤ (⟪x.val, (op (H := H) q).op x⟫_ℂ).re := by
  simpa only [hx, one_pow, mul_one] using
    (lowerBound_iff_inner_right (H := H) q x _).mp (lowerBound (H := H) q x)

/-- A single normalized state supplies nonemptiness for the lower infimum bound. -/
theorem groundEnergy_le_sectorEnergy (hx : ‖x.val‖ = 1) :
    (⟨groundEnergy (H := H) q⟩ : Quantity Energy) ≤ sectorEnergy (H := H) q := by
  change groundEnergy (H := H) q ≤ groundEnergyInf (op (H := H) q).toPMap
  unfold groundEnergyInf
  refine le_csInf ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact unit_bound (H := H) q y hy

/-- A trial state bounds the actual infimum even without a minimizing eigenstate. -/
theorem sectorEnergy_le_rayleigh (hx : x.val ≠ 0) :
    sectorEnergy (H := H) q ≤ (⟨rayleigh (H := H) q x⟩ : Quantity Energy) :=
  (op (H := H) q).rayleigh_lower_bound (unit_bound (H := H) q) x hx

variable (neutral ion : Q)

/-- Energy required to move from the neutral sector to the ionized sector. -/
def ionizationGap : Quantity Energy :=
  sectorEnergy (H := H) ion - sectorEnergy (H := H) neutral

/-- Subtract an upper estimate for the neutral sector from a lower estimate for the ion. -/
theorem ionization_gap_lower_bound (ψ : (op (H := H) neutral).domain) (hψ : ψ.val ≠ 0)
    {l u : Quantity Energy} (hl : l ≤ sectorEnergy (H := H) ion)
    (hu : rayleigh (H := H) neutral ψ ≤ u.value) :
    l - u ≤ ionizationGap (H := H) neutral ion :=
  sub_le_sub hl ((sectorEnergy_le_rayleigh (H := H) neutral ψ hψ).trans hu)

/-- Subtract a lower estimate for the neutral sector from an upper estimate for the ion. -/
theorem ionization_gap_upper_bound (ψ : (op (H := H) ion).domain) (hψ : ψ.val ≠ 0)
    {l u : Quantity Energy} (hl : l ≤ sectorEnergy (H := H) neutral)
    (hu : rayleigh (H := H) ion ψ ≤ u.value) :
    ionizationGap (H := H) neutral ion ≤ u - l :=
  sub_le_sub ((sectorEnergy_le_rayleigh (H := H) ion ψ hψ).trans hu) hl

/-- Both endpoints of a gap enclosure transform with the energy scale. -/
theorem toUnits_ionization_gap (s : UnitScale) (l u : Quantity Energy) :
    (toUnits s l ≤ toUnits s (ionizationGap (H := H) neutral ion) ∧
      toUnits s (ionizationGap (H := H) neutral ion) ≤ toUnits s u) ↔
    l ≤ ionizationGap (H := H) neutral ion ∧ ionizationGap (H := H) neutral ion ≤ u := by
  rw [(toUnits_strictMono s Energy).le_iff_le, (toUnits_strictMono s Energy).le_iff_le]

/-- Two normalized trials and the two form estimates enclose the physical gap in any units. -/
theorem toUnits_ionization_gap_of_trials (s : UnitScale)
    (x : (op (H := H) neutral).domain) (y : (op (H := H) ion).domain)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1) :
    toUnits s (⟨groundEnergy (H := H) ion⟩ - ⟨rayleigh (H := H) neutral x⟩ : Quantity Energy) ≤
      toUnits s (ionizationGap (H := H) neutral ion) ∧
    toUnits s (ionizationGap (H := H) neutral ion) ≤
      toUnits s (⟨rayleigh (H := H) ion y⟩ - ⟨groundEnergy (H := H) neutral⟩ :
        Quantity Energy) := by
  apply (toUnits_ionization_gap (H := H) neutral ion s _ _).mpr
  exact ⟨ionization_gap_lower_bound (H := H) neutral ion x
    (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    (groundEnergy_le_sectorEnergy (H := H) ion y hy) le_rfl,
    ionization_gap_upper_bound (H := H) neutral ion y
    (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero))
    (groundEnergy_le_sectorEnergy (H := H) neutral x hx) le_rfl⟩

end QuantumHamiltonianSystemFamily

/-- Hermitian matrices indexed by sector, allowing different basis sizes. -/
class MatrixSystemFamily (Q : Type*) (dim : Q → ℕ) where
  /-- Hermitian Hamiltonian in the chosen sector basis. -/
  system : (q : Q) → MatrixSystem (dim q)

namespace MatrixSystemFamily

variable {Q : Type*} {dim : Q → ℕ} [MatrixSystemFamily Q dim] [∀ q, Nonempty (Fin (dim q))]

/-- The least eigenvalue gives the form bound in each nonempty finite sector. -/
instance : QuantumHamiltonianSystemFamily Q (fun q => EuclideanSpace ℂ (Fin (dim q))) where
  op q := (system (dim := dim) q).observable
  groundEnergy q := QuantumHamiltonianSystem.groundEnergy (system (dim := dim) q)
  lowerBound q := QuantumHamiltonianSystem.lowerBound (system (dim := dim) q)

open QuantumHamiltonianSystemFamily

/-- The family quotient is the matrix Rayleigh quotient in each sector. -/
theorem trial (q : Q) (x : (system (dim := dim) q).observable.domain) :
    rayleigh (H := fun i => EuclideanSpace ℂ (Fin (dim i))) q x =
      VariationalPrinciple.rayleigh (system (dim := dim) q).matrix x.val := rfl

/-- The least eigenvalue is attained, so the form estimate equals the infimum. -/
theorem minimum (q : Q) :
    sectorEnergy (H := fun i => EuclideanSpace ℂ (Fin (dim i))) q =
      (⟨VariationalPrinciple.groundEnergy (system (dim := dim) q).matrix
        (system (dim := dim) q).hermitian⟩ : Quantity Energy) := by
  let V := fun i => EuclideanSpace ℂ (Fin (dim i))
  obtain ⟨x, hx, he⟩ := (system (dim := dim) q).minimum
  refine le_antisymm ?_ (groundEnergy_le_sectorEnergy (H := V) q x hx)
  refine (sectorEnergy_le_rayleigh (H := V) q x
    (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).trans_eq ?_
  exact Quantity.ext he

end MatrixSystemFamily

namespace DenselyDefinedSymmetricOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In finite dimension the graph is a closed linear subspace of the product. -/
theorem isClosedOp_of_finiteDim [FiniteDimensional ℂ H] (A : DenselyDefinedSymmetricOp H) :
    A.IsClosedOp :=
  (LinearMap.range (A.domain.subtype.prod A.op)).isClosed_of_finiteDimensional

/-- For an everywhere-defined symmetric operator, the graph is the intersection of
closed sets given by the symmetry identities against all test vectors. -/
theorem isClosedOp_of_top_domain (A : DenselyDefinedSymmetricOp H) (hd : A.domain = ⊤) :
    A.IsClosedOp := by
  let lift (x : H) : A.domain := ⟨x, by rw [hd]; exact Submodule.mem_top⟩
  have graph : Set.range (fun x : A.domain => (x.val, A.op x)) =
      ⋂ y : H, {p : H × H | ⟪p.2, y⟫_ℂ = ⟪p.1, A.op (lift y)⟫_ℂ} := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩ y
      exact A.symmetric x (lift y)
    · intro hp
      refine ⟨lift p.1, Prod.ext rfl (ext_inner_right ℂ fun y => ?_)⟩
      exact (A.symmetric (lift p.1) (lift y)).trans (hp y).symm
  unfold IsClosedOp
  rw [graph]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)

/-- Read `B.isRelativelyBounded_by A a b` as a bound on the perturbation `B` by
the unperturbed operator `A` on the domain of `A`. -/
@[nolint defsWithUnderscore]
abbrev isRelativelyBounded_by (B A : DenselyDefinedSymmetricOp H) (a b : ℝ) : Prop :=
  A.IsRelativelyBounded B a b

end DenselyDefinedSymmetricOp

end Chemlib.QuantumChemistry.Operators

namespace Chemlib.QuantumChemistry.Operators

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises QuantumHamiltonianSystem

/-- Spectroscopic threshold of the ionization gap, signed for exothermic removal. -/
noncomputable def thresholdFrequency
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) : Quantity Frequency :=
  Quantity.cast (by dim_eq)
    (QuantumHamiltonianSystemFamily.ionizationGap (H := fun _ => H) q ion / planckQuantity p)

/-- For sectors attaining their bounds the threshold is their energy difference divided by h. -/
theorem threshold_of_attainment
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) (x : (op q).domain) (y : (op ion).domain)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (ex : rayleigh q x = groundEnergy q) (ey : rayleigh ion y = groundEnergy ion) :
    (thresholdFrequency q ion p).value = (groundEnergy ion - groundEnergy q) / p.h := by
  have bottom (r : Q) (v : (op r).domain) (hv : ‖v.val‖ = 1)
      (he : rayleigh r v = groundEnergy r) :
      QuantumHamiltonianSystemFamily.sectorEnergy (H := fun _ => H) r =
        (⟨groundEnergy r⟩ : Quantity Energy) := by
    apply le_antisymm _ (QuantumHamiltonianSystemFamily.groundEnergy_le_sectorEnergy
      (H := fun _ => H) r v hv)
    change groundEnergyInf (op r).toPMap ≤ groundEnergy r
    rw [← he]
    exact infimum_le_trial r v (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
  unfold thresholdFrequency QuantumHamiltonianSystemFamily.ionizationGap
  rw [bottom q x hx ex, bottom ion y hy ey]
  rfl

/-- The threshold is an ordinary frequency in any coherent unit system. -/
@[chemlib_simp] theorem threshold_units
    {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (ion : Q) (p : PlanckConstant) (u : UnitScale) :
    toUnits u (thresholdFrequency q ion p) =
      toUnits u (QuantumHamiltonianSystemFamily.ionizationGap (H := fun _ => H) q ion) /
        toUnits u (planckQuantity p) := by
  unfold thresholdFrequency
  chemlib_units

end Chemlib.QuantumChemistry.Operators
