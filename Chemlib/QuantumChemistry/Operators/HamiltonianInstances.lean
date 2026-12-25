/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.Operators.SpectralBridge
public import Chemlib.QuantumChemistry.VariationalPrinciple
public import Chemlib.QuantumChemistry.HydrogenSpectrum
/-!
# Concrete lower-bounded Hamiltonians and transition energies
-/

@[expose] public section

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace
open QuantumHamiltonianSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric operator with a lower bound on its normalized form. -/
structure SemiboundedObservable (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Observable with its dense domain. -/
  observable : DenselyDefinedSymmetricOp H
  /-- Lower estimate on normalized states. -/
  bound : ℝ
  /-- Certificate of semiboundedness. -/
  bounded : ∀ x : observable.domain, ‖x.val‖ = 1 → bound ≤ (⟪x.val, observable.op x⟫_ℂ).re

/-- Use the variational infimum even when no minimum is attained. -/
instance : QuantumHamiltonianSystem (SemiboundedObservable H) H where
  op q := q.observable
  groundEnergy q := groundEnergyInf q.observable.toPMap
  lowerBound q x := by
    rw [q.observable.symmetric x x]
    by_cases hx : x.val = 0
    · simp [hx]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
      (q.observable.rayleigh_lower_bound q.bounded x hx)

/-- A finite Hermitian Hamiltonian in an orthonormal basis. -/
structure MatrixSystem (n : ℕ) where
  /-- Matrix in energy coordinates. -/
  matrix : Matrix (Fin n) (Fin n) ℂ
  /-- Hermiticity certificate. -/
  hermitian : matrix.IsHermitian

/-- A bounded self-adjoint operator on its full domain is bounded below by minus its norm. -/
def boundedSystem (A : selfAdjoint (H →L[ℂ] H)) : SemiboundedObservable H where
  observable :=
    { domain := ⊤
      dense := by simp
      op := A.val.toLinearMap.comp (⊤ : Submodule ℂ H).subtype
      symmetric := fun x y => (show IsSelfAdjoint A.val from A.property).isSymmetric x.val y.val }
  bound := -‖A.val‖
  bounded := by
    intro x hx
    change -‖A.val‖ ≤ (⟪x.val, A.val x.val⟫_ℂ).re
    have h : ‖⟪x.val, A.val x.val⟫_ℂ‖ ≤ ‖A.val‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      simpa only [hx, one_mul, mul_one] using
        (mul_le_mul_of_nonneg_left (A.val.le_opNorm x.val) (norm_nonneg x.val))
    exact neg_le.mp ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h))

namespace MatrixSystem

variable {n : ℕ} [Nonempty (Fin n)] (M : MatrixSystem n)

/-- Full-domain realization of the matrix operator. -/
def observable : DenselyDefinedSymmetricOp (EuclideanSpace ℂ (Fin n)) where
  domain := ⊤
  dense := by simp
  op := (VariationalPrinciple.hermOp M.matrix).comp (⊤ : Submodule ℂ _).subtype
  symmetric x y := matrix_symmetric M.hermitian x.val y.val

/-- The least eigenvalue supplies the exact quadratic form bound. -/
instance : QuantumHamiltonianSystem (MatrixSystem n) (EuclideanSpace ℂ (Fin n)) where
  op := observable
  groundEnergy A := VariationalPrinciple.groundEnergy A.matrix A.hermitian
  lowerBound A x := by
    rw [A.observable.symmetric x x]
    by_cases hx : x.val = 0
    · simp [hx]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
      (VariationalPrinciple.rayleigh_ge_groundEnergy A.matrix A.hermitian x.val hx)

/-- The two Rayleigh quotient conventions agree on the full domain. -/
theorem trial (x : (op M).domain) :
    rayleigh M x = VariationalPrinciple.rayleigh M.matrix x.val := rfl

/-- In finite dimension the class bound is attained by a unit vector. -/
theorem minimum : ∃ x : (op M).domain, ‖x.val‖ = 1 ∧ rayleigh M x = groundEnergy M := by
  obtain ⟨v, hv, he⟩ := VariationalPrinciple.groundEnergy_attained M.matrix M.hermitian
  exact ⟨⟨v, Submodule.mem_top⟩, hv, he⟩

end MatrixSystem

namespace Diagonal

/-- The unbounded harmonic oscillator with unit level spacing. -/
def oscillatorSystem : SemiboundedObservable Space where
  observable := observable oscillator
  bound := 1 / 2
  bounded := lower_bound (w := oscillator) fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- The abstract variational infimum recovers the half quantum. -/
@[chemlib_simp] theorem oscillatorGround : groundEnergy oscillatorSystem = 1 / 2 :=
  oscillator_groundEnergyInf

/-- The strongly continuous diagonal group has the system operator as generator. -/
theorem oscillatorGenerator : (generator oscillator).ham = op oscillatorSystem := rfl

/-- Every oscillator level is represented by a normalized domain eigenstate. -/
theorem oscillatorLevel (n : ℕ) :
    ∃ x : (op oscillatorSystem).domain, ‖x.val‖ = 1 ∧
      (op oscillatorSystem).op x = (oscillator n : ℂ) • x.val :=
  level oscillator n

/-- Every consecutive oscillator gap equals the same energy quantum. -/
theorem oscillatorGap (n : ℕ) :
    ∃ x y : (op oscillatorSystem).domain, ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
      transitionEnergy oscillatorSystem x y = (⟨1⟩ : Quantity Energy) := by
  obtain ⟨x, hx, ex⟩ := oscillatorLevel n
  obtain ⟨y, hy, ey⟩ := oscillatorLevel (n + 1)
  refine ⟨x, y, hx, hy, ?_⟩
  rw [transitionEnergy_of_eigen _ _ _ (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)) ex ey]
  simp [oscillator]

/-- One coordinate per principal shell, without multiplicities or continuum states. -/
def shellLevels (A : Hydrogen.Atom) (k : ℕ) : ℝ := A.E (k + 1)

/-- The first physical shell minimizes the discrete spectrum. -/
theorem firstShell (A : Hydrogen.Atom) (k : ℕ) : shellLevels A 0 ≤ shellLevels A k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (A.increasing (n := 1) (m := k + 2) one_pos (by omega)).le

/-- The hydrogenic bound-state energies realized on the shell index space. -/
def shellSystem (A : Hydrogen.Atom) : SemiboundedObservable Space where
  observable := observable (shellLevels A)
  bound := A.E 1
  bounded := lower_bound (firstShell A)

/-- The ground energy of the shell model is the first hydrogen level. -/
@[chemlib_simp] theorem shellGround (A : Hydrogen.Atom) :
    (⟨groundEnergy (shellSystem A)⟩ : Quantity Energy) = A.level 1 :=
  Quantity.ext (groundEnergyInf_eq 0 (firstShell A))

/-- The diagonal generator realizes the discrete hydrogenic system. -/
theorem shellGenerator (A : Hydrogen.Atom) :
    (generator (shellLevels A)).ham = op (shellSystem A) := rfl

end Diagonal

variable {Q : Type*} [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- The system form bound on normalized domain vectors. -/
theorem unitBound (hx : ‖x.val‖ = 1) : groundEnergy q ≤ (⟪x.val, (op q).op x⟫_ℂ).re := by
  simpa only [hx, one_pow, mul_one, (op q).symmetric x x] using lowerBound q x

/-- The spectral infimum improves the supplied lower estimate on trial vectors. -/
theorem infimum_le_trial (hx : x.val ≠ 0) :
    groundEnergyInf (op q).toPMap ≤ rayleigh q x :=
  (op q).rayleigh_lower_bound (unitBound q) x hx

/-- A bounded realization preserves the quotient along every admissible orbit. -/
theorem boundedOrbit (A : selfAdjoint (H →L[ℂ] H))
    (ha : ∀ z : (op q).domain, (op q).op z = A.val z.val)
    (t : ℝ) (hy : y.val = (evolve A t).val x.val) : rayleigh q y = rayleigh q x := by
  unfold rayleigh
  rw [ha, ha, hy, norm_evolve, expectation_evolve A (Commute.refl A.val)]

/-- No Bohr frequency is accumulated between two points of a stationary energy orbit. -/
theorem boundedFrequency (A : selfAdjoint (H →L[ℂ] H))
    (ha : ∀ z : (op q).domain, (op q).op z = A.val z.val)
    (t : ℝ) (hy : y.val = (evolve A t).val x.val) (p : PlanckConstant) :
    bohrFrequency q x y p = (0 : Quantity Frequency) := by
  unfold bohrFrequency transitionEnergy
  rw [boundedOrbit q x y A ha t hy]
  chemlib_units

/-- Energy divided by action has frequency dimension. -/
theorem gapDimension : Energy - Chemlib.Foundations.Units.Action = Frequency := by
  dim_eq

/-- The physical frequency is the energy gap divided by Planck's constant. -/
@[chemlib_simp] theorem gapFrequency (p : PlanckConstant) :
    Quantity.cast gapDimension (transitionEnergy q x y / planckQuantity p) =
      (bohrFrequency q x y p : Quantity Frequency) := rfl

/-- Every upward line has positive frequency in every coherent system. -/
theorem upwardFrequency (p : PlanckConstant) (u : UnitScale) (h : rayleigh q x < rayleigh q y) :
    0 < toUnits u (bohrFrequency q x y p : Quantity Frequency) := by
  have hp := (bohrFrequency_pos_iff q x y p).mpr h
  change 0 < (bohrFrequency q x y p).value / dimScale u Frequency
  chemlib_pos

variable (A : Hydrogen.Atom) (n m : ℕ) (hx : x.val ≠ 0) (hy : y.val ≠ 0)
  (hn : (op q).op x = (A.E n : ℂ) • x.val) (hm : (op q).op y = (A.E m : ℂ) • y.val)

include hx hy hn hm in
/-- A realization of two hydrogen levels gives the oriented photon energy. -/
theorem hydrogenGap : transitionEnergy q x y = (A.photon n m : Quantity Energy) :=
  transitionEnergy_of_eigen q x y hx hy hn hm

include hx hy hn hm in
/-- The same realization identifies the Balmer frequency without any unit convention. -/
theorem hydrogenFrequency (p : PlanckConstant) :
    bohrFrequency q x y p = (A.frequency p n m : Quantity Frequency) := by
  rw [bohrFrequency, hydrogenGap q x y A n m hx hy hn hm]
  rfl

/-- Every pair of positive principal levels gives a witnessed line in the shell model. -/
theorem shellTransition (atom : Hydrogen.Atom) (i j : ℕ) (p : PlanckConstant) :
    ∃ v w : (op (Diagonal.shellSystem atom)).domain, ‖v.val‖ = 1 ∧ ‖w.val‖ = 1 ∧
      bohrFrequency (Diagonal.shellSystem atom) v w p =
        (atom.frequency p (i + 1) (j + 1) : Quantity Frequency) := by
  obtain ⟨v, hv, ev⟩ := Diagonal.level (Diagonal.shellLevels atom) i
  obtain ⟨w, hw, ew⟩ := Diagonal.level (Diagonal.shellLevels atom) j
  exact ⟨v, w, hv, hw, hydrogenFrequency (Diagonal.shellSystem atom) v w atom (i + 1) (j + 1)
    (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)) ev ew p⟩

end Chemlib.QuantumChemistry.Operators
