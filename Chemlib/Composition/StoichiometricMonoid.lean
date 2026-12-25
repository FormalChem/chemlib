/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.StoichTactics
public import Chemlib.Foundations.StoichiometricSystemClass
public import Chemlib.Foundations.Stoichiometry
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Complexes, net reaction vectors and the free commutative algebra on species

Species complexes form the free commutative additive monoid on the species set. Sending each
multiplicity to its integer value embeds complexes into the free abelian group of net reactions.
In the species algebra over ℤ, multiplying the monomials of two complexes adds their exponents.
A net reaction with coefficients in ℤ also determines a linear form in the polynomial algebra
over ℚ. Each species variable has its signed reaction coefficient cast from ℤ to ℚ.
Composition adds these forms, and the empty reaction gives the zero polynomial.

For finitely many species, element counting is additive. Its kernel consists of the balanced
reactions, and balance of every matrix column is equivalent to element balance of the matrix.
Topology, measure theory, and uniqueness of element decompositions are outside the scope
of these algebraic statements.

## Physical scope

- **Physical idealizations**: Integer vectors record net changes without rates or ordering.
- **Validity regime**: Element sums use finite species sets and integer multiplicities with no
  concentration scale.
- **Failure modes**: Unbalanced summands may cancel, so balance of the composite alone does not
  certify either one.
- **Regime-independent results**: Adding complexes multiplies their monomials regardless of
  element balance.
-/

@[expose] public section

namespace Chemlib.Composition.StoichiometricMonoid

noncomputable section

/-- Nonnegative species complexes: the free commutative monoid on the species set. -/
abbrev Complex (S : Type*) := S →₀ ℕ

/-- Signed net reaction vectors: the free abelian group on the species set. -/
abbrev NetReaction (S : Type*) := S →₀ ℤ

/-- Free commutative algebra on the species set: the monoid algebra of complexes. -/
abbrev SpeciesAlgebra (S : Type*) := MvPolynomial S ℤ

/-- Canonical map from complexes to signed net reaction vectors. -/
def netOfComplex {S : Type*} (c : Complex S) : NetReaction S :=
  Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) c

/-- The monomial attached to a species complex. -/
def complexMonomial {S : Type*} (c : Complex S) : SpeciesAlgebra S :=
  MvPolynomial.monomial c 1

/-- Linear form of a net reaction in the rational-coefficient algebra: the coefficient of the
species `s` is the signed reaction coefficient `r s`. -/
def reactionLinearForm {S : Type*} (r : NetReaction S) : MvPolynomial S ℚ :=
  r.support.sum fun s => (r s : ℚ) • MvPolynomial.X s

/-- Composition of two reactions, addition of net vectors. -/
def compose {S : Type*} (r s : NetReaction S) : NetReaction S := r + s

/-- The empty reaction. -/
def emptyReaction (S : Type*) : NetReaction S := 0

/-- Scaling of a reaction by an integer reaction extent. -/
def scaleReaction {S : Type*} (k : ℤ) (r : NetReaction S) : NetReaction S := k • r

/-- Element counts of a net reaction vector. -/
def elementCount {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) : E → ℤ :=
  fun e => ∑ s, elem e s * r s

/-- A column of a stoichiometric matrix read as a net reaction vector. -/
def columnReaction {iota kappa : Type*} [Fintype iota]
    (S : Chemlib.Foundations.Stoichiometry.StoichMatrix iota kappa) (r : kappa) :
    NetReaction iota :=
  Finsupp.onFinset Finset.univ (fun i => S i r) (fun i _ => Finset.mem_univ i)

/-- A reaction is balanced when every element count vanishes. -/
def ReactionBalanced {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) : Prop :=
  elementCount elem r = 0

theorem netOfComplex_add {S : Type*} (c d : Complex S) :
    netOfComplex (c + d) = netOfComplex c + netOfComplex d := by
  exact Finsupp.mapRange_add Nat.cast_add c d

theorem netOfComplex_injective {S : Type*} :
    Function.Injective (netOfComplex (S := S)) := by
  exact Finsupp.mapRange_injective (fun n : ℕ => (n : ℤ)) (by simp) Nat.cast_injective

theorem complexMonomial_mul {S : Type*} (c d : Complex S) :
    complexMonomial c * complexMonomial d = complexMonomial (c + d) := by
  simp [complexMonomial, MvPolynomial.monomial_mul_monomial]

theorem complexMonomial_injective {S : Type*} :
    Function.Injective (complexMonomial (S := S)) := by
  intro c d h
  simpa [complexMonomial, MvPolynomial.monomial_eq_monomial_iff] using h

/-- The linear form of a net reaction is additive: composing reactions adds their linear forms in
the rational-coefficient algebra. -/
theorem reactionLinearForm_add {S : Type*} (r s : NetReaction S) :
    reactionLinearForm (compose r s) = reactionLinearForm r + reactionLinearForm s := by
  let term (i : S) (n : ℤ) : MvPolynomial S ℚ := (n : ℚ) • MvPolynomial.X i
  change (r + s).sum term = r.sum term + s.sum term
  apply Finsupp.sum_add_index'
  · intro i
    simp [term]
  · intro i n m
    simp [term, add_smul]

/-- The empty reaction has vanishing linear form. -/
theorem reactionLinearForm_zero (S : Type*) :
    reactionLinearForm (emptyReaction S) = 0 := by
  simp [reactionLinearForm, emptyReaction]

theorem compose_assoc {S : Type*} (r s t : NetReaction S) :
    compose (compose r s) t = compose r (compose s t) := by
  exact add_assoc r s t

theorem compose_empty_left {S : Type*} (r : NetReaction S) :
    compose (emptyReaction S) r = r := by
  exact zero_add r

theorem compose_empty_right {S : Type*} (r : NetReaction S) :
    compose r (emptyReaction S) = r := by
  exact add_zero r

theorem elementCount_add {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r s : NetReaction S) :
    elementCount elem (compose r s) = elementCount elem r + elementCount elem s := by
  funext e
  simp [elementCount, compose, mul_add, Finset.sum_add_distrib]

theorem elementCount_zero {E S : Type*} [Fintype S] (elem : E → S → ℤ) :
    elementCount elem (emptyReaction S) = 0 := by
  funext e
  simp [elementCount, emptyReaction]

theorem elementCount_neg {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) :
    elementCount elem (-r) = -elementCount elem r := by
  funext e
  simp [elementCount, Finset.sum_neg_distrib]

theorem reactionBalanced_iff {E S : Type*} [Fintype S] (elem : E → S → ℤ) (r : NetReaction S) :
    ReactionBalanced elem r ↔ ∀ e, ∑ s, elem e s * r s = 0 := by
  exact funext_iff

theorem reactionBalanced_compose {E S : Type*} [Fintype S] {elem : E → S → ℤ}
    {r s : NetReaction S} (hr : ReactionBalanced elem r) (hs : ReactionBalanced elem s) :
    ReactionBalanced elem (compose r s) := by
  change elementCount elem (compose r s) = 0
  rw [elementCount_add, hr, hs, add_zero]

theorem elementBalanced_iff_column_balanced {eps iota kappa : Type*} [Fintype iota]
    (E : Chemlib.Foundations.Stoichiometry.ElementMatrix eps iota)
    (S : Chemlib.Foundations.Stoichiometry.StoichMatrix iota kappa) :
    (∀ r, ReactionBalanced (fun e i => E e i) (columnReaction S r)) ↔
      Chemlib.Foundations.Stoichiometry.ElementBalanced E S := by
  simp only [reactionBalanced_iff]
  exact ⟨fun h e r => h r e, fun h r e => h e r⟩

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

open Chemlib.Foundations

variable {M S R : Type*} [Fintype S] [Fintype R] [StoichiometricSystem M S R]

/-- Signed change of a species for one reaction extent. -/
def columnAmount (model : M) (r : R) (i : S)
    (q : Quantity (base .amount)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq)
    ((⟨(columnReaction (StoichiometricSystem.ν model) r i : ℝ)⟩ : Quantity Dimensionless) * q)

/-- SI coordinate of the dimensional expression. -/
@[chemlib_simp] theorem columnAmount_value (model : M) (r : R) (i : S)
    (q : Quantity (base .amount)) :
    (columnAmount model r i q).value =
      (columnReaction (StoichiometricSystem.ν model) r i : ℝ) * q.value := rfl

/-- The same law in any coherent system of units. -/
@[chemlib_simp] theorem toUnits_columnAmount (u : UnitScale)
    (model : M) (r : R) (i : S)
    (q : Quantity (base .amount)) :
    toUnits u (columnAmount model r i q) =
      (columnReaction (StoichiometricSystem.ν model) r i : ℝ) * toUnits u q := by
  rw [columnAmount, toUnits_cast, toUnits_mul]
  simp only [Chemlib.Foundations.UnitSystems.toUnits, Dimensionless, dimScale_zero, div_one]

/-- Consecutive extents of one reaction contribute additively. -/
theorem columnAmount_add (model : M) (r : R) (i : S) (x y : Quantity (base .amount)) :
    (columnAmount model r i (x + y)).value =
      (columnAmount model r i x).value + (columnAmount model r i y).value := by
  rw [columnAmount_value, columnAmount_value, columnAmount_value, Quantity.add_value]
  chemlib_stoich

end

end

end Chemlib.Composition.StoichiometricMonoid
