/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.Kinetics.StoichCore
public import Chemlib.Kinetics.StoichiometryBridge
public import Chemlib.Thermodynamics.StoichiometryBridge
public import Chemlib.Composition.StoichiometricMonoid
public import Chemlib.Composition.PetriNet

/-!
# Reaction networks with reservoir and electron exchange

## ModelAssumptions

- **Premise structure**: Each reaction has a pair of finite complexes, a signed
  reservoir column and an integer electron coefficient.
- **Physical idealizations**: Reservoir exchange and electron transfer share the
  internal reaction flux. The prescribed rates depend only on internal concentrations.
- **Validity regime**: Full conservation requires balance across all three blocks.
  The reversible rate law has positive coefficients and is positive in each
  direction on the positive orthant.
- **Failure modes**: With exchange, internal quantities can change even when the
  full system conserves them. A signed column alone cannot establish enablement.
- **Regime-independent results**: Integer columns agree across network, multiset
  and Petri representations without any kinetic or balance assumption.
-/

@[expose] public section

namespace Chemlib.Kinetics.OpenStoichiometryBridge

open Chemlib.Foundations Chemlib.Composition Matrix
open Chemlib.Thermodynamics (OpenStoichiometry PositiveKinetics)
open Chemlib.Thermodynamics.StoichiometryBridge
open StoichCore StoichiometryBridge

variable {S C R Y ε : Type*} [Fintype S] [Fintype C] [Fintype R] [Fintype Y]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

theorem netStoichMatrix_eq_intStoich :
    netStoichMatrix N = Matrix.of (intStoich N) := rfl

theorem netStoichMatrix_apply (s : S) (r : R) :
    netStoichMatrix N s r = intStoich N s r := rfl

theorem castReal_intStoich_col_eq_rxnVec (r : R) :
    (Stoichiometry.castReal (Matrix.of (intStoich N))).col r = N.rxnVec r :=
  castReal_netStoichMatrix_col_eq_rxnVec N r

variable (nuY : Y → R → ℤ) (nuElectron : R → ℤ)

/-- Extend the internal network by signed exchange rows on the same reactions. -/
def toOpenStoichWithReservoir : OpenStoichiometry S Y R :=
  ⟨intStoich N, nuY, nuElectron⟩

theorem toOpenStoichWithReservoir_empty (rows : PEmpty.{1} → R → ℤ) :
    toOpenStoichWithReservoir N rows 0 = toOpenStoich N := by
  have h : rows = fun e _ => PEmpty.elim e := funext fun e => PEmpty.elim e
  rw [h]
  rfl

theorem vectorField_eq_internal_mulVec (K : PositiveKinetics S R) (x : S → ℝ) :
    (toOpenStoichWithReservoir N nuY nuElectron).vectorField K x =
      Stoichiometry.castReal (netStoichMatrix N) *ᵥ K.netFlux x := rfl

theorem reversibleMassAction_vectorField_apply (kf kr : Rates R)
    (hkf : PosRates kf) (hkr : PosRates kr) (x : S → ℝ) (i : S) :
    (toOpenStoichWithReservoir N nuY nuElectron).vectorField
      (reversibleMassActionKinetics N kf kr hkf hkr) x i =
      ∑ r, (kf r * monomial (N.complexVec (N.source r)) x -
        kr r * monomial (N.complexVec (N.target r)) x) * N.rxnVec r i :=
  StoichCore.reversibleMassAction_vectorField_apply N kf kr hkf hkr x i

variable {E : Matrix ε (S ⊕ (Y ⊕ Unit)) ℤ}

theorem full_element_conservation
    (h : Stoichiometry.ElementBalanced E
      (openFullMatrix (toOpenStoichWithReservoir N nuY nuElectron))) (v : R → ℝ) :
    Stoichiometry.castReal E *ᵥ
      (Stoichiometry.castReal (openFullMatrix (toOpenStoichWithReservoir N nuY nuElectron))
        *ᵥ v) = 0 :=
  openSystem_full_element_conservation _ h v

theorem internal_conservation_of_closed
    (h : Stoichiometry.ElementBalanced E
      (openFullMatrix (toOpenStoichWithReservoir N nuY nuElectron)))
    (hy : nuY = 0) (he : nuElectron = 0) :
    Stoichiometry.ElementBalanced (fun e s => E e (.inl s)) (netStoichMatrix N) :=
  internal_conservation_of_closed_reservoir_and_electron _ h hy he

/-- The finitely supported signed multiset of one reaction. -/
noncomputable def toNetReaction (r : R) : StoichiometricMonoid.NetReaction S :=
  StoichiometricMonoid.columnReaction (netStoichMatrix N) r

theorem toNetReaction_apply (r : R) (s : S) :
    toNetReaction N r s = intStoich N s r := rfl

theorem petri_incidence_eq_netStoichMatrix :
    PetriNet.incidence (PetriNet.ofReactionNetwork N) = netStoichMatrix N := rfl

theorem petri_netChange_eq_toNetReaction {m n : PetriNet.Marking S} {r : R}
    (h : PetriNet.Fire (PetriNet.ofReactionNetwork N) m r n) :
    PetriNet.signedMarking n - PetriNet.signedMarking m = ⇑(toNetReaction N r) := by
  rw [PetriNet.fire_state h, add_sub_cancel_left]
  rfl

/-- Consuming one internal molecule produces one reservoir ion and one electron.
The two rows track material and charge, respectively. -/
theorem openNetwork_bridge_witness :
    ∃ (net : ReactionNetwork Unit (Fin 2) Unit)
      (E : Matrix (Fin 2) (Unit ⊕ (Unit ⊕ Unit)) ℤ),
      let M := toOpenStoichWithReservoir net (fun _ _ => 1) (fun _ => 1)
      M.nuX () () = -1 ∧ M.nuY () () = 1 ∧ M.nuElectron () = 1 ∧
      toNetReaction net () () = -1 ∧
      PetriNet.incidence (PetriNet.ofReactionNetwork net) () () = -1 ∧
      E 0 (.inl ()) = 1 ∧ E 1 (.inr (.inr ())) = -1 ∧
      Stoichiometry.ElementBalanced E (openFullMatrix M) ∧
      ∀ v : Unit → ℝ,
        Stoichiometry.castReal E *ᵥ (Stoichiometry.castReal (openFullMatrix M) *ᵥ v) = 0 := by
  let net : ReactionNetwork Unit (Fin 2) Unit :=
    ⟨![fun _ => 1, fun _ => 0], fun _ => 0, fun _ => 1⟩
  let M := toOpenStoichWithReservoir net (fun _ : Unit => fun _ => 1) (fun _ => 1)
  let E : Matrix (Fin 2) (Unit ⊕ (Unit ⊕ Unit)) ℤ :=
    of fun i => Sum.elim (fun _ => ![1, 0] i)
      (Sum.elim (fun _ => ![1, 1] i) (fun _ => ![0, -1] i))
  have hb : Stoichiometry.ElementBalanced E (openFullMatrix M) := by
    intro e r
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change ![1, 0] e * (-1 : ℤ) + (![1, 1] e * (1 : ℤ) + ![0, -1] e * (1 : ℤ)) = 0
    revert e
    decide
  exact ⟨net, E, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, openSystem_full_element_conservation M hb⟩

end Chemlib.Kinetics.OpenStoichiometryBridge

namespace Chemlib.Kinetics.OpenStoichiometryBridge

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Reservoir exchange at a signed reaction extent. -/
noncomputable def reservoirChange {Y R : Type*} (rows : Y → R → ℤ) (y : Y) (j : R)
    (ξ : Quantity (base .amount)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((⟨rows y j⟩ : Quantity Dimensionless) * ξ)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem reservoirChange_value {Y R : Type*} (rows : Y → R → ℤ) (y : Y) (j : R)
    (ξ : Quantity (base .amount)) :
    (reservoirChange rows y j ξ).value =
      rows y j * ξ.value := by
  unfold reservoirChange
  chemlib_units

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_reservoirChange (u : UnitScale)
    {Y R : Type*} (rows : Y → R → ℤ) (y : Y) (j : R)
    (ξ : Quantity (base .amount)) :
    toUnits u (reservoirChange rows y j ξ) =
      toUnits u (⟨rows y j⟩ : Quantity Dimensionless) * toUnits u ξ := by
  unfold reservoirChange
  rw [toUnits_cast, toUnits_mul]

/-- The reservoir amount is independent of the electron column. -/
theorem reservoirChange_open {S C R Y : Type*} [Fintype S] [Fintype C] [Fintype R] [Fintype Y]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (G : ReactionNetwork S C R)
    (rows : Y → R → ℤ) (e : R → ℤ) (y : Y) (j : R) (ξ : Quantity (base .amount)) :
    reservoirChange (toOpenStoichWithReservoir G rows e).nuY y j ξ =
      reservoirChange rows y j ξ := rfl

end Chemlib.Kinetics.OpenStoichiometryBridge
