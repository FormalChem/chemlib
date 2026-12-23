/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.ChemicalEngineering.ConversionSelectivity
import Chemlib.Composition.OpenNetworks
import Chemlib.Composition.PetriNet
import Chemlib.Kinetics.MassAction
import Chemlib.Kinetics.StoichiometryBridge
import Chemlib.Thermodynamics.StoichiometryBridge

/-!
# Species balances from integer stoichiometry

## Physical scope

Columns describe signed net changes. Real fluxes need not be realizable firing counts.
A trajectory conserves a weighted sum only when its entire velocity is accounted for.
The cycle identity assumes a single enthalpy value for each species across all reactions.
-/

noncomputable section

namespace Chemlib.Foundations

open Stoichiometry Matrix

/-- A model whose species change is the linear combination of its reaction columns. -/
class StoichiometricSystem (M : Type*) (S R : outParam Type*) [Fintype R] where
  /-- Signed species counts per reaction. -/
  ν : M → Matrix S R ℤ
  /-- Species change for given extents or rates. -/
  change : M → (R → ℝ) → S → ℝ
  /-- The model agrees with its integer balance. -/
  balance : ∀ m v, change m v = (castReal (ν m)).mulVec v

namespace StoichiometricSystem

variable {M S R : Type*} [Fintype R] [StoichiometricSystem M S R] (m : M)

/-- Independent changes add. -/
theorem change_add (v u : R → ℝ) : change m (v + u) = change m v + change m u := by
  simp only [balance, mulVec_add]

/-- Rescaling all extents rescales the change. -/
theorem change_smul (a : ℝ) (v : R → ℝ) : change m (a • v) = a • change m v := by
  simp only [balance, mulVec_smul]

/-- Zero flux gives zero change. -/
theorem change_zero : change m 0 = 0 := by simp [balance]

/-- Every change belongs to the column space. -/
theorem change_mem_stoichSubspace (v : R → ℝ) :
    change m v ∈ stoichSubspace (castReal (ν m)) :=
  ⟨v, (balance m v).symm⟩

/-- Reindexing columns and fluxes together preserves the species balance. -/
theorem change_relabel {T : Type*} [Fintype T] (e : T ≃ R) (v : R → ℝ) :
    (castReal ((ν m).submatrix id e)).mulVec (v ∘ e) = change m v := by
  rw [balance]
  funext i
  exact e.sum_comp (fun r => (ν m i r : ℝ) * v r)

variable [Fintype S]

/-- Left null vectors annihilate all allowed changes. -/
theorem conserved {w : S → ℝ} (hw : w ∈ conservationSubspace (castReal (ν m)))
    (v : R → ℝ) : dotProduct w (change m v) = 0 :=
  dotProduct_eq_zero_of_mem_conservationSubspace hw (change_mem_stoichSubspace m v)

/-- A conserved weight gives a first integral along any solution of the balance. -/
theorem conservation_on_trajectory {w : S → ℝ}
    (hw : w ∈ conservationSubspace (castReal (ν m)))
    (x : ℝ → S → ℝ) (v : ℝ → R → ℝ)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (change m (v t) i) t) (t t₀ : ℝ) :
    dotProduct w (x t) = dotProduct w (x t₀) := by
  have hd (u : ℝ) : HasDerivAt (fun s => dotProduct w (x s)) 0 u := by
    rw [← conserved m hw (v u)]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hx u i).const_mul (w i)
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t t₀

/-- Hess's law for a cycle with zero net species change. -/
theorem cycle_enthalpy_zero (h : S → ℝ) {v : R → ℝ}
    (hv : (castReal (ν m)).mulVec v = 0) :
    dotProduct (fun r => dotProduct (fun i => (ν m i r : ℝ)) h) v = 0 := by
  change ((castReal (ν m))ᵀ *ᵥ h) ⬝ᵥ v = 0
  rw [mulVec_transpose, ← dotProduct_mulVec, hv, dotProduct_zero]

section Kinetics

open Chemlib.Kinetics

variable {C : Type*} [Fintype C] [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- Reaction network with rates supplied separately. -/
structure KineticStoich (S C R : Type*) [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] where
  /-- Complexes and reaction endpoints. -/
  network : ReactionNetwork S C R

instance instKineticStoich : StoichiometricSystem (KineticStoich S C R) S R where
  ν a := StoichiometryBridge.netStoichMatrix a.network
  change a := (castReal (StoichiometryBridge.netStoichMatrix a.network)).mulVec
  balance _ _ := rfl

variable (N : ReactionNetwork S C R)

/-- The source monomials recover the network's mass-action vector field. -/
theorem change_massAction (k : Rates R) (x : S → ℝ) :
    change (KineticStoich.mk N) (fun r => k r * monomial (N.complexVec (N.source r)) x) =
      N.massActionVF k x := by
  funext i
  rw [balance, N.massActionVF_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm]
  exact congrArg (fun y : S → ℝ => k r * monomial (N.complexVec (N.source r)) x * y i)
    (StoichiometryBridge.castReal_netStoichMatrix_col_eq_rxnVec N r)

/-- A mass-action solution preserves every left null weight of the integer network. -/
theorem massAction_conservation (k : Rates R) {w : S → ℝ}
    (hw : w ∈ conservationSubspace (castReal (StoichiometryBridge.netStoichMatrix N)))
    (x : ℝ → S → ℝ) (hx : ∀ t i, HasDerivAt (fun s => x s i) (N.massActionVF k (x t) i) t)
    (t t₀ : ℝ) : dotProduct w (x t) = dotProduct w (x t₀) := by
  refine conservation_on_trajectory (KineticStoich.mk N) hw x
    (fun u r => k r * monomial (N.complexVec (N.source r)) (x u)) ?_ t t₀
  intro u i
  rw [change_massAction]
  exact hx u i

end Kinetics

open Chemlib.Composition

/-- A Petri net viewed through its signed incidence matrix. -/
structure PetriStoich (P T : Type*) [Fintype P] [Fintype T] where
  /-- Input and output multiplicities. -/
  net : PetriNet.Net P T

instance instPetriStoich : StoichiometricSystem (PetriStoich S R) S R where
  ν a := PetriNet.incidence a.net
  change a := (castReal (PetriNet.incidence a.net)).mulVec
  balance _ _ := rfl

/-- The real balance extends the integer Petri state equation. -/
theorem change_petri (N : PetriNet.Net S R) (v : R → ℤ) :
    change (PetriStoich.mk N) (fun r => (v r : ℝ)) =
      fun i => ((PetriNet.incidence N).mulVec v i : ℝ) := by
  rw [balance]
  funext i
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  rfl

universe u

variable {X Y : Type u}

/-- A fixed open network with its own place and transition types. -/
structure OpenNetworkStoich (N : OpenNetworks.Network X Y) where

instance instOpenNetworkStoich {N : OpenNetworks.Network X Y} [Fintype N.Transition] :
    StoichiometricSystem (OpenNetworkStoich N) N.Place N.Transition where
  ν _ := Matrix.of fun i r => (N.stoich .output r i : ℤ) - N.stoich .input r i
  change _ v i := ∑ r, ((N.stoich .output r i : ℝ) - N.stoich .input r i) * v r
  balance _ v := by
    funext i
    simp [castReal, mulVec, dotProduct]

/-- Each transition adds its outputs and consumes its inputs. -/
theorem change_openNetwork (N : OpenNetworks.Network X Y) [Fintype N.Transition]
    (v : N.Transition → ℝ) (i : N.Place) :
    change (OpenNetworkStoich.mk (N := N)) v i =
      ∑ r, ((N.stoich .output r i : ℝ) - N.stoich .input r i) * v r := rfl

section Internal

open Chemlib.Thermodynamics

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Only the internal block is tracked. Reservoir and electron exchange are excluded,
so conservation for the full system need not hold for this projection. -/
structure InternalOpenStoich (A B R : Type*) [Fintype A] [Fintype B] [Fintype R] where
  /-- Full stoichiometry including external exchange. -/
  system : OpenStoichiometry A B R

instance instInternalOpenStoich : StoichiometricSystem (InternalOpenStoich A B R) A R where
  ν a := StoichiometryBridge.openInternalMatrix a.system
  change a := blockFlux a.system.nuX
  balance a v := (StoichiometryBridge.internal_mulVec_eq_blockFlux a.system v).symm

/-- Internal rates coincide with the thermodynamic block flux. -/
theorem change_internal (N : OpenStoichiometry A B R) (v : R → ℝ) :
    change (InternalOpenStoich.mk N) v = blockFlux N.nuX v := rfl

end Internal

open Chemlib.ChemicalEngineering.ConversionSelectivity

/-- Two reaction layouts for a feed and two products. -/
inductive ReactorStoich
  /-- Both channels consume feed. -/
  | parallel
  /-- The second channel consumes the intermediate. -/
  | series

/-- Integer columns of the selected reactor layout. -/
def ReactorStoich.matrix : ReactorStoich → Matrix (Fin 3) (Fin 2) ℤ
  | .parallel => parallelStoich
  | .series => seriesStoich

instance instReactorStoich : StoichiometricSystem ReactorStoich (Fin 3) (Fin 2) where
  ν := ReactorStoich.matrix
  change a := (castReal a.matrix).mulVec
  balance _ _ := rfl

/-- Adding the parallel changes to the feed gives the parallel outlet. -/
theorem parallel_outlet (feed : ℝ) (v : Fin 2 → ℝ) :
    ![feed, 0, 0] + change ReactorStoich.parallel v = outlet feed parallelStoich v := rfl

/-- Adding the successive changes to the feed gives the series outlet. -/
theorem series_outlet (feed : ℝ) (v : Fin 2 → ℝ) :
    ![feed, 0, 0] + change ReactorStoich.series v = outlet feed seriesStoich v := rfl

end StoichiometricSystem

end Chemlib.Foundations
