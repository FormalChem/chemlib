module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Kinetics.ReactionNetworkClass
public import Chemlib.Dynamics.Brusselator
public import Chemlib.Dynamics.LotkaVolterra
public import Chemlib.ChemicalEngineering.ConsecutiveReactions
public import Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood
public import Chemlib.SurfaceAndCatalysis.EleyRideal

/-!
# Series reactions, open systems and reactions on occupied sites
-/

@[expose] public section

noncomputable section

namespace Chemlib.Bridges

open Kinetics Kinetics.ReactionNetworkSystem Dynamics SurfaceAndCatalysis

/-- Series conversion A → B → C. -/
structure ConsecutiveSeriesNetwork where
  /-- First rate. -/
  k₁ : ℝ
  /-- Second rate. -/
  k₂ : ℝ
  /-- Positive first coefficient. -/
  first : 0 < k₁
  /-- Positive second coefficient. -/
  second : 0 < k₂

instance ConsecutiveSeriesNetwork.system :
    ReactionNetworkSystem ConsecutiveSeriesNetwork (Fin 3) where
  complexCount _ := 3
  reactionCount _ := 2
  toNetwork _ :=
    { complexVec := ![![1, 0, 0],
        ![0, 1, 0],
        ![0, 0, 1]]
      source := ![0, 1]
      target := ![1, 2] }
  rateConst n := ![n.k₁, n.k₂]
  rateConst_pos n i := by
    fin_cases i
    · exact n.first
    · exact n.second

open ChemicalEngineering.ConsecutiveReactions in
/-- Series production agrees with the three batch balances. -/
theorem ConsecutiveSeriesNetwork.flux (n : ConsecutiveSeriesNetwork) (x : Fin 3 → ℝ) :
    netFlux n x = balances n.k₁ n.k₂ x := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.sum_univ_succ, Fin.prod_univ_succ, ReactionNetwork.rxnVec,
      balances]
  ring

/-- The feed and sink are external reservoirs. -/
structure BrusselatorNetwork where
  /-- Fixed feed parameters. -/
  m : Brusselator.ModelAssumptions

instance BrusselatorNetwork.system :
    ReactionNetworkSystem BrusselatorNetwork (Fin 2) where
  complexCount _ := 5
  reactionCount _ := 4
  toNetwork _ :=
    { complexVec := ![![0, 0],
        ![1, 0],
        ![0, 1],
        ![2, 1],
        ![3, 0]]
      source := ![0, 1, 3, 1]
      target := ![1, 2, 4, 0] }
  rateConst n := ![n.m.A, n.m.B, 1, 1]
  rateConst_pos n i := by
    fin_cases i
    · exact n.m.A_pos
    · exact n.m.B_pos
    · exact one_pos
    · exact one_pos

/-- The four channels recover the complete nonlinear Brusselator field. -/
theorem BrusselatorNetwork.flux (n : BrusselatorNetwork) (x : Fin 2 → ℝ) :
    netFlux n x = Brusselator.field n.m.A n.m.B x := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.sum_univ_succ, Fin.prod_univ_succ, ReactionNetwork.rxnVec,
      Brusselator.field] <;> ring

/-- Separate predation and recruitment channels allow independent rates. -/
structure LotkaVolterraNetwork where
  /-- Growth, loss, mortality and recruitment. -/
  p : LotkaVolterra.Rates

instance LotkaVolterraNetwork.system :
    ReactionNetworkSystem LotkaVolterraNetwork (Fin 2) where
  complexCount _ := 6
  reactionCount _ := 4
  toNetwork _ :=
    { complexVec := ![![1, 0],
        ![2, 0],
        ![1, 1],
        ![0, 1],
        ![1, 2],
        ![0, 0]]
      source := ![0, 2, 2, 3]
      target := ![1, 3, 4, 5] }
  rateConst n := ![n.p.α, n.p.β, n.p.δ, n.p.γ]
  rateConst_pos n i := by
    fin_cases i
    · exact n.p.hα
    · exact n.p.hβ
    · exact n.p.hδ
    · exact n.p.hγ

/-- Coordinate conversion to the predator-prey plane. -/
theorem LotkaVolterraNetwork.flux (n : LotkaVolterraNetwork) (x : Fin 2 → ℝ) :
    netFlux n x = ![(LotkaVolterra.field n.p (x 0, x 1)).1,
      (LotkaVolterra.field n.p (x 0, x 1)).2] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, reactionCount, toNetwork, rateConst,
      Fin.sum_univ_succ, Fin.prod_univ_succ, ReactionNetwork.rxnVec,
      LotkaVolterra.field] <;> ring

/-- A, B, vacancy, A*, B*. Products leave two vacant sites. -/
structure LangmuirHinshelwoodNetwork where
  /-- Adsorption coefficient of A. -/
  a : ℝ
  /-- Desorption coefficient of A. -/
  d : ℝ
  /-- Reaction coefficient. -/
  k : ℝ
  /-- Positive adsorption. -/
  ha : 0 < a
  /-- Positive desorption. -/
  hd : 0 < d
  /-- Positive reaction. -/
  hk : 0 < k
  /-- Adsorption coefficient of B. -/
  b : ℝ
  /-- Desorption coefficient of B. -/
  e : ℝ
  /-- Positive B adsorption. -/
  hb : 0 < b
  /-- Positive B desorption. -/
  he : 0 < e

instance LangmuirHinshelwoodNetwork.system :
    ReactionNetworkSystem LangmuirHinshelwoodNetwork (Fin 5) where
  complexCount _ := 6
  reactionCount _ := 5
  toNetwork _ :=
    { complexVec := ![![1, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0],
        ![0, 1, 1, 0, 0],
        ![0, 0, 0, 0, 1],
        ![0, 0, 0, 1, 1],
        ![0, 0, 2, 0, 0]]
      source := ![0, 1, 2, 3, 4]
      target := ![1, 0, 3, 2, 5] }
  rateConst n := ![n.a, n.d, n.b, n.e, n.k]
  rateConst_pos n i := by
    fin_cases i
    · exact n.ha
    · exact n.hd
    · exact n.hb
    · exact n.he
    · exact n.hk

namespace LangmuirHinshelwoodNetwork

variable (n : LangmuirHinshelwoodNetwork) (x : Fin 5 → ℝ)

/-- Adsorption quasi-equilibrium balances only the two reversible adsorption pairs. -/
def adsorptionEquilibrium : Prop :=
  massActionFlux n x 0 = massActionFlux n x 1 ∧ massActionFlux n x 2 = massActionFlux n x 3

/-- With normalized sites and gas activities as pressures, channel four gives the rate. -/
theorem flux (hs : x 3 + x 4 + x 2 = 1) (h : n.adsorptionEquilibrium x) :
    massActionFlux n x 4 =
      LangmuirHinshelwood.rate n.k (n.a / n.d) (n.b / n.e) (x 0) (x 1) := by
  rw [LangmuirHinshelwood.rate_eq]
  simp only [adsorptionEquilibrium, massActionFlux, rateConst, Fin.isValue,
    Matrix.cons_val_zero, toNetwork, Matrix.cons_val', Matrix.cons_val_fin_one,
    Fin.prod_univ_succ, pow_one, Matrix.cons_val_succ, Fin.succ_zero_eq_one, pow_zero,
    Fin.succ_one_eq_two, Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_const_one, mul_one, one_mul, ← mul_assoc, Matrix.cons_val_one,
    Matrix.cons_val, Finset.prod_singleton] at h ⊢
  apply LangmuirHinshelwood.rate_eq_of_siteBalance (ka := ![n.a, n.b]) (kd := ![n.d, n.e])
    (theta := ![x 3, x 4]) (vacancy := x 2) (p := ![x 0, x 1])
  · intro i
    fin_cases i
    · exact n.hd.ne'
    · exact n.he.ne'
  · simpa [Fin.sum_univ_two] using hs
  · intro i
    fin_cases i
    · exact h.1
    · exact h.2

end LangmuirHinshelwoodNetwork

/-- A, B, vacancy, A*. Incoming B reacts directly with adsorbed A. -/
structure EleyRidealNetwork where
  /-- Adsorption coefficient of A. -/
  a : ℝ
  /-- Desorption coefficient of A. -/
  d : ℝ
  /-- Reaction coefficient. -/
  k : ℝ
  /-- Positive adsorption. -/
  ha : 0 < a
  /-- Positive desorption. -/
  hd : 0 < d
  /-- Positive reaction. -/
  hk : 0 < k

instance EleyRidealNetwork.system :
    ReactionNetworkSystem EleyRidealNetwork (Fin 4) where
  complexCount _ := 4
  reactionCount _ := 3
  toNetwork _ :=
    { complexVec := ![![1, 0, 1, 0],
        ![0, 0, 0, 1],
        ![0, 1, 0, 1],
        ![0, 0, 1, 0]]
      source := ![0, 1, 2]
      target := ![1, 0, 3] }
  rateConst n := ![n.a, n.d, n.k]
  rateConst_pos n i := by
    fin_cases i
    · exact n.ha
    · exact n.hd
    · exact n.hk

namespace EleyRidealNetwork

variable (n : EleyRidealNetwork) (x : Fin 4 → ℝ)

/-- Adsorption quasi-equilibrium excludes the gas-surface reaction channel. -/
def adsorptionEquilibrium : Prop := massActionFlux n x 0 = massActionFlux n x 1

/-- The gas-surface channel is first order in gas B at adsorption quasi-equilibrium. -/
theorem flux (hs : x 3 + x 2 = 1) (h : n.adsorptionEquilibrium x) :
    massActionFlux n x 2 = EleyRideal.rate n.k (n.a / n.d) (x 0) (x 1) := by
  simp only [adsorptionEquilibrium, massActionFlux, rateConst, Fin.isValue,
    Matrix.cons_val_zero, toNetwork, Matrix.cons_val', Matrix.cons_val_fin_one,
    Fin.prod_univ_succ, pow_one, Matrix.cons_val_succ, Fin.succ_zero_eq_one, pow_zero,
    Fin.succ_one_eq_two, Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_const_one, mul_one, one_mul, ← mul_assoc, Matrix.cons_val_one,
    Matrix.cons_val, Finset.prod_singleton] at h ⊢
  rw [LangmuirIsotherm.coverage_eq_of_site_balance n.hd.ne' hs h]
  unfold EleyRideal.rate LangmuirIsotherm.langmuirK
  ring

end EleyRidealNetwork

namespace NetworkRates

variable {N S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem N S]
  (n : N) (x : S → ℝ) (i j : Fin (reactionCount n))

/-- Ratio of positive channel fluxes. -/
theorem ratio_pos (hx : IsPos x) : 0 < massActionFlux n x i / massActionFlux n x j :=
  div_pos (massActionFlux_pos n hx i) (massActionFlux_pos n hx j)

/-- Equality of two rates can be checked with a dimensionless ratio. -/
theorem balance_iff (hx : IsPos x) :
    massActionFlux n x i / massActionFlux n x j = 1 ↔
      massActionFlux n x i = massActionFlux n x j :=
  div_eq_one_iff_eq (massActionFlux_pos n hx j).ne'

/-- Branches from a common source have the same concentration factor. -/
theorem branch_cross (h : (toNetwork n).source i = (toNetwork n).source j) :
    massActionFlux n x i * rateConst n j = massActionFlux n x j * rateConst n i := by
  unfold massActionFlux
  rw [h]
  ring

/-- The branching ratio is independent of positive activities. -/
theorem branch_ratio (hx : IsPos x) (h : (toNetwork n).source i = (toNetwork n).source j) :
    massActionFlux n x i / massActionFlux n x j = rateConst n i / rateConst n j := by
  apply (div_eq_div_iff (massActionFlux_pos n hx j).ne' (rateConst_pos n j).ne').mpr
  rw [branch_cross n x i j h, mul_comm]

/-- Balanced opposing channels cancel in the species velocity. -/
theorem pair_cancel (h : massActionFlux n x i = massActionFlux n x j)
    (hv : (toNetwork n).rxnVec i = -(toNetwork n).rxnVec j) :
    massActionFlux n x i • (toNetwork n).rxnVec i +
      massActionFlux n x j • (toNetwork n).rxnVec j = 0 := by
  simp [h, hv]

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Extent accumulated at a frozen channel flux in a well-mixed volume. -/
def channelExtent (v : Quantity Volume) (dt : Quantity (base .time)) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((⟨massActionFlux n x i⟩ : Quantity ReactionRate) * v * dt)

/-- Converting a frozen-rate extent uses the same volume and time scales. -/
@[chemlib_simp] theorem channelExtent_units (u : UnitScale) (v : Quantity Volume)
    (dt : Quantity (base .time)) :
    toUnits u (channelExtent n x i v dt) =
      toUnits u (⟨massActionFlux n x i⟩ : Quantity ReactionRate) * toUnits u v * toUnits u dt := by
  unfold channelExtent
  chemlib_units

/-- Common-source branching fixes the extent ratio for any positive exposure. -/
theorem extent_ratio (u : UnitScale) (v : Quantity Volume) (dt : Quantity (base .time))
    (hv : 0 < v.value) (ht : 0 < dt.value) (hx : IsPos x)
    (h : (toNetwork n).source i = (toNetwork n).source j) :
    toUnits u (channelExtent n x i v dt) / toUnits u (channelExtent n x j v dt) =
      rateConst n i / rateConst n j := by
  rw [dimensionless_ratio_unit_invariant]
  simp only [channelExtent, Quantity.cast_value, Quantity.mul_value,
    mul_div_mul_right _ _ ht.ne', mul_div_mul_right _ _ hv.ne', branch_ratio n x i j hx h]

end NetworkRates

end Chemlib.Bridges
