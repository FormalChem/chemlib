/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Chemlib
import Chemlib.Composition.SymmetricMonoidalNetworks

/-! # Public chemistry APIs available through the root facade -/

namespace ChemlibTest.V27NewAPIs

open Chemlib Chemlib.Foundations Units Premises

example (s : ThermalState) (f : FaradayConstant) : 0 < s.R * s.T / f.F := by
  chemlib_pos

example : Pressure + MolarVolume = MolarEnergy := by chemlib_units

example (n F D δ cb : ℝ) :
    Electrochemistry.LimitingCurrent.current n F D δ cb cb = 0 := by
  chemlib_simp_all

example {M : Type*} [LinearTransportLaw M] (m : M) (x y : ℝ) :
    LinearTransportLaw.J m (x + y) = LinearTransportLaw.J m x + LinearTransportLaw.J m y :=
  LinearTransportLaw.flux_add m x y

example {M S R : Type*} [Fintype R] [StoichiometricSystem M S R]
    (m : M) (v : R → ℝ) (a : ℝ) :
    StoichiometricSystem.change m (a • v) = a • StoichiometricSystem.change m v :=
  StoichiometricSystem.change_smul m a v

open Kinetics ReversibleInterface

example (m : ReversibleFirstOrder.ReversibleFirstOrderModel) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ netFlux m (a, b) * affinity m (a, b) :=
  dissipation_nonneg m (a, b) (And.intro ha hb)

example {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (q : ReactionDiffusionMeasure.Flow Ω) (t : ℝ) : 0 ≤ q.entropy t :=
  q.entropy_nonneg t

open QuantumChemistry.Operators

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : DenselyDefinedSymmetricOp H) (x : A.domain) : ‖A.op x‖ ≤ A.graphNorm x :=
  A.norm_op_le_graphNorm x

example (t : ℝ) (ψ : Diagonal.Space) :
    ‖(Diagonal.group Diagonal.oscillator).U t ψ‖ = ‖ψ‖ :=
  (Diagonal.group Diagonal.oscillator).norm_eq t ψ

open Thermodynamics.ThermodynamicManifold

example (x : Plane) : idealGas.P x * idealGas.V x = idealGas.T x := idealGas_law x

open Structure.ConfigurationManifold

example (V : ℝ) (n : ℕ) : (torsion V n).Critical 0 :=
  torsion_critical V n 0 (by simp)

open StatisticalMechanics.ThermodynamicLimit.DimerGas

example (μ : ℝ) : (gas 0 le_rfl μ).density = Real.log (1 + Real.exp μ) :=
  independent_pressure μ

open Bridges.KineticsSurfaceBridge

example (s : ThermalState) (A : Quantity Frequency) (E : Quantity MolarEnergy)
    (B : Quantity InversePressure) (H : Quantity MolarEnergy) (p : Quantity Pressure)
    (ha : 0 < A.value) (hb : 0 < B.value) (hp : 0 < p.value) :
    0 < turnover s A E B H p :=
  (turnover_bounds s E H ha hb hp).1

section

open CategoryTheory Chemlib.Composition.SymmetricMonoidalNetworks
open scoped MonoidalCategory

variable {X Y Z W : OpenNetCat}

example (N : Cospan X Y) (M : Cospan Y Z) :
    ((arrow N : X ⟶ Y) ≫ (arrow M : Y ⟶ Z) : X ⟶ Z) = arrow (serial N M) := rfl

example (N : Cospan X Y) (M : Cospan Z W) :
    ((arrow N : X ⟶ Y) ⊗ₘ (arrow M : Z ⟶ W) : X ⊗ Z ⟶ Y ⊗ W) =
      arrow (parallel N M) := rfl

example (f : X → Y) : forward f = arrow (bare f id) := rfl
example (f : X → Y) : backward f = arrow (bare id f) := rfl

example : (α_ X Y Z).hom = forward (Equiv.sumAssoc X Y Z) := rfl
example : (λ_ X).hom = forward (Equiv.emptySum Empty X) := rfl
example : (ρ_ X).hom = forward (Equiv.sumEmpty X Empty) := rfl
example : (β_ X Y).hom = forward (Equiv.sumComm X Y) := rfl

end

end ChemlibTest.V27NewAPIs
