/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.PointGroupOperations
public import Chemlib.ComputationalChemistry.Equivariance
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cartesian representations of molecular point groups

## Physical scope

The real action describes polar vectors, including forces. Its complexification acts
on complex amplitudes. Both actions exist for arbitrary subgroups of O(3). Finite
character orthogonality requires `[Fintype G]`. Linear molecules can have continuous
stabilizers. Inversion belongs to the chosen group only when explicitly present.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Structure.PointGroupRepresentation

open Matrix PointGroupOperations
open Chemlib.ComputationalChemistry.Equivariance
open scoped RealInnerProductSpace

/-- The polar-vector representation in real Cartesian coordinates. -/
def cartesianRepReal (G : Subgroup O3) : Representation ℝ G Vec3 where
  toFun g := g.val.val.toLin'
  map_one' := Matrix.toLin'_one
  map_mul' g h := Matrix.toLin'_mul g.val.val h.val.val

/-- The same Cartesian matrices acting linearly on complex amplitudes. -/
def cartesianRepComplex (G : Subgroup O3) : Representation ℂ G (Fin 3 → ℂ) where
  toFun g := (Complex.ofRealHom.mapMatrix g.val.val).toLin'
  map_one' := by
    change (Complex.ofRealHom.mapMatrix (1 : Mat3)).toLin' = _
    rw [map_one, Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    change (Complex.ofRealHom.mapMatrix (g.val.val * h.val.val)).toLin' = _
    rw [map_mul, Matrix.toLin'_mul]
    rfl

variable (G : Subgroup O3) (g : G)

/-- The real character is the trace of the physical operation. -/
theorem cartesianRepReal_character : (cartesianRepReal G).character g = g.val.val.trace :=
  Matrix.trace_toLin'_eq _

/-- Complexification preserves the Cartesian character. -/
theorem cartesianRepComplex_character :
    (cartesianRepComplex G).character g = (g.val.val.trace : ℂ) := by
  change LinearMap.trace ℂ _ (g.val.val.map Complex.ofRealHom).toLin' = _
  rw [Matrix.trace_toLin'_eq]
  exact (AddMonoidHom.map_trace Complex.ofRealHom _).symm

/-- A rotation contributes one axial and two transverse components. -/
theorem character_rotation {u : Vec3} (hu : UnitAxis u) (θ : ℝ)
    (hg : g.val.val = rotation u θ) :
    (cartesianRepReal G).character g = 1 + 2 * Real.cos θ := by
  rw [cartesianRepReal_character, hg, trace_rotation hu]

/-- A mirror fixes two coordinates and reverses one. -/
theorem character_reflection {u : Vec3} (hu : UnitAxis u) (hg : g.val.val = reflection u) :
    (cartesianRepReal G).character g = 1 := by
  rw [cartesianRepReal_character, hg, trace_reflection hu]

/-- Inversion reverses all three Cartesian coordinates. -/
theorem character_inversion (hg : g.val.val = inversion) :
    (cartesianRepReal G).character g = -3 := by
  rw [cartesianRepReal_character, hg, trace_inversion]

/-- Orthogonal action with the Euclidean metric on both domain and range. -/
def euclideanAction (Q : O3) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Q.val *ᵥ x.ofLp)

/-- Orthogonal operations preserve the real inner product. -/
theorem euclideanAction_inner (Q : O3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclideanAction Q x, euclideanAction Q y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact orthogonal_preserves_dot Q y.ofLp x.ofLp

/-- Orthogonal operations preserve the Euclidean norm. -/
theorem euclideanAction_norm (Q : O3) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖euclideanAction Q x‖ = ‖x‖ :=
  orthogonal_preserves_norm Q x.ofLp

/-- Forces derived from an orthogonally invariant potential transform as polar vectors. -/
theorem force_cartesian_equivariant {N : Type*} [Finite N] [DecidableEq N]
    {V : Config N → ℝ} {r : Config N} (inv : IsO3Invariant V)
    (hV : DifferentiableAt ℝ V r) (i : N) :
    force V (fun j => cartesianRepReal G g (r j)) i = cartesianRepReal G g (force V r i) := by
  let := Fintype.ofFinite N
  exact force_orthogonal_equivariant inv hV g.val.property i

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Physical distance from the origin after an orthogonal site transformation. -/
def transformedRadius (Q : O3) (x : EuclideanSpace ℝ (Fin 3))
    (unit : Quantity (base .length)) :
    Quantity (base .length) :=
  Quantity.cast (by dim_eq)
    ((⟨(‖euclideanAction Q x‖)⟩ : Quantity Dimensionless) * unit)

@[chemlib_simp] theorem transformedRadius_value
    (Q : O3) (x : EuclideanSpace ℝ (Fin 3))
    (unit : Quantity (base .length)) :
    (transformedRadius Q x unit).value =
      (‖euclideanAction Q x‖) * unit.value := by
  unfold transformedRadius
  chemlib_units

@[chemlib_simp] theorem transformedRadius_toUnits
    (u : UnitScale) (Q : O3) (x : EuclideanSpace ℝ (Fin 3))
    (unit : Quantity (base .length)) :
    toUnits u (transformedRadius Q x unit) =
      (‖euclideanAction Q x‖) * toUnits u unit := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [transformedRadius_value, Quantity.smul_value]

theorem transformedRadius_invariant (Q : O3) (x : EuclideanSpace ℝ (Fin 3))
    (unit : Quantity (base .length)) :
    (transformedRadius Q x unit).value = ‖x‖ * unit.value := by
  rw [transformedRadius_value, euclideanAction_norm]

end

end Chemlib.Structure.PointGroupRepresentation
