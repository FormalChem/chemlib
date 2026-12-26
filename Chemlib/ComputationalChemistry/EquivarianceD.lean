/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Dynamics.FlowClass

public import Chemlib.ComputationalChemistry.Equivariance
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Forces and coordinate-plane torques in arbitrary dimension

## Physical scope

The potential is differentiable at the configuration of a finite set of particles.
Common translations give zero net force. Proper rotations give zero net torque in
every coordinate plane. Reflections are needed only for full orthogonal equivariance.
Coordinates and potential values use SI units in the dimensional statements.
-/

@[expose] public section

noncomputable section

namespace Chemlib.ComputationalChemistry.EquivarianceD

open Matrix
open scoped BigOperators

/-- Cartesian positions of particles indexed by `N` in dimension `d`. -/
abbrev ConfigD (d : ℕ) (N : Type*) := N → Fin d → ℝ

variable {d : ℕ} {N : Type*}

/-- Displace every particle by the vector `a`. -/
def translateD (a : Fin d → ℝ) (r : ConfigD d N) : ConfigD d N := fun i => r i + a

/-- Apply the matrix `Q` to every position vector. -/
def applyOrthD (Q : Matrix (Fin d) (Fin d) ℝ) (r : ConfigD d N) : ConfigD d N :=
  fun i => Q *ᵥ r i

/-- The potential is unchanged by a common translation of all particles. -/
def IsTranslationInvariantD (V : ConfigD d N → ℝ) : Prop :=
  ∀ a r, V (translateD a r) = V r

/-- The potential is unchanged by every orthogonal transformation. -/
def IsOdInvariant (V : ConfigD d N → ℝ) : Prop :=
  ∀ Q ∈ orthogonalGroup (Fin d) ℝ, ∀ r, V (applyOrthD Q r) = V r

/-- The potential is unchanged by every rotation about the origin. -/
def IsSOdInvariant (V : ConfigD d N → ℝ) : Prop :=
  ∀ Q ∈ specialOrthogonalGroup (Fin d) ℝ, ∀ r, V (applyOrthD Q r) = V r

variable [Fintype N] [DecidableEq N]

/-- Cartesian components of the potential gradient at each particle. -/
def gradD (V : ConfigD d N → ℝ) (r : ConfigD d N) : ConfigD d N :=
  fun i k => fderiv ℝ V r (Pi.single i (Pi.single k 1))

/-- Force on each particle given by the negative potential gradient. -/
def forceD (V : ConfigD d N → ℝ) (r : ConfigD d N) : ConfigD d N := fun i => -gradD V r i

variable {V : ConfigD d N → ℝ} {r : ConfigD d N}

theorem fderiv_eq_sum_dotProduct (_hV : DifferentiableAt ℝ V r) (h : ConfigD d N) :
    fderiv ℝ V r h = ∑ i, gradD V r i ⬝ᵥ h i := by
  have decomp : h = ∑ i : N, ∑ k : Fin d, h i k • Pi.single i (Pi.single k (1 : ℝ)) := by
    ext j l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    simp [ite_apply, Pi.single_apply]
  conv_lhs => rw [decomp]
  simp [dotProduct, gradD, map_sum, mul_comm]

omit [Fintype N] in
theorem forceD_translate [Finite N] (inv : IsTranslationInvariantD V) (_hV : DifferentiableAt ℝ V r)
    (a : Fin d → ℝ) (i : N) : forceD V (translateD a r) i = forceD V r i := by
  let := Fintype.ofFinite N
  have hinv : (fun s : ConfigD d N => V (s + fun _ => a)) = V := funext (inv a)
  have heq := congrArg (fun f : ConfigD d N → ℝ => fderiv ℝ f r) hinv
  rw [fderiv_comp_add_right] at heq
  have heq' : fderiv ℝ V (translateD a r) = fderiv ℝ V r := heq
  funext k
  simp only [forceD, Pi.neg_apply, gradD, heq']

private def applyOrthCLM (Q : Matrix (Fin d) (Fin d) ℝ) : ConfigD d N →L[ℝ] ConfigD d N :=
  LinearMap.toContinuousLinearMap
    { toFun := applyOrthD Q
      map_add' := fun x y => funext fun i => Q.mulVec_add (x i) (y i)
      map_smul' := fun c x => funext fun i => Q.mulVec_smul c (x i) }

omit [DecidableEq N] in
private theorem applyOrthCLM_apply (Q : Matrix (Fin d) (Fin d) ℝ) (x : ConfigD d N) (i : N) :
    applyOrthCLM Q x i = Q *ᵥ x i := rfl

omit [DecidableEq N] in
private theorem fderiv_applyOrth (inv : IsOdInvariant V) (hV : DifferentiableAt ℝ V r)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) :
    fderiv ℝ V (applyOrthD Q r) = (fderiv ℝ V r).comp (applyOrthCLM Qᵀ) := by
  have hinverse : Qᵀ * Q = 1 := by rwa [← mem_orthogonalGroup_iff']
  have hQT : Qᵀ ∈ orthogonalGroup (Fin d) ℝ := by
    simpa only [mem_orthogonalGroup_iff, transpose_transpose] using
      hinverse
  let T : ConfigD d N →L[ℝ] ConfigD d N := applyOrthCLM Qᵀ
  have hback : T (applyOrthD Q r) = r := by
    funext j
    change Qᵀ *ᵥ (Q *ᵥ r j) = r j
    rw [mulVec_mulVec, hinverse, one_mulVec]
  have hcomp : V ∘ T = V := funext (inv Qᵀ hQT)
  have hd : HasFDerivAt V (fderiv ℝ V r) (T (applyOrthD Q r)) := by
    rw [hback]
    exact hV.hasFDerivAt
  have hder := hd.comp (applyOrthD Q r) T.hasFDerivAt
  rw [hcomp] at hder
  exact hder.fderiv

omit [Fintype N] in
theorem forceD_orthogonal_equivariant [Finite N] (inv : IsOdInvariant V)
    (hV : DifferentiableAt ℝ V r)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (i : N) :
    forceD V (applyOrthD Q r) i = Q *ᵥ forceD V r i := by
  let := Fintype.ofFinite N
  unfold forceD
  rw [mulVec_neg]
  apply congrArg Neg.neg
  funext k
  change fderiv ℝ V (applyOrthD Q r) (Pi.single i (Pi.single k 1)) = _
  rw [fderiv_applyOrth inv hV hQ, ContinuousLinearMap.comp_apply, fderiv_eq_sum_dotProduct hV]
  simp only [applyOrthCLM_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mulVec_single_one]
    exact dotProduct_comm _ _
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem derivative_on_constant_orbit {p : ℝ → ConfigD d N} {v : ConfigD d N}
    (hV : DifferentiableAt ℝ V r) (hp : HasDerivAt p v 0) (p0 : p 0 = r)
    (inv : ∀ t, V (p t) = V r) : ∑ i, gradD V r i ⬝ᵥ v i = 0 := by
  rw [← fderiv_eq_sum_dotProduct hV]
  have hd := hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp p0.symm
  rw [show V ∘ p = fun _ => V r from funext inv] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem sum_forceD_eq_zero (inv : IsTranslationInvariantD V) (hV : DifferentiableAt ℝ V r) :
    ∑ i, forceD V r i = 0 := by
  funext k
  let e : Fin d → ℝ := Pi.single k 1
  have hp : HasDerivAt (fun t : ℝ => translateD (t • e) r) (fun _ => e) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [translateD] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (r i))
  have hz := derivative_on_constant_orbit hV hp (by funext j; simp [translateD])
    (fun t => inv (t • e) r)
  simpa [forceD, Finset.sum_apply, e] using congrArg Neg.neg hz

section Rotations

open NormedSpace
open scoped Matrix.Norms.Operator

private theorem exp_skew_mem {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    exp (t • A) ∈ specialOrthogonalGroup (Fin d) ℝ := by
  have orth (s : ℝ) : exp (s • A) * (exp (s • A))ᵀ = 1 := by
    rw [← Matrix.exp_transpose, transpose_smul, hA, smul_neg,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • A)).neg_right, add_neg_cancel, exp_zero]
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨orth t, ?_⟩
  -- Halving the parameter expresses the determinant as the square of a unit sign.
  have h := congrArg Matrix.det (orth (t / 2))
  rw [det_mul, det_transpose, det_one] at h
  rw [show t • A = (t / 2) • A + (t / 2) • A by rw [← add_smul, add_halves],
    Matrix.exp_add_of_commute _ _ (Commute.refl ((t / 2) • A)), det_mul]
  exact h

omit [Fintype N] [DecidableEq N] in
private theorem orbit_deriv (A : Matrix (Fin d) (Fin d) ℝ) (x : ConfigD d N) :
    HasDerivAt (fun t : ℝ => applyOrthD (exp (t • A)) x) (applyOrthD A x) 0 := by
  have hd : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using! hasDerivAt_exp_smul_const A (0 : ℝ)
  apply hasDerivAt_pi.mpr
  intro i
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ x i
        map_add' := fun M P => add_mulVec M P _
        map_smul' := fun c M => smul_mulVec c M _ }
  exact L.hasFDerivAt.comp_hasDerivAt 0 hd

/-- Infinitesimal rotation in any coordinate plane gives the corresponding torque balance. -/
theorem sum_torqueD_eq_zero_of_SOd (inv : IsSOdInvariant V) (hV : DifferentiableAt ℝ V r)
    (a b : Fin d) :
    ∑ i, (r i a * forceD V r i b - r i b * forceD V r i a) = 0 := by
  let A := Matrix.single a b (1 : ℝ) - Matrix.single b a 1
  have hA : Aᵀ = -A := by simp [A]
  have hz := derivative_on_constant_orbit hV (orbit_deriv A r)
    (by funext i; simp [applyOrthD]) (fun t => inv _ (exp_skew_mem hA t) r)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  have single (k : Fin d) (x : ℝ) : Function.update (0 : Fin d → ℝ) k x = Pi.single k x := rfl
  simp only [applyOrthD, A, sub_mulVec, single_mulVec, one_mul, single,
    dotProduct_sub, dotProduct_single, forceD, Pi.neg_apply]
  ring

end Rotations

/-- Orthogonal invariance implies all the coordinate-plane torque identities. -/
theorem sum_torqueD_eq_zero_of_Od (inv : IsOdInvariant V) (hV : DifferentiableAt ℝ V r)
    (a b : Fin d) :
    ∑ i, (r i a * forceD V r i b - r i b * forceD V r i a) = 0 :=
  sum_torqueD_eq_zero_of_SOd (fun Q hQ => inv Q (mem_specialOrthogonalGroup_iff.mp hQ).1)
    hV a b

/-- The single signed torque in the plane vanishes for rotation-invariant energies. -/
theorem sum_planar_torque_eq_zero {U : ConfigD 2 N → ℝ} {x : ConfigD 2 N}
    (inv : IsSOdInvariant U) (hU : DifferentiableAt ℝ U x) :
    ∑ i, (x i 0 * forceD U x i 1 - x i 1 * forceD U x i 0) = 0 :=
  sum_torqueD_eq_zero_of_SOd inv hU 0 1

section Three

omit [Fintype N]

omit [DecidableEq N] in
/-- The three-dimensional displacement agrees with the Cartesian translation. -/
theorem translateD_three (a : Fin 3 → ℝ) (x : Equivariance.Config N) :
    translateD a x = Equivariance.translate a x := rfl

omit [DecidableEq N] in
/-- Both actions use left multiplication on each Cartesian position. -/
theorem applyOrthD_three (Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Equivariance.Config N) :
    applyOrthD Q x = Equivariance.applyOrth Q x := rfl

omit [DecidableEq N] in
/-- The three symmetry hypotheses agree definitionally with the Cartesian API. -/
theorem invariance_three (U : Equivariance.Config N → ℝ) :
    (IsTranslationInvariantD U ↔ Equivariance.IsTranslationInvariant U) ∧
    (IsOdInvariant U ↔ Equivariance.IsO3Invariant U) ∧
    (IsSOdInvariant U ↔ Equivariance.IsSO3Invariant U) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- In three dimensions the gradient components agree with the Cartesian gradient. -/
theorem gradD_three (U : Equivariance.Config N → ℝ) : gradD U = Equivariance.grad U := rfl

/-- In three dimensions the two force fields coincide. -/
theorem forceD_three (U : Equivariance.Config N → ℝ) : forceD U = Equivariance.force U := rfl

end Three

/-- The three independent bivector entries are precisely the Cartesian torque components. -/
theorem torque_three_iff (U : Equivariance.Config N → ℝ) (x : Equivariance.Config N) :
    (∀ a b : Fin 3, ∑ i, (x i a * forceD U x i b - x i b * forceD U x i a) = 0) ↔
      ∑ i, crossProduct (x i) (Equivariance.force U x i) = 0 := by
  constructor
  · intro h
    funext k
    rw [Finset.sum_apply]
    fin_cases k
    · exact h 1 2
    · exact h 2 0
    · exact h 0 1
  · intro h a b
    have hc (k : Fin 3) := congrFun h k
    simp only [Finset.sum_apply, Pi.zero_apply] at hc
    have swap (j k : Fin 3)
        (hjk : ∑ i, (x i j * forceD U x i k - x i k * forceD U x i j) = 0) :
        ∑ i, (x i k * forceD U x i j - x i j * forceD U x i k) = 0 := by
      simpa only [← Finset.sum_neg_distrib, neg_sub, neg_zero] using congrArg Neg.neg hjk
    fin_cases a <;> fin_cases b
    · simp
    · exact hc 2
    · exact swap 2 0 (hc 1)
    · exact swap 0 1 (hc 2)
    · simp
    · exact hc 0
    · exact hc 1
    · exact swap 1 2 (hc 0)
    · simp

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Component of the force with its physical dimension, given SI input coordinates. -/
def forceQuantity (U : ConfigD d N → ℝ) (x : ConfigD d N) (i : N) (k : Fin d) :
    Quantity Force := ⟨forceD U x i k⟩

/-- The total force vanishes as a dimensional quantity. -/
theorem sum_forceQuantity_eq_zero (inv : IsTranslationInvariantD V)
    (hV : DifferentiableAt ℝ V r) (k : Fin d) :
    ∑ i, forceQuantity V r i k = 0 := by
  apply (Quantity.valueAddEquiv Force).injective
  rw [map_sum, map_zero]
  simpa only [Finset.sum_apply, Pi.zero_apply, Quantity.valueAddEquiv_apply, forceQuantity]
    using congrFun (sum_forceD_eq_zero inv hV) k

/-- The force components still sum to zero after conversion to any coherent units. -/
theorem sum_toUnits_forceD_eq_zero (u : UnitScale) (inv : IsTranslationInvariantD V)
    (hV : DifferentiableAt ℝ V r) (k : Fin d) :
    ∑ i, toUnits u (forceQuantity V r i k) = 0 := by
  have hz := congrFun (sum_forceD_eq_zero inv hV) k
  rw [Finset.sum_apply, Pi.zero_apply] at hz
  simp only [Chemlib.Foundations.UnitSystems.toUnits, forceQuantity, ← Finset.sum_div, hz,
    zero_div]

/-- Changing both length and force units preserves the torque balance in every plane. -/
theorem sum_toUnits_torqueD_eq_zero (u : UnitScale) (inv : IsSOdInvariant V)
    (hV : DifferentiableAt ℝ V r) (a b : Fin d) :
    ∑ i, (toUnits u (⟨r i a⟩ : Quantity (base .length)) * toUnits u (forceQuantity V r i b) -
      toUnits u (⟨r i b⟩ : Quantity (base .length)) * toUnits u (forceQuantity V r i a)) = 0 := by
  simp only [Chemlib.Foundations.UnitSystems.toUnits, forceQuantity, div_mul_div_comm,
    ← sub_div, ← Finset.sum_div, sum_torqueD_eq_zero_of_SOd inv hV, zero_div]

omit [Fintype N]
variable [Finite N]

/-- A common translation leaves the force reading unchanged in any coherent units. -/
theorem toUnits_forceD_translate (u : UnitScale) (inv : IsTranslationInvariantD V)
    (hV : DifferentiableAt ℝ V r) (a : Fin d → ℝ) (i : N) (k : Fin d) :
    toUnits u (forceQuantity V (translateD a r) i k) = toUnits u (forceQuantity V r i k) := by
  rw [forceQuantity, forceQuantity, forceD_translate inv hV]

/-- Unit conversion commutes with the orthogonal action on force components. -/
theorem toUnits_forceD_orthogonal_equivariant (u : UnitScale) (inv : IsOdInvariant V)
    (hV : DifferentiableAt ℝ V r) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (i : N) :
    (fun k => toUnits u (forceQuantity V (applyOrthD Q r) i k)) =
      Q *ᵥ (fun k => toUnits u (forceQuantity V r i k)) := by
  funext k
  simp only [Chemlib.Foundations.UnitSystems.toUnits, forceQuantity,
    forceD_orthogonal_equivariant inv hV hQ,
    mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

open Chemlib.Dynamics DynamicalFlowSystem

/-- Along a flow of rigid translations the force at each site stays fixed. -/
theorem force_along_translation {M : Type*} [DynamicalFlowSystem M (ConfigD d N)]
    (m : M) (U : ConfigD d N → ℝ) (inv : IsTranslationInvariantD U)
    (x : ConfigD d N) (hx : x ∈ invariantSet m) (hu : DifferentiableAt ℝ U x)
    (a : ℝ → Fin d → ℝ) (move : ∀ t, 0 ≤ t → flow m t x = translateD (a t) x)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (i : N) :
    forceD U ((flow m t)^[n] x) i = forceD U x i := by
  rw [flow_iterate m hx ht, move _ (mul_nonneg (Nat.cast_nonneg _) ht)]
  exact forceD_translate inv hu _ _

end Chemlib.ComputationalChemistry.EquivarianceD

namespace Chemlib.ComputationalChemistry.EquivarianceD

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

variable {d : ℕ} {N : Type*} [DecidableEq N]
    (U : ConfigD d N → ℝ) (x : ConfigD d N) (i : N) (k : Fin d)

/-- Infinitesimal work of one force component along a displacement. -/
noncomputable def componentWork (dx : Quantity (base .length)) : Quantity Energy :=
  Quantity.cast (by dim_eq) (forceQuantity U x i k * dx)

/-- Force times displacement is work in any coherent unit system. -/
@[chemlib_simp] theorem componentWork_units (s : UnitScale) (dx : Quantity (base .length)) :
    toUnits s (componentWork U x i k dx) = toUnits s (forceQuantity U x i k) * toUnits s dx := by
  unfold componentWork
  chemlib_units

end Chemlib.ComputationalChemistry.EquivarianceD
