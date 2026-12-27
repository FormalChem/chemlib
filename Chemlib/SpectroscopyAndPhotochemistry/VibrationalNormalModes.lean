/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Structure.PointGroupRepresentation
public import Chemlib.Foundations.Units
public import Chemlib.Meta.DimEq
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! # Normal modes of polyatomic molecules and the GF eigenvalue problem

Rigid velocities have the form t + w × r. Rotation about the molecular axis lies in the
kernel for linear molecules with distinct sites. Mass weighting gives a symmetric eigenproblem
on either reduced coordinates or Cartesian coordinates with possible zero frequencies.

Reference: Wilson, Decius and Cross, *Molecular Vibrations* (1955), Ch. 4.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` supplies sites, positive masses and a positive
  semidefinite force matrix. `IsolatedMoleculeAssumptions` adds `rigid_zero`.
  `IsEuclideanInvariantEquilibrium` assumes a gradient vanishing at equilibrium, its Hessian
  there and translation and proper rotation symmetry. `IsLocalEuclideanInvariantEquilibrium`
  requires the gradient only on an open neighborhood and both symmetry endpoints in it.
- **Physical idealizations**: Harmonic motion excludes anharmonicity and Coriolis coupling.
  Differentiating the zero gradient along rigid paths yields `rigid_zero`.
- **Validity regime**: Positive masses and a semidefinite force matrix give real frequencies.
  Local symmetry permits singular potentials outside the neighborhood.
- **Failure modes**: A zero mass makes the mass metric degenerate. Collinearity removes a
  rotational direction for distinct sites. External fields can break Euclidean symmetry.
- **Regime-independent results**: The rigid velocity space is a linear image independent of the
  force constants.
-/
@[expose] public section
namespace Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes
noncomputable section
open Matrix Module
open scoped Matrix BigOperators
/-- Three Cartesian components of a spatial vector. -/
abbrev Vec3 := Fin 3 → ℝ
/-- Cartesian components indexed by nucleus and coordinate. -/
abbrev Cartesian (N : ℕ) := Fin N × Fin 3 → ℝ
variable {N : ℕ}
/-- Evaluate the translational and angular velocity at every nuclear site. -/
def rigidVelocity (r : Fin N → Vec3) : Vec3 × Vec3 →ₗ[ℝ] Cartesian N where
  toFun p ia := (p.1 + p.2 ⨯₃ r ia.1) ia.2
  map_add' p q := by
    funext ia
    simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' c p := by
    funext ia
    simp [map_smul, mul_add]
/-- Space of velocities induced by rigid motions. -/
def rigidSubspace (r : Fin N → Vec3) := LinearMap.range (rigidVelocity r)
/-- Two bonds from the same site span a plane. -/
def Nonlinear (r : Fin N → Vec3) : Prop :=
  ∃ a b c, (r b - r a) ⨯₃ (r c - r a) ≠ 0
/-- All sites lie on the line through two distinct nuclear positions. -/
def LinearGeometry (r : Fin N → Vec3) : Prop :=
  ∃ a b, r b - r a ≠ 0 ∧ ∀ i, ∃ s : ℝ, s • (r b - r a) = r i - r a
private theorem parallel_of_cross_zero {u v : Vec3} (hu : u ≠ 0) (h : u ⨯₃ v = 0) :
    ∃ s : ℝ, s • u = v := by
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hu).mpr hn)) h
private theorem rigid_kernel_iff (r : Fin N → Vec3) (a : Fin N) (p : Vec3 × Vec3) :
    p ∈ LinearMap.ker (rigidVelocity r) ↔
      p.1 = -(p.2 ⨯₃ r a) ∧ ∀ i, p.2 ⨯₃ (r i - r a) = 0 := by
  change (rigidVelocity r p = 0) ↔ _
  constructor
  · intro h
    have hz (i : Fin N) : p.1 + p.2 ⨯₃ r i = 0 :=
      funext fun j => congrFun h (i, j)
    refine ⟨eq_neg_of_add_eq_zero_left (hz a), fun i => ?_⟩
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((hz i).trans (hz a).symm)
  · rintro ⟨ht, hw⟩
    funext ⟨i, j⟩
    have h := hw i
    rw [map_sub, sub_eq_zero] at h
    change (p.1 + p.2 ⨯₃ r i) j = 0
    rw [ht, h, neg_add_cancel]
    rfl
private theorem parameter_dimension : finrank ℝ (Vec3 × Vec3) = 6 := by
  simp [Vec3, Module.finrank_prod]
/-- A nonlinear configuration admits six independent rigid velocities. -/
theorem rigid_finrank_nonlinear {r : Fin N → Vec3} (hr : Nonlinear r) :
    finrank ℝ (rigidSubspace r) = 6 := by
  obtain ⟨a, b, c, hbc⟩ := hr
  have hk : LinearMap.ker (rigidVelocity r) = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    obtain ⟨ht, hw⟩ := (rigid_kernel_iff r a p).mp hp
    have hrot : p.2 = 0 := by
      by_contra hn
      obtain ⟨s, hs⟩ := parallel_of_cross_zero hn (hw b)
      obtain ⟨t, ht'⟩ := parallel_of_cross_zero hn (hw c)
      apply hbc
      simp [← hs, ← ht', map_smul]
    exact Prod.ext (by simpa [hrot] using ht) hrot
  have h := (rigidVelocity r).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, parameter_dimension] at h
  exact h
/-- A linear configuration admits five independent rigid velocities. -/
theorem rigid_finrank_linear {r : Fin N → Vec3} (hr : LinearGeometry r) :
    finrank ℝ (rigidSubspace r) = 5 := by
  obtain ⟨a, b, hd, hline⟩ := hr
  let d := r b - r a
  let axis : Vec3 × Vec3 := (-(d ⨯₃ r a), d)
  have haxis : axis ≠ 0 := fun h => hd (congrArg Prod.snd h)
  have hk : LinearMap.ker (rigidVelocity r) = ℝ ∙ axis := by
    ext p
    rw [rigid_kernel_iff r a, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ht, hw⟩
      have hz : d ⨯₃ p.2 = 0 := by rw [← cross_anticomm, hw b, neg_zero]
      obtain ⟨s, hs⟩ := parallel_of_cross_zero hd hz
      change s • d = p.2 at hs
      refine ⟨s, Prod.ext ?_ hs⟩
      change s • (-(d ⨯₃ r a)) = p.1
      rw [ht, ← hs, map_smul, LinearMap.smul_apply, smul_neg]
    · rintro ⟨s, rfl⟩
      constructor
      · change s • (-(d ⨯₃ r a)) = -((s • d) ⨯₃ r a)
        rw [map_smul, LinearMap.smul_apply, smul_neg]
      · intro i
        obtain ⟨t, ht⟩ := hline i
        change (s • d) ⨯₃ (r i - r a) = 0
        rw [← ht]
        simp [d, map_smul]
  have h := (rigidVelocity r).finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton haxis, parameter_dimension] at h
  change finrank ℝ (LinearMap.range _) = 5
  exact Nat.add_right_cancel (m := 1) h
/-- The mass of a nucleus occurs on each of its three Cartesian coordinates. -/
def nuclearMass (m : Fin N → ℝ) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  diagonal fun ia => m ia.1
/-- Mass-orthogonal complement of the rigid velocities. -/
def vibrationalSubspace (m : Fin N → ℝ) (r : Fin N → Vec3) :=
  (nuclearMass m).toBilin'.orthogonal (rigidSubspace r)
/-- Vibrations are mass-orthogonal to every rigid velocity. -/
theorem mem_vibrationalSubspace (m : Fin N → ℝ) (r : Fin N → Vec3) (v : Cartesian N) :
    v ∈ vibrationalSubspace m r ↔
      ∀ u ∈ rigidSubspace r, u ⬝ᵥ (nuclearMass m *ᵥ v) = 0 := by
  simp only [vibrationalSubspace, LinearMap.BilinForm.mem_orthogonal_iff, Matrix.toBilin'_apply']
private theorem vibration_codimension {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (r : Fin N → Vec3) : finrank ℝ (vibrationalSubspace m r) =
      3 * N - finrank ℝ (rigidSubspace r) := by
  have hn : (nuclearMass m).toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by
      simp [nuclearMass, det_diagonal, Finset.prod_ne_zero_iff, (hm _).ne'])
  rw [vibrationalSubspace, LinearMap.BilinForm.finrank_orthogonal hn]
  simp [Nat.mul_comm]
/-- A nonlinear molecule has three vibrational coordinates per nucleus minus six. -/
theorem vibrational_finrank_nonlinear {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {r : Fin N → Vec3} (hr : Nonlinear r) :
    finrank ℝ (vibrationalSubspace m r) = 3 * N - 6 := by
  rw [vibration_codimension hm, rigid_finrank_nonlinear hr]
/-- A linear molecule has three vibrational coordinates per nucleus minus five. -/
theorem vibrational_finrank_linear {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {r : Fin N → Vec3} (hr : LinearGeometry r) :
    finrank ℝ (vibrationalSubspace m r) = 3 * N - 5 := by
  rw [vibration_codimension hm, rigid_finrank_linear hr]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Change from displacement coordinates to mass-weighted coordinates. -/
def massWeight {m : ι → ℝ} (hm : ∀ i, 0 < m i) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun v i := √(m i) * v i
  invFun q i := (√(m i))⁻¹ * q i
  left_inv v := funext fun i => by simp [(Real.sqrt_pos.mpr (hm i)).ne']
  right_inv q := funext fun i => by simp [(Real.sqrt_pos.mpr (hm i)).ne']
  map_add' v w := funext fun i => by simp [mul_add]
  map_smul' c v := funext fun i => by simp [mul_left_comm]
/-- Diagonal matrix of reciprocal square roots of masses. -/
def inverseSqrtMass (m : ι → ℝ) := diagonal fun i => (√(m i))⁻¹
/-- Force matrix scaled by inverse square root masses on both sides. -/
def weightedHessian (m : ι → ℝ) (F : Matrix ι ι ℝ) :=
  inverseSqrtMass m * F * inverseSqrtMass m
/-- Mass weighting preserves Hermitian symmetry of the force matrix. -/
theorem weightedHessian_isHermitian (m : ι → ℝ) {F : Matrix ι ι ℝ} (hF : F.IsHermitian) :
    (weightedHessian m F).IsHermitian := by
  have hD := isHermitian_diagonal (fun i => (√(m i))⁻¹)
  rw [weightedHessian, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    show (inverseSqrtMass m)ᴴ = inverseSqrtMass m from hD.eq, hF.eq, Matrix.mul_assoc]
/-- Inverting the mass matrix converts the generalized eigenproblem to the GF equation. -/
theorem generalized_iff_GF {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (F : Matrix ι ι ℝ) (v : ι → ℝ) (l : ℝ) :
    F *ᵥ v = l • (diagonal m *ᵥ v) ↔ ((diagonal m)⁻¹ * F) *ᵥ v = l • v := by
  have hu : IsUnit (diagonal m).det := isUnit_iff_ne_zero.mpr (by
    simp [det_diagonal, Finset.prod_ne_zero_iff, (hm _).ne'])
  rw [← mulVec_mulVec]
  constructor
  · intro h
    rw [h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  · intro h
    have hh := congrArg (fun x => diagonal m *ᵥ x) h
    simpa only [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hu, mulVec_smul] using hh
/-- Mass weighting converts generalized modes to eigenvectors of the weighted Hessian. -/
theorem generalized_iff_weighted {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (F : Matrix ι ι ℝ) (v : ι → ℝ) (l : ℝ) :
    F *ᵥ v = l • (diagonal m *ᵥ v) ↔
      weightedHessian m F *ᵥ massWeight hm v = l • massWeight hm v := by
  have hc : inverseSqrtMass m *ᵥ massWeight hm v = v := by
    funext i
    rw [inverseSqrtMass, mulVec_diagonal]
    change (√(m i))⁻¹ * (√(m i) * v i) = v i
    simp [(Real.sqrt_pos.mpr (hm i)).ne']
  rw [weightedHessian, ← mulVec_mulVec, ← mulVec_mulVec, hc]
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul, inverseSqrtMass, mulVec_diagonal]
  apply forall_congr'
  intro i
  change _ ↔ (√(m i))⁻¹ * (F *ᵥ v) i = l * (√(m i) * v i)
  rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (hm i)).ne']
  rw [← Real.sq_sqrt (hm i).le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring_nf
/-- A positive semidefinite force matrix gives nonnegative squared mode frequencies. -/
theorem generalized_eigenvalue_nonneg {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) {v : ι → ℝ} (hv : v ≠ 0) {l : ℝ}
    (he : F *ᵥ v = l • (diagonal m *ᵥ v)) : 0 ≤ l := by
  have hpos : 0 < v ⬝ᵥ (diagonal m *ᵥ v) := by
    simpa using (Matrix.PosDef.diagonal hm).dotProduct_mulVec_pos hv
  have hnn : 0 ≤ v ⬝ᵥ (F *ᵥ v) := by simpa using hF.dotProduct_mulVec_nonneg v
  rw [he, dotProduct_smul, smul_eq_mul] at hnn
  exact nonneg_of_mul_nonneg_left hnn hpos
/-- Spectral basis of the weighted Hessian pulled back to displacement space. -/
def normalBasis {m : ι → ℝ} (hm : ∀ i, 0 < m i) {F : Matrix ι ι ℝ}
    (hF : F.IsHermitian) : Basis ι ℝ (ι → ℝ) :=
  (weightedHessian_isHermitian m hF).eigenvectorBasis.toBasis.map
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans (massWeight hm).symm)
/-- Eigenvalues of the Hermitian mass-weighted Hessian. -/
def normalEigenvalue (m : ι → ℝ) {F : Matrix ι ι ℝ} (hF : F.IsHermitian) :=
  (weightedHessian_isHermitian m hF).eigenvalues
private theorem weight_normalBasis {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (k : ι) :
    massWeight hm (normalBasis hm hF k) =
      WithLp.ofLp ((weightedHessian_isHermitian m hF).eigenvectorBasis k) := by
  simp [normalBasis]
/-- Each normal basis vector solves the generalized eigenproblem. -/
theorem normalBasis_generalized {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (k : ι) :
    F *ᵥ normalBasis hm hF k =
      normalEigenvalue m hF k • (diagonal m *ᵥ normalBasis hm hF k) := by
  apply (generalized_iff_weighted hm ..).mpr
  rw [weight_normalBasis]
  exact (weightedHessian_isHermitian m hF).mulVec_eigenvectorBasis k
private theorem weighted_dot {m : ι → ℝ} (hm : ∀ i, 0 < m i) (x y : ι → ℝ) :
    x ⬝ᵥ (diagonal m *ᵥ y) = massWeight hm x ⬝ᵥ massWeight hm y := by
  apply Finset.sum_congr rfl
  intro i _
  change x i * _ = (√(m i) * x i) * (√(m i) * y i)
  rw [mulVec_diagonal]
  linear_combination -(x i * y i) * Real.sq_sqrt (hm i).le
/-- Normal coordinates are orthogonal in the mass metric. -/
theorem normalBasis_mass_orthogonal {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (j k : ι) :
    normalBasis hm hF j ⬝ᵥ (diagonal m *ᵥ normalBasis hm hF k) =
      if j = k then 1 else 0 := by
  rw [weighted_dot hm, weight_normalBasis, weight_normalBasis, dotProduct_comm]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    (orthonormal_iff_ite.mp (weightedHessian_isHermitian m hF).eigenvectorBasis.orthonormal j k)
/-- Normal coordinates diagonalize the force form. -/
theorem normalBasis_force_orthogonal {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (j k : ι) :
    normalBasis hm hF j ⬝ᵥ (F *ᵥ normalBasis hm hF k) =
      normalEigenvalue m hF k * (if j = k then 1 else 0) := by
  rw [normalBasis_generalized hm hF, dotProduct_smul, normalBasis_mass_orthogonal hm hF,
    smul_eq_mul]
/-- Synthesize a physical displacement or velocity from its modal components. -/
def fromModes (b : Basis ι ℝ (ι → ℝ)) (Q : ι → ℝ) : ι → ℝ := ∑ k, Q k • b k
private theorem quadratic_in_modes (A : Matrix ι ι ℝ) (b : Basis ι ℝ (ι → ℝ))
    (d Q : ι → ℝ) (h : ∀ j k, b j ⬝ᵥ (A *ᵥ b k) = d k * (if j = k then 1 else 0)) :
    fromModes b Q ⬝ᵥ (A *ᵥ fromModes b Q) = ∑ k, d k * Q k ^ 2 := by
  unfold fromModes
  rw [sum_dotProduct, mulVec_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_dotProduct, dotProduct_sum, mulVec_smul, dotProduct_smul, h, smul_eq_mul]
  simp [mul_ite, sq]
  ring
/-- The kinetic energy is a sum of independent mode contributions. -/
theorem kinetic_energy_decoupled {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (P : ι → ℝ) :
    let v := fromModes (normalBasis hm hF) P
    (1 / 2 : ℝ) * (v ⬝ᵥ (diagonal m *ᵥ v)) = (1 / 2 : ℝ) * ∑ k, P k ^ 2 := by
  dsimp only
  rw [quadratic_in_modes _ _ (fun _ => 1) P (fun j k => by
    simpa using normalBasis_mass_orthogonal hm hF j k)]
  simp
/-- The potential energy separates into frequency-weighted mode contributions. -/
theorem potential_energy_decoupled {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (Q : ι → ℝ) :
    let x := fromModes (normalBasis hm hF) Q
    (1 / 2 : ℝ) * (x ⬝ᵥ (F *ᵥ x)) =
      (1 / 2 : ℝ) * ∑ k, normalEigenvalue m hF k * Q k ^ 2 := by
  dsimp only
  rw [quadratic_in_modes _ _ _ Q (normalBasis_force_orthogonal hm hF)]
/-- In unit modal mass the canonical momentum equals the modal velocity. -/
theorem harmonic_hamiltonian_decoupled {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) (P Q : ι → ℝ) :
    let b := normalBasis hm hF.isHermitian
    let v := fromModes b P
    let x := fromModes b Q
    (1 / 2 : ℝ) * (v ⬝ᵥ (diagonal m *ᵥ v)) + (1 / 2 : ℝ) * (x ⬝ᵥ (F *ᵥ x)) =
      ∑ k, (1 / 2 : ℝ) * (P k ^ 2 + (√(normalEigenvalue m hF.isHermitian k)) ^ 2 * Q k ^ 2) := by
  dsimp only
  rw [kinetic_energy_decoupled hm hF.isHermitian, potential_energy_decoupled hm hF.isHermitian,
    ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hk := generalized_eigenvalue_nonneg hm hF ((normalBasis hm hF.isHermitian).ne_zero k)
    (normalBasis_generalized hm hF.isHermitian k)
  rw [Real.sq_sqrt hk]
/-- Nuclear geometry, inertial parameters, and the Cartesian Hessian at a minimum. -/
structure ModelAssumptions (N : ℕ) where
  /-- Equilibrium position of each nucleus. -/
  position : Fin N → Vec3
  /-- Mass of each nucleus. -/
  mass : Fin N → ℝ
  /-- Positive nuclear masses. -/ mass_pos : ∀ i, 0 < mass i
  /-- Cartesian force-constant matrix. -/
  force : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ
  /-- Nonnegative harmonic energy. -/ force_psd : force.PosSemidef
/-- Rigid translations and rotations are zero modes of the Cartesian Hessian. -/
structure IsolatedMoleculeAssumptions (N : ℕ) extends ModelAssumptions N where
  /-- Rigid motions are zero modes. -/ rigid_zero : ∀ u ∈ rigidSubspace position, force *ᵥ u = 0
namespace IsolatedMoleculeAssumptions
variable (M : IsolatedMoleculeAssumptions N)
/-- Symmetry annihilates the mixed force term in either order. -/
theorem force_orthogonal_rigid (v : Cartesian N) {u : Cartesian N}
    (hu : u ∈ rigidSubspace M.position) : u ⬝ᵥ (M.force *ᵥ v) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, M.force_psd.isHermitian.isSymm.eq,
    M.rigid_zero u hu, zero_dotProduct]
/-- The mass-inverted force maps every displacement into the vibrational space. -/
theorem inverse_mass_force_mem_vibrationalSubspace (v : Cartesian N) :
    ((nuclearMass M.mass)⁻¹ * M.force) *ᵥ v ∈ vibrationalSubspace M.mass M.position := by
  have hu : IsUnit (nuclearMass M.mass).det := isUnit_iff_ne_zero.mpr (by
    simp [nuclearMass, det_diagonal, Finset.prod_ne_zero_iff, (M.mass_pos _).ne'])
  rw [mem_vibrationalSubspace]
  intro u h
  rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hu]
  exact M.force_orthogonal_rigid v h
/-- For uniform masses the Cartesian force itself preserves the vibrational space. -/
theorem force_mem_vibrationalSubspace_of_equal_mass {m : ℝ} (hm : ∀ i, M.mass i = m)
    (v : Cartesian N) : M.force *ᵥ v ∈ vibrationalSubspace M.mass M.position := by
  rw [mem_vibrationalSubspace]
  intro u h
  have heq : nuclearMass M.mass *ᵥ (M.force *ᵥ v) = m • (M.force *ᵥ v) := by
    funext i
    rw [nuclearMass, mulVec_diagonal, hm, Pi.smul_apply, smul_eq_mul]
  rw [heq, dotProduct_smul, M.force_orthogonal_rigid v h, smul_zero]
/-- Any generalized mode with nonzero eigenvalue is mass-orthogonal to rigid motion. -/
theorem mode_mem_vibrationalSubspace {v : Cartesian N} {l : ℝ} (hl : l ≠ 0)
    (he : M.force *ᵥ v = l • (nuclearMass M.mass *ᵥ v)) :
    v ∈ vibrationalSubspace M.mass M.position := by
  rw [mem_vibrationalSubspace]
  intro u hu
  have h := M.force_orthogonal_rigid v hu
  rw [he, dotProduct_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hl
end IsolatedMoleculeAssumptions
/-- Restrict the harmonic form to actual vibrational displacements. Its basis
has exactly the size computed by the two vibrational dimension theorems.
The eigen-equation is tested against every allowed displacement. -/
theorem modelAssumptions_bridge (model : ModelAssumptions N) :
    let V := vibrationalSubspace model.mass model.position
    let M := nuclearMass model.mass
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, ∃ freq : Fin (finrank ℝ V) → ℝ,
      (∀ k, 0 ≤ freq k) ∧
      (∀ j k, (b j : Cartesian N) ⬝ᵥ (M *ᵥ (b k : Cartesian N)) = if j = k then 1 else 0) ∧
      ∀ k (x : V), (x : Cartesian N) ⬝ᵥ (model.force *ᵥ (b k : Cartesian N)) =
        freq k ^ 2 * ((x : Cartesian N) ⬝ᵥ (M *ᵥ (b k : Cartesian N))) := by
  let V := vibrationalSubspace model.mass model.position
  let M := nuclearMass model.mass
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i => model.mass_pos i.1
  let massForm := M.toBilin'.restrict V
  let forceForm := model.force.toBilin'.restrict V
  have hmassSym : massForm.IsSymm := ⟨fun x y =>
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr hM.isHermitian.isSymm).eq x y⟩
  have hforceSym : forceForm.IsSymm := ⟨fun x y =>
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr model.force_psd.isHermitian.isSymm).eq x y⟩
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hmassSym)
  let d := fun k => massForm (e k) (e k)
  let K := forceForm.toMatrix e
  have hd (k) : 0 < d k := by
    have hv : (e k : Cartesian N) ≠ 0 := fun h => e.ne_zero k (Subtype.ext h)
    change 0 < M.toBilin' (e k) (e k)
    rw [Matrix.toBilin'_apply']
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv
  have hdiag : massForm.toMatrix e = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [d]
    · simp [diagonal, h, he h]
  let C := e.equivFun.symm
  have hmass (x y) : (C x : Cartesian N) ⬝ᵥ (M *ᵥ (C y : Cartesian N)) =
      x ⬝ᵥ (diagonal d *ᵥ y) := by
    rw [← hdiag, massForm.dotProduct_toMatrix_mulVec]
    exact (Matrix.toBilin'_apply' ..).symm
  have hforce (x y) : (C x : Cartesian N) ⬝ᵥ (model.force *ᵥ (C y : Cartesian N)) =
      x ⬝ᵥ (K *ᵥ y) := by
    rw [show K = forceForm.toMatrix e from rfl, forceForm.dotProduct_toMatrix_mulVec]
    exact (Matrix.toBilin'_apply' ..).symm
  have hK : K.IsHermitian := isHermitian_iff_isSymm.mpr
    ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm e).mpr hforceSym)
  have hpsd : K.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK fun x => by
    rw [star_trivial, ← hforce]
    simpa only [star_trivial] using model.force_psd.dotProduct_mulVec_nonneg (C x : Cartesian N)
  let b := normalBasis hd hK
  let l := normalEigenvalue d hK
  have heig (k) : K *ᵥ b k = l k • (diagonal d *ᵥ b k) := normalBasis_generalized hd hK k
  have hnn (k) : 0 ≤ l k := generalized_eigenvalue_nonneg hd hpsd (b.ne_zero k) (heig k)
  refine ⟨b.map C, fun k => √(l k), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro j k
    exact (hmass (b j) (b k)).trans (normalBasis_mass_orthogonal hd hK j k)
  · intro k x
    obtain ⟨u, rfl⟩ := C.surjective x
    change (C u : Cartesian N) ⬝ᵥ (model.force *ᵥ (C (b k) : Cartesian N)) =
      (√(l k)) ^ 2 * ((C u : Cartesian N) ⬝ᵥ (M *ᵥ (C (b k) : Cartesian N)))
    rw [hforce, hmass, Real.sq_sqrt (hnn k), heig, dotProduct_smul, smul_eq_mul]
/-- The unit-mass diatomic molecule has one stretch of angular frequency √2. -/
theorem diatomic_modelAssumptions_witness :
    let e : Vec3 := ![1, 0, 0]
    let b : Cartesian 2 := fun ia => ![e, -e] ia.1 ia.2
    ∃ M : IsolatedMoleculeAssumptions 2,
      M.position = ![0, e] ∧ M.mass = (fun _ => 1) ∧ M.force = vecMulVec b b ∧
      finrank ℝ (vibrationalSubspace M.mass M.position) = 1 ∧
      b ∈ vibrationalSubspace M.mass M.position ∧ b ≠ 0 ∧ 0 < √(2 : ℝ) ∧
      M.force *ᵥ b = (√(2 : ℝ)) ^ 2 • (nuclearMass M.mass *ᵥ b) := by
  intro e b
  let r : Fin 2 → Vec3 := ![0, e]
  have hlin : LinearGeometry r := by
    refine ⟨0, 1, ?_, ?_⟩
    · intro h
      exact one_ne_zero (α := ℝ) (by simpa [r, e] using congrFun h 0)
    · intro i
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨1, one_smul _ _⟩
  have hmul (v : Cartesian 2) : vecMulVec b b *ᵥ v = (b ⬝ᵥ v) • b := by
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  have hz : ∀ u ∈ rigidSubspace r, vecMulVec b b *ᵥ u = 0 := by
    rintro _ ⟨p, rfl⟩
    have h : b ⬝ᵥ rigidVelocity r p = 0 := by
      simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        b, e, rigidVelocity, r, cross_apply]
    rw [hmul, h, zero_smul]
  have hpsd : (vecMulVec b b).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star b
  let M : IsolatedMoleculeAssumptions 2 := ⟨⟨r, fun _ => 1, fun _ => one_pos,
    vecMulVec b b, hpsd⟩, hz⟩
  have heig : M.force *ᵥ b = (2 : ℝ) • (nuclearMass M.mass *ᵥ b) := by
    have hbb : b ⬝ᵥ b = 2 := by
      norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, b, e]
    have hm : nuclearMass M.mass *ᵥ b = b := by
      funext i
      simp [nuclearMass, M]
    rw [hm, show M.force = vecMulVec b b from rfl, hmul, hbb]
  refine ⟨M, rfl, rfl, rfl, vibrational_finrank_linear M.mass_pos hlin,
    M.mode_mem_vibrationalSubspace (by norm_num : (2 : ℝ) ≠ 0) heig,
    fun h => one_ne_zero (α := ℝ) (congrFun h (0, 0)), by positivity, ?_⟩
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact heig
/-- Flatten `N` nuclear 3-vectors into a single Cartesian coordinate vector. -/
def toCartesian {N : ℕ} (r : Fin N → Vec3) : Cartesian N :=
  fun ia => r ia.1 ia.2
/-- Translate every nuclear site in a Cartesian configuration by `t`. -/
def translateConfig {N : ℕ} (t : Vec3) (x : Cartesian N) : Cartesian N :=
  fun ia => x ia + t ia.2
/-- Apply a spatial `3 × 3` matrix `R` simultaneously to every nuclear site. -/
def rotateConfig {N : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Cartesian N) : Cartesian N :=
  fun ia => (R *ᵥ fun a => x (ia.1, a)) ia.2
open Real in
/-- Elementary right-handed rotation by angle `s` about the x-axis. -/
def rotX (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, cos s, -sin s; 0, sin s, cos s]
open Real in
/-- Elementary right-handed rotation by angle `s` about the y-axis. -/
def rotY (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos s, 0, sin s; 0, 1, 0; -sin s, 0, cos s]
open Real in
/-- Elementary right-handed rotation by angle `s` about the z-axis. -/
def rotZ (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos s, -sin s, 0; sin s, cos s, 0; 0, 0, 1]
/-- Continuous linear functional pairing a Cartesian vector with `v` by dot product. -/
def dotProductCLM {N : ℕ} (v : Cartesian N) : Cartesian N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => v ⬝ᵥ u
    map_add' := dotProduct_add v
    map_smul' := fun c u => dotProduct_smul c v u }
/-- A stationary configuration of a Euclidean-invariant potential with Hessian `F`. -/
structure IsEuclideanInvariantEquilibrium {N : ℕ}
    (V : Cartesian N → ℝ) (g : Cartesian N → Cartesian N)
    (r : Fin N → Vec3) (F : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) : Prop where
  /-- Cartesian gradient. -/ hasGrad : ∀ x, HasFDerivAt V (dotProductCLM (g x)) x
  /-- Zero force at equilibrium. -/ equilibrium : g (toCartesian r) = 0
  /-- Hessian at equilibrium. -/
  hasHessian : HasFDerivAt g F.mulVecLin.toContinuousLinearMap (toCartesian r)
  /-- Translation symmetry. -/
  trans_invariant : ∀ (t : Vec3) (x : Cartesian N), V (translateConfig t x) = V x
  /-- Proper rotation symmetry. -/ rot_invariant : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ),
    Rᵀ * R = 1 → R.det = 1 → ∀ x, V (rotateConfig R x) = V x
/-- Local translation and proper rotation symmetry near a stationary configuration.
The domain need not contain a whole rigid orbit. -/
structure IsLocalEuclideanInvariantEquilibrium {N : ℕ} (U : Set (Cartesian N))
    (V : Cartesian N → ℝ) (g : Cartesian N → Cartesian N)
    (r : Fin N → Vec3) (F : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) : Prop where
  /-- Open domain. -/ isOpen : IsOpen U
  /-- The reference lies in the domain. -/ mem : toCartesian r ∈ U
  /-- Local Cartesian gradient. -/ hasGrad : ∀ x ∈ U, HasFDerivAt V (dotProductCLM (g x)) x
  /-- Zero force at equilibrium. -/ equilibrium : g (toCartesian r) = 0
  /-- Hessian at equilibrium. -/
  hasHessian : HasFDerivAt g F.mulVecLin.toContinuousLinearMap (toCartesian r)
  /-- Local translation symmetry. -/
  trans_invariant : ∀ (t : Vec3) x, x ∈ U → translateConfig t x ∈ U →
    V (translateConfig t x) = V x
  /-- Local proper rotation symmetry. -/ rot_invariant : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ),
    Rᵀ * R = 1 → R.det = 1 → ∀ x ∈ U, rotateConfig R x ∈ U → V (rotateConfig R x) = V x
/-- Each coordinate-axis rotation is orthogonal with determinant one. -/
theorem elementaryRotations_mem_SO3 (s : ℝ) :
    (rotX s)ᵀ * rotX s = 1 ∧ (rotX s).det = 1 ∧
    (rotY s)ᵀ * rotY s = 1 ∧ (rotY s).det = 1 ∧
    (rotZ s)ᵀ * rotZ s = 1 ∧ (rotZ s).det = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try
      ext i j
      fin_cases i <;> fin_cases j
  all_goals
    simp [rotX, rotY, rotZ, det_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals ring_nf
  all_goals linarith [Real.sin_sq_add_cos_sq s]
section Symmetry
variable {V : Cartesian N → ℝ} {g : Cartesian N → Cartesian N}
  {r : Fin N → Vec3} {F : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ}
open Filter Topology
variable {U : Set (Cartesian N)}
/-- Global symmetry restricts to any open neighborhood of the equilibrium. -/
theorem IsEuclideanInvariantEquilibrium.toLocal (h : IsEuclideanInvariantEquilibrium V g r F)
    (hU : IsOpen U) (hx : toCartesian r ∈ U) : IsLocalEuclideanInvariantEquilibrium U V g r F :=
  ⟨hU, hx, fun x _ => h.hasGrad x, h.equilibrium, h.hasHessian,
    fun t x _ _ => h.trans_invariant t x, fun R ho hd x _ _ => h.rot_invariant R ho hd x⟩
private theorem local_gradient_translate (h : IsLocalEuclideanInvariantEquilibrium U V g r F)
    (t : Vec3) (x : Cartesian N) (hx : x ∈ U) (htx : translateConfig t x ∈ U) :
    g (translateConfig t x) = g x := by
  have ht : HasFDerivAt (translateConfig t) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const (fun ia : Fin N × Fin 3 => t ia.2)
  have heq : V =ᶠ[𝓝 x] V ∘ translateConfig t := by
    filter_upwards [h.isOpen.mem_nhds hx, ht.continuousAt (h.isOpen.mem_nhds htx)]
      with y hy hty using (h.trans_invariant t y hy hty).symm
  have hd := ((h.hasGrad _ htx).comp x ht).congr_of_eventuallyEq heq
  funext i
  have he := DFunLike.congr_fun (hd.unique (h.hasGrad x hx)) (Pi.single i 1)
  change g (translateConfig t x) ⬝ᵥ Pi.single i 1 = g x ⬝ᵥ Pi.single i 1 at he
  simpa only [dotProduct_single_one] using he
private theorem local_gradient_rotate (h : IsLocalEuclideanInvariantEquilibrium U V g r F)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hO : Rᵀ * R = 1) (hD : R.det = 1)
    (hx : rotateConfig R (toCartesian r) ∈ U) :
    g (rotateConfig R (toCartesian r)) = 0 := by
  let L : Cartesian N →ₗ[ℝ] Cartesian N := {
    toFun := rotateConfig R
    map_add' := fun x y => funext fun ia =>
      congrFun (mulVec_add R (fun j => x (ia.1, j)) (fun j => y (ia.1, j))) ia.2
    map_smul' := fun c x => funext fun ia =>
      congrFun (mulVec_smul R c (fun j => x (ia.1, j))) ia.2 }
  have ht := L.toContinuousLinearMap.hasFDerivAt (x := toCartesian r)
  have heq : V =ᶠ[𝓝 (toCartesian r)] V ∘ ⇑L.toContinuousLinearMap := by
    filter_upwards [h.isOpen.mem_nhds h.mem, ht.continuousAt (h.isOpen.mem_nhds hx)]
      with y hy hry using (h.rot_invariant R hO hD y hy hry).symm
  have hd := ((h.hasGrad _ hx).comp (toCartesian r) ht).congr_of_eventuallyEq heq
  have hi (w : Cartesian N) : rotateConfig R (rotateConfig Rᵀ w) = w := by
    funext ia
    change (R *ᵥ (Rᵀ *ᵥ fun j => w (ia.1, j))) ia.2 = _
    rw [mulVec_mulVec, mul_eq_one_comm.mp hO, one_mulVec]
  funext i
  have he := DFunLike.congr_fun (hd.unique (h.hasGrad _ h.mem))
    (rotateConfig Rᵀ (Pi.single i 1))
  change g (rotateConfig R (toCartesian r)) ⬝ᵥ rotateConfig R (rotateConfig Rᵀ (Pi.single i 1)) =
    g (toCartesian r) ⬝ᵥ rotateConfig Rᵀ (Pi.single i 1) at he
  rw [hi, h.equilibrium, zero_dotProduct, dotProduct_single_one] at he
  exact he
/-- A common translation preserves the Cartesian gradient. -/
theorem gradient_translate_invariant (h : IsEuclideanInvariantEquilibrium V g r F)
    (t : Vec3) (x : Cartesian N) : g (translateConfig t x) = g x :=
  local_gradient_translate (h.toLocal isOpen_univ (Set.mem_univ _)) t x
    (Set.mem_univ _) (Set.mem_univ _)
/-- A proper rotation takes an equilibrium to another stationary configuration. -/
theorem gradient_rotate_eq_zero_at_equilibrium (h : IsEuclideanInvariantEquilibrium V g r F)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hO : Rᵀ * R = 1) (hD : R.det = 1) :
    g (rotateConfig R (toCartesian r)) = 0 :=
  local_gradient_rotate (h.toLocal isOpen_univ (Set.mem_univ _)) hO hD (Set.mem_univ _)
open Chemlib.Structure.PointGroupOperations Chemlib.Structure.PointGroupRepresentation in
/-- Acting on each nucleus by a proper point-group operation preserves equilibrium. -/
theorem gradient_cartesianRep_eq_zero (h : IsEuclideanInvariantEquilibrium V g r F)
    {G : Subgroup O3} (Q : G) (hq : Q ∈ properRotations G) :
    g (toCartesian (fun i => cartesianRepReal G Q (r i))) = 0 :=
  gradient_rotate_eq_zero_at_equilibrium h
    ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp Q.val.property) ((mem_properRotations Q).mp hq)
private theorem stationary_path (h : IsLocalEuclideanInvariantEquilibrium U V g r F)
    {p : ℝ → Cartesian N} {v : Cartesian N} (hp : p 0 = toCartesian r)
    (hd : HasDerivAt p v 0) (hz : ∀ s, p s ∈ U → g (p s) = 0) : F *ᵥ v = 0 := by
  have hg := h.hasHessian
  rw [← hp] at hg
  have hc := hg.comp_hasDerivAt 0 hd
  have heq : (fun _ => (0 : Cartesian N)) =ᶠ[𝓝 0] g ∘ p := by
    filter_upwards [hd.continuousAt (h.isOpen.mem_nhds (hp.symm ▸ h.mem : p 0 ∈ U))]
      with s hs using (hz s hs).symm
  exact (hc.congr_of_eventuallyEq heq).unique (hasDerivAt_const _ _)
private theorem rotation_path (h : IsLocalEuclideanInvariantEquilibrium U V g r F)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (w : Vec3)
    (hR : ∀ s, (R s)ᵀ * R s = 1 ∧ (R s).det = 1) (h0 : R 0 = 1)
    (hd : ∀ a : Vec3, HasDerivAt (fun s => R s *ᵥ a) (w ⨯₃ a) 0) :
    F *ᵥ rigidVelocity r (0, w) = 0 := by
  apply stationary_path h (p := fun s => rotateConfig (R s) (toCartesian r))
  · funext ia
    simp [rotateConfig, h0]
  · apply hasDerivAt_pi.mpr
    intro ia
    simpa [rigidVelocity, rotateConfig, toCartesian] using
      hasDerivAt_pi.mp (hd (r ia.1)) ia.2
  · exact fun s => local_gradient_rotate h (hR s).1 (hR s).2
/-- Translation and infinitesimal rotation velocities lie in the Hessian kernel
even when the potential has singularities outside the open neighborhood. -/
theorem hessian_mulVec_rigid_eq_zero_of_local
    (h : IsLocalEuclideanInvariantEquilibrium U V g r F)
    {u : Cartesian N} (hu : u ∈ rigidSubspace r) : F *ᵥ u = 0 := by
  obtain ⟨⟨t, w⟩, rfl⟩ := hu
  have ht : F *ᵥ rigidVelocity r (t, 0) = 0 := by
    apply stationary_path h (p := fun s => translateConfig (s • t) (toCartesian r))
    · funext ia
      simp [translateConfig]
    · apply hasDerivAt_pi.mpr
      intro ia
      simpa [translateConfig, rigidVelocity] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (t ia.2)).const_add (toCartesian r ia)
    · intro s hs
      rw [local_gradient_translate h _ _ h.mem hs, h.equilibrium]
  have dc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have ds : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hX : F *ᵥ rigidVelocity r (0, ![1, 0, 0]) = 0 := by
    apply rotation_path h rotX
    · intro s
      obtain ⟨ho, hd, _, _, _, _⟩ := elementaryRotations_mem_SO3 s
      exact ⟨ho, hd⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotX]
    · intro a
      apply hasDerivAt_pi.mpr
      intro j
      fin_cases j <;> simp [rotX, mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
      · simpa using hasDerivAt_const (0 : ℝ) (a 0)
      · simpa using (dc.mul_const (a 1)).fun_add (ds.neg.mul_const (a 2))
      · simpa using (ds.mul_const (a 1)).fun_add (dc.mul_const (a 2))
  have hY : F *ᵥ rigidVelocity r (0, ![0, 1, 0]) = 0 := by
    apply rotation_path h rotY
    · intro s
      obtain ⟨_, _, ho, hd, _, _⟩ := elementaryRotations_mem_SO3 s
      exact ⟨ho, hd⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotY]
    · intro a
      apply hasDerivAt_pi.mpr
      intro j
      fin_cases j <;> simp [rotY, mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
      · simpa using (dc.mul_const (a 0)).fun_add (ds.mul_const (a 2))
      · simpa using hasDerivAt_const (0 : ℝ) (a 1)
      · simpa using (ds.neg.mul_const (a 0)).fun_add (dc.mul_const (a 2))
  have hZ : F *ᵥ rigidVelocity r (0, ![0, 0, 1]) = 0 := by
    apply rotation_path h rotZ
    · intro s
      obtain ⟨_, _, _, _, ho, hd⟩ := elementaryRotations_mem_SO3 s
      exact ⟨ho, hd⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotZ]
    · intro a
      apply hasDerivAt_pi.mpr
      intro j
      fin_cases j <;> simp [rotZ, mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
      · simpa using (dc.mul_const (a 0)).fun_add (ds.neg.mul_const (a 1))
      · simpa using (ds.mul_const (a 0)).fun_add (dc.mul_const (a 1))
      · simpa using hasDerivAt_const (0 : ℝ) (a 2)
  have hw : (t, w) = (t, (0 : Vec3)) + w 0 • ((0 : Vec3), (![1, 0, 0] : Vec3)) +
      w 1 • ((0 : Vec3), (![0, 1, 0] : Vec3)) + w 2 • ((0 : Vec3), (![0, 0, 1] : Vec3)) := by
    ext j <;> fin_cases j <;> simp
  rw [hw]
  simp only [map_add, map_smul, mulVec_add, mulVec_smul, ht, hX, hY, hZ, smul_zero, add_zero]
/-- The Hessian of an invariant potential annihilates every rigid velocity at equilibrium. -/
theorem hessian_mulVec_rigid_eq_zero (h : IsEuclideanInvariantEquilibrium V g r F)
    {u : Cartesian N} (hu : u ∈ rigidSubspace r) : F *ᵥ u = 0 :=
  hessian_mulVec_rigid_eq_zero_of_local (h.toLocal isOpen_univ (Set.mem_univ _)) hu
/-- Local symmetry suffices for the isolated-molecule normal mode decomposition. -/
def isolatedMoleculeOfLocalEuclideanInvariant (M : ModelAssumptions N)
    (h : IsLocalEuclideanInvariantEquilibrium U V g M.position M.force) :
    IsolatedMoleculeAssumptions N :=
  ⟨M, fun _ hu => hessian_mulVec_rigid_eq_zero_of_local h hu⟩
/-- Promote a Euclidean-invariant equilibrium model to isolated-molecule assumptions. -/
def isolatedMoleculeOfEuclideanInvariant (M : ModelAssumptions N)
    (h : IsEuclideanInvariantEquilibrium V g M.position M.force) : IsolatedMoleculeAssumptions N :=
  ⟨M, fun _ hu => hessian_mulVec_rigid_eq_zero h hu⟩
/-- Euclidean invariance makes force responses orthogonal to rigid velocities. -/
theorem force_orthogonal_rigid_of_euclideanInvariant (M : ModelAssumptions N)
    (h : IsEuclideanInvariantEquilibrium V g M.position M.force) (v : Cartesian N)
    {u : Cartesian N} (hu : u ∈ rigidSubspace M.position) : u ⬝ᵥ (M.force *ᵥ v) = 0 :=
  (isolatedMoleculeOfEuclideanInvariant M h).force_orthogonal_rigid v hu
/-- A nonzero squared frequency excludes rigid motion from the corresponding mode. -/
theorem mode_mem_vibrationalSubspace_of_euclideanInvariant (M : ModelAssumptions N)
    (h : IsEuclideanInvariantEquilibrium V g M.position M.force) {v : Cartesian N} {l : ℝ}
    (hl : l ≠ 0) (he : M.force *ᵥ v = l • (nuclearMass M.mass *ᵥ v)) :
    v ∈ vibrationalSubspace M.mass M.position :=
  (isolatedMoleculeOfEuclideanInvariant M h).mode_mem_vibrationalSubspace hl he
end Symmetry
/-- A quartic bond potential with a nonzero rank-one Hessian at unit separation. -/
theorem isEuclideanInvariantEquilibrium_witness :
    let q : Cartesian 2 → ℝ := fun x => (∑ j : Fin 3, (x (0, j) - x (1, j)) ^ 2) - 1
    let V : Cartesian 2 → ℝ := fun x => (1 / 8 : ℝ) * q x ^ 2
    let g : _ → Cartesian 2 := fun x a => (if a.1=0 then 1/2 else -(1/2))*q x*(x (0,a.2)-x (1,a.2))
    let r : Fin 2 → Vec3 := ![![(1 / 2 : ℝ), 0, 0], ![-(1 / 2 : ℝ), 0, 0]]
    let b : Cartesian 2 := fun ia => ![![(1 : ℝ), 0, 0], ![-(1 : ℝ), 0, 0]] ia.1 ia.2
    let F : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := Matrix.vecMulVec b b
    IsEuclideanInvariantEquilibrium V g r F ∧ F.PosSemidef ∧ F ≠ 0 := by
  intro q V g r b F
  have dd (x : Cartesian 2) (j : Fin 3) :=
    (hasFDerivAt_apply (𝕜 := ℝ) (0, j) x).sub (hasFDerivAt_apply (𝕜 := ℝ) (1, j) x)
  have dq (x : Cartesian 2) := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (dd x j).pow 2)).sub_const (1 : ℝ)
  have hq : q (toCartesian r) = 0 := by norm_num [q, toCartesian, r, Fin.sum_univ_three]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    convert! ((dq x).pow 2).const_mul (1 / 8 : ℝ) using 1
    ext u
    change g x ⬝ᵥ u = _
    simp [g, q, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · funext a
    simp [g, hq]
  · apply hasFDerivAt_pi'.mpr
    rintro ⟨i, j⟩
    convert! ((dq (toCartesian r)).const_mul
      (if i = 0 then (1 / 2 : ℝ) else -(1 / 2))).fun_mul (dd (toCartesian r) j) using 1
    ext u
    change (F *ᵥ u) (i, j) = _
    rw [show F = vecMulVec b b from rfl, vecMulVec_mulVec, op_smul_eq_smul]
    fin_cases i <;> fin_cases j <;>
      norm_num [b, r, toCartesian, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] <;> ring
  · intro t x
    simp [V, q, translateConfig]
  · intro R hO _ x
    let d : Vec3 := fun j => x (0, j) - x (1, j)
    have hd : (R *ᵥ d) ⬝ᵥ (R *ᵥ d) = d ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
    have he : q (rotateConfig R x) = q x := by
      simp only [q, rotateConfig, ← Pi.sub_apply, ← mulVec_sub, sq]
      exact congrArg (· - 1) hd
    simp only [V, he]
  · simpa [F] using posSemidef_vecMulVec_self_star b
  · intro hz
    have he := congrArg (fun A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ =>
      A (0, 0) (0, 0)) hz
    norm_num [F, vecMulVec, b] at he
open Chemlib.Foundations.Premises
/-- Energy spacing for a mode with squared angular frequency λ. -/
def modeSpacing (p : PlanckConstant) (l : ℝ) : ℝ := p.h * Real.sqrt l / (2 * Real.pi)
open Chemlib.Foundations.Units in
/-- Restoring energy units from a nonnegative angular frequency gives the mode spacing. -/
theorem modeSpacing_of_frequency (p : PlanckConstant) (ω : Quantity Frequency) (h : 0 ≤ ω.value) :
    (Quantity.cast (by dim_eq) ((⟨p.h⟩ : Quantity Action) * ω) : Quantity Energy).value /
      (2 * Real.pi) = modeSpacing p (ω.value ^ 2) := by
  rw [modeSpacing, Real.sqrt_sq h]
  rfl
/-- A stable nonzero normal mode has positive spacing. -/
theorem normalModeSpacing_pos (p : PlanckConstant) {m : ι → ℝ} (_hm : ∀ i, 0 < m i)
    {F : Matrix ι ι ℝ} (hF : F.IsHermitian) (k : ι) (hl : 0 < normalEigenvalue m hF k) :
    0 < modeSpacing p (normalEigenvalue m hF k) :=
  div_pos (mul_pos p.h_pos (Real.sqrt_pos.mpr hl)) (mul_pos two_pos Real.pi_pos)
/-- Recover the angular frequency factor from the mode spacing. -/
@[chemlib_simp] theorem modeSpacing_mul_two_pi (p : PlanckConstant) {l : ℝ} (_hl : 0 < l) :
    modeSpacing p l * (2 * Real.pi) = p.h * Real.sqrt l :=
  div_mul_cancel₀ _ (mul_pos two_pos Real.pi_pos).ne'

end
/-- One unit mass with identity force matrix satisfies the harmonic assumptions. -/
theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1) :=
  ⟨⟨fun _ => 0, fun _ => 1, fun _ => one_pos, 1, Matrix.PosSemidef.one⟩⟩
end Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes
