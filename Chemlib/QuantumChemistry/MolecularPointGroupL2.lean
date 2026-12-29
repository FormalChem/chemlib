/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Operators.CoulombSelfAdjointL2
public import Chemlib.QuantumChemistry.MolecularSymmetryAction
public import Chemlib.Structure.StructureClass

/-!
# Molecular symmetries on the fermionic Hilbert space

Configurations are expressed in orthonormal three-dimensional blocks. We use the
intersection of H² and the maximal multiplication domain of the molecular potential.
No uniform bound for H² functions in dimension 3N is assumed.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.MolecularPointGroupL2

open MeasureTheory Filter FourierTransform Operators
open Chemlib.Foundations.Units Chemlib.Structure
open scoped SchwartzMap

variable {M N d : ℕ}

/-- Orthogonal transformations of physical space, including reflections. -/
abbrev Ortho := E3 ≃ₗᵢ[ℝ] E3

/-- Fixed nuclei with charges in atomic units. -/
structure NuclearGeometry (M : ℕ) where
  /-- Positions relative to the symmetry center. -/
  pos : Fin M → E3
  /-- Nuclear charges. -/
  charge : Fin M → ℝ

/-- A spatial symmetry together with a compatible relabeling. -/
def IsNuclearSymmetry (g : NuclearGeometry M) (R : Ortho) (π : Equiv.Perm (Fin M)) : Prop :=
  (∀ a, R (g.pos a) = g.pos (π a)) ∧ ∀ a, g.charge (π a) = g.charge a

variable {g : NuclearGeometry M} {R S : Ortho} {π τ : Equiv.Perm (Fin M)}

/-- Composition respects both positions and charges. -/
theorem IsNuclearSymmetry.mul (h : IsNuclearSymmetry g R π) (k : IsNuclearSymmetry g S τ) :
    IsNuclearSymmetry g (R * S) (π * τ) :=
  ⟨fun a => (congrArg R (k.1 a)).trans (h.1 _), fun a => (h.2 (τ a)).trans (k.2 a)⟩

/-- Reversing a symmetry reverses the site permutation. -/
theorem IsNuclearSymmetry.inv (h : IsNuclearSymmetry g R π) :
    IsNuclearSymmetry g R.symm π.symm := by
  constructor
  · intro a
    rw [LinearIsometryEquiv.symm_apply_eq, h.1, Equiv.apply_symm_apply]
  · intro a
    simpa using (h.2 (π.symm a)).symm

/-- Full spatial stabilizer. Collinear geometries can have continuous stabilizers. -/
def stabilizer (g : NuclearGeometry M) : Subgroup Ortho where
  carrier := {R | ∃ π, IsNuclearSymmetry g R π}
  one_mem' := ⟨1, fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro R S ⟨π, h⟩ ⟨τ, k⟩
    exact ⟨π * τ, h.mul k⟩
  inv_mem' := by
    rintro R ⟨π, h⟩
    exact ⟨π.symm, h.inv⟩

/-- A finite subgroup of the nuclear stabilizer. -/
structure PointGroup (g : NuclearGeometry M) extends Subgroup Ortho where
  /-- Finiteness is imposed only on the chosen subgroup. -/
  finite : Set.Finite carrier
  /-- Every element admits a charge-preserving site permutation. -/
  compatible : toSubgroup ≤ stabilizer g

/-- One-electron attraction with totalized division at collisions. -/
def nuclearPotential (g : NuclearGeometry M) (r : E3) : ℝ :=
  -∑ a, g.charge a / ‖r - g.pos a‖

/-- Nuclear attraction is constant on spatial orbits. -/
theorem V_nuc_invariant (h : IsNuclearSymmetry g R π) (r : E3) :
    nuclearPotential g (R r) = nuclearPotential g r := by
  unfold nuclearPotential
  rw [← Equiv.sum_comp π (fun a => g.charge a / ‖R r - g.pos a‖)]
  simp only [h.2, ← h.1, ← map_sub, R.norm_map]

/-- Physical coordinate blocks. -/
abbrev Blocks (N : ℕ) := PiLp 2 (fun _ : Fin N => E3)

/-- Flat Euclidean configuration space. -/
abbrev E3N (N : ℕ) := E (3 * N)

/-- Orthonormal coordinates identifying block and flat configurations. -/
def blocks (N : ℕ) : E3N N ≃ₗᵢ[ℝ] Blocks N :=
  ((stdOrthonormalBasis ℝ (Blocks N)).reindex (finCongr (by
    rw [(WithLp.linearEquiv 2 ℝ (Fin N → E3)).finrank_eq]
    simp [Module.finrank_pi_fintype, E3, E, mul_comm]))).repr.symm

/-- Complex many-electron Hilbert space. -/
abbrev L2Space3N (N : ℕ) := L2Space (3 * N)

/-- Orthogonal change of coordinates acting on wave functions by inverse substitution. -/
def pullback (U : E d ≃ₗᵢ[ℝ] E d) : L2Space d ≃ₗᵢ[ℂ] L2Space d :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ _ U.symm.measurePreserving)
    (Lp.compMeasurePreservingₗ ℂ _ U.measurePreserving)
    (by
      ext1 u
      exact (Lp.compMeasurePreserving_comp_apply u U.measurePreserving
        U.symm.measurePreserving).symm.trans (by simp))
    (by
      ext1 u
      exact (Lp.compMeasurePreserving_comp_apply u U.symm.measurePreserving
        U.measurePreserving).symm.trans (by simp))

/-- Representative formula for pullback. -/
theorem pullback_ae (U : E d ≃ₗᵢ[ℝ] E d) (u : L2Space d) :
    ⇑(pullback U u) =ᵐ[volume] u ∘ U.symm :=
  Lp.coeFn_compMeasurePreserving u U.symm.measurePreserving

/-- Pullbacks respect multiplication. -/
theorem pullback_mul (U V : E d ≃ₗᵢ[ℝ] E d) (u : L2Space d) :
    pullback (U * V) u = pullback U (pullback V u) :=
  Lp.compMeasurePreserving_comp_apply u V.symm.measurePreserving U.symm.measurePreserving

/-- Simultaneous rotation or reflection of all electron coordinates. -/
def diagonal (N : ℕ) (R : Ortho) : E3N N ≃ₗᵢ[ℝ] E3N N :=
  (blocks N).trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Fin N => R)).trans (blocks N).symm)

/-- Relabeling of electrons. -/
def permute (N : ℕ) (σ : Equiv.Perm (Fin N)) : E3N N ≃ₗᵢ[ℝ] E3N N :=
  (blocks N).trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ E3 σ).trans (blocks N).symm)

/-- The spatial action on a single block. -/
theorem diagonal_apply (R : Ortho) (x : E3N N) (i : Fin N) :
    blocks N (diagonal N R x) i = R (blocks N x i) := by
  simp only [diagonal, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The permutation action on a single block. -/
theorem permute_apply (σ : Equiv.Perm (Fin N)) (x : E3N N) (i : Fin N) :
    blocks N (permute N σ x) i = blocks N x (σ.symm i) := by
  simp only [permute, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Diagonal unitary action. -/
def diagAction (N : ℕ) (R : Ortho) := pullback (diagonal N R)

/-- Unitary electron exchange. -/
def permAction (N : ℕ) (σ : Equiv.Perm (Fin N)) := pullback (permute N σ)

/-- Inverse substitution applies the inverse spatial map in every block. -/
theorem diagonal_symm_apply (R : Ortho) (x : E3N N) (i : Fin N) :
    blocks N ((diagonal N R).symm x) i = R.symm (blocks N x i) := by
  rw [LinearIsometryEquiv.eq_symm_apply, ← diagonal_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Composition law for simultaneous spatial transformations. -/
theorem diagAction_mul (R S : Ortho) (u : L2Space3N N) :
    diagAction N (R * S) u = diagAction N R (diagAction N S u) := by
  unfold diagAction
  rw [← pullback_mul]
  suffices diagonal N (R * S) = diagonal N R * diagonal N S by rw [this]
  ext1 x
  apply (blocks N).injective
  ext1 i
  change _ = blocks N (diagonal N R (diagonal N S x)) i
  rw [diagonal_apply, diagonal_apply, diagonal_apply]
  rfl

/-- Composition law for electron exchanges. -/
theorem permAction_mul (σ ρ : Equiv.Perm (Fin N)) (u : L2Space3N N) :
    permAction N (σ * ρ) u = permAction N σ (permAction N ρ u) := by
  unfold permAction
  rw [← pullback_mul]
  suffices permute N (σ * ρ) = permute N σ * permute N ρ by rw [this]
  ext1 x
  apply (blocks N).injective
  ext1 i
  change _ = blocks N (permute N σ (permute N ρ x)) i
  rw [permute_apply, permute_apply, permute_apply]
  rfl

/-- Rotations and reflections commute with electron exchange. -/
theorem actions_commute (R : Ortho) (σ : Equiv.Perm (Fin N)) (u : L2Space3N N) :
    diagAction N R (permAction N σ u) = permAction N σ (diagAction N R u) := by
  unfold diagAction permAction
  rw [← pullback_mul, ← pullback_mul]
  suffices diagonal N R * permute N σ = permute N σ * diagonal N R by rw [this]
  ext1 x
  apply (blocks N).injective
  ext1 i
  change blocks N (diagonal N R (permute N σ x)) i = blocks N (permute N σ (diagonal N R x)) i
  rw [diagonal_apply, permute_apply, permute_apply, diagonal_apply]

/-- The sign representation component for electron exchange. -/
def fermionicSubspace (N : ℕ) : Submodule ℂ (L2Space3N N) where
  carrier := {u | ∀ σ, permAction N σ u = ((Equiv.Perm.sign σ : ℤ) : ℂ) • u}
  zero_mem' := fun σ => by simp
  add_mem' := fun {u v} hu hv σ => by rw [map_add, hu σ, hv σ, smul_add]
  smul_mem' := fun c u hu σ => by rw [map_smul, hu σ, smul_comm]

/-- Antisymmetry is a closed condition, hence the induced space is Hilbert. -/
theorem fermionic_closed (N : ℕ) : IsClosed (fermionicSubspace N : Set (L2Space3N N)) := by
  change IsClosed {u : L2Space3N N | ∀ σ, permAction N σ u = ((Equiv.Perm.sign σ : ℤ) : ℂ) • u}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun σ => isClosed_eq (permAction N σ).continuous
    (continuous_id.const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ))

/-- Completeness in the inherited norm. -/
instance (N : ℕ) : CompleteSpace (fermionicSubspace N) :=
  (fermionic_closed N).completeSpace_coe

/-- Diagonal transformations preserve antisymmetry. -/
theorem diag_fermionic (R : Ortho) {u : L2Space3N N} (hu : u ∈ fermionicSubspace N) :
    diagAction N R u ∈ fermionicSubspace N := by
  intro σ
  rw [← actions_commute, hu σ, map_smul]

/-- Rows are electron coordinates and columns are orbitals. -/
def orbitalMatrix (φ : Fin N → L2Space 3) (x : E3N N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => φ j (blocks N x i)

/-- Product integrability needed for each term of the determinant expansion. -/
def ProductL2 (φ : Fin N → L2Space 3) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), MemLp (fun x : E3N N => ∏ i, φ i (blocks N x (σ i))) 2 volume

/-- Finite sums of signed orbital products are square integrable. -/
theorem det_memLp (φ : Fin N → L2Space 3) (h : ProductL2 φ) :
    MemLp (fun x => (orbitalMatrix φ x).det) 2 volume := by
  simp_rw [Matrix.det_apply']
  exact memLp_finsetSum _ fun σ _ => (h σ).const_mul _

/-- Unnormalized Slater determinant. -/
def slater (φ : Fin N → L2Space 3) (h : ProductL2 φ) : L2Space3N N :=
  (det_memLp φ h).toLp _

/-- Pullback by an exchange permutes the rows of a Slater determinant. -/
theorem slater_fermionic (φ : Fin N → L2Space 3) (h : ProductL2 φ) :
    slater φ h ∈ fermionicSubspace N := by
  intro σ
  apply Lp.ext
  have he : ⇑(slater φ h) =ᵐ[volume] fun x => (orbitalMatrix φ x).det :=
    (det_memLp φ h).coeFn_toLp
  refine ((pullback_ae (permute N σ) _).trans
    ((permute N σ).symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp he)).trans ?_
  filter_upwards [Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (slater φ h), he] with x hs hx
  have hm : orbitalMatrix φ ((permute N σ).symm x) = (orbitalMatrix φ x).submatrix σ id := by
    ext i j
    change φ j (blocks N ((permute N σ).symm x) i) = φ j (blocks N x (σ i))
    have e := permute_apply σ ((permute N σ).symm x) (σ i)
    rw [LinearIsometryEquiv.apply_symm_apply, Equiv.symm_apply_apply] at e
    rw [e]
  rw [Function.comp_apply, hm, Matrix.det_permute, hs, Pi.smul_apply, hx, smul_eq_mul]

private theorem pull_schwartz (U : E d ≃ₗᵢ[ℝ] E d) (f : 𝓢(E d, ℂ)) :
    pullback U (f.toLp 2) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.symm.toContinuousLinearEquiv f).toLp 2 := by
  apply Lp.ext
  exact ((pullback_ae U _).trans
    (U.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp (p := 2) (by norm_num) volume))).trans
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.symm.toContinuousLinearEquiv f).coeFn_toLp
        (p := 2) (by norm_num) volume).symm

/-- Orthogonal covariance of the Plancherel transform, by Schwartz density. -/
theorem fourier_pullback (U : E d ≃ₗᵢ[ℝ] E d) (u : L2Space d) :
    𝓕 (pullback U u) = pullback U (𝓕 u) := by
  apply DenseRange.induction_on (p := fun v : L2Space d => 𝓕 (pullback U v) = pullback U (𝓕 v))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
  · have hc := (Lp.fourierTransformₗᵢ (E d) ℂ).continuous
    exact isClosed_eq (hc.comp (pullback U).continuous) ((pullback U).continuous.comp hc)
  intro f
  change 𝓕 (pullback U (f.toLp 2)) = pullback U (𝓕 (f.toLp 2))
  rw [pull_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, pull_schwartz]
  congr 1
  ext x
  exact Real.fourier_comp_linearIsometry U.symm f x

private theorem weighted_pullback (U : E d ≃ₗᵢ[ℝ] E d) (u : L2Space d) :
    freeWeighted (pullback U u) =ᵐ[volume] freeWeighted u ∘ U.symm := by
  filter_upwards [pullback_ae U (𝓕 u)] with x hx
  simp only [freeWeighted, fourier_pullback, hx, Function.comp_apply, freeSymbol,
    LinearIsometryEquiv.norm_map]

/-- Orthogonal transformations preserve the H² domain. -/
theorem pullback_freeDom (U : E d ≃ₗᵢ[ℝ] E d) {u : L2Space d} (h : u ∈ freeLaplacianDom d) :
    pullback U u ∈ freeLaplacianDom d :=
  (((mem_freeLaplacianDom u).mp h).comp_measurePreserving U.symm.measurePreserving).ae_eq
    (weighted_pullback U u).symm

/-- The free Laplacian commutes with all configuration isometries fixing the origin. -/
theorem pullback_free (U : E d ≃ₗᵢ[ℝ] E d) (u : freeLaplacianDom d) :
    pullback U ((freeLaplacianL2 d).op u) =
      (freeLaplacianL2 d).op ⟨pullback U u.val, pullback_freeDom U u.property⟩ := by
  let v : freeLaplacianDom d := ⟨pullback U u.val, pullback_freeDom U u.property⟩
  suffices 𝓕 (pullback U (freeLaplacianAction d u)) = 𝓕 (freeLaplacianAction d v) from
    (Lp.fourierTransformₗᵢ (E d) ℂ).injective this
  rw [fourier_pullback]
  apply Lp.ext
  exact ((pullback_ae U _).trans (U.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (freeLaplacianAction_fourier u))).trans
      ((freeLaplacianAction_fourier v).trans (weighted_pullback U u.val)).symm

/-- Each distinct unordered pair contributes once. -/
def repulsion (x : E3N N) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / ‖blocks N x i - blocks N x j‖ else 0

/-- Ordered-pair formula. Diagonal terms vanish by totalized division. -/
theorem twice_repulsion (x : E3N N) :
    2 * repulsion x = ∑ i, ∑ j, 1 / ‖blocks N x i - blocks N x j‖ := by
  let f (i j : Fin N) := if i < j then 1 / ‖blocks N x i - blocks N x j‖ else 0
  have e : repulsion x = ∑ i, ∑ j, f j i := Finset.sum_comm
  rw [two_mul, e]
  conv_lhs => rhs; rw [← e, repulsion]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [f, h, h.not_gt]
  · simp [f, h]
  · simp [f, h, h.not_gt, norm_sub_rev (blocks N x j) (blocks N x i)]

/-- Molecular Coulomb potential in atomic units. -/
def molecularPotential (g : NuclearGeometry M) (N : ℕ) (x : E3N N) : ℝ :=
  (∑ i, nuclearPotential g (blocks N x i)) + repulsion x

/-- A common orthogonal transformation preserves all pair distances. -/
theorem V_mol_diagonal (h : IsNuclearSymmetry g R π) (x : E3N N) :
    molecularPotential g N (diagonal N R x) = molecularPotential g N x := by
  simp only [molecularPotential, repulsion, diagonal_apply, V_nuc_invariant h,
    ← map_sub, R.norm_map]

/-- Electron labels do not affect molecular energy. -/
theorem V_mol_permute (g : NuclearGeometry M) (σ : Equiv.Perm (Fin N)) (x : E3N N) :
    molecularPotential g N (permute N σ x) = molecularPotential g N x := by
  unfold molecularPotential
  congr 1
  · exact Fintype.sum_equiv σ.symm _ _ fun i => by rw [permute_apply]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [twice_repulsion, twice_repulsion]
  refine Fintype.sum_equiv σ.symm _ _ fun i => Fintype.sum_equiv σ.symm _ _ fun j => ?_
  rw [permute_apply, permute_apply]

/-- Multiplication before passage to L² equivalence classes. -/
def weighted (g : NuclearGeometry M) (u : L2Space3N N) (x : E3N N) : ℂ :=
  molecularPotential g N x * u x

/-- Pointwise multiplication respects addition almost everywhere. -/
theorem weighted_add (g : NuclearGeometry M) (u v : L2Space3N N) :
    weighted g (u + v) =ᵐ[volume] weighted g u + weighted g v := by
  filter_upwards [Lp.coeFn_add u v] with x hx
  simp only [weighted, hx, Pi.add_apply, mul_add]

/-- Pointwise multiplication respects complex scaling almost everywhere. -/
theorem weighted_smul (g : NuclearGeometry M) (c : ℂ) (u : L2Space3N N) :
    weighted g (c • u) =ᵐ[volume] c • weighted g u := by
  filter_upwards [Lp.coeFn_smul c u] with x hx
  simp only [weighted, hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Common operator domain. The extra condition is square integrability of VΨ
over the full set of electron coordinates, including all spectator variables. -/
def molDom (g : NuclearGeometry M) (N : ℕ) : Submodule ℂ (L2Space3N N) where
  carrier := {u | u ∈ freeLaplacianDom (3 * N) ∧ MemLp (weighted g u) 2 volume}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    have h := weighted_smul g 0 (0 : L2Space3N N)
    simp only [zero_smul] at h
    exact MemLp.zero.ae_eq h.symm
  add_mem' := fun {u v} hu hv => ⟨Submodule.add_mem _ hu.1 hv.1,
    (hu.2.add hv.2).ae_eq (weighted_add g u v).symm⟩
  smul_mem' := fun c u hu => ⟨Submodule.smul_mem _ c hu.1,
    (hu.2.const_smul c).ae_eq (weighted_smul g c u).symm⟩

/-- The molecular domain lies in H². -/
theorem molDom_le (g : NuclearGeometry M) (N : ℕ) : molDom g N ≤ freeLaplacianDom (3 * N) :=
  fun _ h => h.1

/-- Potential energy on the common domain. -/
def potential (g : NuclearGeometry M) (N : ℕ) : molDom g N →ₗ[ℂ] L2Space3N N where
  toFun u := u.property.2.toLp _
  map_add' u v := by
    apply Lp.ext
    refine ((u + v).property.2.coeFn_toLp.trans (weighted_add g u.val v.val)).trans
      ((Lp.coeFn_add _ _).trans ?_).symm
    filter_upwards [u.property.2.coeFn_toLp, v.property.2.coeFn_toLp] with x hx hy
    rw [Pi.add_apply, Pi.add_apply, hx, hy]
  map_smul' c u := by
    apply Lp.ext
    refine ((c • u).property.2.coeFn_toLp.trans (weighted_smul g c u.val)).trans
      ((Lp.coeFn_smul c _).trans ?_).symm
    filter_upwards [u.property.2.coeFn_toLp] with x hx
    rw [Pi.smul_apply, Pi.smul_apply, hx]

/-- Molecular Hamiltonian with kinetic coefficient one. -/
def molecularHamiltonian (g : NuclearGeometry M) (N : ℕ) : molDom g N →ₗ[ℂ] L2Space3N N :=
  (freeLaplacianAction _).comp (Submodule.inclusion (molDom_le g N)) + potential g N

variable {U : E3N N ≃ₗᵢ[ℝ] E3N N}

private theorem potential_pull
    (h : ∀ x, molecularPotential g N (U x) = molecularPotential g N x) (u : L2Space3N N) :
    weighted g (pullback U u) =ᵐ[volume] weighted g u ∘ U.symm := by
  filter_upwards [pullback_ae U u] with x hx
  have he := h (U.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  simp only [weighted, hx, Function.comp_apply, he]

/-- Any orthogonal symmetry of the potential preserves the common domain. -/
theorem pull_molDom
    (h : ∀ x, molecularPotential g N (U x) = molecularPotential g N x) {u : L2Space3N N}
    (hu : u ∈ molDom g N) : pullback U u ∈ molDom g N :=
  ⟨pullback_freeDom U hu.1, (hu.2.comp_measurePreserving U.symm.measurePreserving).ae_eq
    (potential_pull h u).symm⟩

/-- Intertwining on the common domain, with both domain witnesses explicit. -/
theorem pull_H_mol
    (h : ∀ x, molecularPotential g N (U x) = molecularPotential g N x) (u : molDom g N) :
    pullback U (molecularHamiltonian g N u) =
      molecularHamiltonian g N ⟨pullback U u.val, pull_molDom h u.property⟩ := by
  let v : molDom g N := ⟨pullback U u.val, pull_molDom h u.property⟩
  change pullback U ((freeLaplacianL2 _).op ⟨u.val, u.property.1⟩ + potential g N u) =
    (freeLaplacianL2 _).op ⟨v.val, v.property.1⟩ + potential g N v
  rw [map_add]
  refine congrArg₂ (· + ·) (pullback_free U ⟨u.val, u.property.1⟩) ?_
  apply Lp.ext
  exact ((pullback_ae U _).trans
    (U.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp u.property.2.coeFn_toLp)).trans
      (v.property.2.coeFn_toLp.trans (potential_pull h u.val)).symm

/-- Point-group invariance of the domain. -/
theorem diag_molDom (h : IsNuclearSymmetry g R π) {u : L2Space3N N} (hu : u ∈ molDom g N) :
    diagAction N R u ∈ molDom g N :=
  pull_molDom (V_mol_diagonal h) hu

/-- Point-group invariance of the Hamiltonian. -/
theorem diag_H_mol (h : IsNuclearSymmetry g R π) (u : molDom g N) :
    diagAction N R (molecularHamiltonian g N u) =
      molecularHamiltonian g N ⟨diagAction N R u.val, diag_molDom h u.property⟩ :=
  pull_H_mol (V_mol_diagonal h) u

/-- Exchange symmetry of the Hamiltonian. -/
theorem perm_H_mol (σ : Equiv.Perm (Fin N)) (u : molDom g N) :
    permAction N σ (molecularHamiltonian g N u) =
      molecularHamiltonian g N ⟨permAction N σ u.val, pull_molDom (V_mol_permute g σ) u.property⟩ :=
  pull_H_mol (V_mol_permute g σ) u

/-- The Hamiltonian sends admissible antisymmetric states to antisymmetric states. -/
theorem H_mol_fermionic (u : molDom g N) (hu : u.val ∈ fermionicSubspace N) :
    molecularHamiltonian g N u ∈ fermionicSubspace N := by
  intro σ
  rw [perm_H_mol, ← map_smul]
  exact congrArg (molecularHamiltonian g N) (Subtype.ext (hu σ))

/-- Physical energy sector restricted to fermionic states. -/
def sector (g : NuclearGeometry M) (N : ℕ) (e : Quantity Energy) : Submodule ℂ (L2Space3N N) :=
  fermionicSubspace N ⊓ (LinearMap.ker (molecularHamiltonian g N - (e.value : ℂ) •
    (molDom g N).subtype)).map (molDom g N).subtype

/-- Membership unpacks antisymmetry, admissibility and the eigenvalue equation. -/
theorem mem_sector {e : Quantity Energy} {u : L2Space3N N} :
    u ∈ sector g N e ↔ u ∈ fermionicSubspace N ∧
      ∃ v : molDom g N, v.val = u ∧ molecularHamiltonian g N v = (e.value : ℂ) • v.val := by
  rw [sector, Submodule.mem_inf, Submodule.mem_map]
  apply and_congr_right
  intro _
  apply exists_congr
  intro v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero, and_comm]
  rfl

/-- Every finite point group acts within each fermionic energy sector. -/
theorem sector_invariant (G : PointGroup g) (hR : R ∈ G.toSubgroup)
    {e : Quantity Energy} {u : L2Space3N N} (hu : u ∈ sector g N e) :
    diagAction N R u ∈ sector g N e := by
  obtain ⟨π, h⟩ := G.compatible hR
  obtain ⟨hf, v, rfl, hv⟩ := mem_sector.mp hu
  refine mem_sector.mpr ⟨diag_fermionic R hf,
    ⟨diagAction N R v.val, diag_molDom h v.property⟩, rfl, ?_⟩
  rw [← diag_H_mol h, hv, map_smul]

/-- Two independent orbit vectors force multiplicity at least two, even for infinite rank. -/
theorem sector_degeneracy (G : PointGroup g) (hR : R ∈ G.toSubgroup)
    {e : Quantity Energy} {u : L2Space3N N} (hu : u ∈ sector g N e)
    (hi : LinearIndependent ℂ ![u, diagAction N R u]) :
    2 ≤ Module.rank ℂ (sector g N e) := by
  have hs : Submodule.span ℂ (Set.range ![u, diagAction N R u]) ≤ sector g N e :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr
      (Fin.forall_fin_two.mpr ⟨hu, sector_invariant G hR hu⟩))
  have hr := finrank_span_eq_card hi
  rw [Fintype.card_fin] at hr
  have := Module.finite_of_finrank_eq_succ hr
  have h := Submodule.rank_mono hs
  rw [← Module.finrank_eq_rank, hr] at h
  simpa using h

/-- A native site action that transports positions and charges gives spatial invariance. -/
theorem structure_symmetry {A B : Type*} (sys : MolecularStructure A (Fin M) B)
    (a : A) (b : B)
    (hp : ∀ i, R (g.pos i) = g.pos (sys.perm a b i))
    (hc : ∀ i, g.charge (sys.perm a b i) = g.charge i)
    (u : molDom g N) :
    diagAction N R (molecularHamiltonian g N u) =
      molecularHamiltonian g N ⟨diagAction N R u.val, diag_molDom ⟨hp, hc⟩ u.property⟩ :=
  diag_H_mol ⟨hp, hc⟩ u

open QuantumHamiltonianSystem

/-- For any native Hamiltonian agreeing on the common domain, the physical Rayleigh energy
of a nonzero symmetry partner equals the original level. No lower bound is postulated here. -/
theorem partner_energy {Q : Type*} [QuantumHamiltonianSystem Q (L2Space3N N)] (q : Q)
    (hd : molDom g N ≤ (op q).domain)
    (ha : ∀ v : molDom g N, (op q).op ⟨v.val, hd v.property⟩ = molecularHamiltonian g N v)
    (h : IsNuclearSymmetry g R π) (u : molDom g N) (hu : u.val ≠ 0)
    (e : Quantity Energy) (he : molecularHamiltonian g N u = (e.value : ℂ) • u.val) :
    MolecularSymmetryAction.levelEnergy (op q)
      ⟨diagAction N R u.val, hd (diag_molDom h u.property)⟩ = e := by
  apply MolecularSymmetryAction.levelEnergy_of_eigen
  · exact (map_ne_zero_iff _ (diagAction N R).injective).mpr hu
  · exact (ha ⟨_, diag_molDom h u.property⟩).trans
      ((diag_H_mol h u).symm.trans (by rw [he, map_smul]))

end Chemlib.QuantumChemistry.MolecularPointGroupL2
