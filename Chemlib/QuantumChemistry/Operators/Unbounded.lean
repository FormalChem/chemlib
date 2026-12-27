/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore

public import Chemlib.QuantumChemistry.Operators.Symmetric
public import Chemlib.QuantumChemistry.Operators.Rayleigh
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Symmetric operators with dense domain

## Physical scope

The domain carries the physical boundary conditions. Symmetry gives real energies but
does not ensure self-adjointness. The variational estimate assumes a lower bound on the
unit sphere. The parameter derivative uses a fixed domain and a differentiable eigenbranch,
without differentiating an unbounded operator applied to a moving state.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace Topology

/-- A symmetric observable defined on a dense complex linear subspace. -/
structure DenselyDefinedSymmetricOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Admissible states. -/
  domain : Submodule ℂ H
  /-- Every ambient state can be approximated by admissible states. -/
  dense : Dense (domain : Set H)
  /-- Action on admissible states. -/
  op : domain →ₗ[ℂ] H
  /-- The two placements of the observable give the same matrix element. -/
  symmetric : ∀ x y : domain, ⟪op x, (y : H)⟫_ℂ = ⟪(x : H), op y⟫_ℂ

namespace DenselyDefinedSymmetricOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : DenselyDefinedSymmetricOp H)

/-- Forget the density and symmetry proofs. -/
def toPMap : H →ₗ.[ℂ] H := ⟨A.domain, A.op⟩

/-- Graph norm in the Hilbert direct sum. -/
def graphNorm (x : A.domain) : ℝ := Real.sqrt (‖(x : H)‖ ^ 2 + ‖A.op x‖ ^ 2)

/-- Closedness of the graph in the ambient product topology. -/
def IsClosedOp : Prop := IsClosed (Set.range fun x : A.domain => ((x : H), A.op x))

/-- In finite dimension the graph is a closed linear subspace of the product. -/
theorem isClosedOp_of_finiteDim [FiniteDimensional ℂ H] (A : DenselyDefinedSymmetricOp H) :
    A.IsClosedOp :=
  (LinearMap.range (A.domain.subtype.prod A.op)).isClosed_of_finiteDimensional

/-- For an everywhere-defined symmetric operator, the graph is the intersection of
closed sets given by the symmetry identities against all test vectors. -/
theorem isClosedOp_of_top_domain (A : DenselyDefinedSymmetricOp H) (hd : A.domain = ⊤) :
    A.IsClosedOp := by
  let lift (x : H) : A.domain := ⟨x, by rw [hd]; exact Submodule.mem_top⟩
  have graph : Set.range (fun x : A.domain => (x.val, A.op x)) =
      ⋂ y : H, {p : H × H | ⟪p.2, y⟫_ℂ = ⟪p.1, A.op (lift y)⟫_ℂ} := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩ y
      exact A.symmetric x (lift y)
    · intro hp
      refine ⟨lift p.1, Prod.ext rfl (ext_inner_right ℂ fun y => ?_)⟩
      exact (A.symmetric (lift p.1) (lift y)).trans (hp y).symm
  unfold IsClosedOp
  rw [graph]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)

/-- The graph norm controls the observable even when the ambient norm does not. -/
theorem norm_op_le_graphNorm (x : A.domain) : ‖A.op x‖ ≤ A.graphNorm x := by
  unfold graphNorm
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))

/-- The quadratic form is real. -/
theorem expectation_real (x : A.domain) : (⟪(x : H), A.op x⟫_ℂ).im = 0 :=
  expectation_im (A := A.toPMap) A.symmetric x

/-- Eigenvalues witnessed in the domain are real. -/
theorem eigenvalue_real {x : A.domain} {a : ℂ} (hx : (x : H) ≠ 0)
    (he : A.op x = a • (x : H)) : a.im = 0 :=
  eigenvalue_im (A := A.toPMap) A.symmetric hx he

/-- Distinct eigenvalues give orthogonal states. -/
theorem orthogonal {x y : A.domain} {a b : ℂ} (hx : A.op x = a • (x : H))
    (hy : A.op y = b • (y : H)) (hab : a ≠ b) : ⟪(x : H), (y : H)⟫_ℂ = 0 :=
  orthogonal_eigenvectors (A := A.toPMap) A.symmetric hx hy hab

/-- Normalizing a domain vector gives the variational bound for the full quotient. -/
theorem rayleigh_lower_bound {b : ℝ}
    (hb : ∀ y : A.domain, ‖(y : H)‖ = 1 → b ≤ (⟪(y : H), A.op y⟫_ℂ).re)
    (x : A.domain) (hx : (x : H) ≠ 0) :
    groundEnergyInf A.toPMap ≤ (⟪(x : H), A.op x⟫_ℂ).re / ‖(x : H)‖ ^ 2 := by
  let r := ‖(x : H)‖⁻¹
  have hn : ‖((r : ℂ) • (x : H))‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r by
      unfold r; positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have h := groundEnergyInf_le (A := A.toPMap) hb ((r : ℂ) • x) hn
  change _ ≤ (⟪(r : ℂ) • (x : H), A.op ((r : ℂ) • x)⟫_ℂ).re at h
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [div_eq_mul_inv, ← inv_pow, sq, mul_comm, mul_assoc]
  exact h

/-- Hellmann–Feynman in the weak pairing with the state frozen at time `t`.
The operator derivative is needed only on this one state. -/
theorem hellmann_feynman (D : Submodule ℂ H) (hd : Dense (D : Set H))
    (B : ℝ → D →ₗ[ℂ] H)
    (hs : ∀ s (x y : D), ⟪B s x, (y : H)⟫_ℂ = ⟪(x : H), B s y⟫_ℂ)
    (ψ : ℝ → D) (E : ℝ → ℝ) (t : ℝ) (v w : H) (e : ℝ)
    (he : ∀ s, B s (ψ s) = (E s : ℂ) • (ψ s : H)) (hn : ‖(ψ t : H)‖ = 1)
    (hv : HasDerivAt (fun s => (ψ s : H)) v t)
    (hw : HasDerivAt (fun s => B s (ψ t)) w t) (hE : HasDerivAt E e t) :
    (e : ℂ) = ⟪w, (ψ t : H)⟫_ℂ := by
  have hp (s : ℝ) : ⟪B s (ψ t), (ψ s : H)⟫_ℂ =
      (E s : ℂ) * ⟪(ψ t : H), (ψ s : H)⟫_ℂ := by
    let F : DenselyDefinedSymmetricOp H := ⟨D, hd, B s, hs s⟩
    rw [show ⟪B s (ψ t), (ψ s : H)⟫_ℂ = ⟪(ψ t : H), B s (ψ s)⟫_ℂ from
      F.symmetric (ψ t) (ψ s), he, inner_smul_right]
  have h := (hw.inner ℂ hv).unique
    ((hE.ofReal_comp.mul ((hasDerivAt_const t (ψ t : H)).inner ℂ hv)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hp))
  rw [he, inner_smul_left, Complex.conj_ofReal, inner_self_eq_one_of_norm_eq_one hn,
    inner_zero_left, add_zero, mul_one, add_comm] at h
  exact (add_right_cancel h).symm

open Chemlib.Dynamics DynamicalFlowSystem

/-- A domain-preserving trial flow with the quadratic form as energy keeps
the variational infimum below every normalized iterate. -/
theorem iterate_trial_bound {M : Type*} [DynamicalFlowSystem M A.domain] (m : M)
    {b : ℝ} (hb : ∀ y : A.domain, ‖y.val‖ = 1 → b ≤ (⟪y.val, A.op y⟫_ℂ).re)
    (unit : ∀ y ∈ invariantSet m, ‖y.val‖ = 1)
    (form : ∀ y : A.domain, energy m y = (⟪y.val, A.op y⟫_ℂ).re)
    (x : A.domain) (hx : x ∈ invariantSet m) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    groundEnergyInf A.toPMap ≤ energy m ((flow m t)^[n] x) := by
  rw [flow_iterate m hx ht, form]
  exact groundEnergyInf_le (A := A.toPMap) hb _
    (unit _ (forward_invariant m _ (mul_nonneg (Nat.cast_nonneg n) ht) x hx))

end DenselyDefinedSymmetricOp

namespace Diagonal

variable (w : ℕ → ℝ)

/-- Finite truncations approximate every state by vectors in the maximal domain. -/
theorem dense_domain : Dense ((multiplier w).domain : Set Space) := by
  intro ψ
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) ψ)
  filter_upwards with s
  apply subset_closure
  apply Submodule.sum_mem
  intro n _
  rw [mem_domain_iff]
  have h : (fun k => (w k : ℂ) * (lp.single 2 n (ψ n) : Space) k) =
      ⇑((w n : ℂ) • (lp.single 2 n (ψ n) : Space)) := by
    funext k
    change _ = (w n : ℂ) * (lp.single 2 n (ψ n) : Space) k
    by_cases hk : k = n
    · rw [hk]
    · rw [lp.single_apply_ne _ _ _ hk, mul_zero, mul_zero]
  rw [h]
  exact lp.memℓp _

/-- The maximal real diagonal multiplier as a densely defined symmetric observable. -/
def observable : DenselyDefinedSymmetricOp Space :=
  ⟨(multiplier w).domain, dense_domain w, (multiplier w).toFun, multiplier_symmetric w⟩

/-- Each coordinate imposes a closed graph equation. Their intersection is the full graph. -/
theorem observable_closed : (observable w).IsClosedOp := by
  let Γ (n : ℕ) := {p : Space × Space | (w n : ℂ) * p.1 n = p.2 n}
  have h : Set.range (fun x : (observable w).domain => ((x : Space), (observable w).op x)) =
      ⋂ n, Γ n := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩ n
      rfl
    · intro hp
      have he : (fun n => (w n : ℂ) * p.1 n) = ⇑p.2 := funext hp
      have hm : p.1 ∈ (multiplier w).domain := by
        rw [mem_domain_iff, he]
        exact lp.memℓp _
      exact ⟨⟨p.1, hm⟩, Prod.ext rfl (lp.ext he)⟩
  unfold DenselyDefinedSymmetricOp.IsClosedOp
  rw [h]
  apply isClosed_iInter
  intro n
  have hc := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).continuous
  exact isClosed_eq (continuous_const.mul (hc.comp continuous_fst)) (hc.comp continuous_snd)

/-- A closed, unbounded oscillator on the infinite-dimensional sequence space. -/
theorem oscillator_witness :
    ¬FiniteDimensional ℂ Space ∧ (observable oscillator).IsClosedOp ∧
      ∀ C : ℝ, ∃ x : (observable oscillator).domain, ‖(x : Space)‖ = 1 ∧
        C < ‖(observable oscillator).op x‖ :=
  ⟨infinite_dimensional, observable_closed oscillator, oscillator_unbounded⟩

/-- The zero-point energy bounds every nonzero oscillator trial state. -/
theorem oscillator_rayleigh (x : (multiplier oscillator).domain) (hx : (x : Space) ≠ 0) :
    1 / 2 ≤ (⟪(x : Space), multiplier oscillator x⟫_ℂ).re / ‖(x : Space)‖ ^ 2 := by
  have hb : ∀ n, 1 / 2 ≤ oscillator n := fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [← oscillator_groundEnergyInf]
  exact (observable oscillator).rayleigh_lower_bound (lower_bound hb) x hx

/-- A uniform shift of the unbounded oscillator leaves its domain fixed.
Hellmann–Feynman gives a unit slope on each normalized level. -/
theorem shifted_oscillator (n : ℕ) (t : ℝ) :
    ∃ x : (multiplier oscillator).domain, ‖(x : Space)‖ = 1 ∧
      (∀ s : ℝ, multiplier oscillator x + (s : ℂ) • x.val =
        ((oscillator n + s : ℝ) : ℂ) • x.val) ∧
      (↑(deriv (fun s => oscillator n + s) t) : ℂ) = ⟪x.val, x.val⟫_ℂ := by
  obtain ⟨x, hx, he⟩ := level oscillator n
  let D := (multiplier oscillator).domain
  let B (s : ℝ) : D →ₗ[ℂ] Space := (multiplier oscillator).toFun + (s : ℂ) • D.subtype
  have hs (s : ℝ) (y z : D) : ⟪B s y, z.val⟫_ℂ = ⟪y.val, B s z⟫_ℂ := by
    change ⟪multiplier oscillator y + (s : ℂ) • y.val, z.val⟫_ℂ =
      ⟪y.val, multiplier oscillator z + (s : ℂ) • z.val⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, multiplier_symmetric oscillator y z]
  have hlevel (s : ℝ) : B s x = ((oscillator n + s : ℝ) : ℂ) • x.val := by
    change multiplier oscillator x + (s : ℂ) • x.val = _
    rw [he, Complex.ofReal_add, add_smul]
  refine ⟨x, hx, hlevel, ?_⟩
  have hE := (hasDerivAt_id' t).const_add (oscillator n)
  rw [hE.deriv]
  apply DenselyDefinedSymmetricOp.hellmann_feynman D (dense_domain oscillator) B hs
    (fun _ => x) _ t 0 x.val 1 hlevel hx (hasDerivAt_const t x.val) _ hE
  have hw := ((hasDerivAt_id' t).ofReal_comp.smul_const x.val).const_add
    (multiplier oscillator x)
  rw [Complex.ofReal_one, one_smul] at hw
  exact hw

end Diagonal

end Chemlib.QuantumChemistry.Operators

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

namespace Diagonal

open scoped InnerProductSpace

variable (x : (multiplier oscillator).domain)

/-- Physical oscillator trial energy. -/
def oscillatorTrial (e : Quantity Energy) : Quantity Energy :=
  ((⟪x.val, multiplier oscillator x⟫_ℂ).re / ‖x.val‖ ^ 2) • e

/-- Reading the trial energy preserves the Rayleigh coefficient. -/
@[chemlib_simp] theorem oscillatorTrial_units (u : UnitScale) (e : Quantity Energy) :
    toUnits u (oscillatorTrial x e) =
      (⟪x.val, multiplier oscillator x⟫_ℂ).re / ‖x.val‖ ^ 2 * toUnits u e := by
  unfold oscillatorTrial
  chemlib_units

/-- The zero point bound survives positive energy rescaling. -/
@[chemlib_simp] theorem oscillatorTrial_bound (hx : x.val ≠ 0)
    (e : Quantity Energy) (he : 0 ≤ e.value) : zeroPointEnergy e ≤ oscillatorTrial x e := by
  unfold zeroPointEnergy oscillatorTrial
  rw [oscillator_groundEnergyInf]
  exact mul_le_mul_of_nonneg_right (oscillator_rayleigh x hx) he

end Diagonal

end Chemlib.QuantumChemistry.Operators
