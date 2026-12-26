/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass

public import Chemlib.QuantumChemistry.Operators.Unbounded
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strongly continuous quantum dynamics

## Physical scope

In units with ℏ = 1 the Hamiltonian generates velocities through multiplication by -i.
An invariant dense domain is specified explicitly. This does not assert Stone's existence
theorem or maximality of an arbitrary generator domain. Ehrenfest's formula uses a bounded
observable and a possibly unbounded Hamiltonian. For the oscillator the strong derivative
is obtained by integrating the continuous velocity in ℓ².
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open scoped InnerProductSpace
open Filter

/-- A unitary representation of real time, continuous on each state. -/
structure OneParamUnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Unitary evolution for an elapsed time. -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  /-- Identity at zero time. -/
  zero : U 0 = 1
  /-- Successive time steps compose. -/
  add : ∀ s t, U (s + t) = (U s).trans (U t)
  /-- Strong continuity, without operator norm continuity. -/
  continuous : ∀ ψ, Continuous (fun t => U t ψ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace OneParamUnitaryGroup

variable (G : OneParamUnitaryGroup H)

/-- State norms are invariant under the evolution. -/
theorem norm_eq (t : ℝ) (ψ : H) : ‖G.U t ψ‖ = ‖ψ‖ := (G.U t).norm_map ψ

/-- Simultaneous evolution preserves transition amplitudes, including their phase. -/
theorem amplitude (t : ℝ) (ψ φ : H) : ⟪G.U t ψ, G.U t φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (G.U t).inner_map_map ψ φ

end OneParamUnitaryGroup

variable [CompleteSpace H]

/-- An invariant domain carrying a Hamiltonian whose transported action gives the velocity. -/
structure GeneratorDomain (G : OneParamUnitaryGroup H) where
  /-- Symmetric Hamiltonian on a dense domain. -/
  ham : DenselyDefinedSymmetricOp H
  /-- The group preserves admissibility. -/
  invariant : ∀ t (x : ham.domain), G.U t x.val ∈ ham.domain
  /-- Strong Schrödinger derivative along every admissible orbit. -/
  velocity : ∀ t (x : ham.domain), HasDerivAt (fun s => G.U s x.val)
    (-Complex.I • G.U t (ham.op x)) t

namespace GeneratorDomain

variable {G : OneParamUnitaryGroup H} (D : GeneratorDomain G)

/-- Evolution with its domain membership proof. -/
def orbit (t : ℝ) (x : D.ham.domain) : D.ham.domain := ⟨_, D.invariant t x⟩

/-- Uniqueness of the velocity at the shifted origin forces commutation. -/
theorem commute (t : ℝ) (x : D.ham.domain) :
    D.ham.op (D.orbit t x) = G.U t (D.ham.op x) := by
  have hd := D.velocity 0 (D.orbit t x)
  rw [G.zero] at hd
  change HasDerivAt _ (-Complex.I • D.ham.op (D.orbit t x)) 0 at hd
  have ht := (D.velocity (t + 0) x).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_add t)
  simp only [add_zero, one_smul] at ht
  have he : (fun s : ℝ => G.U s (D.orbit t x).val) = fun s => G.U (t + s) x.val := by
    funext s
    rw [G.add]
    rfl
  rw [he] at hd
  exact smul_right_injective H (neg_ne_zero.mpr Complex.I_ne_zero) (hd.unique ht)

/-- Conservation of the energy form on the invariant domain. -/
theorem energy (t : ℝ) (x : D.ham.domain) :
    ⟪D.ham.op (D.orbit t x), (D.orbit t x : H)⟫_ℂ = ⟪D.ham.op x, (x : H)⟫_ℂ := by
  rw [D.commute]
  exact G.amplitude t _ _

/-- Ehrenfest's identity in form sense. No membership of the observed vector in the
Hamiltonian domain is needed. -/
theorem ehrenfest (A : H →L[ℂ] H) (t : ℝ) (x : D.ham.domain) :
    HasDerivAt (fun s => ⟪G.U s x.val, A (G.U s x.val)⟫_ℂ)
      (Complex.I * (⟪D.ham.op (D.orbit t x), A (G.U t x.val)⟫_ℂ -
        ⟪G.U t x.val, A (D.ham.op (D.orbit t x))⟫_ℂ)) t := by
  have hv := D.velocity t x
  have ha := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv
  rw [D.commute]
  convert hv.inner ℂ ha using 1
  · rfl
  change _ = ⟪G.U t x.val, A (-Complex.I • G.U t (D.ham.op x))⟫_ℂ +
    ⟪-Complex.I • G.U t (D.ham.op x), A (G.U t x.val)⟫_ℂ
  rw [map_smul, inner_smul_right, inner_smul_left, map_neg, Complex.conj_I]
  ring

/-- An eigenstate evolves by a scalar phase. The integrating factor cancels the velocity. -/
theorem eigenstate (x : D.ham.domain) (E : ℝ) (he : D.ham.op x = (E : ℂ) • x.val)
    (t : ℝ) : G.U t x.val = Complex.exp (-Complex.I * E * t) • x.val := by
  let a := Complex.I * (E : ℂ)
  let f (s : ℝ) := Complex.exp (a * s) • G.U s x.val
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hp := (((hasDerivAt_id' s).ofReal_comp).const_mul a).cexp
    have hv := D.velocity s x
    rw [he, map_smul] at hv
    convert hp.smul hv using 1
    simp only [Complex.ofReal_one, mul_one, smul_smul, ← add_smul, a]
    ring_nf
    simp
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [f, G.zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_smul] at h
  rw [neg_mul, neg_mul, Complex.exp_neg]
  exact (eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).mpr h

end GeneratorDomain

namespace Diagonal

variable (w : ℕ → ℝ)

/-- Truncating the state approximates the entire orbit uniformly in time. -/
theorem continuous_evolve (ψ : Space) : Continuous (fun t => evolve w t ψ) := by
  let e (n : ℕ) : Space := lp.single 2 n (ψ n)
  have hc (n : ℕ) : Continuous (fun t => evolve w t (e n)) := by
    have he : (fun t => evolve w t (e n)) =
        fun t : ℝ => Complex.exp (Complex.I * ↑(-t * w n)) • e n := by
      funext t
      apply lp.ext
      funext k
      rw [evolve_apply]
      change _ = Complex.exp (Complex.I * ↑(-t * w n)) * e n k
      by_cases hk : k = n
      · rw [hk]
      · rw [show e n k = 0 from lp.single_apply_ne 2 n _ hk, mul_zero, mul_zero]
    rw [he]
    fun_prop
  let F (s : Finset ℕ) (t : ℝ) := evolve w t (∑ n ∈ s, e n)
  have hu : TendstoUniformly F (fun t => evolve w t ψ) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have ht : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, e n) atTop (nhds ψ) :=
      lp.hasSum_single (by norm_num) ψ
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with s hs t
    unfold F
    rw [(evolve w t).isometry.dist_eq, dist_comm]
    exact hs
  apply hu.continuous
  apply Eventually.frequently
  filter_upwards with s
  simp only [F, map_sum]
  exact continuous_finsetSum _ (fun n _ => hc n)

/-- Strongly continuous diagonal group for arbitrary real energy levels. -/
def group : OneParamUnitaryGroup Space where
  U := evolve w
  zero := LinearIsometryEquiv.ext (evolve_zero w)
  add s t := by
    rw [add_comm]
    exact LinearIsometryEquiv.ext (congrFun (evolve_add w t s))
  continuous := continuous_evolve w

/-- The coordinate fundamental theorem of calculus lifts to a strong ℓ² derivative. -/
theorem evolve_derivative (t : ℝ) (x : (multiplier w).domain) :
    HasDerivAt (fun s => evolve w s x.val) (-Complex.I • evolve w t (multiplier w x)) t := by
  let v (s : ℝ) := -Complex.I • evolve w s (multiplier w x)
  have hc : Continuous v := (continuous_evolve w (multiplier w x)).const_smul (-Complex.I)
  have hint (b : ℝ) : (∫ s in (0 : ℝ)..b, v s) = evolve w b x.val - x.val := by
    apply lp.ext
    funext n
    let L := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n
    change L (∫ s in (0 : ℝ)..b, v s) = L (evolve w b x.val - x.val)
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), map_sub]
    have hd (s : ℝ) : HasDerivAt (fun r => L (evolve w r x.val)) (L (v s)) s := by
      have h := ((((hasDerivAt_id' s).neg.mul_const (w n)).ofReal_comp.const_mul
        Complex.I).cexp).mul_const (x.val n)
      change HasDerivAt (fun r => evolve w r x.val n)
        (-Complex.I * evolve w s (multiplier w x) n) s
      simp only [evolve_apply, multiplier_apply]
      convert h using 1
      simp only [Pi.neg_apply]
      push_cast
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((L.continuous.comp hc).intervalIntegrable 0 b)
    rw [evolve_zero] at h
    exact h
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [hint, sub_add_cancel, v] using h.add_const x.val

/-- The maximal weighted domain supports the diagonal Schrödinger generator. -/
def generator : GeneratorDomain (group w) where
  ham := observable w
  invariant t x := by
    obtain ⟨y, hy, _⟩ := evolve_domain w t x
    change evolve w t x.val ∈ (multiplier w).domain
    rw [← hy]
    exact y.property
  velocity := evolve_derivative w

/-- The oscillator has unbounded generator and phases with zero-point shift one half. -/
theorem oscillator_dynamics :
    (∀ C : ℝ, ∃ x : (generator oscillator).ham.domain, ‖(x : Space)‖ = 1 ∧
      C < ‖(generator oscillator).ham.op x‖) ∧
    ∀ t (ψ : Space) (n : ℕ), (group oscillator).U t ψ n =
      Complex.exp (Complex.I * ↑(-t * ((n : ℝ) + 1 / 2))) * ψ n :=
  ⟨oscillator_unbounded, evolve_apply oscillator⟩

/-- Every oscillator level undergoes a pure phase rotation at its own frequency. -/
theorem oscillator_level_evolution (n : ℕ) :
    ∃ x : (generator oscillator).ham.domain, ‖(x : Space)‖ = 1 ∧
      ∀ t : ℝ, (group oscillator).U t x.val =
        Complex.exp (-Complex.I * oscillator n * t) • x.val := by
  obtain ⟨x, hx, he⟩ := level oscillator n
  exact ⟨x, hx, (generator oscillator).eigenstate x (oscillator n) he⟩

end Diagonal

end Chemlib.QuantumChemistry.Operators

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

namespace Chemlib.QuantumChemistry.Operators

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem

variable {Q V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [QuantumHamiltonianSystem Q V] (q : Q) (x y : (op q).domain)

open scoped InnerProductSpace

variable {G : OneParamUnitaryGroup V} (D : GeneratorDomain G)

/-- Orbit invariance of the dimensional energy form. -/
@[chemlib_simp] theorem orbitEnergy (t : ℝ) (z : D.ham.domain) :
    (⟨(⟪D.ham.op (D.orbit t z), (D.orbit t z).val⟫_ℂ).re⟩ : Quantity Energy) =
      ⟨(⟪D.ham.op z, z.val⟫_ℂ).re⟩ := by
  rw [D.energy]

/-- The phase of a Hamiltonian eigenstate uses its energy in units of action. -/
theorem systemPhase (h : D.ham = op q) (e : Quantity Energy)
    (he : (op q).op x = (e.value : ℂ) • x.val) (t : ℝ) :
    G.U t x.val = Complex.exp (-Complex.I * e.value * t) • x.val := by
  revert x
  rw [← h]
  intro x he
  exact D.eigenstate x e.value he t

/-- Photon energies from consecutive orbits telescope in every coherent unit system. -/
@[chemlib_simp] theorem cascade_units (u : UnitScale) (z : (op q).domain) :
    toUnits u (transitionEnergy q x y : Quantity Energy) + toUnits u (transitionEnergy q y z) =
      toUnits u (transitionEnergy q x z) := by
  rw [← transitionEnergy_add q x y z]
  chemlib_units

end Chemlib.QuantumChemistry.Operators
