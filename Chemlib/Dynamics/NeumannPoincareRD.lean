/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Dynamics.SobolevWeakPDE
public import Chemlib.Meta.CRNTactics

public import Chemlib.Dynamics.NeumannPoincare
public import Chemlib.Dynamics.ReactionDiffusionPDE

/-!
# Forward Neumann dynamics

The clock u ↦ u² permits differentiation under the integral even at the initial
time without positivity assumptions at negative times. The two-species solution
has a decaying homogeneous component and a first Neumann mode.

## ModelAssumptions

- **Premise structure**: `ForwardSpatialGap` combines positivity, Poincaré and dissipation.
- **Physical idealizations**: Reflecting boundaries and a common spatial gap for all species.
- **Validity regime**: Nonnegative times on a domain of normalized volume.
- **Failure modes**: Positive net fluctuation work can invalidate the variance decay estimate.
- **Witness**: `Data.exists_spatialGap` verifies the bound for a two-species cosine profile.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Dynamics.NeumannPoincareRD

open MeasureTheory Filter Real Chemlib.Kinetics.ReactionDiffusionMeasure
open scoped Topology

/-- Positive reaction–diffusion trajectory with a weak spatial integration rule. -/
structure ForwardMultiFlow (Ω S : Type*) [MeasureSpace Ω] where
  /-- Concentration at time and position. -/
  c : S → ℝ → Ω → ℝ
  /-- Reaction evaluated at the local concentration. -/
  R : (S → ℝ) → S → ℝ
  /-- Diffusivity. -/
  D : S → ℝ
  /-- Diffusion has the dissipative sign. -/
  nonneg : ∀ i, 0 ≤ D i
  /-- Spatial Laplacian along the trajectory. -/
  lap : S → ℝ → Ω → ℝ
  /-- Spatial derivative (only its norm enters the Green rule). -/
  grad : S → ℝ → Ω → ℝ
  /-- Positivity on the common set of full measure. -/
  positive : ∀ i, ∀ᵐ x, ∀ t ≥ 0, 0 < c i t x
  /-- Local time evolution. -/
  equation : ∀ i, ∀ᵐ x, ∀ t ≥ 0, HasDerivAt (fun s => c i s x)
    (D i * lap i t x + R (fun j => c j t x) i) t
  /-- No-flux integration by parts for admissible scalar tests. -/
  green : ∀ i (t : ℝ), 0 ≤ t → ∀ (g dg : ℝ → ℝ), (∀ u, 0 < u → HasDerivAt g (dg u) u) →
    Integrable (fun x => g (c i t x) * lap i t x) →
    Integrable (fun x => dg (c i t x) * ‖grad i t x‖ ^ 2) →
    (∫ x, g (c i t x) * lap i t x) = -(∫ x, dg (c i t x) * ‖grad i t x‖ ^ 2)

namespace ForwardMultiFlow

variable {Ω S : Type*} [MeasureSpace Ω] (q : ForwardMultiFlow Ω S) (i : S)

/-- Species source evaluated on the full local concentration vector. -/
def source (t : ℝ) (x : Ω) : ℝ := q.R (fun j => q.c j t x) i

/-- Integrability and local domination for a density, its slope and its curvature. -/
def ForwardAdmissible (f g dg : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Integrable (fun x => f (q.c i t x)) ∧
    Integrable (fun x => g (q.c i t x) * q.lap i t x) ∧
    Integrable (fun x => g (q.c i t x) * q.source i t x) ∧
    Integrable (fun x => dg (q.c i t x) * ‖q.grad i t x‖ ^ 2) ∧
    ∃ s ∈ 𝓝 t, ∃ b : Ω → ℝ, Integrable b ∧ ∀ᵐ x, ∀ r ∈ s, 0 ≤ r →
      ‖g (q.c i r x) * (q.D i * q.lap i r x + q.source i r x)‖ ≤ b x

/-- Differentiate a tested Bochner integral, then integrate its diffusion term by parts. -/
theorem balance {f g dg : ℝ → ℝ} (h : q.ForwardAdmissible i f g dg)
    (hf : ∀ u, 0 < u → HasDerivAt f (g u) u) (hg : ∀ u, 0 < u → HasDerivAt g (dg u) u)
    (u : ℝ) :
    HasDerivAt (fun r => ∫ x, f (q.c i (r ^ 2) x))
      ((-q.D i * (∫ x, dg (q.c i (u ^ 2) x) * ‖q.grad i (u ^ 2) x‖ ^ 2) +
        ∫ x, g (q.c i (u ^ 2) x) * q.source i (u ^ 2) x) * (2 * u)) u := by
  let t := u ^ 2
  obtain ⟨hi, hl, hr, hd, s, hs, b, hb, hbound⟩ := h t (sq_nonneg _)
  let v (r : ℝ) (x : Ω) := g (q.c i r x) * (q.D i * q.lap i r x + q.source i r x)
  have hv : v t = fun x => q.D i * (g (q.c i t x) * q.lap i t x) +
      g (q.c i t x) * q.source i t x := by
    funext x
    unfold v
    ring
  have hm : Integrable (v t) := by
    rw [hv]
    exact (hl.const_mul _).add hr
  let U := {r : ℝ | r ^ 2 ∈ s ∧ ‖2 * r‖ < ‖2 * u‖ + 1}
  have hu : U ∈ 𝓝 u :=
    inter_mem ((show ContinuousAt (fun r : ℝ => r ^ 2) u by fun_prop).preimage_mem_nhds hs)
      ((show ContinuousAt (fun r : ℝ => ‖2 * r‖) u by fun_prop).preimage_mem_nhds
        (gt_mem_nhds (lt_add_one _)))
  let w (r : ℝ) (x : Ω) := v (r ^ 2) x * (2 * r)
  have bound : ∀ᵐ x, ∀ r ∈ U, ‖w r x‖ ≤ b x * (‖2 * u‖ + 1) := by
    filter_upwards [hbound] with x hx r hr
    unfold w
    rw [norm_mul]
    exact mul_le_mul (hx _ hr.1 (sq_nonneg r)) hr.2.le (norm_nonneg _)
      ((norm_nonneg _).trans (hx _ hr.1 (sq_nonneg r)))
  have hdv : ∀ᵐ x, ∀ r ∈ U, HasDerivAt (fun z => f (q.c i (z ^ 2) x)) (w r x) r := by
    filter_upwards [q.equation i, q.positive i] with x hx hp r _
    have hsquare : HasDerivAt (fun z : ℝ => z ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact ((hf _ (hp _ (sq_nonneg r))).comp (r ^ 2) (hx _ (sq_nonneg r))).comp
      (h := fun z : ℝ => z ^ 2) r hsquare
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => f (q.c i (r ^ 2) x)) (F' := w) hu
    (Eventually.of_forall fun r => (h _ (sq_nonneg r)).1.aestronglyMeasurable) hi
    (hm.mul_const (2 * u)).aestronglyMeasurable bound (hb.mul_const _) hdv).2
  change HasDerivAt _ (∫ x, v t x * (2 * u)) u at key
  rw [integral_mul_const, hv, integral_add (hl.const_mul _) hr, integral_const_mul,
    q.green i t (sq_nonneg _) g dg hg hl hd, mul_neg, ← neg_mul] at key
  exact key

/-- Total mass. -/
def mass (t : ℝ) : ℝ := ∫ x, q.c i t x

/-- Diffusion contributes no net mass. -/
theorem mass_balance (h : q.ForwardAdmissible i id (fun _ => 1) (fun _ => 0)) (t : ℝ) :
    HasDerivAt (fun r => q.mass i (r ^ 2)) ((∫ x, q.source i (t ^ 2) x) * (2 * t)) t := by
  unfold mass
  simpa using q.balance i h (fun u _ => hasDerivAt_id u)
    (fun u _ => hasDerivAt_const u 1) t

/-- Admissibility of mass tests across all species. -/
def MassRegular : Prop := ∀ j, q.ForwardAdmissible j id (fun _ => 1) (fun _ => 0)

/-- Relative Boltzmann density with positive reference a. -/
def density (a u : ℝ) : ℝ := u * log (u / a) - u + a

/-- Integrability and domination for the entropy test. -/
def ForwardEntropyRegular (a : S → ℝ) : Prop :=
  ∀ j, q.ForwardAdmissible j (density (a j)) (fun u => log (u / a j)) (fun u => u⁻¹)

/-- Quadratic and mass tests needed for the modal decomposition. -/
def ForwardRegular : Prop :=
  q.MassRegular ∧ ∀ j, q.ForwardAdmissible j Flow.quadratic id (fun _ => 1)

/-- Half the integrated squared concentration. -/
def energy (t : ℝ) : ℝ := ∫ x, Flow.quadratic (q.c i t x)

/-- Dirichlet integral. -/
def dirichlet (t : ℝ) : ℝ := ∫ x, ‖q.grad i t x‖ ^ 2

/-- Half the spatial variance for normalized volume. -/
def fluct (t : ℝ) : ℝ := q.energy i t - Flow.quadratic (q.mass i t)

/-- Reaction work on a centered concentration, expanded by linearity. -/
def work (t : ℝ) : ℝ :=
  (∫ x, q.c i t x * q.source i t x) - q.mass i t * ∫ x, q.source i t x

/-- Energy in the spatially constant mode relative to the target. -/
def uniform (a : S → ℝ) (t : ℝ) : ℝ := Flow.quadratic (q.mass i t - a i)

/-- Reaction work on the constant mode. -/
def meanWork (a : S → ℝ) (t : ℝ) : ℝ := (q.mass i t - a i) * ∫ x, q.source i t x


variable [Fintype S]

/-- Combined half-variance. -/
def variance (t : ℝ) : ℝ := ∑ j, q.fluct j t

/-- Squared L² distance to the homogeneous target, divided by two. -/
def deviation (a : S → ℝ) (t : ℝ) : ℝ := q.variance t + ∑ j, q.uniform j a t

private theorem quad (u : ℝ) : HasDerivAt Flow.quadratic u u := by
  unfold Flow.quadratic
  convert ((hasDerivAt_id' u).pow 2).div_const 2 using 1
  norm_num

omit [Fintype S] in
private theorem fluct_deriv (h : q.ForwardRegular) (t : ℝ) :
    HasDerivAt (fun r => q.fluct i (r ^ 2))
      ((-q.D i * q.dirichlet i (t ^ 2) + q.work i (t ^ 2)) * (2 * t)) t := by
  have hd := q.balance i (h.2 i) (fun u _ => quad u) (fun u _ => hasDerivAt_id u) t
  have hm := (quad (q.mass i (t ^ 2))).comp t (q.mass_balance i (h.1 i) t)
  have he := hd.sub hm
  simp only [id_eq, one_mul, ← mul_assoc, ← sub_mul, add_sub_assoc] at he
  rw [← mul_assoc]
  exact he

omit [Fintype S] in
private theorem uniform_deriv (h : q.ForwardRegular) (a : S → ℝ) (t : ℝ) :
    HasDerivAt (fun r => q.uniform i a (r ^ 2))
      (q.meanWork i a (t ^ 2) * (2 * t)) t := by
  unfold meanWork
  rw [mul_assoc]
  exact (quad _).comp t ((q.mass_balance i (h.1 i) t).sub_const (a i))

private theorem exponential {f g : ℝ → ℝ} {r : ℝ}
    (hd : ∀ u, HasDerivAt (fun z => f (z ^ 2)) (g (u ^ 2) * (2 * u)) u)
    (hi : ∀ t ≥ 0, g t ≤ -(2 * r) * f t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    f t ≤ f s * exp (-(2 * r) * (t - s)) := by
  have he (u : ℝ) := (hd u).mul ((((hasDerivAt_id' u).pow 2).const_mul (2 * r)).exp)
  have hm : AntitoneOn (fun u => f (u ^ 2) * exp (2 * r * u ^ 2)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u _ => (he u).continuousAt.continuousWithinAt)
      (fun u _ => (he u).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    rw [(he u).deriv]
    norm_num
    linarith [mul_le_mul_of_nonneg_right (hi _ (sq_nonneg u))
      (show 0 ≤ 2 * u * exp (2 * r * u ^ 2) by positivity)]
  have e := hm (sqrt_nonneg s) (sqrt_nonneg t) (sqrt_le_sqrt hst)
  dsimp only at e
  rw [Real.sq_sqrt hs, Real.sq_sqrt (hs.trans hst)] at e
  rw [show -(2 * r) * (t - s) = 2 * r * s - 2 * r * t by ring, exp_sub, ← mul_div_assoc,
    le_div_iff₀ (exp_pos _)]
  exact e

section Normalized

variable [IsProbabilityMeasure (volume : Measure Ω)]

omit [Fintype S] in
/-- Orthogonal splitting about any scalar reference on normalized volume. -/
theorem split (h : q.ForwardRegular) (b t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Flow.quadratic (q.c i t x - b)) =
      q.fluct i t + Flow.quadratic (q.mass i t - b) := by
  have hi : Integrable (q.c i t) := (h.1 i t ht).1
  have hf : Integrable (fun x => Flow.quadratic (q.c i t x)) := (h.2 i t ht).1
  have e (u : ℝ) : Flow.quadratic (u - b) =
      Flow.quadratic u - b * u + Flow.quadratic b := by unfold Flow.quadratic; ring
  simp_rw [e]
  have hj : Integrable (fun x => Flow.quadratic (q.c i t x) - b * q.c i t x) :=
    hf.sub (hi.const_mul b)
  rw [integral_add hj (integrable_const _),
    integral_sub hf (hi.const_mul b), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, fluct, energy, mass]
  ring

/-- The variance is the centered squared L² norm divided by two. -/
theorem variance_eq (h : q.ForwardRegular) (t : ℝ) (ht : 0 ≤ t) :
    q.variance t = ∑ j, ∫ x, Flow.quadratic (q.c j t x - q.mass j t) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [q.split j h _ _ ht, sub_self]
  simp [Flow.quadratic]

/-- Identification of the total deviation with the actual L² integral. -/
theorem deviation_eq (h : q.ForwardRegular) (a : S → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    q.deviation a t = ∑ j, ∫ x, Flow.quadratic (q.c j t x - a j) := by
  simp_rw [q.split _ h _ _ ht]
  rw [Finset.sum_add_distrib]
  rfl

private theorem variance_nonneg (h : q.ForwardRegular) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ q.variance t := by
  rw [q.variance_eq h t ht]
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) two_pos.le

variable [Nonempty S]

/-- Slowest diffusivity among the species. -/
def slowest : ℝ := Finset.univ.inf' Finset.univ_nonempty q.D

/-- Poincaré inequality with gap l and non-amplification of spatial fluctuations. -/
structure ForwardSpatialGap (l : ℝ) : Prop where
  /-- Positive first nonconstant eigenvalue. -/
  positive : 0 < l
  /-- Poincaré bound in the half-variance convention. -/
  poincare : ∀ j t, 0 ≤ t → 2 * l * q.fluct j t ≤ q.dirichlet j t
  /-- The kinetics do not increase the combined spatial variance. -/
  dissipative : ∀ t ≥ 0, ∑ j, q.work j t ≤ 0

omit [IsProbabilityMeasure (volume : Measure Ω)] [Nonempty S] in
private theorem variance_deriv (h : q.ForwardRegular) (t : ℝ) :
    HasDerivAt (fun u => q.variance (u ^ 2))
      (((∑ j, -q.D j * q.dirichlet j (t ^ 2)) + ∑ j, q.work j (t ^ 2)) * (2 * t)) t := by
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  exact HasDerivAt.fun_sum fun j _ => q.fluct_deriv j h t

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private theorem estimate {l : ℝ} (p : q.ForwardSpatialGap l) (t : ℝ) (ht : 0 ≤ t) :
    (∑ j, -q.D j * q.dirichlet j t) + ∑ j, q.work j t ≤
      -(2 * (l * q.slowest)) * q.variance t := by
  apply (add_le_of_nonpos_right (p.dissipative t ht)).trans
  rw [variance, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hd : q.slowest ≤ q.D j := Finset.inf'_le _ hj
  have hn : 0 ≤ q.slowest := Finset.le_inf' _ _ fun k _ => q.nonneg k
  have hi : 0 ≤ q.dirichlet j t := integral_nonneg fun _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hd hi,
    mul_le_mul_of_nonneg_left (p.poincare j t ht) hn]

/-- Variance decays at rate `2 * (l * q.slowest)`. `ForwardSpatialGap` assumes both the Poincaré
inequality and non-amplifying reaction work on fluctuations along the trajectory. -/
theorem fluctuation_decay (h : q.ForwardRegular) {l : ℝ} (p : q.ForwardSpatialGap l)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∑ j, ∫ x, Flow.quadratic (q.c j t x - q.mass j t)) ≤
      (∑ j, ∫ x, Flow.quadratic (q.c j s x - q.mass j s)) *
        exp (-(2 * (l * q.slowest)) * (t - s)) := by
  rw [← q.variance_eq h t (hs.trans hst), ← q.variance_eq h s hs]
  exact exponential (g := fun u => (∑ j, -q.D j * q.dirichlet j u) + ∑ j, q.work j u)
    (q.variance_deriv h) (q.estimate p) hs hst

/-- A reaction gap on the uniform mode and a spatial gap control the full L² error.
The squared norm decays at twice the smaller gap.
`ForwardSpatialGap` combines the Poincaré inequality with non-amplifying reaction work on
fluctuations. The uniform-mode reaction gap along the trajectory is a separate hypothesis `hr`. -/
theorem global_decay (h : q.ForwardRegular) {l γ : ℝ} (p : q.ForwardSpatialGap l)
    (hd : 0 < l * q.slowest) (hg : 0 < γ) (a : S → ℝ)
    (hr : ∀ u ≥ 0, ∑ j, q.meanWork j a u ≤ -(2 * γ) * ∑ j, q.uniform j a u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 < min (l * q.slowest) γ ∧
    q.deviation a t ≤ q.deviation a s * exp (-(2 * min (l * q.slowest) γ) * (t - s)) := by
  refine ⟨lt_min hd hg, exponential
    (g := fun u => ((∑ j, -q.D j * q.dirichlet j u) + ∑ j, q.work j u) +
      ∑ j, q.meanWork j a u) ?_ ?_ hs hst⟩
  · intro u
    rw [add_mul, Finset.sum_mul (f := fun j => q.meanWork j a (u ^ 2))]
    exact (q.variance_deriv h u).add (HasDerivAt.fun_sum fun j _ => q.uniform_deriv j h a u)
  intro u hu
  have hn : 0 ≤ ∑ j, q.uniform j a u :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) two_pos.le
  have e := mul_le_mul_of_nonneg_right (min_le_left (l * q.slowest) γ)
    (q.variance_nonneg h u hu)
  have f := mul_le_mul_of_nonneg_right (min_le_right (l * q.slowest) γ) hn
  unfold deviation
  linarith [q.estimate p u hu, hr u hu]

/-- L² distance to the homogeneous state in the normalized spatial measure. -/
def distance (a : S → ℝ) (t : ℝ) : ℝ := √(2 * q.deviation a t)

/-- The norm decays at the smaller of the spatial and homogeneous rates.
`ForwardSpatialGap` combines the Poincaré inequality with non-amplifying reaction work on
fluctuations. The uniform-mode reaction gap along the trajectory is a separate hypothesis `hr`. -/
theorem convergence (h : q.ForwardRegular) {l γ : ℝ} (p : q.ForwardSpatialGap l)
    (hd : 0 < l * q.slowest) (hg : 0 < γ) (a : S → ℝ)
    (hr : ∀ u ≥ 0, ∑ j, q.meanWork j a u ≤ -(2 * γ) * ∑ j, q.uniform j a u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    q.distance a t ≤ q.distance a s * exp (-min (l * q.slowest) γ * (t - s)) := by
  have hn : 0 ≤ q.deviation a s := by
    rw [q.deviation_eq h a s hs]
    exact Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => div_nonneg (sq_nonneg _) two_pos.le
  unfold distance
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), sq (exp _),
    ← exp_add, show -min (l * q.slowest) γ * (t - s) + -min (l * q.slowest) γ * (t - s) =
      -(2 * min (l * q.slowest) γ) * (t - s) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.global_decay h p hd hg a hr hs hst).2 two_pos.le

end Normalized

end ForwardMultiFlow


open Chemlib.Dynamics.NeumannPoincare

/-- Data for the two-species solution. Species 0 is A and species 1 is B. -/
structure Data (L : ℝ) where
  /-- Common diffusivity. -/
  D : ℝ
  /-- Forward rate. -/
  kf : ℝ
  /-- Backward rate. -/
  kb : ℝ
  /-- Equilibrium concentrations. -/
  m : Fin 2 → ℝ
  /-- Uniform perturbation. -/
  δ : ℝ
  /-- First cosine amplitude. -/
  ε : ℝ
  /-- Positive interval length. -/
  length : 0 < L
  /-- Strict diffusion. -/
  diff : 0 < D
  /-- Strict forward rate. -/
  forward : 0 < kf
  /-- Strict reverse rate. -/
  backward : 0 < kb
  /-- Detailed balance. -/
  balance : kf * m 0 = kb * m 1
  /-- A nonconstant initial profile. -/
  hetero : ε ≠ 0
  /-- Positive lower bound for both concentrations. -/
  small : |ε| + |δ| < min (m 0) (m 1)

namespace Data

variable {L : ℝ} (p : Data L)

/-- Stoichiometric orientation of each perturbation. -/
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- Homogeneous reaction rate. -/
def rate := p.kf + p.kb

/-- Reaction and diffusion rate on the first mode. -/
def fast := p.D * (π / L) ^ 2 + p.rate

/-- Spatial average. -/
def base (i : Fin 2) (t : ℝ) := p.m i + sign i * p.δ * exp (-p.rate * t)

/-- Time-dependent first Fourier coefficient. -/
def amp (i : Fin 2) (t : ℝ) := sign i * p.ε * exp (-p.fast * t)

/-- Concentration extended in space for ordinary derivatives at both endpoints. -/
def profile (i : Fin 2) (t x : ℝ) := p.base i t + p.amp i t * cos (π / L * x)

/-- Signed spatial derivative. -/
def slopeX (i : Fin 2) (t x : ℝ) := -p.amp i t * (π / L) * sin (π / L * x)

/-- Second spatial derivative. -/
def lapX (i : Fin 2) (t x : ℝ) := -p.amp i t * (π / L) ^ 2 * cos (π / L * x)

/-- Mass-action kinetics of the reversible pair. -/
def reaction (v : Fin 2 → ℝ) (i : Fin 2) := sign i * (p.kb * v 1 - p.kf * v 0)

/-- The reaction rate is positive. -/
theorem rate_pos : 0 < p.rate := add_pos p.forward p.backward

private theorem small_at (i : Fin 2) : |p.ε| + |p.δ| < p.m i := by
  fin_cases i
  · exact (lt_min_iff.mp p.small).1
  · exact (lt_min_iff.mp p.small).2

/-- Positivity holds everywhere for all forward times. -/
theorem positive (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 < p.profile i t x := by
  have he (r : ℝ) (hr : 0 < r) : |exp (-r * t)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ht
  have hs : |sign i| = 1 := by unfold sign; split <;> simp
  have ha : |p.amp i t * cos (π / L * x)| ≤ |p.ε| := by
    rw [amp, abs_mul, abs_mul, abs_mul, hs, one_mul]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (he _ (add_pos_of_nonneg_of_pos
        (mul_nonneg p.diff.le (sq_nonneg _)) p.rate_pos)))
  have hb : |sign i * p.δ * exp (-p.rate * t)| ≤ |p.δ| := by
    rw [abs_mul, abs_mul, hs, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he _ p.rate_pos)
  unfold profile base
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).1, p.small_at i]

/-- Kinetics act diagonally on the conserved-total trajectory. -/
theorem reaction_eq (i : Fin 2) (t x : ℝ) :
    p.reaction (fun j => p.profile j t x) i = -p.rate * (p.profile i t x - p.m i) := by
  unfold reaction profile base amp rate
  dsimp only
  rw [show sign 1 = -1 by simp [sign], show sign 0 = 1 by simp [sign]]
  have h := p.balance
  linear_combination -(sign i) * h

/-- Pointwise time equation. -/
theorem evolves (i : Fin 2) (t x : ℝ) :
    HasDerivAt (fun s => p.profile i s x)
      (p.D * p.lapX i t x + p.reaction (fun j => p.profile j t x) i) t := by
  rw [p.reaction_eq]
  have hd (r a : ℝ) := (((hasDerivAt_id' t).const_mul (-r)).exp.const_mul a)
  convert ((hd p.rate (sign i * p.δ)).const_add (p.m i)).add
    ((hd p.fast (sign i * p.ε)).mul_const (cos (π / L * x))) using 1
  · rfl
  unfold profile base lapX amp fast
  ring

/-- Integration by parts for differentiable scalar tests. -/
theorem green_rule (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) (g dg : ℝ → ℝ)
    (hg : ∀ u, 0 < u → HasDerivAt g (dg u) u)
    (hl : Integrable (fun x : Segment L => g (p.profile i t x) * p.lapX i t x) (law L))
    (hd : Integrable (fun x : Segment L =>
      dg (p.profile i t x) * ‖p.slopeX i t x‖ ^ 2) (law L)) :
    (∫ x, g (p.profile i t x) * p.lapX i t x ∂law L) =
      -(∫ x, dg (p.profile i t x) * ‖p.slopeX i t x‖ ^ 2 ∂law L) := by
  let F (x : ℝ) := g (p.profile i t x) * p.slopeX i t x
  let H (x : ℝ) := g (p.profile i t x) * p.lapX i t x +
    dg (p.profile i t x) * ‖p.slopeX i t x‖ ^ 2
  have hF (x : ℝ) : HasDerivAt F (H x) x := by
    have hw := (hasDerivAt_id' x).const_mul (π / L)
    have hc : HasDerivAt (p.profile i t) (p.slopeX i t x) x := by
      convert (hw.cos.const_mul (p.amp i t)).const_add (p.base i t) using 1
      · rfl
      unfold slopeX
      ring
    have hs : HasDerivAt (p.slopeX i t) (p.lapX i t x) x := by
      convert hw.sin.const_mul (-p.amp i t * (π / L)) using 1
      · rfl
      unfold lapX
      ring
    convert ((hg _ (p.positive i ht x)).comp x hc).mul hs using 1
    · rfl
    unfold H
    rw [Real.norm_eq_abs, sq_abs, Function.comp_apply]
    ring
  rw [eq_neg_iff_add_eq_zero, ← integral_add hl hd, average p.length H,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (interval p.length (f := H) (hl.add hd))]
  simp [F, slopeX, div_mul_cancel₀ _ p.length.ne']

/-- Use normalized volume only inside the explicit construction. -/
local instance segmentSpace (l : ℝ) : MeasureSpace (Segment l) := space l

/-- Explicit positive solution with reflecting boundaries. -/
def flow : ForwardMultiFlow (Segment L) (Fin 2) where
  c i t x := p.profile i t x
  R := p.reaction
  D _ := p.D
  nonneg _ := p.diff.le
  lap i t x := p.lapX i t x
  grad i t x := p.slopeX i t x
  positive i := Eventually.of_forall fun x _ ht => p.positive i ht x
  equation i := Eventually.of_forall fun x t _ => p.evolves i t x
  green := p.green_rule

open ForwardMultiFlow

/-- Endpoint values differ at every finite time. -/
theorem heterogeneous (t : ℝ) :
    p.flow.c 0 t ⟨0, le_rfl, p.length.le⟩ ≠ p.flow.c 0 t ⟨L, p.length.le, le_rfl⟩ := by
  have ha : p.amp 0 t ≠ 0 := by simp [amp, sign, p.hetero, exp_ne_zero]
  change p.profile 0 t 0 ≠ p.profile 0 t L
  simp only [profile, mul_zero, cos_zero, mul_one, div_mul_cancel₀ _ p.length.ne', cos_pi]
  intro he
  exact ha (by linarith)

private theorem admissible (i : Fin 2) (f g dg : ℝ → ℝ)
    (hf : ∀ u, 0 < u → ContinuousAt f u) (hg : ∀ u, 0 < u → ContinuousAt g u)
    (hd : ∀ u, 0 < u → ContinuousAt dg u) : p.flow.ForwardAdmissible i f g dg := by
  have : IsProbabilityMeasure (volume : Measure (Segment L)) := probability p.length
  intro t ht
  have hc : Continuous (p.flow.c i t) := by
    change Continuous (fun x : Segment L => p.profile i t x)
    unfold profile
    fun_prop
  have hl : Continuous (p.flow.lap i t) := by
    change Continuous (fun x : Segment L => p.lapX i t x)
    unfold lapX
    fun_prop
  have hx : Continuous (p.flow.grad i t) := by
    change Continuous (fun x : Segment L => p.slopeX i t x)
    unfold slopeX
    fun_prop
  have hr : Continuous (p.flow.source i t) := by
    change Continuous (fun x : Segment L => p.reaction (fun j => p.profile j t x) i)
    unfold reaction profile
    fun_prop
  have comp (v : ℝ → ℝ) (hv : ∀ u, 0 < u → ContinuousAt v u) :
      Continuous (fun x => v (p.flow.c i t x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hv _ (p.positive i ht x)).comp (f := p.flow.c i t) hc.continuousAt
  have hi (v : Segment L → ℝ) (hv : Continuous v) : Integrable v :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi _ (comp f hf), hi _ ((comp g hg).mul hl), hi _ ((comp g hg).mul hr),
    hi _ ((comp dg hd).mul (hx.norm.pow 2)), ?_⟩
  let K := Set.Icc 0 (t + 1) ×ˢ (Set.univ : Set (Segment L))
  let V (z : ℝ × Segment L) := g (p.profile i z.1 z.2) *
    (p.D * p.lapX i z.1 z.2 + p.reaction (fun j => p.profile j z.1 z.2) i)
  have hV : ContinuousOn V K := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · apply (hg _ (p.positive i hz.1.1 z.2)).comp
        (f := fun y : ℝ × Segment L => p.profile i y.1 y.2)
      unfold profile base amp
      fun_prop
    · unfold lapX reaction profile base amp
      fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hV
  exact ⟨Set.Iio (t + 1), gt_mem_nhds (lt_add_one _), fun _ => B, integrable_const _,
    Eventually.of_forall fun x r hr' hr0 => hB (r, x) ⟨⟨hr0, le_of_lt hr'⟩, trivial⟩⟩

/-- Both mass and quadratic tests are admissible. -/
theorem regular : p.flow.ForwardRegular := by
  constructor <;> intro i <;> apply p.admissible <;> intro u _ <;>
    first | fun_prop | (unfold Flow.quadratic; fun_prop)

/-- The entropy test is admissible on compact forward time slabs. -/
theorem entropyRegular : p.flow.ForwardEntropyRegular p.m := by
  intro i
  have hm : 0 < p.m i := lt_of_le_of_lt (by positivity) (p.small_at i)
  have hg (u : ℝ) (hu : 0 < u) : ContinuousAt (fun x => log (x / p.m i)) u :=
    (continuousAt_id.div_const _).log (div_pos hu hm).ne'
  refine p.admissible i _ _ _ ?_ hg (fun _ hu => continuousAt_id.inv₀ hu.ne')
  intro u hu
  exact ((continuousAt_id.mul (hg u hu)).sub continuousAt_id).add continuousAt_const

private theorem source_eq (i : Fin 2) (t : ℝ) (x : Segment L) :
    p.flow.source i t x = -p.rate * (p.flow.c i t x - p.m i) :=
  p.reaction_eq i t x

private theorem source_mean (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, p.flow.source i t x) = -p.rate * (p.flow.mass i t - p.m i) := by
  have : IsProbabilityMeasure (volume : Measure (Segment L)) := probability p.length
  have hi : Integrable (p.flow.c i t) := (p.regular.1 i t ht).1
  simp_rw [p.source_eq]
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul, mass]

/-- Exact dissipation of the spatially constant mode. -/
theorem meanWork_eq (t : ℝ) (ht : 0 ≤ t) :
    ∑ j, p.flow.meanWork j p.m t = -(2 * p.rate) * ∑ j, p.flow.uniform j p.m t := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [meanWork, p.source_mean i t ht, uniform, Flow.quadratic]
  ring

private theorem work_eq (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    p.flow.work i t = -(2 * p.rate) * p.flow.fluct i t := by
  have hi : Integrable (p.flow.c i t) := (p.regular.1 i t ht).1
  have hj : Integrable (fun x => Flow.quadratic (p.flow.c i t x)) := (p.regular.2 i t ht).1
  have e (x : Segment L) : p.flow.c i t x * p.flow.source i t x =
      -p.rate * (2 * Flow.quadratic (p.flow.c i t x) - p.m i * p.flow.c i t x) := by
    rw [p.source_eq, Flow.quadratic]
    ring
  rw [work, p.source_mean i t ht]
  simp_rw [e]
  rw [integral_const_mul, integral_sub (hj.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, fluct, energy, Flow.quadratic, mass]
  ring

/-- The first cosine mode saturates the spectral estimate and reactions damp it. -/
theorem spatialGap : p.flow.ForwardSpatialGap ((π / L) ^ 2) := by
  have : IsProbabilityMeasure (volume : Measure (Segment L)) := probability p.length
  have hl := p.length
  refine ⟨by positivity, ?_, ?_⟩
  · intro i t ht
    have he := p.flow.split i p.regular (p.flow.mass i t) t ht
    rw [sub_self, show Flow.quadratic 0 = 0 by simp [Flow.quadratic], add_zero] at he
    rw [← he, dirichlet]
    obtain ⟨hm, hg⟩ := first_mode hl (p.base i t) (p.amp i t)
    have hmean : p.flow.mass i t = p.base i t := hm
    rw [hmean]
    simp only [Flow.quadratic, integral_div, Real.norm_eq_abs, sq_abs]
    apply le_of_eq
    rw [show ∀ a b : ℝ, 2 * a * (b / 2) = a * b by intros; ring]
    exact hg
  · intro t ht
    refine Finset.sum_nonpos fun i _ => ?_
    rw [p.work_eq i t ht]
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg two_pos.le p.rate_pos.le))
    have he := p.flow.split i p.regular (p.flow.mass i t) t ht
    rw [sub_self, show Flow.quadratic 0 = 0 by simp [Flow.quadratic], add_zero] at he
    rw [← he]
    exact integral_nonneg fun _ => div_nonneg (sq_nonneg _) two_pos.le

/-- Unconditional exponential convergence to the detailed-balance pair. -/
theorem convergence (t : ℝ) (ht : 0 ≤ t) :
    p.flow.distance p.m t ≤ p.flow.distance p.m 0 *
      exp (-min (p.D * (π / L) ^ 2) (p.kf + p.kb) * t) := by
  have : IsProbabilityMeasure (volume : Measure (Segment L)) := probability p.length
  have hs : p.flow.slowest = p.D := by simp [slowest, flow]
  have hl := p.length
  have hd : 0 < (π / L) ^ 2 * p.flow.slowest := by
    rw [hs]
    exact mul_pos (by positivity) p.diff
  have he := p.flow.convergence p.regular p.spatialGap hd p.rate_pos p.m
    (fun u hu => (p.meanWork_eq u hu).le) le_rfl ht
  rw [hs, mul_comm _ p.D, sub_zero] at he
  exact he

/-- The normalized L² distance tends to zero at late times. -/
theorem tendsto_distance : Tendsto (p.flow.distance p.m) atTop (𝓝 0) := by
  have hl := p.length
  have hr := lt_min (mul_pos p.diff (show 0 < (π / L) ^ 2 by positivity)) p.rate_pos
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hr)).const_mul (p.flow.distance p.m 0)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Function.comp_apply, id_eq, neg_mul, rate] using p.convergence t ht

/-- Equal rates and a nonzero first mode realize the gap on every positive interval. -/
theorem exists_spatialGap (l : ℝ) (hl : 0 < l) :
    ∃ d : Data l, d.flow.ForwardSpatialGap ((π / l) ^ 2) := by
  let d : Data l :=
    ⟨1, 1, 1, fun _ => 3, 1, 1, hl, one_pos, one_pos, one_pos, rfl, one_ne_zero, by norm_num⟩
  exact ⟨d, d.spatialGap⟩

end Data

open Chemlib.Foundations.Units Chemlib.Foundations.DimensionalChemistry

/-- Diffusive relaxation frequency of the first Neumann mode. -/
def relaxationRate (L : Quantity Length) (D : Quantity Diffusivity) : Quantity Frequency :=
  let k := (⟨π⟩ : Quantity Dimensionless) / L
  Quantity.cast (by dim_eq) (D * (k * k))

/-- Numerical value of the dimensionally typed diffusion rate. -/
theorem relaxationRate_value (L : Quantity Length) (D : Quantity Diffusivity) :
    (relaxationRate L D).value = D.value * (π / L.value) ^ 2 := by
  rw [sq]
  rfl

end Chemlib.Dynamics.NeumannPoincareRD

namespace Chemlib.Dynamics.NeumannPoincareRD

/-- Three reflecting cells with rightward channels followed by leftward channels. -/
def reflectingMatrix : Matrix (Fin 3) (Fin 4) ℚ :=
  !![-1, 0, 1, 0;
     1, -1, -1, 1;
     0, 1, 0, -1]

/-- A strictly positive conserved weighting of the reflecting coordinates. -/
theorem reflecting_conserved_weights :
    ∃ w : Fin 3 → ℚ, (∀ i, 0 < w i) ∧ ∀ j : Fin 4,
      ∑ i, w i * reflectingMatrix i j = 0 := by
  chemlib_crn

/-- A steady flux that uses every reflecting channel. -/
theorem reflecting_steady_flux :
    ∃ v : Fin 4 → ℚ, (∀ j, 0 < v j) ∧ ∀ i : Fin 3,
      ∑ j, reflectingMatrix i j * v j = 0 := by
  chemlib_crn

end Chemlib.Dynamics.NeumannPoincareRD

namespace Chemlib.Dynamics.NeumannPoincareRD

open Chemlib.Foundations Chemlib.Foundations.Units SobolevWeakPDE MeasureTheory
open Chemlib.Foundations.DimensionalChemistry

/-- Each species determines a scalar diffusion channel with its own diffusivity. -/
noncomputable instance speciesDiffusion {Ω S : Type*} [MeasureSpace Ω] :
    LinearTransportLaw (ForwardMultiFlow Ω S × S) where
  L p := p.1.D p.2
  J p x := p.1.D p.2 * x
  nonneg p := p.1.nonneg p.2
  linear _ _ := rfl

/-- A species diffusivity also gives a passive weak response for any nonnegative sink. -/
theorem species_weak_power {Ω S : Type*} [MeasureSpace Ω] (q : ForwardMultiFlow Ω S)
    (i : S) {d : ℕ} (u : SobolevH1 d) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ rdBilin (LinearTransportLaw.L (q, i)) k u u :=
  weak_power_nonneg (⟨q.D i, k⟩ : WeakCoefficients d) (q.nonneg i) hk u

/-- The first positive Neumann rate times the diffusion time equals π squared. -/
theorem rate_mul_time (L : Quantity Length) (D : Quantity Diffusivity)
    (hl : 0 < L.value) (hd : 0 < D.value) :
    (relaxationRate L D).value * (ReactionDiffusionPDE.relaxationTime L D).value =
      Real.pi ^ 2 := by
  rw [relaxationRate_value]
  unfold ReactionDiffusionPDE.relaxationTime
  change _ * (L.value * L.value / D.value) = _
  field_simp

end Chemlib.Dynamics.NeumannPoincareRD
