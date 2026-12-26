/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.CRNTactics

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Kinetics.ReactionDiffusionMeasure
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Foundations.DimensionalChemistry
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets

/-!
# Coupled reaction–diffusion balances

The scalar weak Green rule is imposed separately for each component. Source terms
may depend nonlinearly on the entire vector. Spatial averages in the decay results
use normalized volume. The reaction gap is imposed along the trajectory, allowing
restriction to the stoichiometric class of the target equilibrium.

## ModelAssumptions

- **Premise structure** `SpatialGap` combines a positive gap with nonpositive reaction work.
- **Physical idealizations** The spatial integration rule has no boundary flux term.
- **Validity regime** The variance estimate uses normalized volume and a finite species family.
- **Failure modes** Positive reaction work can amplify the nonconstant modes.
- **Regime-independent results** The integrated balance needs no spectral gap.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Dynamics.ReactionDiffusionPDE

open MeasureTheory Filter Real Chemlib.Kinetics.ReactionDiffusionMeasure
open scoped Topology

/-- Positive reaction–diffusion trajectory with a weak spatial integration rule. -/
structure MultiFlow (Ω S : Type*) [MeasureSpace Ω] where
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
  /-- Magnitude of the spatial gradient. -/
  grad : S → ℝ → Ω → ℝ
  /-- Positivity on the common set of full measure. -/
  positive : ∀ i, ∀ᵐ x, ∀ t, 0 < c i t x
  /-- Local time evolution. -/
  equation : ∀ i, ∀ᵐ x, ∀ t, HasDerivAt (fun s => c i s x)
    (D i * lap i t x + R (fun j => c j t x) i) t
  /-- No-flux integration by parts for admissible scalar tests. -/
  green : ∀ i (t : ℝ) (g dg : ℝ → ℝ), (∀ u, 0 < u → HasDerivAt g (dg u) u) →
    Integrable (fun x => g (c i t x) * lap i t x) →
    Integrable (fun x => dg (c i t x) * ‖grad i t x‖ ^ 2) →
    (∫ x, g (c i t x) * lap i t x) = -(∫ x, dg (c i t x) * ‖grad i t x‖ ^ 2)

namespace MultiFlow

variable {Ω S : Type*} [MeasureSpace Ω] (q : MultiFlow Ω S) (i : S)

/-- Species source evaluated on the full local concentration vector. -/
def source (t : ℝ) (x : Ω) : ℝ := q.R (fun j => q.c j t x) i

/-- Integrability and local domination for a density, its slope and its curvature. -/
def Admissible (f g dg : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun x => f (q.c i t x)) ∧
    Integrable (fun x => g (q.c i t x) * q.lap i t x) ∧
    Integrable (fun x => g (q.c i t x) * q.source i t x) ∧
    Integrable (fun x => dg (q.c i t x) * ‖q.grad i t x‖ ^ 2) ∧
    ∃ s ∈ 𝓝 t, ∃ b : Ω → ℝ, Integrable b ∧ ∀ᵐ x, ∀ r ∈ s,
      ‖g (q.c i r x) * (q.D i * q.lap i r x + q.source i r x)‖ ≤ b x

/-- Differentiate a tested Bochner integral, then integrate its diffusion term by parts. -/
theorem balance {f g dg : ℝ → ℝ} (h : q.Admissible i f g dg)
    (hf : ∀ u, 0 < u → HasDerivAt f (g u) u) (hg : ∀ u, 0 < u → HasDerivAt g (dg u) u)
    (t : ℝ) :
    HasDerivAt (fun r => ∫ x, f (q.c i r x))
      (-q.D i * (∫ x, dg (q.c i t x) * ‖q.grad i t x‖ ^ 2) +
        ∫ x, g (q.c i t x) * q.source i t x) t := by
  obtain ⟨hi, hl, hr, hd, s, hs, b, hb, hbound⟩ := h t
  let v (r : ℝ) (x : Ω) := g (q.c i r x) * (q.D i * q.lap i r x + q.source i r x)
  have hv : v t = fun x => q.D i * (g (q.c i t x) * q.lap i t x) +
      g (q.c i t x) * q.source i t x := by
    funext x
    unfold v
    ring
  have hm : Integrable (v t) := by
    rw [hv]
    exact (hl.const_mul _).add hr
  have hder : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u => f (q.c i u x)) (v r x) r := by
    filter_upwards [q.equation i, q.positive i] with x hx hp r _
    exact (hf _ (hp r)).comp r (hx r)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => f (q.c i r x)) (F' := v) hs
    (Eventually.of_forall fun r => (h r).1.aestronglyMeasurable) hi
    hm.aestronglyMeasurable hbound hb hder).2
  rw [hv, integral_add (hl.const_mul _) hr, integral_const_mul, q.green i t g dg hg hl hd,
    mul_neg, ← neg_mul] at key
  exact key

/-- Total mass. -/
def mass (t : ℝ) : ℝ := ∫ x, q.c i t x

/-- Diffusion contributes no net mass. -/
theorem mass_balance (h : q.Admissible i id (fun _ => 1) (fun _ => 0)) (t : ℝ) :
    HasDerivAt (q.mass i) (∫ x, q.source i t x) t := by
  unfold mass
  simpa using q.balance i h (fun u _ => hasDerivAt_id u)
    (fun u _ => hasDerivAt_const u 1) t

/-- Admissibility of mass tests across all species. -/
def MassRegular : Prop := ∀ j, q.Admissible j id (fun _ => 1) (fun _ => 0)

variable [Fintype S]

/-- Every left conservation vector annihilating the kinetics conserves weighted mass. -/
theorem conserved (h : q.MassRegular) (l : S → ℝ)
    (hl : ∀ v, ∑ j, l j * q.R v j = 0) (s t : ℝ) :
    ∑ j, l j * q.mass j s = ∑ j, l j * q.mass j t := by
  have hd (r : ℝ) : HasDerivAt (fun u => ∑ j, l j * q.mass j u) 0 r := by
    have hi (j : S) : Integrable (q.source j r) := by
      simpa using (h j r).2.2.1
    have he : ∑ j, l j * (∫ x, q.source j r x) = 0 := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun j _ => (hi j).const_mul (l j))]
      simp [source, hl]
    rw [← he]
    exact HasDerivAt.fun_sum fun j _ => (q.mass_balance j (h j) r).const_mul (l j)
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s t

/-- Relative Boltzmann density with positive reference a. -/
def density (a u : ℝ) : ℝ := u * log (u / a) - u + a

/-- Integrability and domination for the entropy test. -/
def EntropyRegular (a : S → ℝ) : Prop :=
  ∀ j, q.Admissible j (density (a j)) (fun u => log (u / a j)) (fun u => u⁻¹)

/-- Relative free energy. -/
def entropy (a : S → ℝ) (t : ℝ) : ℝ := ∑ j, ∫ x, density (a j) (q.c j t x)

/-- Fisher information weighted by the diffusivities. -/
def diffusionLoss (t : ℝ) : ℝ :=
  ∑ j, q.D j * ∫ x, (q.c j t x)⁻¹ * ‖q.grad j t x‖ ^ 2

/-- Integrated chemical entropy production. -/
def reactionLoss (a : S → ℝ) (t : ℝ) : ℝ :=
  -(∑ j, ∫ x, log (q.c j t x / a j) * q.source j t x)

private theorem logSlope {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun v => log (v / a)) u⁻¹ u := by
  convert ((hasDerivAt_id' u).div_const a).log (div_pos hu ha).ne' using 1
  field_simp

/-- Exact entropy balance with both loss mechanisms. The dissipative sign uses the
explicit non-amplifying reaction hypothesis `hr : 0 ≤ q.reactionLoss a t`. -/
theorem dissipation {a : S → ℝ} (ha : ∀ j, 0 < a j) (h : q.EntropyRegular a)
    (t : ℝ) (hr : 0 ≤ q.reactionLoss a t) :
    HasDerivAt (q.entropy a) (-q.diffusionLoss t - q.reactionLoss a t) t ∧
    deriv (q.entropy a) t ≤ 0 := by
  have hd : HasDerivAt (q.entropy a) (-q.diffusionLoss t - q.reactionLoss a t) t := by
    unfold entropy diffusionLoss reactionLoss
    rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    rw [← neg_mul]
    apply q.balance j (h j) _ (fun _ hu => logSlope (ha j) hu)
    intro u hu
    unfold density
    simpa [mul_inv_cancel₀ hu.ne'] using
      ((((hasDerivAt_id' u).mul (logSlope (ha j) hu)).sub (hasDerivAt_id' u)).add_const (a j))
  refine ⟨hd, hd.deriv.le.trans (sub_nonpos.mpr ((neg_nonpos.mpr ?_).trans hr))⟩
  refine Finset.sum_nonneg fun j _ => mul_nonneg (q.nonneg j) (integral_nonneg_of_ae ?_)
  filter_upwards [q.positive j] with x hx
  exact mul_nonneg (inv_nonneg.mpr (hx t).le) (sq_nonneg _)

/-- Global free-energy monotonicity under integrated reaction dissipation. -/
theorem entropy_antitone {a : S → ℝ} (ha : ∀ j, 0 < a j) (h : q.EntropyRegular a)
    (hr : ∀ t, 0 ≤ q.reactionLoss a t) : Antitone (q.entropy a) :=
  antitone_of_deriv_nonpos (fun t => (q.dissipation ha h t (hr t)).1.differentiableAt)
    (fun t => (q.dissipation ha h t (hr t)).2)

private theorem reversible_sign {u v a b kf kb : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ kf) (he : kf * a = kb * b) :
    log (u / a) * (kb * v - kf * u) + log (v / b) * (kf * u - kb * v) ≤ 0 := by
  have hf : kf * a * (u / a) = kf * u := by field_simp
  have hg : kf * a * (v / b) = kb * v := by rw [he]; field_simp
  have hp := mul_nonneg hk ha.le
  rcases le_total (u / a) (v / b) with h | h
  · have e := mul_le_mul_of_nonneg_left h hp
    rw [hf, hg] at e
    linarith [mul_nonneg (sub_nonneg.mpr (log_le_log (div_pos hu ha) h)) (sub_nonneg.mpr e)]
  · have e := mul_le_mul_of_nonneg_left h hp
    rw [hf, hg] at e
    linarith [mul_nonneg (sub_nonneg.mpr (log_le_log (div_pos hv hb) h)) (sub_nonneg.mpr e)]

/-- Detailed balance makes the integrated production nonnegative for A ⇌ B. -/
theorem reversible (p : MultiFlow Ω (Fin 2)) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j)
    (h : p.EntropyRegular a) {kf kb : ℝ} (hk : 0 ≤ kf) (he : kf * a 0 = kb * a 1)
    (hA : ∀ v, p.R v 0 = kb * v 1 - kf * v 0)
    (hB : ∀ v, p.R v 1 = kf * v 0 - kb * v 1) (t : ℝ) :
    0 ≤ p.reactionLoss a t := by
  rw [reactionLoss, Fin.sum_univ_two, neg_nonneg,
    ← integral_add (h 0 t).2.2.1 (h 1 t).2.2.1]
  apply integral_nonpos_of_ae
  filter_upwards [p.positive 0, p.positive 1] with x hx hy
  unfold source
  rw [hA, hB]
  exact reversible_sign (hx t) (hy t) (ha 0) (ha 1) hk he

/-- Quadratic and mass tests needed for the modal decomposition. -/
def Regular : Prop :=
  q.MassRegular ∧ ∀ j, q.Admissible j Flow.quadratic id (fun _ => 1)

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

/-- Combined half-variance. -/
def variance (t : ℝ) : ℝ := ∑ j, q.fluct j t

/-- Squared L² distance to the homogeneous target, divided by two. -/
def deviation (a : S → ℝ) (t : ℝ) : ℝ := q.variance t + ∑ j, q.uniform j a t

private theorem quad (u : ℝ) : HasDerivAt Flow.quadratic u u := by
  unfold Flow.quadratic
  convert ((hasDerivAt_id' u).pow 2).div_const 2 using 1
  norm_num

omit [Fintype S] in
private theorem fluct_deriv (h : q.Regular) (t : ℝ) :
    HasDerivAt (q.fluct i) (-q.D i * q.dirichlet i t + q.work i t) t := by
  have hd := q.balance i (h.2 i) (fun u _ => quad u) (fun u _ => hasDerivAt_id u) t
  have hm := (quad (q.mass i t)).comp t (q.mass_balance i (h.1 i) t)
  have he := hd.sub hm
  simp only [id_eq, one_mul, add_sub_assoc] at he
  exact he

omit [Fintype S] in
private theorem uniform_deriv (h : q.Regular) (a : S → ℝ) (t : ℝ) :
    HasDerivAt (q.uniform i a) (q.meanWork i a t) t :=
  (quad _).comp t ((q.mass_balance i (h.1 i) t).sub_const (a i))

omit [Fintype S] in
/-- Equivalence with the integral of the centered reaction work. -/
theorem work_eq (h : q.Regular) (t : ℝ) :
    q.work i t = ∫ x, (q.c i t x - q.mass i t) * q.source i t x := by
  have hi : Integrable (q.source i t) := by simpa using (h.1 i t).2.2.1
  simp_rw [sub_mul]
  have hj : Integrable (fun x => q.c i t x * q.source i t x) := (h.2 i t).2.2.1
  rw [integral_sub hj (hi.const_mul _), integral_const_mul]
  rfl

private theorem exponential {f g : ℝ → ℝ} {r : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hi : ∀ t, g t ≤ -(2 * r) * f t) {s t : ℝ} (hst : s ≤ t) :
    f t ≤ f s * exp (-(2 * r) * (t - s)) := by
  have hm : Antitone (fun u => f u * exp (2 * r * u)) := by
    have he (u : ℝ) := (hd u).mul (((hasDerivAt_id' u).const_mul (2 * r)).exp)
    apply antitone_of_hasDerivAt_nonpos he
    intro u
    simp only [Pi.zero_apply]
    linarith [mul_le_mul_of_nonneg_right (hi u) (exp_pos (2 * r * u)).le]
  rw [show -(2 * r) * (t - s) = 2 * r * s - 2 * r * t by ring, exp_sub, ← mul_div_assoc,
    le_div_iff₀ (exp_pos _)]
  exact hm hst

section Normalized

variable [IsProbabilityMeasure (volume : Measure Ω)]

omit [Fintype S] in
/-- Orthogonal splitting about any scalar reference on normalized volume. -/
theorem split (h : q.Regular) (b t : ℝ) :
    (∫ x, Flow.quadratic (q.c i t x - b)) =
      q.fluct i t + Flow.quadratic (q.mass i t - b) := by
  have hi : Integrable (q.c i t) := (h.1 i t).1
  have hf : Integrable (fun x => Flow.quadratic (q.c i t x)) := (h.2 i t).1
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
theorem variance_eq (h : q.Regular) (t : ℝ) :
    q.variance t = ∑ j, ∫ x, Flow.quadratic (q.c j t x - q.mass j t) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [q.split j h, sub_self]
  simp [Flow.quadratic]

/-- Identification of the total deviation with the actual L² integral. -/
theorem deviation_eq (h : q.Regular) (a : S → ℝ) (t : ℝ) :
    q.deviation a t = ∑ j, ∫ x, Flow.quadratic (q.c j t x - a j) := by
  simp_rw [q.split _ h]
  rw [Finset.sum_add_distrib]
  rfl

private theorem variance_nonneg (h : q.Regular) (t : ℝ) : 0 ≤ q.variance t := by
  rw [q.variance_eq h]
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) two_pos.le

variable [Nonempty S]

/-- Slowest diffusivity among the species. -/
def slowest : ℝ := Finset.univ.inf' Finset.univ_nonempty q.D

/-- Poincaré inequality with gap l and non-amplification of spatial fluctuations. -/
structure SpatialGap (l : ℝ) : Prop where
  /-- Positive first nonconstant eigenvalue. -/
  positive : 0 < l
  /-- Poincaré bound in the half-variance convention. -/
  poincare : ∀ j t, 2 * l * q.fluct j t ≤ q.dirichlet j t
  /-- The kinetics do not increase the combined spatial variance. -/
  dissipative : ∀ t, ∑ j, q.work j t ≤ 0

section SingleCell

/-- All volume is concentrated at the active cell. -/
local instance : MeasureSpace Bool where
  volume := Measure.dirac true

/-- The active cell has unit volume. -/
local instance : IsProbabilityMeasure (volume : Measure Bool) := by
  change IsProbabilityMeasure (Measure.dirac true)
  infer_instance

/-- A stationary, uniform species on a single cell has no fluctuating mode. -/
theorem single_cell_gap : ∃ f : MultiFlow Bool Unit, f.SpatialGap 1 := by
  let f : MultiFlow Bool Unit :=
    { c := fun _ _ _ => 1
      R := fun _ _ => 0
      D := fun _ => 1
      nonneg := fun _ => zero_le_one
      lap := fun _ _ _ => 0
      grad := fun _ _ _ => 0
      positive := fun _ => Filter.Eventually.of_forall fun _ _ => zero_lt_one
      equation := fun _ => Filter.Eventually.of_forall fun _ t => by
        simpa using (hasDerivAt_const t (1 : ℝ))
      green := by intros; simp }
  refine ⟨f, zero_lt_one, ?_, ?_⟩
  · intro j t
    simp only [fluct, energy, mass, dirichlet, f, integral_const, probReal_univ, one_smul]
    simp
  · intro t
    simp [work, source, f]

end SingleCell

omit [IsProbabilityMeasure (volume : Measure Ω)] [Nonempty S] in
private theorem variance_deriv (h : q.Regular) (t : ℝ) :
    HasDerivAt q.variance (∑ j, -q.D j * q.dirichlet j t + ∑ j, q.work j t) t := by
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => q.fluct_deriv j h t

omit [IsProbabilityMeasure (volume : Measure Ω)] in
private theorem estimate {l : ℝ} (p : q.SpatialGap l) (t : ℝ) :
    (∑ j, -q.D j * q.dirichlet j t) + ∑ j, q.work j t ≤
      -(2 * (l * q.slowest)) * q.variance t := by
  apply (add_le_of_nonpos_right (p.dissipative t)).trans
  rw [variance, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hd : q.slowest ≤ q.D j := Finset.inf'_le _ hj
  have hn : 0 ≤ q.slowest := Finset.le_inf' _ _ fun k _ => q.nonneg k
  have hi : 0 ≤ q.dirichlet j t := integral_nonneg fun _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hd hi,
    mul_le_mul_of_nonneg_left (p.poincare j t) hn]

/-- Variance decays at rate `2 * (l * q.slowest)`. `SpatialGap` assumes both the Poincaré
inequality and non-amplifying reaction work on fluctuations along the trajectory. -/
theorem fluctuation_decay (h : q.Regular) {l : ℝ} (p : q.SpatialGap l)
    {s t : ℝ} (hst : s ≤ t) :
    (∑ j, ∫ x, Flow.quadratic (q.c j t x - q.mass j t)) ≤
      (∑ j, ∫ x, Flow.quadratic (q.c j s x - q.mass j s)) *
        exp (-(2 * (l * q.slowest)) * (t - s)) := by
  rw [← q.variance_eq h, ← q.variance_eq h]
  exact exponential (q.variance_deriv h) (q.estimate p) hst

/-- A reaction gap on the uniform mode and a spatial gap control the full L² error.
The squared norm decays at twice the smaller gap.
`SpatialGap` combines the Poincaré inequality with non-amplifying reaction work on
fluctuations. The uniform-mode reaction gap along the trajectory is a separate hypothesis `hr`. -/
theorem global_decay (h : q.Regular) {l γ : ℝ} (p : q.SpatialGap l)
    (hd : 0 < l * q.slowest) (hg : 0 < γ) (a : S → ℝ)
    (hr : ∀ u, ∑ j, q.meanWork j a u ≤ -(2 * γ) * ∑ j, q.uniform j a u)
    {s t : ℝ} (hst : s ≤ t) :
    0 < min (l * q.slowest) γ ∧
    q.deviation a t ≤ q.deviation a s * exp (-(2 * min (l * q.slowest) γ) * (t - s)) := by
  refine ⟨lt_min hd hg, exponential (fun u => (q.variance_deriv h u).add
    (HasDerivAt.fun_sum fun j _ => q.uniform_deriv j h a u)) ?_ hst⟩
  intro u
  have hn : 0 ≤ ∑ j, q.uniform j a u :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) two_pos.le
  have e := mul_le_mul_of_nonneg_right (min_le_left (l * q.slowest) γ)
    (q.variance_nonneg h u)
  have f := mul_le_mul_of_nonneg_right (min_le_right (l * q.slowest) γ) hn
  simp only [Pi.add_apply]
  linarith [q.estimate p u, hr u]

/-- L² distance to the homogeneous state in the normalized spatial measure. -/
def distance (a : S → ℝ) (t : ℝ) : ℝ := √(2 * q.deviation a t)

/-- The norm decays at the smaller of the spatial and homogeneous rates.
`SpatialGap` combines the Poincaré inequality with non-amplifying reaction work on
fluctuations. The uniform-mode reaction gap along the trajectory is a separate hypothesis `hr`. -/
theorem convergence (h : q.Regular) {l γ : ℝ} (p : q.SpatialGap l)
    (hd : 0 < l * q.slowest) (hg : 0 < γ) (a : S → ℝ)
    (hr : ∀ u, ∑ j, q.meanWork j a u ≤ -(2 * γ) * ∑ j, q.uniform j a u)
    {s t : ℝ} (hst : s ≤ t) :
    q.distance a t ≤ q.distance a s * exp (-min (l * q.slowest) γ * (t - s)) := by
  have hn : 0 ≤ q.deviation a s := by
    rw [q.deviation_eq h]
    exact Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => div_nonneg (sq_nonneg _) two_pos.le
  unfold distance
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), sq (exp _),
    ← exp_add, show -min (l * q.slowest) γ * (t - s) + -min (l * q.slowest) γ * (t - s) =
      -(2 * min (l * q.slowest) γ) * (t - s) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.global_decay h p hd hg a hr hst).2 two_pos.le

end Normalized

end MultiFlow

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.DimensionalChemistry

/-- Dimension of a relaxation time. -/
@[chemlib_dim] def Time : Dimension := base .time

/-- Characteristic diffusion time over a length scale L for positive diffusivity. -/
def relaxationTime (L : Quantity Length) (D : Quantity Diffusivity) : Quantity Time :=
  Quantity.cast (by dim_eq) (L * L / D)

/-- A positive length and diffusivity give a positive relaxation time. -/
theorem relaxation_pos {L : Quantity Length} {D : Quantity Diffusivity}
    (hl : 0 < L.value) (hd : 0 < D.value) : 0 < (relaxationTime L D).value :=
  div_pos (mul_pos hl hl) hd

/-- The same relaxation law holds in every coherent unit system. -/
theorem relaxation_units (u : UnitScale) (L : Quantity Length) (D : Quantity Diffusivity) :
    toUnits u (relaxationTime L D) = toUnits u L ^ 2 / toUnits u D := by
  rw [relaxationTime, toUnits_cast, toUnits_div, toUnits_mul, sq]

end Chemlib.Dynamics.ReactionDiffusionPDE

noncomputable section

namespace Chemlib.Dynamics.ReactionDiffusionPDE

open Chemlib.Foundations MeasureTheory

/-- One diffusing species selected from a reaction-diffusion solution. -/
structure SpeciesChannel (Ω S : Type*) [MeasureSpace Ω] where
  /-- Spatial model. -/
  flow : MultiFlow Ω S
  /-- Species label. -/
  species : S

variable {Ω S : Type*} [MeasureSpace Ω]

/-- Flux in the direction of decreasing concentration. -/
instance fickResponse : LinearTransportLaw (SpeciesChannel Ω S) where
  L m := m.flow.D m.species
  J m g := m.flow.D m.species * g
  nonneg m := m.flow.nonneg _
  linear _ _ := rfl

/-- The integrand for species diffusion loss is nonnegative. -/
theorem diffusion_density_nonneg (m : SpeciesChannel Ω S) (t : ℝ) (x : Ω) :
    0 ≤ m.flow.D m.species * ‖m.flow.grad m.species t x‖ ^ 2 := by
  have h := m.flow.nonneg m.species
  chemlib_pos

/-- Reversing the signed gradient reverses the flux. -/
@[chemlib_simp] theorem reverse_gradient (m : SpeciesChannel Ω S) (g : ℝ) :
    LinearTransportLaw.J m (-g) = -(m.flow.D m.species * g) :=
  LinearTransportLaw.flux_neg m g

end Chemlib.Dynamics.ReactionDiffusionPDE

end

namespace Chemlib.Dynamics.ReactionDiffusionPDE

/-- Two species interconverting in each of two communicating cells. -/
def exchangeMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![-1, 0, 1, 0;
     1, 0, 0, -1;
     0, 1, -1, 0;
     0, -1, 0, 1]

/-- A strictly positive conserved weighting of the exchange coordinates. -/
theorem exchange_conserved_weights :
    ∃ w : Fin 4 → ℚ, (∀ i, 0 < w i) ∧ ∀ j : Fin 4,
      ∑ i, w i * exchangeMatrix i j = 0 := by
  chemlib_crn

/-- A steady flux that uses every exchange channel. -/
theorem exchange_steady_flux :
    ∃ v : Fin 4 → ℚ, (∀ j, 0 < v j) ∧ ∀ i : Fin 4,
      ∑ j, exchangeMatrix i j * v j = 0 := by
  chemlib_crn

end Chemlib.Dynamics.ReactionDiffusionPDE
