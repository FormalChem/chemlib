/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Dynamics.NeumannPoincareRD
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sharp Neumann gap on a rectangular box

Normalized product volume and arbitrary finite sets of multi-indices are used.
The partial derivatives are computed on the ambient space, including at the faces.
The first axial mode on a longest side attains equality with nonzero variance.

## Physical scope

The forward estimate assumes the Green rule and regularity of `ForwardMultiFlow`,
finite cosine profiles with their actual gradient norms, and nonpositive total
reaction work on the fluctuations. The spatial gap is proved from the profiles.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Dynamics.BoxNeumannPoincare

open MeasureTheory Real Finset NeumannPoincare

variable {d : ℕ} {L : Fin d → ℝ}

/-- Rectangular domain with reflecting faces. -/
abbrev Box (L : Fin d → ℝ) := (j : Fin d) → Segment (L j)

/-- Normalized product of the interval laws. -/
def boxLaw (L : Fin d → ℝ) : Measure (Box L) :=
  Measure.pi (fun j => law (L j))

/-- Coordinates in the ambient space. -/
def point (x : Box L) (j : Fin d) : ℝ := x j

/-- Normalization of the rectangular volume. -/
theorem probability (h : ∀ j, 0 < L j) : IsProbabilityMeasure (boxLaw L) := by
  have : ∀ j, IsProbabilityMeasure (law (L j)) := fun j => NeumannPoincare.probability (h j)
  unfold boxLaw
  infer_instance

/-- Nonnegative frequency indices, including the constant mode. -/
abbrev Mode (d : ℕ) := Fin d → ℕ

/-- Scalar factor of a basis function or its first derivative. -/
def factor (l : ℝ) (n : ℕ) (diff : Prop) [Decidable diff] (z : ℝ) : ℝ :=
  if diff then -((n : ℝ) * (π / l)) * S l n z else C l n z

/-- Tensor cosine for `none`, and its derivative in coordinate j for `some j`. -/
def basis (L : Fin d → ℝ) (p : Option (Fin d)) (n : Mode d) (z : Fin d → ℝ) : ℝ :=
  ∏ j, factor (L j) (n j) (p = some j) (z j)

/-- Squared norm of a tensor cosine. -/
def weight (n : Mode d) : ℝ := ∏ j, if n j = 0 then 1 else 1 / 2

/-- Squared frequency multiplier for a selected partial derivative. -/
def multiplier (L : Fin d → ℝ) (p : Option (Fin d)) (n : Mode d) : ℝ :=
  ∏ j, if p = some j then ((n j : ℝ) * (π / L j)) ^ 2 else 1

/-- No tensor cosine vanishes in L². -/
theorem weight_pos (n : Mode d) : 0 < weight n := by
  apply prod_pos
  intro j _
  split <;> norm_num

private theorem factor_pair {l : ℝ} (hl : 0 < l) (m n : ℕ) (b : Prop) [Decidable b] :
    (∫ x, factor l m b x * factor l n b x ∂law l) =
      if m = n then (if m = 0 then 1 else 1 / 2) *
        (if b then ((m : ℝ) * (π / l)) ^ 2 else 1) else 0 := by
  by_cases hb : b
  · simp only [factor, ite_eq_left hb, mul_mul_mul_comm (-((m : ℝ) * (π / l))) _
      (-((n : ℝ) * (π / l))), integral_const_mul, sin_orthogonal hl]
    by_cases he : m = n
    · subst n
      by_cases hm : m = 0 <;> simp [hm]
      ring
    · rw [ite_eq_right he, ite_eq_right (show m + n ≠ 0 by omega)]
      simp [he]
  · simp only [factor, ite_eq_right hb, cos_orthogonal hl, mul_one]
    by_cases he : m = n
    · subst n
      by_cases hm : m = 0 <;> norm_num [hm]
    · rw [ite_eq_right he, ite_eq_right (show m + n ≠ 0 by omega)]
      simp [he]

/-- Product orthogonality for both concentration and each gradient component. -/
theorem gram (h : ∀ j, 0 < L j) (p : Option (Fin d)) (m n : Mode d) :
    (∫ x, basis L p m (point x) * basis L p n (point x) ∂boxLaw L) =
      if m = n then weight m * multiplier L p m else 0 := by
  have : ∀ j, IsProbabilityMeasure (law (L j)) := fun j => NeumannPoincare.probability (h j)
  simp only [basis, point, ← prod_mul_distrib, boxLaw]
  rw [integral_fintype_prod_eq_prod (fun j (x : Segment (L j)) =>
    factor (L j) (m j) (p = some j) x * factor (L j) (n j) (p = some j) x)]
  by_cases he : m = n
  · subst n
    simp only [factor_pair (h _), ite_true, weight, multiplier, prod_mul_distrib]
  · rw [ite_eq_right he]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ j) (by rw [factor_pair (h j), ite_eq_right hj])

private theorem continuous_basis (p : Option (Fin d)) (n : Mode d) :
    Continuous (fun x : Box L => basis L p n (point x)) := by
  apply continuous_finsetProd
  intro j _
  unfold factor point
  split <;> first | (unfold S; fun_prop) | (unfold C; fun_prop)

/-- A finite sum of modes or differentiated modes. -/
def expansion (L : Fin d → ℝ) (p : Option (Fin d)) (s : Finset (Mode d))
    (a : Mode d → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ n ∈ s, a n * basis L p n z

/-- Exact energy of any finite sum, with or without one spatial derivative. -/
theorem parseval (h : ∀ j, 0 < L j) (p : Option (Fin d)) (s : Finset (Mode d))
    (a : Mode d → ℝ) :
    (∫ x, expansion L p s a (point x) ^ 2 ∂boxLaw L) =
      ∑ n ∈ s, a n ^ 2 * (weight n * multiplier L p n) := by
  have := probability h
  have hi (m n : Mode d) : Integrable (fun x : Box L =>
      a m * basis L p m (point x) * (a n * basis L p n (point x))) (boxLaw L) :=
    (((continuous_basis p m).const_mul (a m)).mul
      ((continuous_basis p n).const_mul (a n))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold expansion
  simp_rw [sq, sum_mul, mul_sum]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun n _ => hi m n)]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (fun n _ => hi m n), sum_eq_single_of_mem m hm]
  · simp_rw [mul_mul_mul_comm (a m) _ (a m), integral_const_mul, gram h, ite_true]
  · intro n _ hne
    simp_rw [mul_mul_mul_comm (a m) _ (a n), integral_const_mul, gram h, ite_eq_right hne.symm,
      mul_zero]

/-- Partial derivative of a basis mode along the ambient coordinate line. -/
theorem basis_deriv (L : Fin d → ℝ) (n : Mode d) (z : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun t => basis L none n (Function.update z j t))
      (basis L (some j) n z) (z j) := by
  let b := ∏ i ∈ univ.erase j, C (L i) (n i) (z i)
  have e (t : ℝ) : basis L none n (Function.update z j t) = b * C (L j) (n j) t := by
    rw [basis, ← prod_erase_mul _ _ (mem_univ j)]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      simp [factor, Function.update_of_ne (mem_erase.mp hi).1]
    · simp [factor]
  have e' : basis L (some j) n z =
      b * (-((n j : ℝ) * (π / L j)) * S (L j) (n j) (z j)) := by
    rw [basis, ← prod_erase_mul _ _ (mem_univ j)]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      simp [factor, (mem_erase.mp hi).1.symm]
    · simp [factor]
  simp_rw [e, e']
  convert (((hasDerivAt_id' (z j)).const_mul ((n j : ℝ) * (π / L j))).cos.const_mul b)
    using 1
  · simp [C]
  · simp [S, mul_comm, mul_assoc]

/-- Cosine polynomial with an explicit mean. Zero in the support is ignored. -/
def poly (L : Fin d → ℝ) (s : Finset (Mode d)) (a : Mode d → ℝ) (z : Fin d → ℝ) : ℝ :=
  a 0 + expansion L none (s.erase 0) a z

/-- Ambient partial derivative, restricted later to the closed box. -/
def partialAt (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (j : Fin d) : ℝ :=
  deriv (fun t => f (Function.update z j t)) (z j)

/-- Exact differentiated expansion. -/
theorem partial_poly (L : Fin d → ℝ) (s : Finset (Mode d)) (a : Mode d → ℝ)
    (z : Fin d → ℝ) (j : Fin d) :
    partialAt (poly L s a) z j = expansion L (some j) (s.erase 0) a z := by
  apply HasDerivAt.deriv
  apply HasDerivAt.const_add
  exact HasDerivAt.fun_sum fun n _ => (basis_deriv L n z j).const_mul (a n)

/-- Each cosine polynomial satisfies the Neumann condition on every face. -/
theorem neumann (h : ∀ j, 0 < L j) (s : Finset (Mode d)) (a : Mode d → ℝ)
    (z : Fin d → ℝ) (j : Fin d) (hz : z j = 0 ∨ z j = L j) :
    partialAt (poly L s a) z j = 0 := by
  rw [partial_poly]
  refine sum_eq_zero fun n _ => mul_eq_zero_of_right _ ?_
  apply prod_eq_zero (mem_univ j)
  have e : ((n j : ℤ) : ℝ) * (π / L j) * L j = ((n j : ℤ) : ℝ) * π := by
    rw [mul_assoc, div_mul_cancel₀ _ (h j).ne']
  rcases hz with hz | hz <;> simp only [factor, ite_true, S, hz, mul_zero, sin_zero, e,
    sin_int_mul_pi]

/-- All nonzero modes are centered. -/
theorem mean_poly (h : ∀ j, 0 < L j) (s : Finset (Mode d)) (a : Mode d → ℝ) :
    (∫ x, poly L s a (point x) ∂boxLaw L) = a 0 := by
  have := probability h
  have hi (n : Mode d) (_ : n ∈ s.erase 0) :
      Integrable (fun x => a n * basis L none n (point x)) (boxLaw L) :=
    ((continuous_basis none n).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold poly expansion
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_finsetSum _ hi,
    integral_const, probReal_univ, one_smul, add_eq_left]
  refine sum_eq_zero fun n hn => ?_
  have he := gram h none n 0
  rw [ite_eq_right (mem_erase.mp hn).1] at he
  have e (x : Box L) : basis L none 0 (point x) = 1 := by simp [basis, factor, C]
  simp only [e, mul_one] at he
  rw [integral_const_mul, he, mul_zero]

/-- Normalized mean-square fluctuation. -/
def variance (L : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, (f (point x) - ∫ y, f (point y) ∂boxLaw L) ^ 2 ∂boxLaw L

/-- Normalized squared gradient integral. -/
def dirichlet (L : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, ∑ j, partialAt f (point x) j ^ 2 ∂boxLaw L

/-- Neumann eigenvalue of the multi-index. -/
def eigenvalue (L : Fin d → ℝ) (n : Mode d) : ℝ :=
  ∑ j, ((n j : ℝ) * (π / L j)) ^ 2

/-- Mean-square fluctuation in spectral coordinates. -/
theorem variance_eq (h : ∀ j, 0 < L j) (s : Finset (Mode d)) (a : Mode d → ℝ) :
    variance L (poly L s a) = ∑ n ∈ s.erase 0, a n ^ 2 * weight n := by
  unfold variance
  rw [mean_poly h]
  simp only [poly, add_sub_cancel_left, parseval h]
  simp [multiplier]

/-- Dirichlet energy in spectral coordinates. -/
theorem dirichlet_eq (h : ∀ j, 0 < L j) (s : Finset (Mode d)) (a : Mode d → ℝ) :
    dirichlet L (poly L s a) = ∑ n ∈ s.erase 0, a n ^ 2 * weight n * eigenvalue L n := by
  have := probability h
  have hi (j : Fin d) (_ : j ∈ univ) :
      Integrable (fun x => expansion L (some j) (s.erase 0) a (point x) ^ 2) (boxLaw L) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (continuous_finsetSum _ fun n _ => (continuous_basis _ n).const_mul _).pow 2
  simp only [dirichlet, partial_poly]
  rw [integral_finsetSum _ hi]
  simp_rw [parseval h]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [eigenvalue, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [multiplier, prod_ite_eq, mul_assoc]

variable [NeZero d]

/-- Least first axial eigenvalue in a nonempty set of directions. -/
def gap (L : Fin d → ℝ) : ℝ := univ.inf' univ_nonempty fun j => (π / L j) ^ 2

/-- Positive lengths give a strictly positive gap. -/
theorem gap_pos (h : ∀ j, 0 < L j) : 0 < gap L := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => (π / L j) ^ 2)
  rw [gap, hj]
  exact pow_pos (div_pos pi_pos (h j)) _

/-- A nonconstant tensor carries at least the first axial frequency. -/
theorem gap_le_eigenvalue (L : Fin d → ℝ) {n : Mode d} (hn : n ≠ 0) :
    gap L ≤ eigenvalue L n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have hj' : (1 : ℝ) ≤ n j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  calc
    gap L ≤ (π / L j) ^ 2 := inf'_le _ (mem_univ j)
    _ ≤ ((n j : ℝ) * (π / L j)) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hj')
    _ ≤ eigenvalue L n := single_le_sum (f := fun i => ((n i : ℝ) * (π / L i)) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)

/-- Sharp Neumann Poincaré inequality for finite tensor-product cosine expansions. -/
theorem wirtinger (h : ∀ j, 0 < L j) (s : Finset (Mode d)) (a : Mode d → ℝ) :
    gap L * variance L (poly L s a) ≤ dirichlet L (poly L s a) := by
  rw [variance_eq h, dirichlet_eq h, mul_comm, sum_mul]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (gap_le_eigenvalue L (mem_erase.mp hn).1) (mul_nonneg (sq_nonneg _) (weight_pos n).le)

/-- An axial cosine realizes equality with strictly positive variance. -/
theorem sharp (h : ∀ j, 0 < L j) :
    ∃ n : Mode d, n ≠ 0 ∧ 0 < variance L (poly L {n} (fun _ => 1)) ∧
      gap L * variance L (poly L {n} (fun _ => 1)) =
        dirichlet L (poly L {n} (fun _ => 1)) := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => (π / L j) ^ 2)
  let n : Mode d := Pi.single j 1
  have hn : n ≠ 0 := fun e => by simpa [n] using congrFun e j
  have he : eigenvalue L n = gap L := by
    rw [eigenvalue, sum_eq_single j, gap, hj]
    · simp [n]
    · intro i _ hi
      simp [n, Pi.single_eq_of_ne hi]
    · simp
  refine ⟨n, hn, ?_⟩
  have hz : (0 : Mode d) ∉ ({n} : Finset _) := by simpa using hn.symm
  simp only [variance_eq h, dirichlet_eq h, erase_eq_of_notMem hz, sum_singleton,
    one_pow, one_mul, he]
  exact ⟨weight_pos n, mul_comm _ _⟩

section ReactionDiffusion

open NeumannPoincareRD Chemlib.Kinetics.ReactionDiffusionMeasure

/-- Normalized volume for the forward reaction–diffusion model. -/
@[instance_reducible] def boxSpace (L : Fin d → ℝ) : MeasureSpace (Box L) where
  volume := boxLaw L

attribute [local instance] boxSpace

variable {S : Type*} (q : ForwardMultiFlow (Box L) S)

/-- Species profiles have finite cosine expansions with matching squared gradient norm.
The support and coefficients may depend on both the species and time. -/
def CosineProfiles : Prop :=
  ∀ i t, 0 ≤ t → ∃ (s : Finset (Mode d)) (a : Mode d → ℝ),
    (∀ x, q.c i t x = poly L s a (point x)) ∧
    ∀ x, ‖q.grad i t x‖ ^ 2 = ∑ j, partialAt (poly L s a) (point x) j ^ 2

variable [Fintype S]

/-- The sharp box inequality supplies the spatial hypothesis for the forward model. -/
theorem spatialGap (h : ∀ j, 0 < L j) (hr : q.ForwardRegular) (hp : CosineProfiles q)
    (hw : ∀ t ≥ 0, ∑ i, q.work i t ≤ 0) : q.ForwardSpatialGap (gap L) := by
  have : IsProbabilityMeasure (volume : Measure (Box L)) := probability h
  refine ⟨gap_pos h, ?_, hw⟩
  intro i t ht
  obtain ⟨s, a, hc, hg⟩ := hp i t ht
  have he := q.split i hr (q.mass i t) t ht
  rw [sub_self, show Flow.quadratic 0 = 0 by simp [Flow.quadratic], add_zero] at he
  rw [← he, ForwardMultiFlow.dirichlet, ForwardMultiFlow.mass]
  simp only [Flow.quadratic, hc, hg, integral_div]
  rw [show ∀ l v : ℝ, 2 * l * (v / 2) = l * v by intros; ring]
  exact wirtinger h s a

/-- Decay of total spatial half-variance at twice the slowest diffusive rate. -/
theorem fluctuation_decay [Nonempty S] (h : ∀ j, 0 < L j) (hr : q.ForwardRegular)
    (hp : CosineProfiles q) (hw : ∀ u ≥ 0, ∑ i, q.work i u ≤ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    q.variance t ≤ q.variance s * exp (-(2 * (gap L * q.slowest)) * (t - s)) := by
  have : IsProbabilityMeasure (volume : Measure (Box L)) := probability h
  rw [q.variance_eq hr t (hs.trans hst), q.variance_eq hr s hs]
  exact q.fluctuation_decay hr (spatialGap q h hr hp hw) hs hst

/-- Positive diffusion in all species forces asymptotic spatial homogenization. -/
theorem tendsto_variance [Nonempty S] (h : ∀ j, 0 < L j) (hr : q.ForwardRegular)
    (hp : CosineProfiles q) (hw : ∀ u ≥ 0, ∑ i, q.work i u ≤ 0) (hd : 0 < q.slowest) :
    Filter.Tendsto q.variance Filter.atTop (nhds 0) := by
  have : IsProbabilityMeasure (volume : Measure (Box L)) := probability h
  have hrate := mul_pos two_pos (mul_pos (gap_pos h) hd)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.tendsto_id.const_mul_atTop hrate)).const_mul (q.variance 0)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [q.variance_eq hr t ht]
    exact sum_nonneg fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _) two_pos.le
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Function.comp_apply, id_eq, neg_mul, sub_zero] using
      fluctuation_decay q h hr hp hw le_rfl ht

end ReactionDiffusion

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.DimensionalChemistry

/-- A mean square displacement divided by time has diffusivity units. -/
def diffusivity (l : Quantity Length) (t : Quantity (base .time)) : Quantity Diffusivity :=
  Quantity.cast (by dim_eq) ((l * l) / t)

/-- The diffusivity computed from a diffusion length and time transforms coherently. -/
theorem toUnits_diffusivity (u : UnitScale) (l : Quantity Length) (t : Quantity (base .time)) :
    toUnits u (diffusivity l t) = (toUnits u l) ^ 2 / toUnits u t := by
  rw [diffusivity, toUnits_cast, toUnits_div, toUnits_mul, sq]

/-- The slowest axial relaxation frequency for a common diffusivity. -/
def decayRate (lengths : Fin d → Quantity Length) (D : Quantity Diffusivity) :
    Quantity Frequency :=
  ⟨univ.inf' univ_nonempty fun j => (NeumannPoincareRD.relaxationRate (lengths j) D).value⟩

private theorem commute_min (f : ℝ → ℝ) (hf : Monotone f) (g : Fin d → ℝ) :
    f (univ.inf' univ_nonempty g) = univ.inf' univ_nonempty (fun j => f (g j)) :=
  map_finset_inf' (OrderHom.mk f hf) univ_nonempty g

/-- The rate in coherent SI units is diffusivity times the sharp spectral gap. -/
theorem decayRate_value (lengths : Fin d → Quantity Length) {D : Quantity Diffusivity}
    (hd : 0 ≤ D.value) :
    (decayRate lengths D).value = D.value * gap (fun j => (lengths j).value) := by
  have hm : Monotone (fun z : ℝ => D.value * z) := fun _ _ h => mul_le_mul_of_nonneg_left h hd
  rw [gap, commute_min _ hm]
  simp only [decayRate, NeumannPoincareRD.relaxationRate_value]

/-- The same box formula holds in every coherent length and time system. -/
theorem toUnits_decayRate (u : UnitScale) (lengths : Fin d → Quantity Length)
    {D : Quantity Diffusivity} (hd : 0 ≤ D.value) :
    toUnits u (decayRate lengths D) = toUnits u D * gap (fun j => toUnits u (lengths j)) := by
  have hm : Monotone (fun z : ℝ => z / dimScale u Frequency) :=
    fun _ _ h => div_le_div_of_nonneg_right h (dimScale_pos u _).le
  have hd' : 0 ≤ toUnits u D := div_nonneg hd (dimScale_pos u _).le
  have hn : Monotone (fun z : ℝ => toUnits u D * z) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h hd'
  rw [gap, commute_min _ hn, Chemlib.Foundations.UnitSystems.toUnits, decayRate,
    commute_min _ hm]
  congr 1
  funext j
  change toUnits u (NeumannPoincareRD.relaxationRate (lengths j) D) = _
  simp only [NeumannPoincareRD.relaxationRate, toUnits_cast, toUnits_mul, toUnits_div, sq]
  unfold Chemlib.Foundations.UnitSystems.toUnits
  simp [Dimensionless]

end Chemlib.Dynamics.BoxNeumannPoincare

noncomputable section

namespace Chemlib.Dynamics.BoxNeumannPoincare

open Chemlib.Foundations

/-- A homogeneous diffusing species on a rectangular box. -/
structure BoxDiffusion (d : ℕ) where
  /-- Edge lengths. -/
  lengths : Fin d → ℝ
  /-- Common diffusivity along all axes. -/
  D : ℝ
  positive : ∀ j, 0 < lengths j
  nonneg : 0 ≤ D

variable {d : ℕ} [NeZero d]

/-- Loss of amplitude in the slowest nonconstant mode. -/
instance slowMode : LinearTransportLaw (BoxDiffusion d) where
  L m := m.D * gap m.lengths
  J m x := m.D * (gap m.lengths * x)
  nonneg m := mul_nonneg m.nonneg (gap_pos m.positive).le
  linear _ _ := (mul_assoc _ _ _).symm

/-- The slow mode gives a lower bound on damping of each nonconstant mode. -/
theorem slowMode_le (m : BoxDiffusion d) {n : Mode d} (hn : n ≠ 0) :
    LinearTransportLaw.L m ≤ m.D * eigenvalue m.lengths n :=
  mul_le_mul_of_nonneg_left (gap_le_eigenvalue _ hn) m.nonneg

/-- Strict decay for positive diffusivity. -/
theorem slowMode_pos (m : BoxDiffusion d) (h : 0 < m.D) :
    0 < LinearTransportLaw.L m := by
  change 0 < m.D * gap m.lengths
  have hg := gap_pos m.positive
  chemlib_pos

end Chemlib.Dynamics.BoxNeumannPoincare

end
