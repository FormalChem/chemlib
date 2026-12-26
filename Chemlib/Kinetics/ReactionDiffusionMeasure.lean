/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.CRNTactics

public import Chemlib.Meta.ChemTacticsCore

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reaction–diffusion balances on a measure space

## Physical scope

The spatial input is a weak no-flux Green identity for the supplied Laplacian and
gradient magnitude. The evolution equation holds pointwise in time almost everywhere
in space. Local domination justifies differentiation of each tested integral. No
existence or spatial regularity theorem is assumed for a specific geometry.
The relative entropy uses unit reference concentration and strictly positive solutions.
-/

@[expose] public section

noncomputable section

namespace Chemlib.Kinetics.ReactionDiffusionMeasure

open MeasureTheory Filter Real
open scoped Topology

/-- Positive reaction–diffusion trajectory with a weak spatial integration rule. -/
structure Flow (Ω : Type*) [MeasureSpace Ω] where
  /-- Concentration at time and position. -/
  c : ℝ → Ω → ℝ
  /-- Reaction evaluated at the local concentration. -/
  R : ℝ → ℝ
  /-- Diffusivity. -/
  D : ℝ
  /-- Diffusion has the dissipative sign. -/
  nonneg : 0 ≤ D
  /-- Spatial Laplacian along the trajectory. -/
  lap : ℝ → Ω → ℝ
  /-- Magnitude of the spatial gradient. -/
  grad : ℝ → Ω → ℝ
  /-- Positivity on the common set of full measure. -/
  positive : ∀ᵐ x, ∀ t, 0 < c t x
  /-- Local time evolution. -/
  equation : ∀ᵐ x, ∀ t, HasDerivAt (fun s => c s x) (D * lap t x + R (c t x)) t
  /-- No-flux integration by parts for admissible scalar tests. -/
  green : ∀ (t : ℝ) (g dg : ℝ → ℝ), (∀ u, 0 < u → HasDerivAt g (dg u) u) →
    Integrable (fun x => g (c t x) * lap t x) →
    Integrable (fun x => dg (c t x) * ‖grad t x‖ ^ 2) →
    (∫ x, g (c t x) * lap t x) = -(∫ x, dg (c t x) * ‖grad t x‖ ^ 2)

namespace Flow

variable {Ω : Type*} [MeasureSpace Ω] (q : Flow Ω)

/-- Integrability and local domination for a density, its slope and its curvature. -/
def Admissible (f g dg : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun x => f (q.c t x)) ∧
    Integrable (fun x => g (q.c t x) * q.lap t x) ∧
    Integrable (fun x => g (q.c t x) * q.R (q.c t x)) ∧
    Integrable (fun x => dg (q.c t x) * ‖q.grad t x‖ ^ 2) ∧
    ∃ s ∈ 𝓝 t, ∃ b : Ω → ℝ, Integrable b ∧ ∀ᵐ x, ∀ r ∈ s,
      ‖g (q.c r x) * (q.D * q.lap r x + q.R (q.c r x))‖ ≤ b x

/-- Differentiate a tested Bochner integral, then integrate its diffusion term by parts. -/
theorem balance {f g dg : ℝ → ℝ} (h : q.Admissible f g dg)
    (hf : ∀ u, 0 < u → HasDerivAt f (g u) u) (hg : ∀ u, 0 < u → HasDerivAt g (dg u) u)
    (t : ℝ) :
    HasDerivAt (fun r => ∫ x, f (q.c r x))
      (-q.D * (∫ x, dg (q.c t x) * ‖q.grad t x‖ ^ 2) +
        ∫ x, g (q.c t x) * q.R (q.c t x)) t := by
  obtain ⟨hi, hl, hr, hd, s, hs, b, hb, hbound⟩ := h t
  let v (r : ℝ) (x : Ω) := g (q.c r x) * (q.D * q.lap r x + q.R (q.c r x))
  have hv : v t = fun x => q.D * (g (q.c t x) * q.lap t x) +
      g (q.c t x) * q.R (q.c t x) := by
    funext x
    unfold v
    ring
  have hm : Integrable (v t) := by
    rw [hv]
    exact (hl.const_mul _).add hr
  have hder : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u => f (q.c u x)) (v r x) r := by
    filter_upwards [q.equation, q.positive] with x hx hp r _
    exact (hf _ (hp r)).comp r (hx r)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => f (q.c r x)) (F' := v) hs
    (Eventually.of_forall fun r => (h r).1.aestronglyMeasurable) hi
    hm.aestronglyMeasurable hbound hb hder).2
  rw [hv, integral_add (hl.const_mul _) hr, integral_const_mul, q.green t g dg hg hl hd,
    mul_neg, ← neg_mul] at key
  exact key

/-- Total mass. -/
def mass (t : ℝ) : ℝ := ∫ x, q.c t x

/-- Diffusion contributes no net mass. -/
theorem mass_balance (h : q.Admissible id (fun _ => 1) (fun _ => 0)) (t : ℝ) :
    HasDerivAt q.mass (∫ x, q.R (q.c t x)) t := by
  unfold mass
  simpa using q.balance h (fun u _ => hasDerivAt_id u)
    (fun u _ => hasDerivAt_const u 1) t

/-- Vanishing integrated reaction conserves the total mass at all times. -/
theorem mass_conserved (h : q.Admissible id (fun _ => 1) (fun _ => 0))
    (hr : ∀ t, (∫ x, q.R (q.c t x)) = 0) (s t : ℝ) : q.mass s = q.mass t :=
  is_const_of_deriv_eq_zero (fun u => (q.mass_balance h u).differentiableAt)
    (fun u => (q.mass_balance h u).deriv.trans (hr u)) s t

/-- Quadratic density for the squared L² norm divided by two. -/
def quadratic (u : ℝ) : ℝ := u ^ 2 / 2

/-- Half the squared L² norm. -/
def energy (t : ℝ) : ℝ := (∫ x, q.c t x ^ 2) / 2

/-- Exact L² balance, including the Dirichlet integral. -/
theorem energy_balance (h : q.Admissible quadratic id (fun _ => 1)) (t : ℝ) :
    HasDerivAt q.energy (-q.D * (∫ x, ‖q.grad t x‖ ^ 2) +
      ∫ x, q.c t x * q.R (q.c t x)) t := by
  have hf (u : ℝ) (_ : 0 < u) : HasDerivAt quadratic (id u) u := by
    unfold quadratic
    convert ((hasDerivAt_id' u).pow 2).div_const 2 using 1
    norm_num
  unfold energy
  simpa [quadratic, integral_div] using q.balance h hf (fun u _ => hasDerivAt_id u) t

/-- Dissipative kinetics and nonnegative diffusivity force the energy derivative down. -/
theorem energy_dissipation (h : q.Admissible quadratic id (fun _ => 1))
    (hr : ∀ t, ∀ᵐ x, q.c t x * q.R (q.c t x) ≤ 0) (t : ℝ) :
    deriv q.energy t ≤ 0 := by
  rw [(q.energy_balance h t).deriv]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.nonneg)
    (integral_nonneg fun x => sq_nonneg _)) (integral_nonpos_of_ae (hr t))

/-- The L² energy is nonincreasing along dissipative trajectories. -/
theorem energy_antitone (h : q.Admissible quadratic id (fun _ => 1))
    (hr : ∀ t, ∀ᵐ x, q.c t x * q.R (q.c t x) ≤ 0) : Antitone q.energy :=
  antitone_of_deriv_nonpos (fun t => (q.energy_balance h t).differentiableAt)
    (q.energy_dissipation h hr)

/-- Relative Boltzmann density at unit reference concentration. -/
def boltzmann (u : ℝ) : ℝ := u * log u - u + 1

/-- Relative entropy integrated over the spatial measure. -/
def entropy (t : ℝ) : ℝ := ∫ x, boltzmann (q.c t x)

/-- The unit reference concentration minimizes the relative entropy density. -/
theorem entropy_nonneg (t : ℝ) : 0 ≤ q.entropy t := by
  apply integral_nonneg_of_ae
  filter_upwards [q.positive] with x hx
  have hp := hx t
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hp.ne'] at h
  change 0 ≤ boltzmann (q.c t x)
  unfold boltzmann
  linarith

/-- The entropy production separates into Fisher information and chemical production. -/
theorem entropy_balance (h : q.Admissible boltzmann log (fun u => u⁻¹)) (t : ℝ) :
    HasDerivAt q.entropy (-q.D * (∫ x, (q.c t x)⁻¹ * ‖q.grad t x‖ ^ 2) +
      ∫ x, log (q.c t x) * q.R (q.c t x)) t := by
  apply q.balance h _ (fun _ hu => Real.hasDerivAt_log hu.ne') t
  intro u hu
  have hd := (((hasDerivAt_id' u).mul (Real.hasDerivAt_log hu.ne')).sub
    (hasDerivAt_id' u)).add_const 1
  unfold boltzmann
  simpa [mul_inv_cancel₀ hu.ne'] using hd

/-- Under the entropy sign condition the relative entropy is a Lyapunov function. -/
theorem entropy_antitone (h : q.Admissible boltzmann log (fun u => u⁻¹))
    (hr : ∀ t, ∀ᵐ x, log (q.c t x) * q.R (q.c t x) ≤ 0) : Antitone q.entropy := by
  apply antitone_of_hasDerivAt_nonpos (q.entropy_balance h)
  intro t
  apply add_nonpos _ (integral_nonpos_of_ae (hr t))
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.nonneg)
  apply integral_nonneg_of_ae
  filter_upwards [q.positive] with x hx
  exact mul_nonneg (inv_nonneg.mpr (hx t).le) (sq_nonneg _)

/-- A well-mixed solution relaxing to unit concentration by first-order kinetics. -/
def relaxation (Ω : Type*) [MeasureSpace Ω] : Flow Ω where
  c t _ := 1 + exp (-t)
  R u := 1 - u
  D := 1
  nonneg := zero_le_one
  lap _ _ := 0
  grad _ _ := 0
  positive := Eventually.of_forall fun _ _ => by positivity
  equation := by
    filter_upwards with _ t
    simpa using ((hasDerivAt_id' t).neg.exp.const_add 1)
  green := by
    intro t g dg _ _ _
    simp

variable [IsFiniteMeasure (volume : Measure Ω)]

/-- On a finite measure space the homogeneous trajectory admits every test whose
slope is continuous on positive concentrations. -/
theorem relaxation_admissible (f g dg : ℝ → ℝ) (hg : ∀ u, 0 < u → ContinuousAt g u) :
    (relaxation Ω).Admissible f g dg := by
  intro t
  simp only [relaxation]
  refine ⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _, ?_⟩
  let a (r : ℝ) := 1 + exp (-r)
  let w (r : ℝ) := ‖g (a r) * (1 * 0 + (1 - a r))‖
  have ha : ContinuousAt a t := by unfold a; fun_prop
  have hw : ContinuousAt w t := by
    have hc := (hg (a t) (by unfold a; positivity)).comp ha
    exact (hc.mul (continuousAt_const.add (continuousAt_const.sub ha))).norm
  refine ⟨{r | w r < w t + 1}, hw (gt_mem_nhds (by linarith : w t < w t + 1)),
    fun _ => w t + 1, integrable_const _, ?_⟩
  filter_upwards with _ r hr
  exact le_of_lt hr

/-- A nonstationary solution dissipates both functionals, with strict energy loss
on any probability space. -/
theorem relaxation_witness [IsProbabilityMeasure (volume : Measure Ω)] :
    Antitone (relaxation Ω).entropy ∧ ∀ t, deriv (relaxation Ω).energy t < 0 := by
  constructor
  · apply entropy_antitone _ (relaxation_admissible _ _ _ fun _ hu =>
      Real.continuousAt_log hu.ne')
    intro t
    filter_upwards with _
    change log (1 + exp (-t)) * (1 - (1 + exp (-t))) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (log_nonneg (by linarith [exp_pos (-t)]))
      (by linarith [exp_pos (-t)])
  · intro t
    rw [((relaxation Ω).energy_balance
      (relaxation_admissible _ _ _ fun _ _ => continuousAt_id) t).deriv]
    simp [relaxation]
    nlinarith [exp_pos (-t)]

section SingleCell

/-- Unit mass at the active site. -/
local instance cellMeasure : MeasureSpace Bool where
  volume := Measure.dirac true

/-- The active site carries the entire probability. -/
local instance cellProbability : IsProbabilityMeasure (volume : Measure Bool) := by
  change IsProbabilityMeasure (Measure.dirac true)
  infer_instance

/-- With unit mass concentrated in one cell, the initial concentration is two and
the initial rate of change of the quadratic energy is minus two. -/
theorem single_cell :
    (relaxation Bool).mass 0 = 2 ∧ deriv (relaxation Bool).energy 0 = -2 ∧
      Antitone (relaxation Bool).entropy := by
  refine ⟨?_, ?_, (relaxation_witness (Ω := Bool)).1⟩
  · simp only [mass, relaxation, integral_const, probReal_univ, one_smul]
    norm_num
  · rw [((relaxation Bool).energy_balance
      (relaxation_admissible _ _ _ fun _ _ => continuousAt_id) 0).deriv]
    simp only [relaxation, integral_const, probReal_univ, one_smul]
    norm_num

end SingleCell

end Flow

end Chemlib.Kinetics.ReactionDiffusionMeasure

namespace Chemlib.Kinetics.ReactionDiffusionMeasure

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Amount in a cell at its local uniform density. -/
noncomputable def localAmount {X : Type*} [MeasureTheory.MeasureSpace X] (q : Flow X)
    (t : ℝ) (x : X)
    (v : Quantity Volume) :
    Quantity (base .amount) :=
  Quantity.cast (by dim_eq) ((⟨q.c t x⟩ : Quantity Concentration) * v)

/-- Scalar formula in coherent SI units. -/
@[chemlib_simp] theorem localAmount_value {X : Type*} [MeasureTheory.MeasureSpace X] (q : Flow X)
    (t : ℝ) (x : X)
    (v : Quantity Volume) :
    (localAmount q t x v).value =
      q.c t x * v.value := by
  rfl

/-- The same law holds for readings in any coherent unit system. -/
@[chemlib_simp] theorem toUnits_localAmount (u : UnitScale)
    {X : Type*} [MeasureTheory.MeasureSpace X] (q : Flow X)
    (t : ℝ) (x : X)
    (v : Quantity Volume) :
    toUnits u (localAmount q t x v) =
      toUnits u (⟨q.c t x⟩ : Quantity Concentration) * toUnits u v := by
  unfold localAmount
  chemlib_units

end Chemlib.Kinetics.ReactionDiffusionMeasure

namespace Chemlib.Kinetics.ReactionDiffusionMeasure

/-- A directed exchange cycle through three compartments. -/
def compartmentMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, 0, 1;
     1, -1, 0;
     0, 1, -1]

/-- A strictly positive conserved weighting of the compartment coordinates. -/
theorem compartment_conserved_weights :
    ∃ w : Fin 3 → ℚ, (∀ i, 0 < w i) ∧ ∀ j : Fin 3,
      ∑ i, w i * compartmentMatrix i j = 0 := by
  chemlib_crn

/-- A steady flux that uses every compartment channel. -/
theorem compartment_steady_flux :
    ∃ v : Fin 3 → ℚ, (∀ j, 0 < v j) ∧ ∀ i : Fin 3,
      ∑ j, compartmentMatrix i j * v j = 0 := by
  chemlib_crn

end Chemlib.Kinetics.ReactionDiffusionMeasure

namespace Chemlib.Kinetics.ReactionDiffusionMeasure

open Chemlib.Foundations MeasureTheory

/-- The scalar spatial transport channel of a measured flow. -/
noncomputable instance diffusionLaw {Ω : Type*} [MeasureSpace Ω] :
    LinearTransportLaw (Flow Ω) where
  L q := q.D
  J q x := q.D * x
  nonneg q := q.nonneg
  linear _ _ := rfl

/-- The diffusion term in the energy balance has dissipative sign. -/
theorem gradient_power {Ω : Type*} [MeasureSpace Ω] (q : Flow Ω) (t : ℝ) (x : Ω) :
    0 ≤ q.grad t x * (q.D * q.grad t x) :=
  LinearTransportLaw.dissipation_nonneg q _

end Chemlib.Kinetics.ReactionDiffusionMeasure
