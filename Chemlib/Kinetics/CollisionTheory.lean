/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Kinetics.ArrheniusLaw
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.NormNum.RealSqrt
public import Chemlib.Foundations.Units

/-!
# Hard-sphere collision theory and the steric factor

For two distinct species in a dilute gas, the collision frequency per unit volume is the integral
of the velocity-resolved collision flux divided by the zeroth moment of the Maxwell–Boltzmann
speed weight. Its first and zeroth moments give the mean relative speed. With a fixed hard-sphere
cross section, the resulting bimolecular rate coefficient scales with the square root of
temperature.

An independent exponential energy distribution along the reaction coordinate gives the Boltzmann
tail above a nonnegative threshold. The steric factor compares observed and collision-theory
prefactors. It is at most one when the reactive cross section is bounded by the geometric cross
section. The model excludes explicit orientational dynamics, long-range forces and resonances.

## Physical scope

- **Physical idealizations**: Two distinct hard-sphere species in a dilute classical gas
  with a Maxwell–Boltzmann relative-speed distribution, a speed-independent cross section,
  and an independent exponential energy distribution along the reaction coordinate.
- **Validity regime**: Positive temperature `T`, Boltzmann constant `k`, reduced mass `mu`,
  cross section `sigma` and number densities; nonnegative threshold `Ea` for the exceedance
  probability; steric factor at most one when the reactive cross section is bounded by the
  geometric cross section.
- **Failure modes**: Explicit orientational dynamics, long-range forces, resonances,
  non-Maxwellian distributions and negative thresholds lie outside the model;
  `stericFactor_of_arrhenius` requires a nonzero reference prefactor.
- **Regime-independent results**: `meanRelativeSpeed_eq_closedForm`,
  `meanRelativeSpeed_scaling`, `collisionFrequency_eq_density_mul_flux`,
  `collisionFrequency_linear_in_density`, `rateCoefficient_strictMono_temperature`,
  `reactionProbability_eq`, `thresholdRateCoefficient_eq`,
  `stericFactor_le_one_of_crossSection_le` and `stericFactor_of_arrhenius`.
-/

@[expose] public section

namespace Chemlib.Kinetics.CollisionTheory

noncomputable section
open MeasureTheory

/-- Reduced mass of two structureless species. -/
def reducedMass (m1 m2 : ℝ) : ℝ := m1 * m2 / (m1 + m2)

/-- Unnormalised Maxwell-Boltzmann weight of the relative speed `v`, namely the three-dimensional
speed density with the normalisation dropped. -/
noncomputable def relativeSpeedWeight (k T mu v : ℝ) : ℝ :=
  v ^ 2 * Real.exp (-(mu * v ^ 2) / (2 * k * T))

/-- Zeroth moment of the relative-speed weight. -/
noncomputable def speedMoment0 (k T mu : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), relativeSpeedWeight k T mu v

/-- First moment of the relative-speed weight. -/
noncomputable def speedMoment1 (k T mu : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), v * relativeSpeedWeight k T mu v

/-- Mean relative speed of the Maxwell-Boltzmann distribution, the ratio of the first and zeroth
speed moments. -/
noncomputable def meanRelativeSpeed (k T mu : ℝ) : ℝ :=
  speedMoment1 k T mu / speedMoment0 k T mu

/-- Hard-sphere collision cross section of diameter `d`. -/
noncomputable def hardSphereCrossSection (d : ℝ) : ℝ := Real.pi * d ^ 2

/-- Flux of particles of density `n` through a cross section `sigma` at speed `v`. -/
def collisionFlux (n sigma v : ℝ) : ℝ := n * sigma * v

/-- Velocity-resolved microscopic collision flux: encounters per unit volume and time of two
species at relative speed `v`, weighted by the relative-speed distribution. -/
noncomputable def velocityResolvedCollisionFlux (k T mu sigma nA nB : ℝ) (v : ℝ) : ℝ :=
  nA * nB * (sigma * v) * relativeSpeedWeight k T mu v

/-- Hard-sphere encounters per unit volume and time: the velocity-resolved microscopic collision
flux integrated over the relative-speed distribution and normalised by its zeroth moment. -/
noncomputable def collisionFrequency (k T mu sigma nA nB : ℝ) : ℝ :=
  (∫ v in Set.Ioi (0 : ℝ), velocityResolvedCollisionFlux k T mu sigma nA nB v) /
    speedMoment0 k T mu

/-- Bimolecular rate coefficient predicted by hard-sphere collision theory. -/
noncomputable def rateCoefficient (k T mu sigma : ℝ) : ℝ :=
  sigma * meanRelativeSpeed k T mu

/-- Boltzmann probability that the energy available along the reactive coordinate exceeds the
threshold `Ea`. -/
noncomputable def reactionProbability (k T Ea : ℝ) : ℝ :=
  ∫ E in Set.Ioi Ea, (1 / (k * T)) * Real.exp (-(E / (k * T)))

/-- Rate coefficient of a reaction with threshold energy `Ea`, the collision rate weighted by the
Boltzmann tail above threshold. -/
noncomputable def thresholdRateCoefficient (k T mu sigma Ea : ℝ) : ℝ :=
  rateCoefficient k T mu sigma * reactionProbability k T Ea

/-- Ratio of the observed pre-exponential factor to the collision-theory prediction. -/
def stericFactor (kObs kColl : ℝ) : ℝ := kObs / kColl

theorem reducedMass_pos {m1 m2 : ℝ} (h1 : 0 < m1) (h2 : 0 < m2) :
    0 < reducedMass m1 m2 := by
  exact div_pos (mul_pos h1 h2) (add_pos h1 h2)

theorem reducedMass_symm (m1 m2 : ℝ) : reducedMass m1 m2 = reducedMass m2 m1 := by
  simp only [reducedMass, mul_comm m1 m2, add_comm m1 m2]

theorem reducedMass_lt_left {m1 m2 : ℝ} (h1 : 0 < m1) (h2 : 0 < m2) :
    reducedMass m1 m2 < m1 := by
  apply (div_lt_iff₀ (add_pos h1 h2)).2
  rw [mul_add]
  exact lt_add_of_pos_left _ (mul_pos h1 h1)

private theorem gaussianSpeedMoment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ n * Real.exp (-b * v ^ 2)) =
      b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) two_pos ((by norm_num :
        (-1 : ℝ) < 0).trans_le n.cast_nonneg) hb

theorem meanRelativeSpeed_eq_closedForm {k T mu : ℝ} (hk : 0 < k) (hT : 0 < T) (hmu : 0 < mu) :
    meanRelativeSpeed k T mu = Real.sqrt (8 * k * T / (Real.pi * mu)) := by
  let b := mu / (2 * k * T)
  have hb : 0 < b := div_pos hmu (by positivity)
  have hw (v : ℝ) : relativeSpeedWeight k T mu v = v ^ 2 * Real.exp (-b * v ^ 2) := by
    unfold relativeSpeedWeight b
    ring_nf
  -- The weight already contains a factor of v², so its two moments use powers 2 and 3.
  have h0 := gaussianSpeedMoment 2 hb
  have h1 := gaussianSpeedMoment 3 hb
  have harg : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have hexp : (-((2 : ℝ) + 1)) / 2 = -(1 / 2 + 1) := by norm_num
  simp only [Nat.cast_ofNat, harg, hexp, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq, Real.rpow_neg hb.le,
        Real.rpow_add_one hb.ne', ← Real.sqrt_eq_rpow] at h0
  norm_num [Real.rpow_neg hb.le] at h1
  simp only [← neg_mul] at h1
  have hweight (v : ℝ) : v * relativeSpeedWeight k T mu v = v ^ 3 * Real.exp (-b * v ^ 2) := by
    rw [hw]
    ring
  have hscale : 8 * k * T / (Real.pi * mu) = 4 / (Real.pi * b) := by
    dsimp [b]
    field_simp
    ring
  rw [meanRelativeSpeed, speedMoment0, speedMoment1]
  simp_rw [hweight, hw]
  rw [h0, h1, hscale, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul Real.pi_pos.le]
  norm_num
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
  nlinarith [Real.sq_sqrt hb.le]

theorem meanRelativeSpeed_pos {k T mu : ℝ} (hk : 0 < k) (hT : 0 < T) (hmu : 0 < mu) :
    0 < meanRelativeSpeed k T mu := by
  rw [meanRelativeSpeed_eq_closedForm hk hT hmu]
  positivity

theorem meanRelativeSpeed_scaling {k T mu c : ℝ} (hk : 0 < k) (hT : 0 < T) (hmu : 0 < mu)
    (hc : 0 < c) :
    meanRelativeSpeed k (c * T) mu = Real.sqrt c * meanRelativeSpeed k T mu := by
  rw [meanRelativeSpeed_eq_closedForm hk (mul_pos hc hT) hmu,
      meanRelativeSpeed_eq_closedForm hk hT hmu,
    ← Real.sqrt_mul hc.le]
  congr 1
  ring

/-- Pulling the density and cross-section prefactor out of the velocity-resolved flux integral
leaves the first moment of the relative-speed weight divided by its zeroth moment. -/
theorem collisionFrequency_eq_velocityIntegral {k T mu sigma nA nB : ℝ} :
    collisionFrequency k T mu sigma nA nB =
      nA * nB * sigma * speedMoment1 k T mu / speedMoment0 k T mu := by
  have hflux (v : ℝ) : velocityResolvedCollisionFlux k T mu sigma nA nB v =
      (nA * nB * sigma) * (v * relativeSpeedWeight k T mu v) := by
    simp only [velocityResolvedCollisionFlux, mul_assoc]
  simp only [collisionFrequency, hflux, integral_const_mul, speedMoment1]

/-- The integrated collision flux collapses to number densities times cross section times mean
relative speed. -/
theorem collisionFrequency_eq_density_mul_flux (k T mu sigma nA nB : ℝ) :
    collisionFrequency k T mu sigma nA nB =
      nA * nB * sigma * meanRelativeSpeed k T mu := by
  rw [collisionFrequency_eq_velocityIntegral, meanRelativeSpeed, mul_div_assoc]

theorem collisionFrequency_symm (k T mu sigma nA nB : ℝ) :
    collisionFrequency k T mu sigma nA nB = collisionFrequency k T mu sigma nB nA := by
  simp only [collisionFrequency_eq_density_mul_flux, mul_comm nA nB]

theorem collisionFrequency_linear_in_density {k T mu sigma nA nB c : ℝ} :
    collisionFrequency k T mu sigma (c * nA) nB = c * collisionFrequency k T mu sigma nA nB := by
  simp only [collisionFrequency_eq_density_mul_flux, mul_assoc]

theorem rateCoefficient_strictMono_temperature {k mu sigma T1 T2 : ℝ} (hk : 0 < k) (hmu : 0 < mu)
    (hsigma : 0 < sigma) (hT1 : 0 < T1) (hT : T1 < T2) :
    rateCoefficient k T1 mu sigma < rateCoefficient k T2 mu sigma := by
  unfold rateCoefficient
  rw [meanRelativeSpeed_eq_closedForm hk hT1 hmu,
      meanRelativeSpeed_eq_closedForm hk (hT1.trans hT) hmu]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT
        (by positivity)) (mul_pos Real.pi_pos hmu))) hsigma

private theorem exponentialTailIntegral {k T : ℝ} (hk : 0 < k) (hT : 0 < T) (Ea : ℝ) :
    reactionProbability k T Ea = Real.exp (-(Ea / (k * T))) := by
  let a := (k * T)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hk hT)
  have hexp (E : ℝ) : -(E / (k * T)) = -a * E := by
    dsimp [a]
    ring
  simp only [reactionProbability, one_div, hexp, integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  change a * (-Real.exp (-a * Ea) / -a) = Real.exp (-a * Ea)
  field_simp [ha.ne']

/-- For a nonnegative threshold, the Boltzmann tail gives its exceedance probability. -/
theorem reactionProbability_eq {k T Ea : ℝ} (hk : 0 < k) (hT : 0 < T) (hEa : 0 ≤ Ea) :
    reactionProbability k T Ea = Real.exp (-(Ea / (k * T))) := by
  lift Ea to NNReal using hEa
  exact exponentialTailIntegral hk hT Ea

theorem thresholdRateCoefficient_eq {k T mu sigma Ea : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hmu : 0 < mu) :
    thresholdRateCoefficient k T mu sigma Ea =
      sigma * Real.sqrt (8 * k * T / (Real.pi * mu)) * Real.exp (-(Ea / (k * T))) := by
  rw [thresholdRateCoefficient, rateCoefficient, meanRelativeSpeed_eq_closedForm hk hT hmu,
    exponentialTailIntegral hk hT]

theorem stericFactor_le_one_of_crossSection_le {k T mu sigmaReact sigmaGeom : ℝ} (hk : 0 < k)
    (hT : 0 < T) (hmu : 0 < mu) (hreact : 0 < sigmaReact) (hle : sigmaReact ≤ sigmaGeom) :
    stericFactor (rateCoefficient k T mu sigmaReact) (rateCoefficient k T mu sigmaGeom) ≤ 1 := by
  have hv := meanRelativeSpeed_pos hk hT hmu
  apply (div_le_one (mul_pos (hreact.trans_le hle) hv)).2
  exact mul_le_mul_of_nonneg_right hle hv.le

theorem stericFactor_of_arrhenius {A1 A2 Ea R T : ℝ} (h2 : A2 ≠ 0) :
    stericFactor (Chemlib.Kinetics.ArrheniusLaw.arrhenius A1 Ea R T)
        (Chemlib.Kinetics.ArrheniusLaw.arrhenius A2 Ea R T) = A1 / A2 := by
  unfold stericFactor Chemlib.Kinetics.ArrheniusLaw.arrhenius
  field_simp [h2, Real.exp_ne_zero]

open Chemlib.Foundations.Premises

/-- Without a threshold every collision is reactive. -/
@[chemlib_simp] theorem reactionProbability_zero (k : BoltzmannConstant)
    (t : PositiveTemperature) : reactionProbability k.kB t.T 0 = 1 := by
  rw [reactionProbability_eq k.kB_pos t.T_pos le_rfl, zero_div, neg_zero, Real.exp_zero]

/-- Positive cross section and reduced mass give a positive collision prefactor. -/
theorem rateCoefficient_pos (k : BoltzmannConstant) (t : PositiveTemperature)
    {mu sigma : ℝ} (hm : 0 < mu) (hs : 0 < sigma) :
    0 < rateCoefficient k.kB t.T mu sigma :=
  mul_pos hs (meanRelativeSpeed_pos k.kB_pos t.T_pos hm)

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Reactive volume swept per unit time by a pair of hard spheres. -/
def reactiveVolumeRate (k : BoltzmannConstant) (t : PositiveTemperature)
    (μ : Quantity (base .mass)) (σ : Quantity Area) (E : Quantity Energy) :
    Quantity (Volume - base .time) :=
  let speed : Quantity Velocity := ⟨meanRelativeSpeed k.kB t.T μ.value⟩
  let tail : Quantity Dimensionless := ⟨reactionProbability k.kB t.T E.value⟩
  Quantity.cast (by dim_eq) (σ * speed * tail)

/-- The reactive volume rate uses the threshold-weighted collision coefficient. -/
@[chemlib_simp] theorem reactiveVolumeRate_value (k : BoltzmannConstant)
    (t : PositiveTemperature) (μ : Quantity (base .mass)) (σ : Quantity Area)
    (E : Quantity Energy) :
    (reactiveVolumeRate k t μ σ E).value =
      thresholdRateCoefficient k.kB t.T μ.value σ.value E.value := rfl

/-- The exponential integral is a probability exactly for nonnegative thresholds. -/
theorem reactionProbability_mem_iff (k : BoltzmannConstant) (t : PositiveTemperature)
    (E : Quantity Energy) :
    reactionProbability k.kB t.T E.value ∈ Set.Ioc (0 : ℝ) 1 ↔ 0 ≤ E := by
  rw [exponentialTailIntegral k.kB_pos t.T_pos, Set.mem_Ioc, and_iff_right (Real.exp_pos _),
    Real.exp_le_one_iff, neg_nonpos, le_div_iff₀ (mul_pos k.kB_pos t.T_pos), zero_mul,
    Quantity.nonneg_iff]

/-- At positive cross section and mass the threshold model never exceeds the collision
rate precisely in the physical energy range. -/
theorem reactiveVolumeRate_le_iff (k : BoltzmannConstant) (t : PositiveTemperature)
    {μ : Quantity (base .mass)} {σ : Quantity Area} (hm : 0 < μ.value) (hs : 0 < σ.value)
    (E : Quantity Energy) :
    (reactiveVolumeRate k t μ σ E).value ≤ rateCoefficient k.kB t.T μ.value σ.value ↔
      0 ≤ E := by
  rw [reactiveVolumeRate_value, thresholdRateCoefficient,
    mul_le_iff_le_one_right (rateCoefficient_pos k t hm hs), ← reactionProbability_mem_iff k t E,
    Set.mem_Ioc, exponentialTailIntegral k.kB_pos t.T_pos, and_iff_right (Real.exp_pos _)]

end
end Chemlib.Kinetics.CollisionTheory

noncomputable section

namespace Chemlib.Kinetics.CollisionTheory

open Chemlib.Kinetics.ActivatedRateClass

/-- Minimum collisional energy for reaction, including barrierless encounters. -/
structure Threshold where
  /-- Energy of the threshold. -/
  E : ℝ
  nonneg : 0 ≤ E

/-- The collision tail integral is an activated fraction with unit prefactor. -/
instance thresholdProbability : ActivatedRateLaw Threshold where
  prefactor _ := 1
  barrier m := m.E
  prefactor_pos _ := one_pos
  rate m rt := reactionProbability 1 rt m.E
  rate_eq m rt h := by
    rw [reactionProbability_eq one_pos h m.nonneg, one_mul, one_mul, neg_div]

/-- The reactive fraction cannot exceed the full collision population. -/
theorem probability_le_one (m : Threshold) {rt : ℝ} (h : 0 < rt) :
    reactionProbability 1 rt m.E ≤ 1 :=
  rate_le_prefactor_of_barrier_nonneg m m.nonneg h

/-- Every finite threshold admits a positive tail at positive thermal energy. -/
theorem threshold_pos (m : Threshold) {rt : ℝ} (h : 0 < rt) :
    0 < reactionProbability 1 rt m.E := by
  rw [reactionProbability_eq one_pos h m.nonneg]
  chemlib_pos

end Chemlib.Kinetics.CollisionTheory

end
