/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.PolymerAndSoftMatter.RouseDynamics
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.PolymerAndSoftMatter.GaussianChainSpring
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Flory size from the excluded-volume free energy

## Physical scope

The elastic coefficient is the Gaussian stretching coefficient 3/2. The interaction
coefficient is one (its normalization is absorbed into the excluded volume).
The variational family uses a positive real dimension and a positive real segment
count, so that the same size law can be evaluated on integer chain lengths.

Reference: P.-G. de Gennes, *Scaling Concepts in Polymer Physics* (1979), Ch. I.

## ModelAssumptions

- **Premise structure**: Thermal energy, segment length and excluded volume are positive.
- **Physical idealizations**: Gaussian stretching competes with a mean-field pair repulsion.
- **Validity regime**: The swollen chain has positive size, segment count and dimension.
- **Failure modes**: In a poor solvent the effective pair interaction can become attractive.
- **Regime-independent results**: Evaluating the exponent at dimension three gives 3/5 without
  material parameters.
-/
@[expose] public section
namespace Chemlib.PolymerAndSoftMatter.FloryExponent

open Chemlib.PolymerAndSoftMatter

open Real Set Filter

noncomputable section

/-- Positive thermal energy, segment length and excluded volume. -/
structure ModelAssumptions where
  /-- Thermal energy `k_B T`. -/
  thermalEnergy : ℝ
  /-- Statistical segment length. -/
  b : ℝ
  /-- Effective excluded volume per pair of segments. -/
  v : ℝ
  thermalEnergy_pos : 0 < thermalEnergy
  b_pos : 0 < b
  v_pos : 0 < v

/-- Positive parameter values realize the Flory model. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

variable (M : ModelAssumptions)

private abbrev elasticCoeff (N : ℝ) := 3 * M.thermalEnergy / (2 * N * M.b ^ 2)
private abbrev interactionCoeff (N : ℝ) := M.thermalEnergy * M.v * N ^ 2

/-- Gaussian stretching energy at chain size `R`. -/
@[no_expose] def elasticEnergy (N R : ℝ) := elasticCoeff M N * R ^ 2

/-- Excluded-volume repulsion in dimension `d`. -/
@[no_expose] def interactionEnergy (d N R : ℝ) := interactionCoeff M N * R ^ (-d)

/-- Sum of elastic and excluded-volume energies. -/
def freeEnergy (d N R : ℝ) := elasticEnergy M N R + interactionEnergy M d N R

/-- For an integer chain the elastic term is exactly the reversible stretching work. -/
theorem elasticEnergy_eq_stretching_work (G : GaussianChainSpring.ModelAssumptions)
    {T : ℝ} (hT : M.thermalEnergy = G.kB * T) (hb : M.b = G.length) (R : ℝ) :
    elasticEnergy M G.segments R =
      GaussianChainSpring.freeEnergy G T R - GaussianChainSpring.freeEnergy G T 0 := by
  rw [GaussianChainSpring.stretching_work]
  unfold elasticEnergy elasticCoeff
  rw [hT, hb]
  ring

/-- Chain-length exponent for the Flory radius in dimension `d`. -/
def floryExponent (d : ℝ) := 3 / (d + 2)

/-- Chain size minimizing the Flory free energy for positive dimension and length. -/
def floryRadius (d N : ℝ) :=
  (d * M.v * M.b ^ 2 / 3) ^ (1 / (d + 2)) * N ^ floryExponent d

private lemma coeff_pos {N : ℝ} (hN : 0 < N) :
    0 < elasticCoeff M N ∧ 0 < interactionCoeff M N := by
  have := M.thermalEnergy_pos
  have := M.b_pos
  have := M.v_pos
  constructor <;> dsimp only [elasticCoeff, interactionCoeff] <;> positivity

/-- The Flory radius is positive in positive dimension at positive chain length. -/
theorem floryRadius_pos {d N : ℝ} (hd : 0 < d) (hN : 0 < N) : 0 < floryRadius M d N := by
  have := M.v_pos
  have := M.b_pos
  unfold floryRadius
  positivity

/-- Raising the proposed size to the balancing power removes both real exponents. -/
theorem floryRadius_balance {d N : ℝ} (hd : 0 < d) (hN : 0 < N) :
    floryRadius M d N ^ (d + 2) = d * M.v * M.b ^ 2 / 3 * N ^ 3 := by
  have := M.v_pos
  have hbase : 0 ≤ d * M.v * M.b ^ 2 / 3 := by positivity
  have hden : d + 2 ≠ 0 := by positivity
  unfold floryRadius floryExponent
  rw [mul_rpow (rpow_nonneg hbase _) (rpow_nonneg hN.le _),
    ← rpow_mul hbase, ← rpow_mul hN.le, div_mul_cancel₀ _ hden,
    div_mul_cancel₀ _ hden, rpow_one]
  norm_cast

private lemma energy_deriv {d N R : ℝ} (hR : 0 < R) :
    HasDerivAt (freeEnergy M d N)
      (2 * elasticCoeff M N * R - interactionCoeff M N * d * R ^ (-d - 1)) R := by
  apply ((((hasDerivAt_id R).pow 2).const_mul (elasticCoeff M N)).add
    ((hasDerivAt_rpow_const (p := -d) (Or.inl hR.ne')).const_mul
      (interactionCoeff M N))).congr_deriv
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

private lemma deriv_strictMono {d N : ℝ} (hd : 0 < d) (hN : 0 < N) :
    StrictMonoOn (deriv (freeEnergy M d N)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [(energy_deriv M hx).deriv, (energy_deriv M hy).deriv]
  obtain ⟨ha, hc⟩ := coeff_pos M hN
  exact sub_lt_sub (mul_lt_mul_of_pos_left hxy (mul_pos two_pos ha))
    (mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx hxy (by linarith)) (mul_pos hc hd))

/-- The free energy is strictly convex on positive radii. -/
theorem freeEnergy_strictConvexOn {d N : ℝ} (hd : 0 < d) (hN : 0 < N) :
    StrictConvexOn ℝ (Ioi 0) (freeEnergy M d N) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun R hR => (energy_deriv M hR).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  exact deriv_strictMono M hd hN

private lemma critical_at_radius {d N : ℝ} (hd : 0 < d) (hN : 0 < N) :
    HasDerivAt (freeEnergy M d N) 0 (floryRadius M d N) := by
  let R := floryRadius M d N
  have hR : 0 < R := floryRadius_pos M hd hN
  apply (energy_deriv M hR).congr_deriv
  have hp : 0 < R ^ (d + 1) := rpow_pos_of_pos hR _
  rw [show -d - 1 = -(d + 1) by ring, rpow_neg hR.le]
  apply (mul_left_inj' hp.ne').mp
  have hpow : R * R ^ (d + 1) = d * M.v * M.b ^ 2 / 3 * N ^ 3 := by
    rw [mul_comm R, ← rpow_add_one hR.ne', show d + 1 + 1 = d + 2 by ring]
    exact floryRadius_balance M hd hN
  unfold elasticCoeff interactionCoeff
  have hb := M.b_pos.ne'
  field_simp at hpow
  field_simp [hp.ne', hN.ne', hb]
  linear_combination M.thermalEnergy * hpow

/-- Only the Flory radius makes the free-energy derivative vanish. -/
theorem critical_iff {d N R : ℝ} (hd : 0 < d) (hN : 0 < N) (hR : 0 < R) :
    deriv (freeEnergy M d N) R = 0 ↔ R = floryRadius M d N := by
  have hf := (critical_at_radius M hd hN).deriv
  rw [← hf]
  exact (deriv_strictMono M hd hN).injOn.eq_iff hR (floryRadius_pos M hd hN)

/-- The Flory radius strictly minimizes the free energy. -/
theorem freeEnergy_strict_minimum {d N R : ℝ} (hd : 0 < d) (hN : 0 < N)
    (hR : 0 < R) (hne : R ≠ floryRadius M d N) :
    freeEnergy M d N (floryRadius M d N) < freeEnergy M d N R := by
  have hc := freeEnergy_strictConvexOn M hd hN
  have hf := critical_at_radius M hd hN
  have hpos := floryRadius_pos M hd hN
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : slope (freeEnergy M d N) R (floryRadius M d N) < 0 :=
      hc.slope_lt_of_hasDerivAt hR hpos h hf
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h), zero_mul, sub_neg] at hs
    exact hs
  · have hs : 0 < slope (freeEnergy M d N) (floryRadius M d N) R :=
      hc.lt_slope_of_hasDerivAt hpos hR h hf
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h), zero_mul, sub_pos] at hs
    exact hs

/-- The same radius minimizes the original Gaussian Helmholtz energy plus repulsion.
The reference free energy drops out of the comparison. -/
theorem gaussian_freeEnergy_strict_minimum (G : GaussianChainSpring.ModelAssumptions)
    {T R : ℝ} (hT : M.thermalEnergy = G.kB * T) (hb : M.b = G.length)
    (hR : 0 < R) (hne : R ≠ floryRadius M 3 G.segments) :
    GaussianChainSpring.freeEnergy G T (floryRadius M 3 G.segments) +
      interactionEnergy M 3 G.segments (floryRadius M 3 G.segments) <
    GaussianChainSpring.freeEnergy G T R + interactionEnergy M 3 G.segments R := by
  have hN : 0 < (G.segments : ℝ) := by exact_mod_cast G.segments_pos
  have h := freeEnergy_strict_minimum M (by norm_num : (0 : ℝ) < 3) hN hR hne
  simp only [freeEnergy, elasticEnergy_eq_stretching_work M G hT hb] at h
  linarith

/-- Evaluate the Flory exponent in dimensions one through four. -/
theorem floryExponent_dimensions :
    floryExponent 1 = 1 ∧ floryExponent 2 = 3 / 4 ∧
    floryExponent 3 = 3 / 5 ∧ floryExponent 4 = 1 / 2 := by
  norm_num [floryExponent]

/-- In three dimensions the Flory radius scales as chain length to the three-fifths power. -/
theorem floryRadius_three (N : ℝ) :
    floryRadius M 3 N = (M.v * M.b ^ 2) ^ (1 / 5 : ℝ) * N ^ (3 / 5 : ℝ) := by
  norm_num [floryRadius, floryExponent, show 3 * M.v * M.b ^ 2 / 3 = M.v * M.b ^ 2 by ring]

/-- Root-mean-square end-to-end distance of the ideal chain. -/
def idealRadius (N : ℝ) := M.b * √N

/-- Three-dimensional Flory radius relative to the ideal chain size. -/
def swellingRatio (N : ℝ) := floryRadius M 3 N / idealRadius M N

/-- Dimensionless measure of excluded-volume interactions in three dimensions. -/
def fixmanParameter (N : ℝ) := (M.v / M.b ^ 3) * √N

/-- Swelling grows as the tenth root of chain length. -/
theorem swelling_power_law {N : ℝ} (hN : 0 < N) :
    swellingRatio M N = (M.v / M.b ^ 3) ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ) := by
  have hb := M.b_pos
  have hv := M.v_pos
  have hscale : (M.v * M.b ^ 2) ^ (1 / 5 : ℝ) =
      (M.v / M.b ^ 3) ^ (1 / 5 : ℝ) * M.b := by
    rw [show M.v * M.b ^ 2 = (M.v / M.b ^ 3) * M.b ^ 5 by field_simp,
      mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul hb.le]
    norm_num
  rw [swellingRatio, floryRadius_three, idealRadius, hscale, sqrt_eq_rpow,
    show (3 / 5 : ℝ) = 1 / 10 + 1 / 2 by norm_num, rpow_add hN]
  field_simp

/-- Swelling is the fifth root of the Fixman parameter. -/
theorem swelling_eq_fixman {N : ℝ} (hN : 0 < N) :
    swellingRatio M N = fixmanParameter M N ^ (1 / 5 : ℝ) := by
  have := M.v_pos
  have := M.b_pos
  rw [swelling_power_law M hN, fixmanParameter, mul_rpow (by positivity) (sqrt_nonneg _),
    sqrt_eq_rpow, ← rpow_mul hN.le]
  norm_num

/-- The swelling ratio diverges in the long-chain limit. -/
theorem swelling_tendsto_atTop : Tendsto (swellingRatio M) atTop atTop := by
  have := M.v_pos
  have := M.b_pos
  apply ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul_atTop
    (show 0 < (M.v / M.b ^ 3) ^ (1 / 5 : ℝ) by positivity)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN using (swelling_power_law M hN).symm

/-- Long enough chains have swelling ratio above one. -/
theorem swelling_eventually_gt_one : ∀ᶠ N in atTop, 1 < swellingRatio M N :=
  (swelling_tendsto_atTop M).eventually_gt_atTop 1

/-- The ratio is evaluated at the unperturbed size, before minimizing the Flory energy. -/
def idealEnergyRatio (N : ℝ) :=
  interactionEnergy M 3 N (idealRadius M N) / elasticEnergy M N (idealRadius M N)

/-- The ideal-size energy ratio is two thirds of the Fixman parameter. -/
theorem idealEnergyRatio_eq_fixman {N : ℝ} (hN : 0 < N) :
    idealEnergyRatio M N = (2 / 3 : ℝ) * fixmanParameter M N := by
  have hb := M.b_pos
  have ht := M.thermalEnergy_pos
  have hs := sqrt_pos_of_pos hN
  unfold idealEnergyRatio interactionEnergy interactionCoeff elasticEnergy elasticCoeff
    idealRadius fixmanParameter
  rw [rpow_neg (mul_pos hb hs).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hsq := sq_sqrt hN.le
  generalize √N = s at *
  rw [← hsq]
  field_simp

/-- Chain length where repulsion and stretching balance at the ideal size. -/
def crossoverLength := (3 * M.b ^ 3 / (2 * M.v)) ^ 2

/-- Express the crossover length in terms of segment length and excluded volume. -/
theorem crossoverLength_formula : crossoverLength M = (9 / 4 : ℝ) * M.b ^ 6 / M.v ^ 2 := by
  unfold crossoverLength
  ring

private lemma crossover_pos : 0 < crossoverLength M := by
  have := M.b_pos
  have := M.v_pos
  unfold crossoverLength
  positivity

/-- The two energy contributions agree at crossover. -/
theorem idealEnergyRatio_at_crossover : idealEnergyRatio M (crossoverLength M) = 1 := by
  have := M.b_pos
  have := M.v_pos
  rw [idealEnergyRatio_eq_fixman M (crossover_pos M), fixmanParameter, crossoverLength,
    sqrt_sq (by positivity)]
  field_simp

/-- The exact crossover separates the two energy orderings on positive chain lengths. -/
theorem crossover_regimes {N : ℝ} (hN : 0 < N) :
    (idealEnergyRatio M N < 1 ↔ N < crossoverLength M) ∧
    (idealEnergyRatio M N = 1 ↔ N = crossoverLength M) ∧
    (1 < idealEnergyRatio M N ↔ crossoverLength M < N) := by
  have hb := M.b_pos
  have hv := M.v_pos
  have hm : StrictMonoOn (idealEnergyRatio M) (Ioi 0) := by
    intro x hx y hy hxy
    rw [idealEnergyRatio_eq_fixman M hx, idealEnergyRatio_eq_fixman M hy]
    unfold fixmanParameter
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (sqrt_lt_sqrt hx.le hxy)
      (by positivity)) (by norm_num)
  rw [← idealEnergyRatio_at_crossover M]
  exact ⟨hm.lt_iff_lt hN (crossover_pos M), hm.injOn.eq_iff hN (crossover_pos M),
    hm.lt_iff_lt (crossover_pos M) hN⟩

open Chemlib.Foundations.Premises

/-- Build a Flory model with thermal energy supplied by the molecular thermal scale. -/
def ModelAssumptions.ofTemperature (k : BoltzmannConstant) (t : PositiveTemperature)
    {b v : ℝ} (hb : 0 < b) (hv : 0 < v) : ModelAssumptions :=
  ⟨k.kB * t.T, b, v, mul_pos k.kB_pos t.T_pos, hb, hv⟩

/-- The thermal energy in this model is exactly the Boltzmann constant times temperature. -/
@[simp]
theorem thermalEnergy_ofTemperature (k : BoltzmannConstant) (t : PositiveTemperature)
    {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    (ModelAssumptions.ofTemperature k t hb hv).thermalEnergy = k.kB * t.T := rfl

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Three-dimensional Flory radius from the ideal coil size and swelling ratio. -/
noncomputable def swollenRadius (model : ModelAssumptions) (n : ℝ)
    (ideal : Quantity (base .length)) : Quantity (base .length) :=
  Quantity.cast (by dim_eq) ((⟨swellingRatio model n⟩ : Quantity Dimensionless) * ideal)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem swollenRadius_value (model : ModelAssumptions) (n : ℝ)
    (ideal : Quantity (base .length)) :
    (swollenRadius model n ideal).value = (swellingRatio model n) * ideal.value := by
  simp only [swollenRadius, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem swollenRadius_toUnits (u : UnitScale) (model : ModelAssumptions) (n : ℝ)
    (ideal : Quantity (base .length)) :
    toUnits u (swollenRadius model n ideal) =
      (swellingRatio model n) * toUnits u ideal := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [swollenRadius_value]
  chemlib_units

open Chemlib.Foundations

/-- A Hookean channel calibrated to the Gaussian spring stores the elastic term. -/
theorem spring_work (M : ModelAssumptions) {A : Type*} [LinearTransportLaw A] (a : A) (n r : ℝ)
    (h : LinearTransportLaw.L a = 3 * M.thermalEnergy / (n * M.b ^ 2)) :
    LinearTransportLaw.J a r * r / 2 = elasticEnergy M n r := by
  rw [LinearTransportLaw.linear, h, elasticEnergy, elasticCoeff]
  ring

/-- The ideal Flory size is the root mean square end-to-end length. -/
theorem ideal_size (m : FloryExponent.ModelAssumptions) (n : ℕ) :
    FloryExponent.idealRadius m n = FreelyJointedChain.rms n m.b := by
  rw [FloryExponent.idealRadius, FreelyJointedChain.rms_eq n m.b_pos.le, mul_comm]

/-- With N bonds of the Rouse statistical length, the continuum gyration
variance times the spring stiffness is N times half the thermal energy. -/
theorem rouse_variance (m : RouseDynamics.ModelAssumptions) {n : ℝ} (hn : 0 < n) :
    RadiusOfGyration.gaussianRadiusSq n m.length * m.springConstant =
      n * m.kB * m.T / 2 := by
  rw [RadiusOfGyration.gaussianRadiusSq_eq hn, m.gaussian_spring]
  have hl := m.length_pos
  field_simp
  ring

/-- Multiplying the Gaussian size identity by modal relaxation time
relates the gyration variance directly to bead friction. -/
theorem rouse_size_time (m : RouseDynamics.ModelAssumptions) {n : ℝ} (hn : 0 < n)
    {p : ℕ} (hp : 0 < p) (hb : p < m.beads) :
    RadiusOfGyration.gaussianRadiusSq n m.length * m.friction =
      n * m.kB * m.T / 2 * RouseDynamics.eigenvalue m.beads p *
        RouseDynamics.relaxationTime m.springConstant m.friction m.beads p := by
  rw [← rouse_variance m hn, RouseDynamics.relaxationTime]
  have he := RouseDynamics.eigenvalue_pos hp hb
  have hk := m.springConstant_pos
  field_simp

end Chemlib.PolymerAndSoftMatter.FloryExponent
