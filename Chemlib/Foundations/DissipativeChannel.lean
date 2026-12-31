/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Monotone dissipative channels

## Physical Scope

A scalar channel maps a signed force to a signed flux.  Strict monotonicity and a
zero-flux equilibrium imply nonnegative power and identify equilibrium exactly.
The De Donder channel specializes the same sign argument to positive forward and
reverse rates, gas constant, and temperature.
-/

@[expose] public section

assert_not_exists MeasureTheory.Measure MeasureTheory.integral intervalIntegral
assert_not_exists Fourier.fourierIntegral VectorFourier.fourierIntegral
assert_not_exists Real.fourierIntegral_convergent_iff Real.Lp.fourierTransform
assert_not_imported Mathlib.MeasureTheory.Measure.MeasureSpaceDef
assert_not_imported Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
assert_not_imported Mathlib.Analysis.Fourier.FourierTransform

noncomputable section

namespace Chemlib.Foundations

/-- A scalar constitutive law with a unique zero-flux equilibrium. -/
structure MonotoneChannel where
  /-- Flux as a function of the signed driving force. -/
  flux : ℝ → ℝ
  /-- No force gives no flux. -/
  flux_zero : flux 0 = 0
  /-- Larger force gives strictly larger flux. -/
  strictMono : StrictMono flux

namespace MonotoneChannel

/-- Power dissipated by a scalar channel. -/
def dissipation (C : MonotoneChannel) (X : ℝ) : ℝ := C.flux X * X

/-- The flux has the sign of the force. -/
theorem flux_pos_iff (C : MonotoneChannel) (X : ℝ) :
    0 < C.flux X ↔ 0 < X := by
  constructor
  · intro h
    by_contra hn
    have hne : X ≠ 0 := by
      intro hzero
      subst X
      simpa [C.flux_zero] using h
    have hX : X < 0 := lt_of_le_of_ne (le_of_not_gt hn) hne
    have hf : C.flux X < 0 := by
      simpa [C.flux_zero] using C.strictMono hX
    linarith
  · intro h
    simpa [C.flux_zero] using C.strictMono h

/-- The flux has the sign of the force on the negative side. -/
theorem flux_neg_iff (C : MonotoneChannel) (X : ℝ) :
    C.flux X < 0 ↔ X < 0 := by
  constructor
  · intro h
    by_contra hn
    have hne : X ≠ 0 := by
      intro hzero
      subst X
      simpa [C.flux_zero] using h
    have hX : 0 < X := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne)
    have hf : 0 < C.flux X := (C.flux_pos_iff X).2 hX
    linarith
  · intro h
    simpa [C.flux_zero] using C.strictMono h

/-- Zero flux occurs exactly at zero force. -/
theorem flux_eq_zero_iff (C : MonotoneChannel) (X : ℝ) :
    C.flux X = 0 ↔ X = 0 := by
  constructor
  · intro h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hf : C.flux X < 0 := (C.flux_neg_iff X).2 hneg
      linarith
    · have hf : 0 < C.flux X := (C.flux_pos_iff X).2 hpos
      linarith
  · intro h
    simpa [h] using C.flux_zero

/-- Scalar channel power is nonnegative for every signed force. -/
theorem dissipation_nonneg (C : MonotoneChannel) (X : ℝ) :
    0 ≤ C.dissipation X := by
  unfold dissipation
  rcases lt_trichotomy X 0 with hneg | hzero | hpos
  · exact mul_nonneg_of_nonpos_of_nonpos
      ((C.flux_neg_iff X).2 hneg).le hneg.le
  · simp [hzero, C.flux_zero]
  · exact mul_nonneg ((C.flux_pos_iff X).2 hpos).le hpos.le

/-- Dissipation vanishes exactly at the zero-force equilibrium. -/
theorem dissipation_eq_zero_iff (C : MonotoneChannel) (X : ℝ) :
    C.dissipation X = 0 ↔ X = 0 := by
  unfold dissipation
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hf | hX
    · exact (C.flux_eq_zero_iff X).mp hf
    · exact hX
  · intro h
    simp [h, C.flux_zero]

/-- Nonzero force gives strictly positive dissipation. -/
theorem dissipation_pos_of_ne_zero (C : MonotoneChannel) {X : ℝ} (hX : X ≠ 0) :
    0 < C.dissipation X := by
  have hz := (C.dissipation_eq_zero_iff X).not.mpr hX
  exact lt_of_le_of_ne (C.dissipation_nonneg X) (Ne.symm hz)

end MonotoneChannel

/-- The strictly positive linear channel with conductance `L`. -/
def LinearChannel (L : ℝ) (hL : 0 < L) : MonotoneChannel :=
  { flux := fun X => L * X
    flux_zero := by simp
    strictMono := by
      intro x y hxy
      exact mul_lt_mul_of_pos_left hxy hL }

theorem linearChannel_dissipation (L : ℝ) (hL : 0 < L) (X : ℝ) :
    (LinearChannel L hL).dissipation X = L * X ^ 2 := by
  simp [MonotoneChannel.dissipation, LinearChannel, pow_two, mul_assoc, mul_left_comm]

/-- A concrete channel with conductance two. -/
def twoConductanceChannel : MonotoneChannel := LinearChannel 2 (by norm_num)

theorem twoConductanceChannel_dissipation :
    twoConductanceChannel.dissipation 3 = 18 := by
  norm_num [twoConductanceChannel, MonotoneChannel.dissipation, LinearChannel]

theorem twoConductanceChannel_dissipation_pos :
    0 < twoConductanceChannel.dissipation 3 := by
  rw [twoConductanceChannel_dissipation]
  norm_num

/-- A reversible De Donder channel with positive rates and thermal factors. -/
structure DeDonderChannel where
  /-- Forward one-way rate. -/
  rf : ℝ
  /-- Reverse one-way rate. -/
  rb : ℝ
  /-- Gas constant. -/
  R : ℝ
  /-- Absolute temperature. -/
  T : ℝ
  /-- Positivity of the forward rate. -/
  hrf : 0 < rf
  /-- Positivity of the reverse rate. -/
  hrb : 0 < rb
  /-- Positivity of the gas constant. -/
  hR : 0 < R
  /-- Positivity of temperature. -/
  hT : 0 < T

namespace DeDonderChannel

/-- Net forward-minus-reverse rate. -/
def netFlux (C : DeDonderChannel) : ℝ := C.rf - C.rb

/-- Thermodynamic affinity in the local detailed-balance form. -/
def affinity (C : DeDonderChannel) : ℝ := C.R * C.T * Real.log (C.rf / C.rb)

/-- Entropy production rate of the channel. -/
def entropyRate (C : DeDonderChannel) : ℝ := C.netFlux * C.affinity / C.T

/-- Unscaled dissipated power. -/
def dissipation (C : DeDonderChannel) : ℝ := C.netFlux * C.affinity

private theorem affinity_pos_iff (C : DeDonderChannel) :
    0 < C.affinity ↔ C.rb < C.rf := by
  have hRT : 0 < C.R * C.T := mul_pos C.hR C.hT
  have hratio : 0 < C.rf / C.rb := div_pos C.hrf C.hrb
  rw [affinity, mul_pos_iff_of_pos_left hRT, Real.log_pos_iff hratio.le,
    one_lt_div C.hrb]

private theorem affinity_neg_iff (C : DeDonderChannel) :
    C.affinity < 0 ↔ C.rf < C.rb := by
  have hRT : 0 < C.R * C.T := mul_pos C.hR C.hT
  have hratio : 0 < C.rf / C.rb := div_pos C.hrf C.hrb
  rw [affinity]
  constructor
  · intro h
    have h' : C.R * C.T * Real.log (C.rf / C.rb) < C.R * C.T * 0 := by
      simpa using h
    have hl : Real.log (C.rf / C.rb) < 0 :=
      (mul_lt_mul_iff_of_pos_left hRT).mp h'
    have hd : C.rf / C.rb < 1 := (Real.log_neg_iff hratio).mp hl
    exact (div_lt_one C.hrb).mp hd
  · intro h
    have hl : Real.log (C.rf / C.rb) < 0 :=
      Real.log_neg (div_pos C.hrf C.hrb) ((div_lt_one C.hrb).mpr h)
    exact mul_neg_of_pos_of_neg hRT hl

/-- Positive net flux is equivalent to positive affinity. -/
theorem deDonder_flux_pos_iff (C : DeDonderChannel) :
    0 < C.netFlux ↔ 0 < C.affinity := by
  constructor
  · intro h
    change 0 < C.rf - C.rb at h
    exact (C.affinity_pos_iff).2 (sub_pos.mp h)
  · intro h
    change 0 < C.rf - C.rb
    exact sub_pos.mpr (C.affinity_pos_iff.mp h)

/-- Negative net flux is equivalent to negative affinity. -/
theorem deDonder_flux_neg_iff (C : DeDonderChannel) :
    C.netFlux < 0 ↔ C.affinity < 0 := by
  constructor
  · intro h
    change C.rf - C.rb < 0 at h
    exact (C.affinity_neg_iff).2 (sub_neg.mp h)
  · intro h
    change C.rf - C.rb < 0
    exact sub_neg.mpr (C.affinity_neg_iff.mp h)

/-- De Donder dissipation is nonnegative. -/
theorem deDonder_dissipation_nonneg (C : DeDonderChannel) :
    0 ≤ C.dissipation := by
  change 0 ≤ (C.rf - C.rb) * C.affinity
  rcases lt_trichotomy C.rf C.rb with h | h | h
  · have hn : C.rf - C.rb < 0 := sub_neg.mpr h
    have ha : C.affinity < 0 := (C.affinity_neg_iff).2 h
    exact mul_nonneg_of_nonpos_of_nonpos hn.le ha.le
  · simp [h, affinity]
  · have hn : 0 < C.rf - C.rb := sub_pos.mpr h
    have ha : 0 < C.affinity := (C.affinity_pos_iff).2 h
    exact mul_nonneg hn.le ha.le

/-- De Donder dissipation vanishes exactly at equal one-way rates. -/
theorem deDonder_dissipation_eq_zero_iff (C : DeDonderChannel) :
    C.dissipation = 0 ↔ C.rf = C.rb := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 0 < C.dissipation := mul_pos_of_neg_of_neg
        (sub_neg.mpr hlt)
        ((C.affinity_neg_iff).2 hlt)
      linarith
    · have hp : 0 < C.dissipation := mul_pos
        (sub_pos.mpr hgt)
        ((C.affinity_pos_iff).2 hgt)
      linarith
  · intro h
    simp [dissipation, netFlux, h]

/-- De Donder entropy production is nonnegative. -/
theorem deDonder_entropyRate_nonneg (C : DeDonderChannel) :
    0 ≤ C.entropyRate := by
  unfold entropyRate
  exact div_nonneg C.deDonder_dissipation_nonneg C.hT.le

/-- A concrete asymmetric rate channel. -/
def asymmetricDeDonderChannel : DeDonderChannel :=
  { rf := 3, rb := 1, R := 1, T := 1
    hrf := by norm_num
    hrb := by norm_num
    hR := by norm_num
    hT := by norm_num }

theorem asymmetricDeDonderChannel_dissipation_pos :
    0 < asymmetricDeDonderChannel.dissipation := by
  simp only [asymmetricDeDonderChannel, dissipation, netFlux, affinity]
  norm_num
  exact Real.log_pos (by norm_num)

end DeDonderChannel

end Chemlib.Foundations
