/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.NuclearAndRadiochemistry.AlphaDecayGamowTheory
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Radiocarbon dating: activity inversion and calibration ambiguity

A closed single reservoir with constant initial specific activity decays exponentially, so
the age follows from the measured activity as the mean life times the logarithm of the
activity ratio, and the half-life is the age at half the initial activity.

Real calibration curves are piecewise monotone. The curve used here is the identity below
`t₁`, a genuine constant plateau `c(t) = t₁` of positive length on `[t₁, t₂]`, and the
shifted identity above `t₂`. A plateau makes the calibration non-injective, so a single
measurement need not determine one calendar age; outside the plateau the two monotone
segments are invertible. Because the age is a logarithm, the derivative of the age with
respect to activity is `-1/(λ A)`, and a constant relative activity uncertainty produces a
constant absolute age uncertainty to first order, with the exact difference
`log((A + dA)/A)/λ` as the nonlinear correction. Reservoir variation, contamination and
three-parameter reservoir models are excluded.

## Physical scope

A closed reservoir decays exponentially with a positive decay constant. A measured activity
between zero (exclusive) and the initial activity (inclusive) gives a nonnegative age.
-/

@[expose] public section

namespace Chemlib.NuclearAndRadiochemistry.RadiocarbonDating

noncomputable section

/-- Specific activity remaining after time `t`. -/
noncomputable def activity (A0 lam t : ℝ) : ℝ := A0 * Real.exp (-(lam * t))

/-- Mean life of the radionuclide. -/
noncomputable def meanLife (lam : ℝ) : ℝ := 1 / lam

/-- Age inferred from an initial and a measured specific activity. -/
noncomputable def age (lam A0 A : ℝ) : ℝ := Real.log (A0 / A) / lam

/-- Piecewise calibration with a genuine plateau of positive length on `[t₁, t₂]`. -/
noncomputable def calibration (t₁ t₂ x : ℝ) : ℝ :=
  if x < t₁ then x else if x ≤ t₂ then t₁ else x - t₂ + t₁

/-- First-order absolute age uncertainty for an activity uncertainty `dA`. -/
noncomputable def ageUncertainty (lam A dA : ℝ) : ℝ := dA / (lam * A)

/-- A positive initial activity stays positive. -/
theorem activity_pos {A0 lam t : ℝ} (hA0 : 0 < A0) : 0 < activity A0 lam t := by
  unfold activity
  positivity

/-- At time zero the activity equals its initial value. -/
theorem activity_zero (A0 lam : ℝ) : activity A0 lam 0 = A0 := by
  simp [activity]

/-- Activity decreases strictly with time for a positive decay constant. -/
theorem activity_strictAntiOn {A0 lam : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) :
    StrictAntiOn (fun t => activity A0 lam t) (Set.Ici 0) := by
  intro s _ t _ hst
  unfold activity
  refine mul_lt_mul_of_pos_left ?_ hA0
  refine Real.exp_lt_exp.mpr ?_
  nlinarith

/-- Inverting an activity measurement recovers the elapsed time. -/
theorem age_activity {lam A0 t : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) :
    age lam A0 (activity A0 lam t) = t := by
  have hexp : Real.exp (lam * t) * Real.exp (-(lam * t)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hratio : A0 / activity A0 lam t = Real.exp (lam * t) := by
    unfold activity
    rw [div_eq_iff (by positivity)]
    calc A0 = A0 * 1 := by ring
      _ = A0 * (Real.exp (lam * t) * Real.exp (-(lam * t))) := by rw [hexp]
      _ = Real.exp (lam * t) * (A0 * Real.exp (-(lam * t))) := by ring
  unfold age
  rw [hratio, Real.log_exp]
  field_simp

/-- Age equals mean lifetime times the logarithm of the activity ratio. -/
theorem age_eq_meanLife_mul_log {lam A0 A : ℝ} (hlam : lam ≠ 0) :
    age lam A0 A = meanLife lam * Real.log (A0 / A) := by
  unfold age meanLife
  field_simp

/-- Half the initial activity corresponds to one half-life. -/
theorem age_half_life {lam A0 : ℝ} (hA0 : 0 < A0) :
    age lam A0 (A0 / 2) = Real.log 2 / lam := by
  have h : A0 / (A0 / 2) = 2 := by
    field_simp
  unfold age
  rw [h]

/-- An unchanged positive activity gives age zero. -/
theorem age_zero {lam A0 : ℝ} (hA0 : 0 < A0) : age lam A0 A0 = 0 := by
  unfold age
  rw [div_self hA0.ne', Real.log_one]
  simp

/-- A positive activity below its initial value gives a positive age. -/
theorem age_pos {lam A0 A : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hlt : A < A0) :
    0 < age lam A0 A := by
  unfold age
  have h : 1 < A0 / A := by
    rw [lt_div_iff₀ hA]
    simpa using hlt
  exact div_pos (Real.log_pos h) hlam

/-- For fixed initial activity the inferred age decreases with the measured activity. -/
theorem age_strictAntiOn {lam A0 : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) :
    StrictAntiOn (fun A => age lam A0 A) (Set.Ioi 0) := by
  intro A hA B hB hAB
  unfold age
  have h1 : 0 < A0 / B := div_pos hA0 hB
  have h2 : A0 / B < A0 / A := by
    rw [div_lt_div_iff₀ hB hA]
    nlinarith
  exact div_lt_div_of_pos_right (Real.log_lt_log h1 h2) hlam

/-- Every point of the calibration plateau has the same calibration value. -/
theorem calibration_plateau {t₁ t₂ x : ℝ} (hx1 : t₁ ≤ x) (hx2 : x ≤ t₂) :
    calibration t₁ t₂ x = t₁ := by
  unfold calibration
  rw [ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

/-- Below the plateau the calibration is the identity. -/
theorem calibration_left_strictMonoOn (t₁ t₂ : ℝ) :
    StrictMonoOn (calibration t₁ t₂) (Set.Iio t₁) := by
  intro x hx y hy hxy
  have hx' : x < t₁ := hx
  have hy' : y < t₁ := hy
  unfold calibration
  rw [ite_eq_left hx', ite_eq_left hy']
  exact hxy

/-- Above the plateau the calibration is a strictly increasing shift. -/
theorem calibration_right_strictMonoOn {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    StrictMonoOn (calibration t₁ t₂) (Set.Ici t₂) := by
  intro x hx y _ hxy
  have hx2 : t₂ ≤ x := hx
  unfold calibration
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · have hx1 : ¬ x < t₁ := by linarith
    have hx3 : ¬ x ≤ t₂ := by linarith
    have hy1 : ¬ y < t₁ := by linarith
    have hy3 : ¬ y ≤ t₂ := by linarith
    rw [ite_eq_right hx1, ite_eq_right hx3, ite_eq_right hy1, ite_eq_right hy3]
    linarith
  · subst heq
    have hy1 : ¬ y < t₁ := by linarith
    have hy3 : ¬ y ≤ t₂ := by linarith
    rw [ite_eq_right (by linarith : ¬ t₂ < t₁), ite_eq_left (le_refl t₂),
      ite_eq_right hy1, ite_eq_right hy3]
    linarith

/-- A plateau of positive length makes the calibration non-injective. -/
theorem calibration_not_injective {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    ¬ Function.Injective (calibration t₁ t₂) := by
  intro hinj
  have h1 : calibration t₁ t₂ t₁ = t₁ := calibration_plateau le_rfl h.le
  have h2 : calibration t₁ t₂ t₂ = t₁ := calibration_plateau h.le le_rfl
  have heq : calibration t₁ t₂ t₁ = calibration t₁ t₂ t₂ := by rw [h1, h2]
  have := hinj heq
  linarith

/-- Derivative of the age with respect to the measured activity. -/
theorem age_hasDerivAt {lam A0 A : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) (hA : 0 < A) :
    HasDerivAt (age lam A0) (-(1 / (lam * A))) A := by
  have hinv : HasDerivAt (fun x : ℝ => A0 / x) (-(A0 / A ^ 2)) A := by
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(A ^ 2)⁻¹) A := by
      simpa using (hasDerivAt_inv hA.ne')
    have := h1.const_mul A0
    convert this using 1
    · funext x
      exact div_eq_mul_inv _ _
    · rw [div_eq_mul_inv, mul_neg]
  have hlog : HasDerivAt (fun x : ℝ => Real.log (A0 / x)) (-(1 / A)) A := by
    have h := hinv.log (by positivity : A0 / A ≠ 0)
    convert h using 1
    field_simp
  have hdiv := hlog.div_const lam
  convert hdiv using 1
  · funext x
    rfl
  · field_simp

/-- Linear uncertainty propagation and its exact nonlinear correction: the first-order age
uncertainty is `dA / (λ A)`, while the exact change of age is `log((A + dA)/A) / λ`. -/
theorem age_linear_uncertainty {lam A0 A dA : ℝ} (hA0 : 0 < A0) (hlam : 0 < lam) (hA : 0 < A)
    (hdA : 0 < dA) :
    |deriv (age lam A0) A| * dA = dA / (lam * A) ∧
      |age lam A0 (A + dA) - age lam A0 A| =
        Real.log ((A + dA) / A) / lam := by
  have hderiv : deriv (age lam A0) A = -(1 / (lam * A)) :=
    (age_hasDerivAt hA0 hlam hA).deriv
  have hpos : 0 < 1 / (lam * A) := by positivity
  constructor
  · rw [hderiv, abs_neg, abs_of_pos hpos]
    ring
  · have hA' : 0 < A + dA := by linarith
    have hlt : age lam A0 (A + dA) < age lam A0 A := by
      have hratio : A0 / (A + dA) < A0 / A := by
        rw [div_lt_div_iff₀ hA' hA]
        nlinarith [hA0, hdA]
      unfold age
      exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos hA0 hA') hratio) hlam
    have hnonneg : 0 ≤ age lam A0 A - age lam A0 (A + dA) := by linarith
    rw [show age lam A0 (A + dA) - age lam A0 A =
        -(age lam A0 A - age lam A0 (A + dA)) by ring, abs_neg, abs_of_nonneg hnonneg]
    unfold age
    rw [show Real.log (A0 / A) / lam - Real.log (A0 / (A + dA)) / lam =
        (Real.log (A0 / A) - Real.log (A0 / (A + dA))) / lam by ring]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp

end

/-! ### Dimensional bridge -/

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

noncomputable section

variable (k ref sample : Quantity Frequency)

/-- Elapsed time inferred from the ratio of reference and sample activities. -/
def sampleAge (k ref sample : Quantity Frequency) : Quantity (base .time) :=
  Quantity.cast (by dim_eq)
    ((Quantity.cast (by dim_eq) (ref / sample) : Quantity Dimensionless).log / k)

/-- SI reading of the radiocarbon age. -/
theorem sampleAge_si (_hk : 0 < k.value) (_hr : 0 < ref.value) (_hs : 0 < sample.value) :
    (sampleAge k ref sample).value = age k.value ref.value sample.value := rfl

/-- A depleted sample of positive activity has positive age. -/
theorem sampleAge_pos (hk : 0 < k.value) (hs : 0 < sample.value) (hlt : sample.value < ref.value) :
    0 < (sampleAge k ref sample).value :=
  age_pos hs hk hlt

end

open Chemlib.Foundations.LinearTransportLaw

/-- Retention of a parent isotope during a fixed storage interval. -/
structure Storage where
  /-- Decay rate. -/
  k : Quantity Frequency
  /-- Time since isolation. -/
  dt : Quantity (base .time)
  hk : 0 < k.value
  ht : 0 ≤ dt.value

/-- Linear transmission of the initial activity through storage. -/
noncomputable instance : Chemlib.Foundations.LinearTransportLaw Storage where
  L m := Real.exp (-(m.k.value * m.dt.value))
  J m x := activity x m.k.value m.dt.value
  nonneg _ := (Real.exp_pos _).le
  linear _ _ := mul_comm _ _

/-- A calibrated age recovers the storage interval from any positive initial activity. -/
@[chemlib_simp] theorem Storage.recover (m : Storage) {a : ℝ} (ha : 0 < a) :
    age m.k.value a (J m a) = m.dt.value := age_activity ha m.hk

/-- Measured activity times the counting interval has the units of a count.
The rate is held constant during the measurement. -/
theorem Storage.expectedCounts (m : Storage) (a : Quantity Frequency)
    (t : Quantity (base .time)) :
    (Quantity.cast (by dim_eq) ((⟨J m a.value⟩ : Quantity Frequency) * t) :
      Quantity Dimensionless).value = activity a.value m.k.value m.dt.value * t.value := by
  change _ = J m a.value * t.value
  chemlib_units

/-- The same activity clock, applied to an alpha emitter at its Gamow half-life. -/
theorem alpha_half_activity {ν k μ ℏ radius E : ℝ}
    (hν : 0 < ν) (hk : 0 < k) (hm : 0 < μ) (hh : 0 < ℏ)
    (hR : 0 < radius) (hE : 0 < E) (hc : radius < AlphaDecayGamowTheory.turningRadius k E) (a : ℝ) :
    activity a (AlphaDecayGamowTheory.decayConstant ν k μ ℏ radius E)
      (AlphaDecayGamowTheory.halfLife ν k μ ℏ radius E) = a / 2 := by
  rw [activity, AlphaDecayGamowTheory.survival_at_halfLife k μ ℏ radius E hν
    hk hm hh hE hR.le hc.le]
  ring

end Chemlib.NuclearAndRadiochemistry.RadiocarbonDating
