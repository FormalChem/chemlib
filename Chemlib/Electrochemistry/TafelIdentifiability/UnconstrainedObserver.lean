/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Electrochemistry.TafelIdentifiability.ECModel
public import Chemlib.Electrochemistry.TafelIdentifiability.VHModel
public import Chemlib.Electrochemistry.TafelIdentifiability.VTModel
public import Chemlib.Electrochemistry.TafelKinetics

/-!
# Local kinetic responses with unrestricted transfer coefficients

Only rate prefactors, concentrations and voltage scale retain positivity assumptions.
Signed slopes are local. A zero logarithmic derivative gives Lean's totalized quotient,
not a finite experimental decade voltage. No large-bias monotonicity is presumed.

## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.TafelIdentifiability

noncomputable section

open TafelIdentifiability.Foundations Chemlib.SurfaceAndCatalysis TafelKinetics

namespace UnconstrainedObserver

/-- Relate the local observer and the constant-coefficient decade convention. -/
theorem localTafelSlope_eq_tafelSlope (f : ℝ) (j : ℝ → ℝ) (η : ℝ) :
    localTafelSlope f j η = tafelSlope (apparentAlpha f j η) f :=
  (tafelSlope_of_f_alpha ..).symm

/-- Slope of a reversible two-step current, with numerator and denominator differentiated
separately. The constant electron count drops out of the logarithmic derivative. -/
private theorem quotient_slope {N D j : ℝ → ℝ} {n f η u v : ℝ}
    (hn : n ≠ 0) (hD : D η ≠ 0) (h : ∀ x, j x = n * N x / D x)
    (hu : HasDerivAt N u η) (hv : HasDerivAt D v η) :
    localTafelSlope f j η =
      tafelSlope (1 / f * ((u * D η - N η * v) / D η ^ 2 / (N η / D η))) f := by
  have he : j = fun x => n * (N x / D x) := by
    ext x
    rw [h, mul_div_assoc]
  rw [localTafelSlope_eq_tafelSlope, he, apparentAlpha_eq_of_hasDerivAt
    ((hu.fun_div hv hD).const_mul n), mul_div_mul_left _ _ hn]

private theorem rate_deriv (k a η : ℝ) :
    HasDerivAt (fun x => k * Real.exp (a * x)) (a * (k * Real.exp (a * η))) η := by
  apply ((hasDerivAt_const_mul (x := η) a).exp.const_mul k).congr_deriv
  ring

/-- EC parameters allowing arbitrary real transfer coefficients. -/
structure UnconstrainedECParams where
  /-- Reference forward electrochemical rate coefficient. -/
  k1p0 : ℝ
  /-- Reference reverse electrochemical rate coefficient. -/
  k1m0 : ℝ
  /-- Forward chemical rate coefficient. -/
  kc : ℝ
  /-- Reverse chemical rate coefficient. -/
  kcm : ℝ
  /-- Electrochemical transfer coefficient. -/
  β1 : ℝ
  /-- Factor converting overpotential to a dimensionless bias. -/
  f : ℝ
  /-- The first forward reference rate is positive. -/
  k1p0_pos : 0 < k1p0
  /-- The first reverse reference rate is positive. -/
  k1m0_pos : 0 < k1m0
  /-- The chemical forward rate is positive. -/
  kc_pos : 0 < kc
  /-- The chemical reverse rate is positive. -/
  kcm_pos : 0 < kcm
  /-- The inverse voltage scale is positive. -/
  f_pos : 0 < f

variable (p : UnconstrainedECParams)

/-- Forward electrochemical coefficient at the applied bias. -/
def ecK1p := bvForward p.k1p0 p.β1 p.f

/-- Reverse electrochemical coefficient at the applied bias. -/
def ecK1m := bvReverse p.k1m0 p.β1 p.f

/-- The EC forward electron-transfer rate is positive. -/
theorem ecK1p_pos (η : ℝ) : 0 < ecK1p p η := bvForward_pos p.k1p0_pos _ _ _

/-- The EC reverse electron-transfer rate is positive. -/
theorem ecK1m_pos (η : ℝ) : 0 < ecK1m p η := bvReverse_pos p.k1m0_pos _ _ _

/-- Net rate of electrochemical adsorption. -/
def ecRate1 (c η θ : ℝ) := c * ecK1p p η * (1 - θ) - ecK1m p η * θ

/-- Net rate of chemical removal of the intermediate. -/
def ecRate2 (θ : ℝ) := p.kc * θ - p.kcm * (1 - θ)

/-- Steady coverage balancing both reversible steps. -/
def ecSteadyTheta (c η : ℝ) :=
  (c * ecK1p p η + p.kcm) / (c * ecK1p p η + ecK1m p η + p.kc + p.kcm)

private theorem steadyDen_pos {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < c * ecK1p p η + ecK1m p η + p.kc + p.kcm :=
  add_pos (add_pos (add_pos (mul_pos hc (ecK1p_pos p η)) (ecK1m_pos p η)) p.kc_pos) p.kcm_pos

/-- The steady EC coverage lies strictly between zero and one. -/
theorem ecSteadyTheta_mem_Ioo {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ecSteadyTheta p c η ∈ Set.Ioo 0 1 := by
  have hd := steadyDen_pos p hc η
  exact ⟨div_pos (add_pos (mul_pos hc (ecK1p_pos p η)) p.kcm_pos) hd,
    (div_lt_one hd).2 (by linarith [ecK1m_pos p η, p.kc_pos])⟩

/-- The steady EC coverage and vacancy form an interior composition. -/
theorem ecSteadyTheta_openSimplex {c : ℝ} (hc : 0 < c) (η : ℝ) :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => ecSteadyTheta p c η)) := by
  obtain ⟨hpos, hlt⟩ := ecSteadyTheta_mem_Ioo p hc η
  apply (withVacancy_open_iff _).2
  exact ⟨fun _ => hpos, by simpa [vacancy] using sub_pos.mpr hlt⟩

/-- The steady EC coverage balances formation and loss. -/
theorem ecSteadyTheta_rate_balance {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ecRate1 p c η (ecSteadyTheta p c η) = ecRate2 p (ecSteadyTheta p c η) := by
  unfold ecRate1 ecRate2 ecSteadyTheta
  field_simp [(steadyDen_pos p hc η).ne']
  ring

/-- The EC balance determines a unique coverage. -/
theorem ecSteadyTheta_unique {c η θ : ℝ} (hc : 0 < c)
    (h : ecRate1 p c η θ = ecRate2 p θ) : θ = ecSteadyTheta p c η := by
  apply (eq_div_iff (steadyDen_pos p hc η).ne').2
  unfold ecRate1 ecRate2 at h
  linarith only [h]

/-- Net electrochemical current at steady coverage. -/
def ecSteadyCurrent (c η : ℝ) := ecRate1 p c η (ecSteadyTheta p c η)

/-- Eliminate steady coverage from the EC current. -/
theorem ecSteadyCurrent_eq_closed_form {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ecSteadyCurrent p c η = (c * ecK1p p η * p.kc - ecK1m p η * p.kcm) /
      (c * ecK1p p η + ecK1m p η + p.kc + p.kcm) := by
  rw [ecSteadyCurrent, ecSteadyTheta_rate_balance p hc]
  unfold ecRate2 ecSteadyTheta
  field_simp [(steadyDen_pos p hc η).ne']
  ring

/-- EC slope from the full reversible current. -/
theorem ecSteadySlope {c : ℝ} (hc : 0 < c) (η : ℝ) :
    let a := c * ecK1p p η
    let b := ecK1m p η
    let da := c * (p.β1 * p.f * ecK1p p η)
    let db := -(1 - p.β1) * p.f * b
    let N := a * p.kc - b * p.kcm
    let D := a + b + p.kc + p.kcm
    localTafelSlope p.f (ecSteadyCurrent p c) η = tafelSlope
      (1 / p.f * (((da * p.kc - db * p.kcm) * D - N * (da + db)) / D ^ 2 / (N / D))) p.f := by
  have ha := (rate_deriv p.k1p0 (p.β1 * p.f) η).const_mul c
  have hb := rate_deriv p.k1m0 (-(1 - p.β1) * p.f) η
  exact quotient_slope (n := 1) (j := ecSteadyCurrent p c) (f := p.f) (η := η)
    (N := fun x => c * ecK1p p x * p.kc - ecK1m p x * p.kcm)
    (D := fun x => c * ecK1p p x + ecK1m p x + p.kc + p.kcm)
    one_ne_zero (steadyDen_pos p hc η).ne'
    (fun x => by rw [ecSteadyCurrent_eq_closed_form p hc, one_mul])
    ((ha.mul_const p.kc).sub (hb.mul_const p.kcm))
    (((ha.add hb).add_const p.kc).add_const p.kcm)

/-- VH parameters allowing arbitrary real transfer coefficients. -/
structure UnconstrainedVHParams where
  /-- Reference forward Volmer coefficient. -/
  k1p0 : ℝ
  /-- Reference reverse Volmer coefficient. -/
  k1m0 : ℝ
  /-- Reference forward Heyrovsky coefficient. -/
  k2p0 : ℝ
  /-- Reference reverse Heyrovsky coefficient. -/
  k2m0 : ℝ
  /-- Volmer transfer coefficient. -/
  β1 : ℝ
  /-- Heyrovsky transfer coefficient. -/
  β2 : ℝ
  /-- Inverse voltage scale. -/
  f : ℝ
  /-- The first forward reference rate is positive. -/
  k1p0_pos : 0 < k1p0
  /-- The first reverse reference rate is positive. -/
  k1m0_pos : 0 < k1m0
  /-- The forward Heyrovsky reference rate is positive. -/
  k2p0_pos : 0 < k2p0
  /-- The reverse Heyrovsky reference rate is positive. -/
  k2m0_pos : 0 < k2m0
  /-- The inverse voltage scale is positive. -/
  f_pos : 0 < f

variable (p : UnconstrainedVHParams)

/-- Forward Volmer coefficient at bias. -/
def vhK1p := bvForward p.k1p0 p.β1 p.f

/-- Reverse Volmer coefficient at bias. -/
def vhK1m := bvReverse p.k1m0 p.β1 p.f

/-- Forward Heyrovsky coefficient at bias. -/
def vhK2p := bvForward p.k2p0 p.β2 p.f

/-- Reverse Heyrovsky coefficient at bias. -/
def vhK2m := bvReverse p.k2m0 p.β2 p.f

/-- The forward Volmer rate in the VH mechanism is positive. -/
theorem vhK1p_pos (η : ℝ) : 0 < vhK1p p η := bvForward_pos p.k1p0_pos _ _ _
/-- The reverse Volmer rate in the VH mechanism is positive. -/
theorem vhK1m_pos (η : ℝ) : 0 < vhK1m p η := bvReverse_pos p.k1m0_pos _ _ _
/-- The forward Heyrovsky rate is positive. -/
theorem vhK2p_pos (η : ℝ) : 0 < vhK2p p η := bvForward_pos p.k2p0_pos _ _ _
/-- The reverse Heyrovsky rate is positive. -/
theorem vhK2m_pos (η : ℝ) : 0 < vhK2m p η := bvReverse_pos p.k2m0_pos _ _ _

/-- Differentiate the forward Volmer rate with respect to overpotential. -/
theorem hasDerivAt_vhK1p (η : ℝ) :
    HasDerivAt (vhK1p p) (p.β1 * p.f * vhK1p p η) η := rate_deriv _ _ _
/-- Differentiate the reverse Volmer rate with respect to overpotential. -/
theorem hasDerivAt_vhK1m (η : ℝ) :
    HasDerivAt (vhK1m p) (-(1 - p.β1) * p.f * vhK1m p η) η := rate_deriv _ _ _
/-- Differentiate the forward Heyrovsky rate with respect to overpotential. -/
theorem hasDerivAt_vhK2p (η : ℝ) :
    HasDerivAt (vhK2p p) (p.β2 * p.f * vhK2p p η) η := rate_deriv _ _ _
/-- Differentiate the reverse Heyrovsky rate with respect to overpotential. -/
theorem hasDerivAt_vhK2m (η : ℝ) :
    HasDerivAt (vhK2m p) (-(1 - p.β2) * p.f * vhK2m p η) η := rate_deriv _ _ _

/-- Net Volmer adsorption rate. -/
def vhRate1 (c η θ : ℝ) := c * vhK1p p η * (1 - θ) - vhK1m p η * θ

/-- Net Heyrovsky consumption rate. -/
def vhRate2 (c η θ : ℝ) := c * vhK2p p η * θ - vhK2m p η * (1 - θ)

local notation "Dirr" => fun (p : UnconstrainedVHParams) (c η : ℝ) =>
  c * vhK1p p η + vhK1m p η + c * vhK2p p η
local notation "Drev" => fun (p : UnconstrainedVHParams) (c η : ℝ) => Dirr p c η + vhK2m p η

private theorem dirr_pos {c : ℝ} (hc : 0 < c) (η : ℝ) : 0 < Dirr p c η :=
  add_pos (add_pos (mul_pos hc (vhK1p_pos p η)) (vhK1m_pos p η)) (mul_pos hc (vhK2p_pos p η))

private theorem drev_pos {c : ℝ} (hc : 0 < c) (η : ℝ) : 0 < Drev p c η :=
  add_pos (dirr_pos p hc η) (vhK2m_pos p η)

private theorem forward_numerator_pos {c : ℝ} (hc : 0 < c) (η : ℝ) :
    0 < 2 * c ^ 2 * vhK1p p η * vhK2p p η :=
  mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc)) (vhK1p_pos p η)) (vhK2p_pos p η)

/-- Steady coverage for the two reversible steps. -/
def vhSteadyTheta (c η : ℝ) := (c * vhK1p p η + vhK2m p η) / Drev p c η

/-- The steady VH coverage lies strictly between zero and one. -/
theorem vhSteadyTheta_mem_Ioo {c : ℝ} (hc : 0 < c) (η : ℝ) :
    vhSteadyTheta p c η ∈ Set.Ioo 0 1 := by
  have hD := drev_pos p hc η
  refine ⟨div_pos (add_pos (mul_pos hc (vhK1p_pos p η)) (vhK2m_pos p η)) hD,
    (div_lt_one hD).2 ?_⟩
  dsimp
  linarith only [vhK1m_pos p η, mul_pos hc (vhK2p_pos p η)]

/-- The steady VH coverage and vacancy form an interior composition. -/
theorem vhSteadyTheta_openSimplex {c : ℝ} (hc : 0 < c) (η : ℝ) :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => vhSteadyTheta p c η)) := by
  obtain ⟨hl, hu⟩ := vhSteadyTheta_mem_Ioo p hc η
  exact (withVacancy_open_iff _).2 ⟨fun _ => hl, by simpa [vacancy] using sub_pos.mpr hu⟩

private theorem balance_iff (c η θ : ℝ) :
    vhRate1 p c η θ = vhRate2 p c η θ ↔ θ * Drev p c η = c * vhK1p p η + vhK2m p η := by
  unfold vhRate1 vhRate2
  constructor <;> intro h <;> linarith only [h]

/-- Steady VH coverage balances the two electrochemical steps. -/
theorem vhSteadyTheta_rate_balance {c : ℝ} (hc : 0 < c) (η : ℝ) :
    vhRate1 p c η (vhSteadyTheta p c η) = vhRate2 p c η (vhSteadyTheta p c η) :=
  (balance_iff p ..).2 ((eq_div_iff (drev_pos p hc η).ne').1 rfl)

/-- The VH balance determines a unique coverage. -/
theorem vhSteadyTheta_unique {c : ℝ} (hc : 0 < c) (η θ : ℝ)
    (h : vhRate1 p c η θ = vhRate2 p c η θ) : θ = vhSteadyTheta p c η :=
  (eq_div_iff (drev_pos p hc η).ne').2 ((balance_iff p ..).1 h)

/-- Twice the steady net Volmer rate. -/
def vhSteadyCurrent (c η : ℝ) := 2 * vhRate1 p c η (vhSteadyTheta p c η)

/-- Eliminate steady coverage from the VH current. -/
theorem vhSteadyCurrent_eq_closed_form {c : ℝ} (hc : 0 < c) (η : ℝ) :
    vhSteadyCurrent p c η =
      2 * (c ^ 2 * vhK1p p η * vhK2p p η - vhK1m p η * vhK2m p η) / Drev p c η := by
  unfold vhSteadyCurrent vhRate1 vhSteadyTheta
  field_simp [(drev_pos p hc η).ne']
  ring

/-- VH slope includes the voltage response of both electron transfers. -/
theorem vhSteadySlope {c : ℝ} (hc : 0 < c) (η : ℝ) :
    let a := vhK1p p η
    let b := vhK1m p η
    let d := vhK2p p η
    let e := vhK2m p η
    let da := p.β1 * p.f * a
    let db := -(1 - p.β1) * p.f * b
    let dd := p.β2 * p.f * d
    let de := -(1 - p.β2) * p.f * e
    let N := c ^ 2 * a * d - b * e
    let D := Drev p c η
    let u := c ^ 2 * da * d + c ^ 2 * a * dd - (db * e + b * de)
    let v := c * da + db + c * dd + de
    localTafelSlope p.f (vhSteadyCurrent p c) η =
      tafelSlope (1 / p.f * ((u * D - N * v) / D ^ 2 / (N / D))) p.f := by
  have ha := hasDerivAt_vhK1p p η
  have hb := hasDerivAt_vhK1m p η
  have hd := hasDerivAt_vhK2p p η
  have he := hasDerivAt_vhK2m p η
  exact quotient_slope (n := 2) (η := η) (f := p.f)
    (N := fun x => c ^ 2 * vhK1p p x * vhK2p p x - vhK1m p x * vhK2m p x)
    (D := Drev p c) two_ne_zero (drev_pos p hc η).ne'
    (vhSteadyCurrent_eq_closed_form p hc)
    (((ha.const_mul (c ^ 2)).mul hd).sub (hb.mul he))
    ((((ha.const_mul c).add hb).add (hd.const_mul c)).add he)

/-- VT parameters allowing arbitrary real transfer coefficients. -/
structure UnconstrainedVTParams where
  /-- Reference forward Volmer coefficient. -/
  k1p0 : ℝ
  /-- Reference reverse Volmer coefficient. -/
  k1m0 : ℝ
  /-- Tafel recombination coefficient. -/
  kT : ℝ
  /-- Volmer transfer coefficient. -/
  β1 : ℝ
  /-- Inverse voltage scale. -/
  f : ℝ
  /-- The first forward reference rate is positive. -/
  k1p0_pos : 0 < k1p0
  /-- The first reverse reference rate is positive. -/
  k1m0_pos : 0 < k1m0
  /-- Recombination has a positive rate coefficient. -/
  kT_pos : 0 < kT
  /-- The inverse voltage scale is positive. -/
  f_pos : 0 < f

/-- Forward Volmer rate coefficient. -/
def vtK1p (p : UnconstrainedVTParams) := bvForward p.k1p0 p.β1 p.f

/-- Reverse Volmer rate coefficient. -/
def vtK1m (p : UnconstrainedVTParams) := bvReverse p.k1m0 p.β1 p.f

/-- Net adsorption minus consumption of two adsorbates per recombination. -/
def vtBalanceResidual (p : UnconstrainedVTParams) (c η θ : ℝ) : ℝ :=
  c * vtK1p p η * (1 - θ) - vtK1m p η * θ - 2 * p.kT * θ ^ 2

/-- Physical quadratic root of the steady coverage balance. -/
def vtSteadyTheta (p : UnconstrainedVTParams) (c η : ℝ) : ℝ :=
  let a := c * vtK1p p η
  let b := vtK1m p η
  2 * a / ((a + b) + Real.sqrt ((a + b) ^ 2 + 8 * p.kT * a))

/-- Twice the recombination rate at steady coverage. -/
def vtSteadyCurrent (p : UnconstrainedVTParams) (c η : ℝ) : ℝ :=
  2 * p.kT * (vtSteadyTheta p c η) ^ 2

private theorem forward_pos (p : UnconstrainedVTParams) (η : ℝ) : 0 < vtK1p p η :=
  bvForward_pos p.k1p0_pos _ _ _

private theorem reverse_pos (p : UnconstrainedVTParams) (η : ℝ) : 0 < vtK1m p η :=
  bvReverse_pos p.k1m0_pos _ _ _

variable (p : UnconstrainedVTParams) {c : ℝ} (hc : 0 < c) (η : ℝ)

private theorem quadratic_root {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    let t := 2 * a / (a + b + Real.sqrt ((a + b) ^ 2 + 8 * k * a))
    0 < t ∧ a * (1 - t) - b * t - 2 * k * t ^ 2 = 0 := by
  let s := Real.sqrt ((a + b) ^ 2 + 8 * k * a)
  have hs : s ^ 2 = (a + b) ^ 2 + 8 * k * a := Real.sq_sqrt (by positivity)
  have hden : 0 < a + b + s := add_pos_of_pos_of_nonneg (add_pos ha hb) (Real.sqrt_nonneg _)
  dsimp only
  change 0 < 2 * a / (a + b + s) ∧ _
  refine ⟨div_pos (by positivity) hden, ?_⟩
  change a * (1 - 2 * a / (a + b + s)) - b * (2 * a / (a + b + s)) -
    2 * k * (2 * a / (a + b + s)) ^ 2 = 0
  field_simp [hden.ne']
  linear_combination a * hs

include hc

/-- The steady VT coverage satisfies the recombination balance. -/
theorem vtSteadyTheta_solves_balance :
    vtBalanceResidual p c η (vtSteadyTheta p c η) = 0 :=
  (quadratic_root (mul_pos hc (forward_pos p η)) (reverse_pos p η) p.kT_pos).2

/-- The steady VT coverage lies strictly between zero and one. -/
theorem vtSteadyTheta_mem_Ioo : vtSteadyTheta p c η ∈ Set.Ioo 0 1 := by
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have ht : 0 < vtSteadyTheta p c η := (quadratic_root ha hb p.kT_pos).1
  have he := vtSteadyTheta_solves_balance p hc η
  unfold vtBalanceResidual at he
  refine ⟨ht, ?_⟩
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h),
    mul_pos hb ht, mul_nonneg (by linarith [p.kT_pos] :
        0 ≤ 2 * p.kT) (sq_nonneg (vtSteadyTheta p c η))]

/-- The steady VT coverage and vacancy form an interior composition. -/
theorem vtSteadyTheta_openSimplex :
    OpenSimplex (Option (Fin 1)) (withVacancy (fun _ : Fin 1 => vtSteadyTheta p c η)) := by
  obtain ⟨hl, hu⟩ := vtSteadyTheta_mem_Ioo p hc η
  apply (withVacancy_open_iff _).2
  exact ⟨fun _ => hl, by simpa [vacancy] using sub_pos.mpr hu⟩

/-- The physical VT balance has a unique coverage. -/
theorem vtSteadyTheta_unique {θ : ℝ} (hθ : 0 ≤ θ) (hbal : vtBalanceResidual p c η θ = 0) :
    θ = vtSteadyTheta p c η := by
  have he := vtSteadyTheta_solves_balance p hc η
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have ht := (vtSteadyTheta_mem_Ioo p hc η).1
  have hk := p.kT_pos
  unfold vtBalanceResidual at he hbal
  have h : (θ - vtSteadyTheta p c η) *
      (c * vtK1p p η + vtK1m p η + 2 * p.kT * (θ + vtSteadyTheta p c η)) = 0 := by
    linear_combination he - hbal
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

/-- The steady VT current is positive. -/
theorem vtSteadyCurrent_pos : 0 < vtSteadyCurrent p c η :=
  mul_pos (mul_pos (by norm_num) p.kT_pos) (pow_pos (vtSteadyTheta_mem_Ioo p hc η).1 _)

omit hc

private theorem hasDerivAt_forward :
    HasDerivAt (fun x => c * vtK1p p x) (p.β1 * p.f * (c * vtK1p p η)) η := by
  apply (((hasDerivAt_const_mul (x := η)
    (p.β1 * p.f)).exp.const_mul p.k1p0).const_mul c).congr_deriv
  unfold vtK1p bvForward
  ring

private theorem hasDerivAt_reverse : HasDerivAt (vtK1m p) (-(1 - p.β1) * p.f * vtK1m p η) η := by
  apply ((hasDerivAt_const_mul (x := η) (-(1 - p.β1) * p.f)).exp.const_mul p.k1m0).congr_deriv
  unfold vtK1m bvReverse
  ring

include hc

/-- Differentiate the physical VT coverage branch. -/
theorem hasDerivAt_vtSteadyTheta :
    let θ := vtSteadyTheta p c η
    HasDerivAt (vtSteadyTheta p c)
      (p.f * (p.β1 * c * vtK1p p η * (1 - θ) + (1 - p.β1) * vtK1m p η * θ) /
        (4 * p.kT * θ + c * vtK1p p η + vtK1m p η)) η := by
  dsimp only
  let t := vtSteadyTheta p c
  let a := fun x => c * vtK1p p x
  let b := vtK1m p
  have ha := hasDerivAt_forward (c := c) p η
  have hb := hasDerivAt_reverse p η
  have hA : 0 < a η := mul_pos hc (forward_pos p η)
  have hB : 0 < b η := reverse_pos p η
  have hk := p.kT_pos
  have ht : 0 < t η := (vtSteadyTheta_mem_Ioo p hc η).1
  have hd : DifferentiableAt ℝ t η := by
    have hsum : DifferentiableAt ℝ (fun x => a x + b x) η :=
      ha.differentiableAt.add hb.differentiableAt
    have hdisc := (hsum.pow 2).add (ha.differentiableAt.const_mul (8 * p.kT))
    apply (ha.differentiableAt.const_mul 2).div (hsum.add (hdisc.sqrt ?_)) ?_
    · change (a η + b η) ^ 2 + 8 * p.kT * a η ≠ 0
      positivity
    · change a η + b η + Real.sqrt _ ≠ 0
      positivity
  have hres := (((ha.mul (hd.hasDerivAt.const_sub 1)).sub (hb.mul hd.hasDerivAt)).sub
    ((hd.hasDerivAt.pow 2).const_mul (2 * p.kT)))
  have hzero : (fun x => a x * (1 - t x) - b x * t x - 2 * p.kT * t x ^ 2) = fun _ => 0 :=
    funext (vtSteadyTheta_solves_balance p hc)
  change HasDerivAt (fun x => a x * (1 - t x) - b x * t x - 2 * p.kT * t x ^ 2) _ η at hres
  rw [hzero] at hres
  have he := hres.unique (hasDerivAt_const η (0 : ℝ))
  apply hd.hasDerivAt.congr_deriv
  apply (eq_div_iff (show 4 * p.kT * t η + a η + b η ≠ 0 by positivity)).2
  dsimp only [t, a, b] at *
  linear_combination -he

/-- Express the apparent VT transfer coefficient in terms of steady coverage. -/
theorem apparentAlpha_vtSteadyCurrent :
    let θ := vtSteadyTheta p c η
    apparentAlpha p.f (vtSteadyCurrent p c) η =
      2 * (p.β1 * c * vtK1p p η * (1 - θ) + (1 - p.β1) * vtK1m p η * θ) /
        (θ * (4 * p.kT * θ + c * vtK1p p η + vtK1m p η)) := by
  dsimp only
  have ht := hasDerivAt_vtSteadyTheta p hc η
  have h := (ht.pow 2).const_mul (2 * p.kT)
  have hθ := (vtSteadyTheta_mem_Ioo p hc η).1
  have ha := mul_pos hc (forward_pos p η)
  have hb := reverse_pos p η
  have hk := p.kT_pos
  have hf := p.f_pos
  change HasDerivAt (vtSteadyCurrent p c) _ η at h
  rw [apparentAlpha_eq_of_hasDerivAt h, vtSteadyCurrent]
  field_simp
  ring

omit hc

/-- VT slope from implicit differentiation of the positive quadratic root. -/
theorem vtSteadySlope (hc : 0 < c) :
    let θ := vtSteadyTheta p c η
    localTafelSlope p.f (vtSteadyCurrent p c) η =
      tafelSlope (2 * (p.β1 * c * vtK1p p η * (1 - θ) + (1 - p.β1) * vtK1m p η * θ) /
        (θ * (4 * p.kT * θ + c * vtK1p p η + vtK1m p η))) p.f := by
  rw [localTafelSlope_eq_tafelSlope, apparentAlpha_vtSteadyCurrent p hc]

open UnconstrainedObserver

/-- Forget the EC transfer-coefficient bounds, retaining all kinetic data. -/
def _root_.Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ECParams.toUnconstrained
    (p : ECModel.ECParams) : UnconstrainedECParams :=
  ⟨p.k1p0, p.k1m0, p.kc, p.kcm, p.β1,
    p.f, p.k1p0_pos, p.k1m0_pos, p.kc_pos, p.kcm_pos, p.f_pos⟩

/-- Forget the additional constraints on EC parameters. -/
instance _root_.Chemlib.Electrochemistry.TafelIdentifiability.instCoeECParamsUnconstrainedECParams :
    Coe ECModel.ECParams UnconstrainedECParams := ⟨ECModel.ECParams.toUnconstrained⟩

/-- The original EC current is preserved pointwise. -/
theorem
    _root_.Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ECParams.current_toUnconstrained
    (p : ECModel.ECParams) (c η : ℝ) :
    UnconstrainedObserver.ecSteadyCurrent p.toUnconstrained c η =
      ECModel.ecSteadyCurrent p c η := rfl

/-- Forget the VH transfer-coefficient bounds, retaining all kinetic data. -/
def _root_.Chemlib.Electrochemistry.TafelIdentifiability.VHModel.VHParams.toUnconstrained
    (p : VHModel.VHParams) : UnconstrainedVHParams :=
  ⟨p.k1p0, p.k1m0, p.k2p0, p.k2m0, p.β1,
    p.β2, p.f, p.k1p0_pos, p.k1m0_pos, p.k2p0_pos, p.k2m0_pos, p.f_pos⟩

/-- Forget the additional constraints on VH parameters. -/
instance _root_.Chemlib.Electrochemistry.TafelIdentifiability.instCoeVHParamsUnconstrainedVHParams :
    Coe VHModel.VHParams UnconstrainedVHParams := ⟨VHModel.VHParams.toUnconstrained⟩

/-- The original VH current is preserved pointwise. -/
theorem
    _root_.Chemlib.Electrochemistry.TafelIdentifiability.VHModel.VHParams.current_toUnconstrained
    (p : VHModel.VHParams) (c η : ℝ) :
    UnconstrainedObserver.vhSteadyCurrent p.toUnconstrained c η =
      VHModel.vhSteadyCurrent p c η := rfl

/-- Forget the VT transfer-coefficient bounds, retaining all kinetic data. -/
def _root_.Chemlib.Electrochemistry.TafelIdentifiability.VTModel.VTParams.toUnconstrained
    (p : VTModel.VTParams) : UnconstrainedVTParams :=
  ⟨p.k1p0, p.k1m0, p.kT, p.β1, p.f,
    p.k1p0_pos, p.k1m0_pos, p.kT_pos, p.f_pos⟩

/-- Forget the additional constraints on VT parameters. -/
instance _root_.Chemlib.Electrochemistry.TafelIdentifiability.instCoeVTParamsUnconstrainedVTParams :
    Coe VTModel.VTParams UnconstrainedVTParams := ⟨VTModel.VTParams.toUnconstrained⟩

/-- The original VT current is preserved pointwise. -/
theorem
    _root_.Chemlib.Electrochemistry.TafelIdentifiability.VTModel.VTParams.current_toUnconstrained
    (p : VTModel.VTParams) (c η : ℝ) :
    UnconstrainedObserver.vtSteadyCurrent p.toUnconstrained c η =
      VTModel.vtSteadyCurrent p c η := rfl

section UnconstrainedObserver_Second

variable {n : ℕ}

/-- Natural log of positive dimensionless flux as a function of scaled potential and
log activities. A reference flux changes only the intercept. -/
abbrev LogFluxKernel (n : ℕ) := (Fin n → ℝ) → ℝ

/-- Experimental operating window in the same coordinates as the log flux. -/
structure ResponseBox (n : ℕ) where
  /-- Lower control bounds. -/
  lower : Fin n → ℝ
  /-- Upper control bounds. -/
  upper : Fin n → ℝ
  /-- Each lower response bound is at most its upper bound. -/
  ordered : lower ≤ upper

/-- Directional curvature, including cross terms between distinct controls. -/
def hessianQuad (K : LogFluxKernel n) (x v : Fin n → ℝ) : ℝ := fderiv ℝ (fderiv ℝ K) x v v

/-- Voltage or concentration response along a specified experimental path. -/
theorem logFlux_response {K : LogFluxKernel n} {x : Fin n → ℝ}
    (hd : DifferentiableAt ℝ K x) (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => K (x + t • v)) (fderiv ℝ K x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

/-- Directional change in the local response along a straight sweep. -/
theorem hessianQuad_response {K : LogFluxKernel n} {x : Fin n → ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ K) x) (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ K (x + t • v) v) (hessianQuad K x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have ht := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  simpa [Function.comp_def, hessianQuad] using ht.clm_apply (hasDerivAt_const (0 : ℝ) v)

/-- A linear perturbation stays in the box throughout the sweep. -/
theorem ResponseBox.sweep (B : ResponseBox n) {x y : Fin n → ℝ}
    (hx : x ∈ Set.Icc B.lower B.upper) (hy : y ∈ Set.Icc B.lower B.upper)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    a • x + b • y ∈ Set.Icc B.lower B.upper := by
  constructor <;> intro i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linarith [congrArg (· * B.lower i) hs,
      mul_le_mul_of_nonneg_left (hx.1 i) ha, mul_le_mul_of_nonneg_left (hy.1 i) hb]
  · linarith [congrArg (· * B.upper i) hs,
      mul_le_mul_of_nonneg_left (hx.2 i) ha, mul_le_mul_of_nonneg_left (hy.2 i) hb]

/-- Serial irreversible steps with log-linear rates in independent controls. -/
structure ReactantCycleParams (m n : ℕ) where
  /-- Step rates at the reference operating point. -/
  prefactor : Fin m → ℝ
  /-- All cycle prefactors are positive. -/
  positive : ∀ i, 0 < prefactor i
  /-- Stepwise log-rate derivatives with respect to the controls. -/
  response : Fin m → (Fin n → ℝ) →L[ℝ] ℝ

/-- The log turnover equals minus the log of the total mean residence time. -/
def ReactantCycleParams.kernel {m : ℕ} (p : ReactantCycleParams m n) : LogFluxKernel n :=
  fun x => -Real.log (∑ i, Real.exp (-p.response i x) / p.prefactor i)

/-- Residence-time weights determine the observed first derivative. -/
theorem ReactantCycleParams.response_eq {m : ℕ} [NeZero m] (p : ReactantCycleParams m n)
    (x v : Fin n → ℝ) :
    let w := fun i => Real.exp (-p.response i x) / p.prefactor i
    HasDerivAt (fun t : ℝ => p.kernel (x + t • v))
      ((∑ i, w i * p.response i v) / ∑ i, w i) 0 := by
  let w := fun i => Real.exp (-p.response i x) / p.prefactor i
  have hp : 0 < ∑ i, w i := Finset.sum_pos
    (fun i _ => div_pos (Real.exp_pos _) (p.positive i)) Finset.univ_nonempty
  have h (i : Fin m) : HasDerivAt
      (fun t : ℝ => Real.exp (-p.response i (x + t • v)) / p.prefactor i)
      (-(w i * p.response i v)) 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    apply ((((hasDerivAt_id' (0 : ℝ)).mul_const (p.response i v)).const_add
      (p.response i x)).neg.exp.div_const (p.prefactor i)).congr_deriv
    simp [w, div_mul_eq_mul_div, neg_div]
  have ht := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  apply (ht.log (by simpa [w] using hp.ne')).neg.congr_deriv
  simp [w, Finset.sum_neg_distrib, neg_div]

/-- Average resistive power for rectangular pulses. Each cycle also dissipates a specified
switching energy in the resistance, for instance during capacitive charging. -/
def pulsedOhmicLoss (Rohm peak duty frequency switchingEnergy : ℝ) : ℝ :=
  duty * Rohm * peak ^ 2 + frequency * switchingEnergy

/-- Useful chemical power divided by total power in the two-loss model. -/
def pulsedEnergyEfficiency (useful Rohm peak duty frequency switchingEnergy : ℝ) : ℝ :=
  useful / (useful + pulsedOhmicLoss Rohm peak duty frequency switchingEnergy)

/-- The additional pulse loss equals the frequency increment times the pulse energy. -/
theorem pulsedOhmicLoss_increment (Rohm I d f E δ : ℝ) :
    pulsedOhmicLoss Rohm I d (f + δ) E = pulsedOhmicLoss Rohm I d f E + δ * E := by
  unfold pulsedOhmicLoss
  ring

/-- Increasing pulse frequency strictly lowers energy efficiency under positive losses. -/
theorem pulsedEnergyEfficiency_strictAnti {P Rohm I d E : ℝ}
    (hp : 0 < P) (hr : 0 ≤ Rohm) (hd : 0 ≤ d) (he : 0 < E) :
    StrictAntiOn (fun f => pulsedEnergyEfficiency P Rohm I d f E) (Set.Ici 0) := by
  intro f hf g _ h
  change 0 ≤ f at hf
  unfold pulsedEnergyEfficiency pulsedOhmicLoss
  exact div_lt_div_of_pos_left hp (by positivity)
    (by gcongr)

open Chemlib.Foundations.Units

/-- Local overpotential increment for a dimensionless number of decades. -/
def overpotentialShift (f : Quantity (-ElectricPotential)) (α decades : ℝ) :
    Quantity ElectricPotential := (decades / α) • decadeVoltageQ f

/-- Evaluate the voltage shift in coherent units. -/
theorem overpotentialShift_value (f : Quantity (-ElectricPotential)) (α decades : ℝ) :
    (overpotentialShift f α decades).value = decades * tafelSlope α f.value := by
  change decades / α * (decadeVoltageQ f).value = _
  rw [decadeVoltageQ_value, tafelSlope_eq_decade_div, decadeVoltage, div_mul_eq_mul_div,
    mul_div_assoc]

/-- Cycle-averaged power dissipated by the pulses. -/
def pulsePower (Rohm : Quantity (ElectricPotential - base .current)) (I : Quantity (base .current))
    (d : ℝ) (f : Quantity Frequency) (E : Quantity Energy) : Quantity Power :=
  d • Quantity.cast (by dim_eq) (Rohm * I * I) + Quantity.cast (by dim_eq) (f * E)

/-- Evaluate the pulse power in coherent units. -/
theorem pulsePower_value (Rohm : Quantity (ElectricPotential - base .current))
    (I : Quantity (base .current)) (d : ℝ) (f : Quantity Frequency) (E : Quantity Energy) :
    (pulsePower Rohm I d f E).value = pulsedOhmicLoss Rohm.value I.value d f.value E.value := by
  change d * (Rohm.value * I.value * I.value) + f.value * E.value = _
  unfold pulsedOhmicLoss
  ring

end UnconstrainedObserver_Second

end UnconstrainedObserver

open Chemlib.Foundations

open TafelIdentifiability.Foundations Chemlib.Electrochemistry.TafelKinetics

/-- For unrestricted kinetics, the voltage readout yields the original decade slope. -/
theorem readout_decade_slope {A : Type*} [LinearTransportLaw A] (a : A)
    (ha : 0 < LinearTransportLaw.L a) {j : ℝ → ℝ} {d v : ℝ} (f : ℝ)
    (hd : HasDerivAt j d v) (hp : 0 < j v) :
    localTafelSlope f (fun x => LinearTransportLaw.J a (j x)) v =
      tafelSlope (apparentAlpha f j v) f := by
  rw [UnconstrainedObserver.localTafelSlope_eq_tafelSlope, apparentAlpha_readout a ha hd hp]

end

end Chemlib.Electrochemistry.TafelIdentifiability

noncomputable section

namespace Chemlib.Electrochemistry.ElectrochemicalSystemsSynthesis

open TafelIdentifiability UnconstrainedObserver TafelKinetics Chemlib.Kinetics

/-- The intrinsic branch ratio excludes concentrations and surface occupancies. -/
@[instance_reducible] def transferBranches {M : Type*} (kp km β f : M → ℝ)
    (hp : ∀ p, 0 < kp p) (hm : ∀ p, 0 < km p) : ReversibleInterface M ℝ where
  domain _ := Set.univ
  fwd p := bvForward (kp p) (β p) (f p)
  rev p := bvReverse (km p) (β p) (f p)
  affinity p η := Real.log (kp p / km p) + f p * η
  fwd_pos p η _ := bvForward_pos (hp p) _ _ η
  rev_pos p η _ := bvReverse_pos (hm p) _ _ η
  ratio p η _ := by rw [bv_ratio, Real.exp_add, Real.exp_log (div_pos (hp p) (hm p))]

end Chemlib.Electrochemistry.ElectrochemicalSystemsSynthesis

end
