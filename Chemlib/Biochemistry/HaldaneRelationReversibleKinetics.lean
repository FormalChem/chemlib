/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Kinetics.DetailedBalance
public import Chemlib.Kinetics.MassAction
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Foundations.StoichiometricSystemInterface
public import Chemlib.Foundations.QuantityBridge

/-!
# The Haldane relation for reversible enzyme kinetics

## Physical scope

One enzyme interconverts a single substrate and product through one bound complex.
The rate law uses positive velocities and Michaelis constants with nonnegative concentrations.
With positive maximal velocities and positive substrate and product concentrations,
zero flux fixes the product-to-substrate ratio at `Vf * Kp / (Vr * Ks)`.

The microscopic reduction assumes conservation of total enzyme and a stationary
complex concentration. It does not establish convergence to that regime.
The chemical equilibrium comparison additionally assumes equal ideal chemical
potentials at zero flux, using activities relative to the standard state.
-/

@[expose] public section

namespace Chemlib.Biochemistry.HaldaneRelationReversibleKinetics

noncomputable section

/-- Reversible one-substrate one-product rate law. -/
noncomputable def reversibleRate (Vf Vr Ks Kp S P : ℝ) : ℝ :=
  (Vf * S / Ks - Vr * P / Kp) / (1 + S / Ks + P / Kp)

/-- Thermodynamic equilibrium ratio implied by the kinetic constants. -/
noncomputable def equilibriumRatio (Vf Vr Ks Kp : ℝ) : ℝ := Vf * Kp / (Vr * Ks)

/-- Specificity constant `V / K`. -/
noncomputable def specificity (V K : ℝ) : ℝ := V / K

/-- Common denominator of the reversible rate law. -/
noncomputable def denominator (Ks Kp S P : ℝ) : ℝ := 1 + S / Ks + P / Kp

/-- Equilibrium constant of the two-step mechanism from the four elementary rate constants. -/
noncomputable def elementaryKeq (k₁ km₁ k₂ km₂ : ℝ) : ℝ := (k₁ * k₂) / (km₁ * km₂)

/-- Michaelis constant for substrate, `(k_{-1} + k_2) / k_1`. -/
noncomputable def microscopicKs (k₁ km₁ k₂ : ℝ) : ℝ := (km₁ + k₂) / k₁

/-- Michaelis constant for product, `(k_{-1} + k_2) / k_{-2}`. -/
noncomputable def microscopicKp (km₁ k₂ km₂ : ℝ) : ℝ := (km₁ + k₂) / km₂

/-- Forward maximal velocity `k_2 E_t`. -/
noncomputable def microscopicVf (k₂ Et : ℝ) : ℝ := k₂ * Et

/-- Reverse maximal velocity `k_{-1} E_t`. -/
noncomputable def microscopicVr (km₁ Et : ℝ) : ℝ := km₁ * Et

/-- Clearing the positive Michaelis constants gives a positive common denominator. -/
theorem rateLaw_eq_ratio {Vf Vr Ks Kp S P : ℝ} (_hVf : 0 < Vf) (_hVr : 0 < Vr)
    (hKs : 0 < Ks) (hKp : 0 < Kp) (_hS : 0 ≤ S) (_hP : 0 ≤ P) :
    reversibleRate Vf Vr Ks Kp S P = (Vf * S * Kp - Vr * P * Ks) / (Ks * Kp + S * Kp + P * Ks) := by
  unfold reversibleRate
  rw [← mul_div_mul_right _ _ (mul_ne_zero hKs.ne' hKp.ne')]
  congr 1 <;> field_simp

/-- Nonnegative concentrations make the rate denominator positive. -/
theorem denominator_pos {Ks Kp S P : ℝ} (hKs : 0 < Ks) (hKp : 0 < Kp) (hS : 0 ≤ S) (hP : 0 ≤ P) :
    0 < denominator Ks Kp S P := by
  unfold denominator
  positivity

/-- Flux vanishes exactly when the forward and reverse terms agree. -/
theorem reversibleRate_eq_zero_iff {Vf Vr Ks Kp S P : ℝ} (_hVf : 0 < Vf) (_hVr : 0 < Vr)
    (hKs : 0 < Ks) (hKp : 0 < Kp)
    (hS : 0 ≤ S) (hP : 0 ≤ P) :
    reversibleRate Vf Vr Ks Kp S P = 0 ↔ Vf * S / Ks = Vr * P / Kp := by
  change (_ / denominator Ks Kp S P = 0) ↔ _
  rw [div_eq_zero_iff, or_iff_left (denominator_pos hKs hKp hS hP).ne', sub_eq_zero]

/-- Positive kinetic constants give a positive equilibrium ratio. -/
theorem equilibriumRatio_pos {Vf Vr Ks Kp : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) : 0 < equilibriumRatio Vf Vr Ks Kp := by
  exact div_pos (mul_pos hVf hKp) (mul_pos hVr hKs)

/-- The equilibrium ratio is the quotient of the two positive specificities. -/
theorem haldane_relation {Vf Vr Ks Kp : ℝ}
    (_hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks) (hKp : 0 < Kp) :
    equilibriumRatio Vf Vr Ks Kp = specificity Vf Ks / specificity Vr Kp := by
  unfold equilibriumRatio specificity
  field_simp

/-- Detailed balance at positive concentrations fixes the product to substrate ratio. -/
theorem detailedBalance_forces_Keq {k₁ km₁ k₂ km₂ S P E ES : ℝ} (h₁ : 0 < k₁) (hm₁ : 0 < km₁)
    (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hS : 0 < S) (hP : 0 < P) (hE : 0 < E) (hES : 0 < ES)
    (hb₁ : k₁ * S * E = km₁ * ES) (hb₂ : k₂ * ES = km₂ * E * P) :
    P / S = elementaryKeq k₁ km₁ k₂ km₂ := by
  have hflux : (k₁ * S * E) / (km₁ * ES) = (km₂ * E * P) / (k₂ * ES) := by
    rw [← hb₁, hb₂, div_self (mul_pos (mul_pos h₁ hS) hE).ne',
      div_self (mul_pos (mul_pos hm₂ hE) hP).ne']
  have hcross := (div_eq_div_iff (mul_pos hm₁ hES).ne' (mul_pos h₂ hES).ne').mp hflux
  apply (div_eq_div_iff hS.ne' (mul_pos hm₁ hm₂).ne').2
  apply mul_right_cancel₀ (mul_pos hE hES).ne'
  linear_combination -hcross

/-- Detailed balance identifies the concentration ratio with the specificity ratio. -/
theorem haldane_necessary {k₁ km₁ k₂ km₂ Et S P E ES : ℝ} (h₁ : 0 < k₁) (hm₁ : 0 < km₁)
    (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hEt : 0 < Et) (hS : 0 < S) (hP : 0 < P)
    (hE : 0 < E) (hES : 0 < ES) (hb₁ : k₁ * S * E = km₁ * ES) (hb₂ : k₂ * ES = km₂ * E * P) :
    P / S = specificity (microscopicVf k₂ Et) (microscopicKs k₁ km₁ k₂) /
        specificity (microscopicVr km₁ Et) (microscopicKp km₁ k₂ km₂) := by
  rw [detailedBalance_forces_Keq h₁ hm₁ h₂ hm₂ hS hP hE hES hb₁ hb₂]
  unfold elementaryKeq specificity microscopicVf microscopicVr microscopicKs microscopicKp
  field_simp [h₁.ne', hm₁.ne', hm₂.ne', hEt.ne', (add_pos hm₁ h₂).ne']

/-- The rate increases strictly with substrate concentration. -/
theorem rate_strictMonoOn_S {Vf Vr Ks Kp P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) (hP : 0 ≤ P) :
    StrictMonoOn (fun S => reversibleRate Vf Vr Ks Kp S P) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply (div_lt_div_iff₀ (denominator_pos hKs hKp hx hP) (denominator_pos hKs hKp hy hP)).2
  unfold denominator
  have hinc : 0 < (y - x) / Ks * (Vf + (Vf + Vr) * (P / Kp)) := by positivity
  linarith only [show (Vf * y / Ks - Vr * P / Kp) * (1 + x / Ks + P / Kp) -
      (Vf * x / Ks - Vr * P / Kp) * (1 + y / Ks + P / Kp) =
      (y - x) / Ks * (Vf + (Vf + Vr) * (P / Kp)) by ring, hinc]

/-- The rate decreases strictly with product concentration. -/
theorem rate_strictAntiOn_P {Vf Vr Ks Kp S : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) (hS : 0 ≤ S) :
    StrictAntiOn (fun P => reversibleRate Vf Vr Ks Kp S P) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hswap (p : ℝ) : reversibleRate Vf Vr Ks Kp S p = -reversibleRate Vr Vf Kp Ks p S := by
    unfold reversibleRate
    rw [← neg_div, neg_sub]
    congr 1
    ring
  change reversibleRate Vf Vr Ks Kp S y < reversibleRate Vf Vr Ks Kp S x
  rw [hswap y, hswap x, neg_lt_neg_iff]
  exact rate_strictMonoOn_S hVr hVf hKp hKs hS hx hy hxy

/-- The forward maximal velocity bounds the net rate from above. -/
theorem rate_le_Vf {Vf Vr Ks Kp S P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks)
    (hKp : 0 < Kp) (hS : 0 ≤ S) (hP : 0 ≤ P) :
    reversibleRate Vf Vr Ks Kp S P ≤ Vf := by
  apply (div_le_iff₀ (denominator_pos hKs hKp hS hP)).2
  unfold denominator
  have hgap : 0 ≤ Vf + (Vf + Vr) * (P / Kp) := by positivity
  linarith only [show Vf * (1 + S / Ks + P / Kp) - (Vf * S / Ks - Vr * P / Kp) =
      Vf + (Vf + Vr) * (P / Kp) by ring, hgap]

/-- Common positive rescaling of both velocities preserves the equilibrium ratio. -/
theorem rate_scale_invariant {Vf Vr Ks Kp lam : ℝ} (hlam : 0 < lam)
    (_hVf : 0 < Vf) (_hVr : 0 < Vr) (_hKs : 0 < Ks) (_hKp : 0 < Kp) :
    equilibriumRatio (lam * Vf) (lam * Vr) Ks Kp = equilibriumRatio Vf Vr Ks Kp := by
  unfold equilibriumRatio
  simpa only [mul_assoc] using mul_div_mul_left (Vf * Kp) (Vr * Ks) hlam.ne'

/-- Reversing the reaction inverts the positive equilibrium ratio. -/
theorem haldane_reverse {Vf Vr Ks Kp : ℝ}
    (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks) (hKp : 0 < Kp) :
    equilibriumRatio Vf Vr Ks Kp = 1 / equilibriumRatio Vr Vf Kp Ks := by
  unfold equilibriumRatio
  field_simp

/-- The reverse-to-forward flux ratio equals the concentration ratio relative to equilibrium. -/
private theorem fluxRatio_eq {Vf Vr Ks Kp S P : ℝ}
    (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks) (hKp : 0 < Kp)
    (hS : 0 < S) (_hP : 0 < P) :
    (Vr * P / Kp) / (Vf * S / Ks) = (P / S) / equilibriumRatio Vf Vr Ks Kp := by
  unfold equilibriumRatio
  field_simp

/-- Flux is positive exactly below the equilibrium concentration ratio. -/
theorem rate_sign_iff_below_equilibrium {Vf Vr Ks Kp S P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr)
    (hKs : 0 < Ks) (hKp : 0 < Kp) (hS : 0 < S) (hP : 0 < P) :
    0 < reversibleRate Vf Vr Ks Kp S P ↔ P / S < equilibriumRatio Vf Vr Ks Kp := by
  change (0 < _ / denominator Ks Kp S P) ↔ _
  rw [div_pos_iff_of_pos_right (denominator_pos hKs hKp hS.le hP.le), sub_pos,
    ← div_lt_one (div_pos (mul_pos hVf hS) hKs),
    fluxRatio_eq hVf hVr hKs hKp hS hP,
    div_lt_one (equilibriumRatio_pos hVf hVr hKs hKp)]

/-- Zero flux characterizes the equilibrium ratio for positive concentrations. -/
theorem rate_eq_zero_iff_product_ratio {Vf Vr Ks Kp S P : ℝ} (hVf : 0 < Vf) (hVr : 0 < Vr)
    (hKs : 0 < Ks) (hKp : 0 < Kp) (hS : 0 < S) (hP : 0 < P) :
    reversibleRate Vf Vr Ks Kp S P = 0 ↔ P / S = equilibriumRatio Vf Vr Ks Kp := by
  rw [reversibleRate_eq_zero_iff hVf hVr hKs hKp hS.le hP.le, eq_comm (a := Vf * S / Ks),
    ← div_eq_one_iff_eq (div_pos (mul_pos hVf hS) hKs).ne',
    fluxRatio_eq hVf hVr hKs hKp hS hP,
    div_eq_one_iff_eq (equilibriumRatio_pos hVf hVr hKs hKp).ne']

/-- Positive velocity and Michaelis constant give positive specificity. -/
theorem specificity_pos {V K : ℝ} (hV : 0 < V) (hK : 0 < K) : 0 < specificity V K := by
  exact div_pos hV hK

/-! ### Mass action for the two reversible elementary steps -/

local notation "spS" => (⟨0, by decide⟩ : Fin 4)
local notation "spP" => (⟨1, by decide⟩ : Fin 4)
local notation "spE" => (⟨2, by decide⟩ : Fin 4)
local notation "spES" => (⟨3, by decide⟩ : Fin 4)

/-- Species are ordered S, P, E, ES. The complexes are E + S, ES, E + P,
and the four channels are binding, dissociation, product release and product binding. -/
def enzymeNetwork : Chemlib.Kinetics.ReactionNetwork (Fin 4) (Fin 3) (Fin 4) where
  complexVec := ![![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 1, 0]]
  source := ![0, 1, 1, 2]
  target := ![1, 0, 2, 1]

/-- Each elementary channel is paired with its reverse. -/
def enzymeRev : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Forward and reverse rate constants for substrate binding, then product release. -/
def enzymeRates (k₁ km₁ k₂ km₂ : ℝ) : Chemlib.Kinetics.Rates (Fin 4) := ![k₁, km₁, k₂, km₂]

/-- Forward and reverse fluxes for substrate binding (true) and product release (false). -/
def enzymePositiveKinetics {k₁ km₁ k₂ km₂ : ℝ}
    (h₁ : 0 < k₁) (hm₁ : 0 < km₁) (h₂ : 0 < k₂) (hm₂ : 0 < km₂) :
    Chemlib.Thermodynamics.PositiveKinetics (Fin 4) Bool where
  domain := {x | Chemlib.Kinetics.IsPos x}
  forward r x := if r then k₁ * x spS * x spE else k₂ * x spES
  reverse r x := if r then km₁ * x spES else km₂ * x spP * x spE
  forward_pos x hx r := by
    cases r
    · exact mul_pos h₂ (hx spES)
    · exact mul_pos (mul_pos h₁ (hx spS)) (hx spE)
  reverse_pos x hx r := by
    cases r
    · exact mul_pos (mul_pos hm₂ (hx spP)) (hx spE)
    · exact mul_pos hm₁ (hx spES)

private theorem enzyme_field (k₁ km₁ k₂ km₂ : ℝ) (x : Fin 4 → ℝ) :
    let j₁ := k₁ * x spS * x spE - km₁ * x spES
    let j₂ := k₂ * x spES - km₂ * x spP * x spE
    enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x =
      ![-j₁, j₂, j₂ - j₁, j₁ - j₂] := by
  funext i
  fin_cases i <;>
    simp [Chemlib.Kinetics.ReactionNetwork.massActionVF_apply, Fin.sum_univ_four, enzymeRates,
      Chemlib.Kinetics.monomial, Fin.prod_univ_four,
        Chemlib.Kinetics.ReactionNetwork.rxnVec, enzymeNetwork] <;> ring

/-- Binding and release preserve the sum of free enzyme and enzyme-substrate complex. -/
theorem enzymeNetwork_enzyme_conservation (k₁ km₁ k₂ km₂ : ℝ) (x : Fin 4 → ℝ) :
    enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spE +
    enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spES = 0 := by
  rw [enzyme_field]
  change (_ - _) + (_ - _) = 0
  ring

private theorem microscopic_equilibriumRatio {k₁ km₁ k₂ km₂ Et : ℝ}
    (h₁ : 0 < k₁) (hm₁ : 0 < km₁) (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hEt : 0 < Et) :
    equilibriumRatio (microscopicVf k₂ Et) (microscopicVr km₁ Et)
      (microscopicKs k₁ km₁ k₂) (microscopicKp km₁ k₂ km₂) = elementaryKeq k₁ km₁ k₂ km₂ := by
  unfold equilibriumRatio microscopicVf microscopicVr microscopicKs microscopicKp elementaryKeq
  field_simp [h₁.ne', hm₁.ne', hm₂.ne', hEt.ne', (add_pos hm₁ h₂).ne']

/-- Channel detailed balance determines the microscopic and macroscopic equilibrium ratios. -/
theorem enzymeNetwork_detailedBalance_forces_haldane {k₁ km₁ k₂ km₂ Et : ℝ} {x : Fin 4 → ℝ}
    (h₁ : 0 < k₁) (hm₁ : 0 < km₁) (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hEt : 0 < Et)
    (hdb : enzymeNetwork.IsChannelDetailedBalanced enzymeRev (enzymeRates k₁ km₁ k₂ km₂) x) :
    x spP / x spS = elementaryKeq k₁ km₁ k₂ km₂ ∧
    x spP / x spS = equilibriumRatio (microscopicVf k₂ Et) (microscopicVr km₁ Et)
      (microscopicKs k₁ km₁ k₂) (microscopicKp km₁ k₂ km₂) := by
  have hk : Chemlib.Kinetics.PosRates (enzymeRates k₁ km₁ k₂ km₂) := by
    intro r
    fin_cases r <;> assumption
  -- Binding followed by release cancels both enzyme species, leaving S → P.
  have hs : Real.log (k₁ / km₁) + Real.log (k₂ / km₂) =
      -Real.log (x spS) + Real.log (x spP) := by
    simpa [Fin.sum_univ_four, enzymeRates, enzymeRev, dotProduct,
      Chemlib.Kinetics.ReactionNetwork.rxnVec, enzymeNetwork] using
      Chemlib.Kinetics.DetailedBalance.channelDetailedBalance_logRatio_sum
        enzymeNetwork hdb hk ![1, 0, 1, 0]
  rw [microscopic_equilibriumRatio h₁ hm₁ h₂ hm₂ hEt, and_self]
  unfold elementaryKeq
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (hdb.1 spP) (hdb.1 spS)))
    (Set.mem_Ioi.mpr (div_pos (mul_pos h₁ h₂) (mul_pos hm₁ hm₂)))
  rw [Real.log_div (hdb.1 spP).ne' (hdb.1 spS).ne', ← div_mul_div_comm,
    Real.log_mul (div_pos h₁ hm₁).ne' (div_pos h₂ hm₂).ne', hs, sub_eq_neg_add]

/-- Eliminating free and bound enzyme from the complex QSSA yields the reversible rate law. -/
theorem reversibleRate_of_massAction_qssa {k₁ km₁ k₂ km₂ Et : ℝ} {x : Fin 4 → ℝ}
    (h₁ : 0 < k₁) (hm₁ : 0 < km₁) (h₂ : 0 < k₂) (hm₂ : 0 < km₂)
    (_hEtPos : 0 < Et) (hS : 0 ≤ x spS) (hP : 0 ≤ x spP) (hEt : x spE + x spES = Et)
    (hqssa : enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spES = 0) :
    enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spP =
      reversibleRate (microscopicVf k₂ Et) (microscopicVr km₁ Et)
        (microscopicKs k₁ km₁ k₂) (microscopicKp km₁ k₂ km₂) (x spS) (x spP) := by
  rw [enzyme_field] at hqssa ⊢
  change (k₁ * x spS * x spE - km₁ * x spES) - (k₂ * x spES - km₂ * x spP * x spE) = 0 at hqssa
  change k₂ * x spES - km₂ * x spP * x spE = _
  have hs := add_pos hm₁ h₂
  rw [reversibleRate, ← hEt]
  apply (eq_div_iff (denominator_pos (div_pos hs h₁) (div_pos hs hm₂) hS hP).ne').2
  simp only [denominator, microscopicVf, microscopicVr, microscopicKs,
    microscopicKp, div_div_eq_mul_div]
  field_simp [hs.ne']
  linear_combination -(k₂ + km₂ * x spP) * hqssa

/-- Zero product flux at complex QSSA characterizes the elementary equilibrium constant. -/
theorem haldane_of_zero_qssa_flux {k₁ km₁ k₂ km₂ Et : ℝ} {x : Fin 4 → ℝ}
    (h₁ : 0 < k₁) (hm₁ : 0 < km₁) (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hEt : 0 < Et)
    (hS : 0 < x spS) (hP : 0 < x spP) (hcons : x spE + x spES = Et)
    (hqssa : enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spES = 0) :
    enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spP = 0 ↔
      x spP / x spS = elementaryKeq k₁ km₁ k₂ km₂ := by
  rw [reversibleRate_of_massAction_qssa h₁ hm₁ h₂ hm₂ hEt hS.le hP.le hcons hqssa,
    ← microscopic_equilibriumRatio h₁ hm₁ h₂ hm₂ hEt]
  exact rate_eq_zero_iff_product_ratio (mul_pos h₂ hEt) (mul_pos hm₁ hEt)
    (div_pos (add_pos hm₁ h₂) h₁) (div_pos (add_pos hm₁ h₂) hm₂) hS hP

/-- At complex QSSA the two steps carry the same flux. Their affinities add to the
macroscopic log flux ratio, so their entropy production vanishes exactly at equilibrium. -/
theorem qssa_entropyProduction_nonneg {k₁ km₁ k₂ km₂ Et : ℝ} {x : Fin 4 → ℝ}
    (h₁ : 0 < k₁) (hm₁ : 0 < km₁) (h₂ : 0 < k₂) (hm₂ : 0 < km₂) (hEt : 0 < Et)
    (hx : Chemlib.Kinetics.IsPos x) (hcons : x spE + x spES = Et)
    (hqssa : enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spES = 0) :
    let Kenz := enzymePositiveKinetics h₁ hm₁ h₂ hm₂
    let Vf := microscopicVf k₂ Et
    let Vr := microscopicVr km₁ Et
    let Ks := microscopicKs k₁ km₁ k₂
    let Kp := microscopicKp km₁ k₂ km₂
    let S := x spS
    let P := x spP
    let Jf := Vf * S / Ks / denominator Ks Kp S P
    let Jr := Vr * P / Kp / denominator Ks Kp S P
    let Jnet := enzymeNetwork.massActionVF (enzymeRates k₁ km₁ k₂ km₂) x spP
    Kenz.netFlux x true = Jnet ∧ Kenz.netFlux x false = Jnet ∧
      Real.log (Kenz.forward true x / Kenz.reverse true x) +
        Real.log (Kenz.forward false x / Kenz.reverse false x) = Real.log (Jf / Jr) ∧
      Kenz.entropyProduction x = Jnet * Real.log (Jf / Jr) ∧
      0 ≤ Kenz.entropyProduction x ∧
      (Kenz.entropyProduction x = 0 ↔ P / S = equilibriumRatio Vf Vr Ks Kp) := by
  intro K Vf Vr Ks Kp S P Jf Jr Jnet
  have hs := add_pos hm₁ h₂
  have hD : 0 < denominator Ks Kp S P :=
    denominator_pos (div_pos hs h₁) (div_pos hs hm₂) (hx spS).le (hx spP).le
  have h₂net : K.netFlux x false = Jnet := by
    dsimp only [Jnet]
    rw [enzyme_field]
    rfl
  have h₁net : K.netFlux x true = Jnet := by
    rw [← h₂net]
    rw [enzyme_field] at hqssa
    exact sub_eq_zero.mp hqssa
  have hlog : Real.log (K.forward true x / K.reverse true x) +
      Real.log (K.forward false x / K.reverse false x) = Real.log (Jf / Jr) := by
    rw [← Real.log_mul (div_pos (K.forward_pos x hx true) (K.reverse_pos x hx true)).ne'
      (div_pos (K.forward_pos x hx false) (K.reverse_pos x hx false)).ne']
    congr 1
    dsimp only [Jf, Jr]
    rw [div_div_div_cancel_right₀ hD.ne']
    change (k₁ * S * x spE / (km₁ * x spES)) * (k₂ * x spES / (km₂ * P * x spE)) =
      (k₂ * Et * S / ((km₁ + k₂) / k₁)) / (km₁ * Et * P / ((km₁ + k₂) / km₂))
    have hP : 0 < P := hx spP
    field_simp [h₁.ne', hm₁.ne', hm₂.ne', hEt.ne', hs.ne', hP.ne', (hx spE).ne', (hx spES).ne']
    rw [div_eq_iff (mul_pos (hx spE) (hx spES)).ne']
    ring
  refine ⟨h₁net, h₂net, hlog, ?_, Chemlib.Thermodynamics.entropyProduction_nonneg K hx, ?_⟩
  · rw [Chemlib.Thermodynamics.PositiveKinetics.entropyProduction, Fintype.sum_bool, h₁net, h₂net,
      ← mul_add, hlog]
  · have heq : Jnet = 0 ↔ P / S = equilibriumRatio Vf Vr Ks Kp := by
      rw [microscopic_equilibriumRatio h₁ hm₁ h₂ hm₂ hEt]
      exact haldane_of_zero_qssa_flux h₁ hm₁ h₂ hm₂ hEt (hx spS) (hx spP) hcons hqssa
    rw [← heq, Chemlib.Thermodynamics.entropyProduction_eq_zero_iff K hx]
    constructor
    · exact fun h => h₂net ▸ sub_eq_zero.mpr (h false)
    · intro h r
      apply sub_eq_zero.mp
      cases r
      · exact h₂net.trans h
      · exact h₁net.trans h

/-- Matching the kinetic and ideal chemical equilibria fixes the ratio of kinetic constants. -/
theorem haldane_of_chemicalPotential_balance {Vf Vr Ks Kp R T mu0S mu0P S P : ℝ}
    (hVf : 0 < Vf) (hVr : 0 < Vr) (hKs : 0 < Ks) (hKp : 0 < Kp)
    (hR : 0 < R) (hT : 0 < T) (hS : 0 < S) (hP : 0 < P)
    (hzero : reversibleRate Vf Vr Ks Kp S P = 0)
    (hchem : mu0S + R * T * Real.log S = mu0P + R * T * Real.log P) :
    equilibriumRatio Vf Vr Ks Kp = Real.exp (-((mu0P - mu0S) / (R * T))) := by
  have hlog : Real.log (P / S) = -((mu0P - mu0S) / (R * T)) := by
    rw [Real.log_div hP.ne' hS.ne', ← neg_div, eq_div_iff (mul_pos hR hT).ne']
    linear_combination -hchem
  rw [← (rate_eq_zero_iff_product_ratio hVf hVr hKs hKp hS hP).mp hzero, ← hlog,
    Real.exp_log (div_pos hP hS)]

/-- With total enzyme 3 and equilibrium ratio 6 both elementary steps balance individually. -/
theorem firstPrinciples_haldane_witness :
    let x : Fin 4 → ℝ := ![1, 6, 1, 2]
    let k := enzymeRates 2 1 3 1
    enzymeNetwork.IsChannelDetailedBalanced enzymeRev k x ∧
      x spE + x spES = 3 ∧ x spP / x spS = elementaryKeq 2 1 3 1 ∧
      enzymeNetwork.massActionVF k x spES = 0 ∧ enzymeNetwork.massActionVF k x spP = 0 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro r
    fin_cases r <;> rfl
  · intro r
    fin_cases r <;>
      norm_num [enzymeNetwork, enzymeRev, enzymeRates, Chemlib.Kinetics.monomial,
        Fin.prod_univ_four]
  · rw [enzyme_field]
    norm_num [elementaryKeq, Matrix.cons_val_succ', Matrix.cons_val_zero']

open Chemlib.Foundations.Premises

/-- For positive substrate and product concentrations the equilibrium ratio detects zero flux. -/
@[chemlib_simp] theorem zero_flux_iff_equilibrium_ratio (s p : PositiveConcentration)
    {Vf Vr Ks Kp : ℝ} (hf : 0 < Vf) (hr : 0 < Vr) (hs : 0 < Ks) (hp : 0 < Kp) :
    reversibleRate Vf Vr Ks Kp s.c p.c = 0 ↔ p.c / s.c = equilibriumRatio Vf Vr Ks Kp :=
  rate_eq_zero_iff_product_ratio hf hr hs hp s.c_pos p.c_pos

open Chemlib.Foundations Units

/-- The bound complex also carries one substrate equivalent. Its inclusion makes the
sum of substrate, product and bound complex invariant along the full mechanism. -/
theorem enzymeNetwork_substrate_conserved (k : Chemlib.Kinetics.Rates (Fin 4))
    (x : ℝ → Fin 4 → ℝ)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (enzymeNetwork.massActionVF k (x t) i) t)
    (t t₀ : ℝ) :
    x t spS + x t spP + x t spES = x t₀ spS + x t₀ spP + x t₀ spES := by
  let w : Fin 4 → ℝ := ![1, 1, 0, 1]
  have hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (Chemlib.Kinetics.StoichiometryBridge.netStoichMatrix
        enzymeNetwork)) := by
    rw [Stoichiometry.mem_conservationSubspace_iff]
    intro r
    rw [Chemlib.Kinetics.StoichiometryBridge.castReal_netStoichMatrix_col_eq_rxnVec]
    fin_cases r <;> norm_num [w, dotProduct, Fin.sum_univ_four, enzymeNetwork,
      Chemlib.Kinetics.ReactionNetwork.rxnVec]
  let v := fun u r => k r * Chemlib.Kinetics.monomial
    (enzymeNetwork.complexVec (enzymeNetwork.source r)) (x u)
  have h := StoichiometricSystem.conservation_on_trajectory
    (StoichiometricSystem.KineticStoich.mk enzymeNetwork) hw x v (by
      intro u i
      unfold v
      rw [StoichiometricSystem.change_massAction]
      exact hx u i) t t₀
  simpa [dotProduct, w, Fin.sum_univ_four, add_assoc] using h

/-- Saturation divides each directional velocity by a concentration scale,
so the specificity constant is a frequency. -/
@[chemlib_simp] theorem specificity_value (V : Quantity ReactionRate)
    (K : Quantity Concentration) :
    (Quantity.cast (e := Frequency) (by dim_eq) (V / K)).value =
      specificity V.value K.value := rfl

open Chemlib.Kinetics

/-- Common positive saturation preserves the sign of the unsaturated branch affinity. -/
theorem rate_pos_iff_affinity (m : ReversibleFirstOrder.ModelAssumptions)
    {Ks Kp S P : ℝ} (hs : 0 < Ks) (hp : 0 < Kp) (hS : 0 < S) (hP : 0 < P) :
    0 < reversibleRate m.kf m.kr Ks Kp S P ↔
      0 < ReversibleInterface.affinity m (S / Ks, P / Kp) := by
  have hd := denominator_pos hs hp hS.le hP.le
  unfold denominator at hd
  rw [reversibleRate, div_pos_iff_of_pos_right hd, mul_div_assoc, mul_div_assoc]
  exact ReversibleInterface.netFlux_pos_iff m (S / Ks, P / Kp)
    (And.intro (div_pos hS hs) (div_pos hP hp))

end

end Chemlib.Biochemistry.HaldaneRelationReversibleKinetics
