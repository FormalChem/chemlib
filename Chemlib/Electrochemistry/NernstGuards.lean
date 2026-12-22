/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Chemlib.Electrochemistry.NernstEquation

/-!
# Positive-domain consequences for the reversible Nernst model

## Physical scope

- **Physical idealizations**: Reversible electrochemical cell at zero current in the
  ideal-solution Nernst model with standard potential `E`, gas constant `R`, temperature `T`,
  electron number `n`, Faraday constant `F` and reaction quotient `Q`; potential
  `E - (R T / (n F)) log Q`, with Gibbs-energy and equilibrium-constant conversions.
- **Validity regime**: Positive `R`, `T`, `n`, `F` and `Q`; `PhysicalLaws` packages slope
  positivity, cancellation identities, equilibrium condition, derivative laws and
  monotonicity, and `standardCell` illustrates a two-electron cell with SI constants.
- **Failure modes**: Nonzero current, non-ideal activity coefficients, junction or ohmic
  potentials, and nonpositive `Q`, `n`, `F`, `R` or `T` lie outside the model; division by
  `n F` requires a nonzero charge denominator.
- **Regime-independent results**: `physicalLaws`, `modelLaws`, `PhysicalLaws.gibbsDerivatives`,
  `PhysicalLaws.enthalpy` and `standardCell`, together with standard-potential, quotient,
  temperature and Gibbs derivative relations.
-/

namespace Chemlib.Electrochemistry.NernstGuards

open NernstEquation

noncomputable section

/-- All expressions use the original functions. The cancellation identities also
characterize the potential and slope without division. -/
structure PhysicalLaws (E R T n F Q : ℝ) : Prop where
  denominators : R * T ≠ 0 ∧ n * F ≠ 0 ∧ Q ≠ 0
  slope : 0 < nernstSlope R T n F
  cancelSlope : nernstSlope R T n F * (n * F) = R * T
  balance : (E - nernst E R T n F Q) * (n * F) = R * T * Real.log Q
  inverse : nernst E R T n F Q = E + R * T / (n * F) * Real.log (1 / Q)
  unit : nernst E R T n F 1 = E
  concentration : nernst 0 R T n F Q = -(R * T / (n * F)) * Real.log Q
  product : ∀ q > 0, nernst E R T n F (Q * q) =
    nernst E R T n F Q + nernst E R T n F q - E
  gibbs : ∀ g, nernst (-(g / (n * F))) R T n F Q =
    cellPotentialOfGibbs (g + R * T * Real.log Q) n F
  zeroGibbs : cellPotentialOfGibbs 0 n F = 0
  zeroStandard : equilibriumConstantFromE0 0 R T n F = 1
  equilibrium : Real.log (equilibriumConstantFromE0 E R T n F) = n * F * E / (R * T)
  reversible : nernst E R T n F Q = 0 ↔ Q = equilibriumConstantFromE0 E R T n F
  quotientDerivative : HasDerivAt (nernst E R T n F) (-(R * T / (n * F)) / Q) Q
  negativeDerivative : deriv (nernst E R T n F) Q < 0
  thermalDerivative : HasDerivAt (fun t => nernst E R t n F Q) (-(R / (n * F)) * Real.log Q) T
  standardOrder : StrictMono fun e => nernst e R T n F Q
  quotientOrder : StrictAntiOn (nernst E R T n F) (Set.Ioi 0)

theorem physicalLaws (E : ℝ) {R T n F Q : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hn : 0 < n) (hF : 0 < F) (hQ : 0 < Q) :
    PhysicalLaws E R T n F Q := by
  have ht := mul_pos hR hT
  have hd := mul_pos hn hF
  refine ⟨⟨ht.ne', hd.ne', hQ.ne'⟩, div_pos ht hd, div_mul_cancel₀ _ hd.ne', ?_,
    nernst_eq_standard_add_log_inv hQ, nernst_at_unit_quotient, nernst_conc_cell hQ,
    fun _ h => nernst_additive_in_log hQ h, fun _ => nernst_eq_gibbs,
    cellPotentialOfGibbs_zero n F, equilibriumConstantFromE0_zero R T n F,
    equilibrium_constant_from_E0, ?_, nernst_hasDerivAt_log hQ, ?_,
    nernst_temperature_slope hQ T, fun _ _ h => nernst_lt_nernst_of_E0 h,
    nernst_strictAntiOn ht hd⟩
  · rw [nernst, sub_sub_cancel, mul_right_comm, div_mul_cancel₀ _ hd.ne']
  · rw [nernst_eq_zero_iff hQ ht.ne' hd.ne',
      ← equilibrium_constant_from_E0]
    exact Real.log_injOn_pos.eq_iff hQ
      (show 0 < equilibriumConstantFromE0 E R T n F from Real.exp_pos _)
  · rw [(nernst_hasDerivAt_log hQ).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos ht hd)) hQ

theorem modelLaws (M : ModelAssumptions) : PhysicalLaws M.E0 M.R M.T M.n M.F M.Q :=
  physicalLaws M.E0 M.R_pos M.T_pos M.n_pos M.F_pos M.Q_pos

/-- The Gibbs derivative laws need only the charge denominator. -/
theorem PhysicalLaws.gibbsDerivatives {E R T n F Q : ℝ} (h : PhysicalLaws E R T n F Q)
    {V G : ℝ → ℝ → ℝ} {p S vol : ℝ} (hv : ∀ t x, V t x = -G t x / (n * F))
    (ht : HasDerivAt (fun t => G t p) (-S) T) (hp : HasDerivAt (G T) vol p) :
    HasDerivAt (fun t => V t p) (S / (n * F)) T ∧
      HasDerivAt (V T) (-(vol / (n * F))) p :=
  ⟨nernst_temperatureCoefficient_of_gibbs h.denominators.2.1 hv ht,
    nernst_pressureCoefficient_of_gibbs h.denominators.2.1 hv hp⟩

theorem PhysicalLaws.enthalpy {E R T n F Q : ℝ} (h : PhysicalLaws E R T n F Q)
    {V G : ℝ → ℝ} {S dV : ℝ}
    (hv : ∀ t, V t = cellPotentialOfGibbs (G t) n F)
    (hg : HasDerivAt G (-S) T) (hd : HasDerivAt V dV T) :
    G T + T * S = -n * F * (V T - T * dV) :=
  gibbsHelmholtz_enthalpy_of_cellPotential h.denominators.2.1 hv hg hd

/-- Illustrative two-electron cell with rounded SI constants and a 1.10 V standard EMF. -/
theorem standardCell :
    PhysicalLaws 1.10 8.314 298.15 2 96485 1 ∧
      0.012 < nernstSlope 8.314 298.15 2 96485 ∧
      nernstSlope 8.314 298.15 2 96485 < 0.013 ∧
      nernst 1.10 8.314 298.15 2 96485 1 = 1.10 := by
  refine ⟨physicalLaws _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos,
    ?_, ?_, nernst_at_unit_quotient⟩ <;> norm_num [nernstSlope]

end
end Chemlib.Electrochemistry.NernstGuards
