/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.SolutionMixtures
public import Chemlib.Thermodynamics.FluidPhases

public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Chemlib.Foundations.JensenConvexity
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Flory–Huggins mixing free energy

In the incompressible binary lattice model, a solvent molecule occupies one site,
a polymer chain occupies `N` sites, and `φ` is the polymer volume fraction.
Derivatives in `φ` hold the interaction parameter `χ` fixed.

The finite-lattice model uses the global vacancy fraction as the probability that a
neighboring site is available after each segment placement. This mean-field assumption
ignores spatial correlations along a self-avoiding walk. Dividing the mixed weight by
the pure-polymer weight removes the effective coordination and chain-label factors.
Stirling’s formula gives the limiting entropy per site. Independently, counting
unordered nearest-neighbor contacts under random mixing gives the enthalpy per site.

## Physical Scope

- **Premise structure**: No separate premise structure; the model is parameterized by chain
  length `N`, interaction parameter `χ` and polymer fraction `φ`, with `0 < N` and `φ ∈ (0,1)`
  wherever a composition derivative is taken.
- **Physical idealizations**: An incompressible binary lattice assigns one site per solvent
  molecule and `N` sites per chain; contacts are counted under random mixing, and the
  segment-by-segment vacancy update treats the vacancy fraction as the probability that a site
  is free.
- **Validity regime**: Positive chain length, polymer fraction strictly inside the unit interval,
  and `χ` held fixed during composition differentiation.
- **Failure modes**: At `φ = 0` or `φ = 1` the logarithms diverge, so the model is not evaluated at
  the endpoints. For positive chain length the critical composition `phiCrit` lies strictly inside
  `(0, 1)` (`phiCrit_mem_Ioo`), not at an endpoint reached by a one-sided limit, and the spinodal
  interaction parameter `chiSpinodal` attains its minimum `chiCrit` there
  (`chiSpinodal_eq_chiCrit_iff`); the mean-field weight also omits correlations along a
  self-avoiding chain.
- **Regime-independent results**: `fhDeriv2_nonneg_iff` and `fhDeriv2_pos_iff` identify the
  curvature sign with the spinodal parameter, and `lattice_contact_enthalpy_per_site` recovers
  the random-mixing enthalpy from the three contact energies.
-/

@[expose] public section

namespace Chemlib.PolymerAndSoftMatter.FloryHuggins

open Set
open scoped Topology

noncomputable section

section
attribute [local instance 2100] PolynormableSpace.continuousSMul NormedField.toNormedSpace

/-- Mixing free energy per lattice site in units of `k_B T`. -/
def mixingFreeEnergy (N χ φ : ℝ) : ℝ :=
  (φ / N) * Real.log φ + (1 - φ) * Real.log (1 - φ) + χ * φ * (1 - φ)

/-- First composition derivative of the reduced mixing free energy. -/
def mixingFreeEnergyDeriv1 (N χ φ : ℝ) : ℝ :=
  (Real.log φ + 1) / N - (Real.log (1 - φ) + 1) + χ * (1 - 2 * φ)

/-- Curvature of the reduced mixing free energy. -/
def mixingFreeEnergyDeriv2 (N χ φ : ℝ) : ℝ :=
  1 / (N * φ) + 1 / (1 - φ) - 2 * χ

/-- Third composition derivative of the reduced mixing free energy. -/
def mixingFreeEnergyDeriv3 (N φ : ℝ) : ℝ :=
  -1 / (N * φ ^ 2) + 1 / (1 - φ) ^ 2

/-- Flory–Huggins mixing free energy. -/
abbrev fhFreeEnergy := mixingFreeEnergy
/-- Alias for the first composition derivative. -/
abbrev fhDeriv1 := mixingFreeEnergyDeriv1
/-- Alias for the second composition derivative. -/
abbrev fhDeriv2 := mixingFreeEnergyDeriv2
/-- Alias for the third composition derivative. -/
abbrev fhDeriv3 := mixingFreeEnergyDeriv3

/-- Interaction parameter at which the free-energy curvature vanishes. -/
def chiSpinodal (N φ : ℝ) : ℝ := (1 / 2) * (1 / (N * φ) + 1 / (1 - φ))

/-- Critical polymer fraction as a function of chain length. -/
def phiCrit (N : ℝ) : ℝ := 1 / (1 + Real.sqrt N)

/-- Critical interaction parameter as a function of chain length. -/
def chiCrit (N : ℝ) : ℝ := (1 / 2) * (1 + 1 / Real.sqrt N) ^ 2

variable {N χ φ : ℝ}

theorem hasDerivAt_fhFreeEnergy (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fhFreeEnergy N χ) (fhDeriv1 N χ φ) φ := by
  have hx := hasDerivAt_id φ
  have hs := hx.const_sub 1
  have hsol := sub_pos.mpr hφ.2
  apply ((((hx.div_const N).mul (hx.log hφ.1.ne')).add (hs.mul (hs.log hsol.ne'))).add
    ((hx.const_mul χ).mul hs)).congr_deriv
  dsimp [fhDeriv1, mixingFreeEnergyDeriv1]
  field_simp [hN.ne', hφ.1.ne', hsol.ne']
  ring

theorem hasDerivAt_fhDeriv1 (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fhDeriv1 N χ) (fhDeriv2 N χ φ) φ := by
  have hx := hasDerivAt_id φ
  have hs := hx.const_sub 1
  have hsol := sub_pos.mpr hφ.2
  apply (((((hx.log hφ.1.ne').add_const 1).div_const N).sub
    ((hs.log hsol.ne').add_const 1)).add (((hx.const_mul 2).const_sub 1).const_mul χ)).congr_deriv
  dsimp [fhDeriv2, mixingFreeEnergyDeriv2]
  field_simp [hN.ne', hφ.1.ne', hsol.ne']
  ring

theorem hasDerivAt_fhDeriv2 (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fhDeriv2 N χ) (fhDeriv3 N φ) φ := by
  have hx := hasDerivAt_id φ
  have hone := hasDerivAt_const φ (1 : ℝ)
  have hsol := sub_pos.mpr hφ.2
  apply (((hone.fun_div (hx.const_mul N) (mul_pos hN hφ.1).ne').add
    (hone.fun_div (hx.const_sub 1) hsol.ne')).sub_const (2 * χ)).congr_deriv
  dsimp [fhDeriv3, mixingFreeEnergyDeriv3]
  field_simp [hN.ne', hφ.1.ne', hsol.ne']
  ring

theorem fhDeriv2_nonneg_iff : 0 ≤ fhDeriv2 N χ φ ↔ χ ≤ chiSpinodal N φ := by
  unfold fhDeriv2 mixingFreeEnergyDeriv2 chiSpinodal
  constructor <;> intro h <;> linarith

theorem fhDeriv2_pos_iff : 0 < fhDeriv2 N χ φ ↔ χ < chiSpinodal N φ := by
  unfold fhDeriv2 mixingFreeEnergyDeriv2 chiSpinodal
  constructor <;> intro h <;> linarith

theorem fhDeriv2_neg_iff : fhDeriv2 N χ φ < 0 ↔ chiSpinodal N φ < χ := by
  unfold fhDeriv2 mixingFreeEnergyDeriv2 chiSpinodal
  constructor <;> intro h <;> linarith

theorem phiCrit_mem_Ioo (hN : 0 < N) : phiCrit N ∈ Ioo 0 1 := by
  have hs := Real.sqrt_pos.2 hN
  unfold phiCrit
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem chiSpinodal_sub_chiCrit (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    chiSpinodal N φ - chiCrit N =
      ((1 - φ) - Real.sqrt N * φ) ^ 2 / (2 * N * φ * (1 - φ)) := by
  unfold chiSpinodal chiCrit
  set s := Real.sqrt N
  have hs : 0 < s := Real.sqrt_pos.2 hN
  have hsq : s ^ 2 = N := Real.sq_sqrt hN.le
  rw [← hsq]
  field_simp [hs.ne', hφ.1.ne', (sub_pos.mpr hφ.2).ne']
  ring

theorem chiCrit_le_chiSpinodal (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    chiCrit N ≤ chiSpinodal N φ := by
  apply sub_nonneg.mp
  rw [chiSpinodal_sub_chiCrit hN hφ]
  exact div_nonneg (sq_nonneg _)
    (mul_pos (mul_pos (mul_pos (by norm_num) hN) hφ.1) (sub_pos.mpr hφ.2)).le

theorem chiSpinodal_eq_chiCrit_iff (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    chiSpinodal N φ = chiCrit N ↔ φ = phiCrit N := by
  have hden : 2 * N * φ * (1 - φ) ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hN) hφ.1) (sub_pos.mpr hφ.2)).ne'
  rw [← sub_eq_zero, chiSpinodal_sub_chiCrit hN hφ, div_eq_zero_iff, or_iff_left hden,
    sq_eq_zero_iff, phiCrit, eq_div_iff (by positivity : 1 + Real.sqrt N ≠ 0)]
  constructor <;> intro h <;> linarith only [h]

theorem fhDeriv3_phiCrit (hN : 0 < N) : fhDeriv3 N (phiCrit N) = 0 := by
  have _hs := Real.sqrt_pos.2 hN
  have hcomp : 1 - phiCrit N = Real.sqrt N * phiCrit N := by
    unfold phiCrit
    field_simp
    ring
  unfold fhDeriv3 mixingFreeEnergyDeriv3
  rw [hcomp, mul_pow, Real.sq_sqrt hN.le]
  ring

@[simp] theorem phiCrit_one : phiCrit 1 = 1 / 2 := by norm_num [phiCrit]

@[simp] theorem chiCrit_one : chiCrit 1 = 2 := by norm_num [chiCrit]

private theorem hasDerivAt_deriv_fhFreeEnergy (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (deriv (fhFreeEnergy N χ)) (fhDeriv2 N χ φ) φ :=
  (hasDerivAt_fhDeriv1 hN hφ).congr_of_eventuallyEq <|
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hφ) fun _ hx =>
        (hasDerivAt_fhFreeEnergy hN hx).deriv

theorem convexOn_fhFreeEnergy_of_le_chiCrit (hN : 1 ≤ N) (hχ : χ ≤ chiCrit N) :
    ConvexOn ℝ (Ioo 0 1) (fhFreeEnergy N χ) := by
  have hpos := lt_of_lt_of_le zero_lt_one hN
  apply convexOn_of_deriv2_nonneg' (convex_Ioo ..)
  · exact fun x hx => (hasDerivAt_fhFreeEnergy hpos hx).differentiableAt.differentiableWithinAt
  · exact fun x hx =>
        (hasDerivAt_deriv_fhFreeEnergy hpos hx).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fhFreeEnergy N χ)) x
    rw [(hasDerivAt_deriv_fhFreeEnergy hpos hx).deriv, fhDeriv2_nonneg_iff]
    exact hχ.trans (chiCrit_le_chiSpinodal hpos hx)

theorem strictConvexOn_fhFreeEnergy_of_lt_chiCrit (hN : 1 ≤ N) (hχ : χ < chiCrit N) :
    StrictConvexOn ℝ (Ioo 0 1) (fhFreeEnergy N χ) := by
  have hpos := lt_of_lt_of_le zero_lt_one hN
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact fun x hx => (hasDerivAt_fhFreeEnergy hpos hx).continuousAt.continuousWithinAt
  · intro x hx
    change 0 < deriv (deriv (fhFreeEnergy N χ)) x
    rw [(hasDerivAt_deriv_fhFreeEnergy hpos hx).deriv, fhDeriv2_pos_iff]
    exact hχ.trans_le (chiCrit_le_chiSpinodal hpos hx)

theorem exists_spinodal_interval_of_chiCrit_lt (hN : 1 ≤ N) (hχ : chiCrit N < χ) :
    ∃ δ > 0, Ioo (phiCrit N - δ) (phiCrit N + δ) ⊆ Ioo 0 1 ∧
      ∀ φ ∈ Ioo (phiCrit N - δ) (phiCrit N + δ), fhDeriv2 N χ φ < 0 := by
  have hpos := lt_of_lt_of_le zero_lt_one hN
  have hc := phiCrit_mem_Ioo hpos
  have hneg : fhDeriv2 N χ (phiCrit N) < 0 := fhDeriv2_neg_iff.2 <| by
    rwa [(chiSpinodal_eq_chiCrit_iff hpos hc).2 rfl]
  have hnear := Filter.Eventually.and (isOpen_Ioo.mem_nhds hc)
    ((hasDerivAt_fhDeriv2 hpos hc).continuousAt.eventually_lt continuousAt_const hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  rw [Real.ball_eq_Ioo] at hball
  exact ⟨δ, hδ, fun x hx => (hball hx).1, fun x hx => (hball hx).2⟩

end

open Filter

/-- Flory–Huggins interaction parameter from lattice coordination number `z` and
pairwise nearest-neighbor contact energies `ε_ss, ε_pp, ε_sp`. -/
def chiOfContacts (z kT epsSS epsPP epsSP : ℝ) : ℝ :=
  (z / kT) * (epsSP - (epsSS + epsPP) / 2)

/-- Mean-field lattice mixing enthalpy per site in units of `k_B T`, from random-mixing
contact energy minus pure solvent and pure polymer energies. -/
def latticeContactEnthalpyPerSite (z kT epsSS epsPP epsSP φ : ℝ) : ℝ :=
  ((z / 2) * ((1 - φ) ^ 2 * epsSS + 2 * φ * (1 - φ) * epsSP + φ ^ 2 * epsPP) -
    (z / 2) * (1 - φ) * epsSS - (z / 2) * φ * epsPP) / kT

/-- Segment-by-segment vacancy-update mean-field lattice placement variant for the `(j + 1)`-th
polymer chain of length `N` onto an `M`-site lattice with effective coordination factor
`cEff = z - 1`: the first segment chooses any of `M - N * j` vacant sites, and each subsequent
segment `r ∈ {1, ..., N - 1}` multiplies by `cEff * ((M - N * j - r) / M)`.
Flory (1942), eqs. (3)–(4), holds the vacancy fraction fixed across each chain. For one
dimer and one solvent site the original approximation gives a weight ratio of `3/2`.
Updating vacancies after each segment gives `2` (see `firstPrinciples_floryHuggins_witness`).
The resulting entropy per site agrees with Flory’s formula in the thermodynamic limit. -/
def floryChainPlacement (M N : ℕ) (cEff : ℝ) (j : ℕ) : ℝ :=
  ((M - N * j : ℕ) : ℝ) *
    ∏ r ∈ Finset.Ico 1 N, (cEff * (((M - N * j - r : ℕ) : ℝ) / (M : ℝ)))

/-- Total configuration weight `Ω_MF(M, N, cEff, np)` in the segment-by-segment vacancy-update
mean-field lattice placement variant for placing `np` indistinguishable `N`-mer chains
sequentially onto `M` lattice sites (remaining `M - N * np` sites are uniquely filled by
indistinguishable solvent molecules). -/
def floryMeanFieldCount (M N : ℕ) (cEff : ℝ) (np : ℕ) : ℝ :=
  (∏ j ∈ Finset.range np, floryChainPlacement M N cEff j) / ((np.factorial : ℕ) : ℝ)

/-- Finite-lattice mean-field mixing free energy per site in units of `k_B T` at lattice
scale `k`, defined directly from the segment-by-segment vacancy-update sequential placement
ratio `Ω_mix^MF / Ω_pure^MF` (matching Flory (1942) in the thermodynamic limit). -/
def finiteLatticeFreeEnergy (N ns0 np0 : ℕ) (cEff χ : ℝ) (k : ℕ) : ℝ :=
  let φ : ℝ := ((N * np0 : ℕ) : ℝ) / ((ns0 + N * np0 : ℕ) : ℝ)
  let Ωmix := floryMeanFieldCount (k * ns0 + N * (k * np0)) N cEff (k * np0)
  let Ωpure := floryMeanFieldCount (N * (k * np0)) N cEff (k * np0)
  χ * φ * (1 - φ) - Real.log (Ωmix / Ωpure) / ((k * (ns0 + N * np0) : ℕ) : ℝ)

/-- Random mixing assigns the three contact frequencies to the `z / 2` unordered pairs
per site. Subtraction of the pure reference energies leaves the exchange-energy term. -/
theorem lattice_contact_enthalpy_per_site {z kT epsSS epsPP epsSP φ : ℝ} (hkT : kT ≠ 0) :
    latticeContactEnthalpyPerSite z kT epsSS epsPP epsSP φ =
      chiOfContacts z kT epsSS epsPP epsSP * φ * (1 - φ) := by
  unfold latticeContactEnthalpyPerSite chiOfContacts
  field_simp [hkT]
  ring

/-- Separate the vacancy factors from the coordination factor for one chain. -/
private theorem placement_eq {M N j : ℕ} {c : ℝ} (hN : 0 < N) :
    floryChainPlacement M N c j = ((M - N * j).descFactorial N : ℝ) *
      (c / M) ^ (N - 1) := by
  rw [floryChainPlacement, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Finset.prod_range_eq_mul_Ico _ hN]
  simp only [Nat.sub_zero, mul_assoc]
  congr 1
  simp_rw [show ∀ x : ℝ, c * (x / M) = x * (c / M) by intro x; ring]
  simp [Finset.prod_mul_distrib, Nat.card_Ico, div_pow]

/-- The successive chains use consecutive blocks of the same falling factorial. -/
private theorem placement_prod_eq {M N : ℕ} {c : ℝ} (hN : 0 < N) (p : ℕ) :
    (∏ j ∈ Finset.range p, floryChainPlacement M N c j) =
      (M.descFactorial (N * p) : ℝ) * (c / M) ^ (p * (N - 1)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ, ih, placement_eq hN, Nat.succ_mul, pow_add]
    have h := Nat.descFactorial_mul_descFactorial (n := M)
      (k := N * p) (m := N * (p + 1)) (by rw [Nat.mul_succ]; omega)
    rw [Nat.mul_succ, Nat.add_sub_cancel_left] at h
    rw [Nat.mul_succ, ← h, Nat.cast_mul]
    ring

/-- Exact finite weight ratio for the segment-by-segment vacancy update. -/
theorem floryMeanField_ratio_eq {N ns np : ℕ} {cEff : ℝ}
    (hN : 0 < N) (hnp : 0 < np) (hc : 0 < cEff) :
    let M := ns + N * np
    let φ : ℝ := ((N * np : ℕ) : ℝ) / (M : ℝ)
    floryMeanFieldCount M N cEff np / floryMeanFieldCount (N * np) N cEff np =
      ((Nat.choose M ns : ℕ) : ℝ) * φ ^ (np * (N - 1)) := by
  dsimp only
  let q := N * np
  change floryMeanFieldCount (ns + q) N cEff np / floryMeanFieldCount q N cEff np = _
  simp only [floryMeanFieldCount, placement_prod_eq hN, ← show q = N * np from rfl,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_self, Nat.mul_one, Nat.cast_mul]
  rw [Nat.choose_symm_of_eq_add (show ns + q = q + ns by omega)]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN hnp).ne'
  have hm : ((ns + q : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [div_pow]
  field_simp [hc.ne', hq, hm, Nat.factorial_ne_zero, q]

/-- Stirling's formula after removing the common divergent term at scale `k`.
Both the logarithmic prefactor and the bounded logarithm of the Stirling sequence
vanish after division by `k`. -/
private theorem scaled_log_factorial {c : ℕ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => Real.log ((k * c).factorial : ℝ) / k - c * Real.log k)
      atTop (𝓝 ((c : ℝ) * Real.log c - c)) := by
  have hkTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hkc : Tendsto (fun k : ℕ => k * c) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hc) tendsto_id
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkc).log
    (by positivity : Real.sqrt Real.pi ≠ 0)
  have hl : Tendsto (fun k : ℕ => Real.log k / (k : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_one, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp hkTop)
  have hfix := hkTop.const_div_atTop (Real.log 2 + Real.log c)
  have hrem := ((hfix.add hl).div_const 2).add (hs.div_atTop hkTop)
  have h := hrem.const_add ((c : ℝ) * Real.log c - c)
  simp only [add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hc' : (c : ℝ) ≠ 0 := by positivity
  have hs' := Stirling.log_stirlingSeq_formula (k * c)
  simp only [Nat.cast_mul, Real.log_div (mul_ne_zero hk' hc') (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hk' hc'),
    Real.log_mul hk' hc'] at hs'
  dsimp
  rw [hs']
  field_simp [hk']
  ring

private theorem log_choose_add (i j : ℕ) :
    Real.log (((i + j).choose i : ℕ) : ℝ) =
      Real.log ((i + j).factorial : ℝ) - Real.log (i.factorial : ℝ) -
        Real.log (j.factorial : ℝ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h
  have hp : 0 < (i + j).choose i := Nat.choose_pos (by omega)
  rw [← h, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

/-- The binomial contribution to the entropy per lattice site at fixed composition. -/
theorem stirling_log_choose_per_site_tendsto {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let φ : ℝ := (b : ℝ) / ((a + b : ℕ) : ℝ)
    Tendsto (fun k : ℕ => Real.log (((k * (a + b)).choose (k * a) : ℕ) : ℝ) /
      ((k * (a + b) : ℕ) : ℝ)) atTop (𝓝 (-(1 - φ) * Real.log (1 - φ) - φ * Real.log φ)) := by
  dsimp only
  have hab : 0 < a + b := by omega
  have h := (((scaled_log_factorial hab).sub (scaled_log_factorial ha)).sub
    (scaled_log_factorial hb)).div_const ((a + b : ℕ) : ℝ)
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hab' : (a : ℝ) + b ≠ 0 := by positivity
  convert h.congr' ?_ using 1
  · congr 1
    push_cast
    rw [show 1 - (b : ℝ) / (a + b) = a / (a + b) by field_simp; ring,
      Real.log_div ha' hab', Real.log_div hb' hab']
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp only [Nat.mul_add, log_choose_add, Nat.cast_mul, Nat.cast_add]
    rw [← mul_add]
    field_simp
    ring

/-- Entropy of mixing per site in the thermodynamic limit at fixed composition. -/
theorem floryHuggins_combinatorial_entropy_tendsto {N ns0 np0 : ℕ} {cEff : ℝ}
    (hN : 0 < N) (hns : 0 < ns0) (hnp : 0 < np0) (hc : 0 < cEff) :
    let φ : ℝ := ((N * np0 : ℕ) : ℝ) / ((ns0 + N * np0 : ℕ) : ℝ)
    Tendsto
      (fun k : ℕ =>
        Real.log (floryMeanFieldCount (k * ns0 + N * (k * np0)) N cEff (k * np0) /
          floryMeanFieldCount (N * (k * np0)) N cEff (k * np0)) /
        ((k * (ns0 + N * np0) : ℕ) : ℝ))
      atTop (𝓝 (-(φ / (N : ℝ)) * Real.log φ - (1 - φ) * Real.log (1 - φ))) := by
  let φ : ℝ := ((N * np0 : ℕ) : ℝ) / ((ns0 + N * np0 : ℕ) : ℝ)
  have hφ : 0 < φ := by dsimp [φ]; positivity
  have h := (stirling_log_choose_per_site_tendsto hns (Nat.mul_pos hN hnp)).add_const
    ((φ - φ / N) * Real.log φ)
  change Tendsto _ atTop (𝓝 (-(φ / N) * Real.log φ - (1 - φ) * Real.log (1 - φ)))
  convert h.congr' ?_ using 1
  · congr 1
    change _ = -(1 - φ) * Real.log (1 - φ) - φ * Real.log φ + _
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    rw [floryMeanField_ratio_eq hN (Nat.mul_pos hk hnp) hc]
    have htotal : k * ns0 + N * (k * np0) = k * (ns0 + N * np0) := by ring
    rw [htotal, show N * (k * np0) = k * (N * np0) by ring]
    have hfrac : ((k * (N * np0) : ℕ) : ℝ) / ((k * (ns0 + N * np0) : ℕ) : ℝ) = φ := by
      simp only [Nat.cast_mul, φ]
      field_simp
    have hchoose : 0 < (k * (ns0 + N * np0)).choose (k * ns0) :=
      Nat.choose_pos (Nat.mul_le_mul_left k (by omega))
    rw [hfrac, Real.log_mul (by positivity) (pow_pos hφ _).ne', Real.log_pow]
    simp only [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one, add_div]
    congr 1
    dsimp [φ]
    push_cast
    field_simp

/-- The finite placement entropy and the random-contact enthalpy yield the full
dimensionless Flory–Huggins mixing free energy in the thermodynamic limit. -/
theorem floryHuggins_freeEnergy_thermodynamic_limit {N ns0 np0 : ℕ} {cEff χ : ℝ}
    (hN : 0 < N) (hns : 0 < ns0) (hnp : 0 < np0) (hc : 0 < cEff) :
    let φ : ℝ := ((N * np0 : ℕ) : ℝ) / ((ns0 + N * np0 : ℕ) : ℝ)
    Tendsto (finiteLatticeFreeEnergy N ns0 np0 cEff χ) atTop
      (𝓝 (mixingFreeEnergy (N : ℝ) χ φ)) := by
  let φ : ℝ := ((N * np0 : ℕ) : ℝ) / ((ns0 + N * np0 : ℕ) : ℝ)
  have h := (floryHuggins_combinatorial_entropy_tendsto hN hns hnp hc).const_sub
    (χ * φ * (1 - φ))
  convert h using 2
  · rfl
  · unfold mixingFreeEnergy
    dsimp [φ]
    ring

/-- A chemical-potential tilt preserves uniqueness of a subcritical minimizer. -/
theorem singlePhase_unique_min_of_lt_chiCrit {N χ μ φ₁ φ₂ : ℝ}
    (hN : 1 ≤ N) (hχ : χ < chiCrit N)
    (h₁ : φ₁ ∈ Ioo 0 1) (h₂ : φ₂ ∈ Ioo 0 1)
    (hm₁ : IsMinOn (fun φ => fhFreeEnergy N χ φ - μ * φ) (Ioo 0 1) φ₁)
    (hm₂ : IsMinOn (fun φ => fhFreeEnergy N χ φ - μ * φ) (Ioo 0 1) φ₂) :
    φ₁ = φ₂ := by
  apply Foundations.JensenConvexity.strict_unique_min _ h₁ h₂ hm₁ hm₂
  have hf := strictConvexOn_fhFreeEnergy_of_lt_chiCrit hN hχ
  refine ⟨hf.1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith only [h]

/-- Equal slopes at distinct compositions require a supercritical interaction parameter.
At the threshold only one composition can have zero curvature. -/
theorem commonTangent_requires_supercritical_chi {N χ φ₁ φ₂ : ℝ}
    (hN : 1 ≤ N) (h₁ : φ₁ ∈ Ioo 0 1) (h₂ : φ₂ ∈ Ioo 0 1) (hlt : φ₁ < φ₂)
    (htan : fhDeriv1 N χ φ₁ = fhDeriv1 N χ φ₂) : chiCrit N < χ := by
  by_contra! hχ
  have hp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have mono : MonotoneOn (fhDeriv1 N χ) (Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
    · exact fun x hx => (hasDerivAt_fhDeriv1 hp hx).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hasDerivAt_fhDeriv1 hp (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hasDerivAt_fhDeriv1 hp hx').deriv, fhDeriv2_nonneg_iff]
      exact hχ.trans (chiCrit_le_chiSpinodal hp hx')
  have critical : ∀ x ∈ Ioo φ₁ φ₂, x = phiCrit N := by
    intro x hx
    have heq : (fun _ : ℝ => fhDeriv1 N χ φ₁) =ᶠ[𝓝 x] fhDeriv1 N χ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy' : y ∈ Ioo 0 1 := ⟨h₁.1.trans hy.1, hy.2.trans h₂.2⟩
      exact le_antisymm (mono h₁ hy' hy.1.le) (htan ▸ mono hy' h₂ hy.2.le)
    have hx' : x ∈ Ioo 0 1 := ⟨h₁.1.trans hx.1, hx.2.trans h₂.2⟩
    have hz := (hasDerivAt_fhDeriv1 (χ := χ) hp hx').unique
      ((hasDerivAt_const x (fhDeriv1 N χ φ₁)).congr_of_eventuallyEq heq.symm)
    apply (chiSpinodal_eq_chiCrit_iff hp hx').mp
    apply le_antisymm _ (chiCrit_le_chiSpinodal hp hx')
    by_contra! h
    exact ((fhDeriv2_pos_iff.mpr (hχ.trans_lt h)).ne' hz)
  obtain ⟨x, hx₁, hx₂⟩ := exists_between hlt
  obtain ⟨y, hxy, hy₂⟩ := exists_between hx₂
  exact hxy.ne ((critical x ⟨hx₁, hx₂⟩).trans (critical y ⟨hx₁.trans hxy, hy₂⟩).symm)

/-- One dimer and one solvent site give a finite weight ratio of two.
At this composition the specified contacts give a subcritical interaction. -/
theorem firstPrinciples_floryHuggins_witness :
    chiOfContacts 6 1 0 0 (1 / 6) = 1 ∧
    latticeContactEnthalpyPerSite 6 1 0 0 (1 / 6) (2 / 3) = 2 / 9 ∧
    floryMeanFieldCount 3 2 5 1 / floryMeanFieldCount 2 2 5 1 = 2 ∧
    Tendsto (finiteLatticeFreeEnergy 2 1 1 5 1) atTop (𝓝 (mixingFreeEnergy 2 1 (2 / 3))) ∧
    1 < chiCrit 2 ∧ ∀ x ∈ Ioo 0 1, ∀ y ∈ Ioo 0 1, x < y → fhDeriv1 2 1 x ≠ fhDeriv1 2 1 y := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hχ : 1 < chiCrit 2 := by
    unfold chiCrit
    have hp : 0 < Real.sqrt 2 := by positivity
    field_simp
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨by norm_num [chiOfContacts], by norm_num [latticeContactEnthalpyPerSite], ?_, ?_,
    hχ, ?_⟩
  · have h := floryMeanField_ratio_eq (N := 2) (ns := 1) (np := 1) (cEff := 5)
      (by decide) (by decide) (by norm_num)
    norm_num [Nat.choose] at h ⊢
    exact h
  · simpa using floryHuggins_freeEnergy_thermodynamic_limit (N := 2) (ns0 := 1)
      (np0 := 1) (cEff := 5) (χ := 1) (by decide) (by decide) (by decide) (by norm_num)
  · intro x hx y hy hxy ht
    exact (commonTangent_requires_supercritical_chi (by norm_num) hx hy hxy ht).not_gt hχ

open Chemlib.Foundations.Premises

/-- Express contact enthalpy in units of the molecular thermal energy. -/
@[chemlib_simp]
theorem latticeContactEnthalpy_thermal (k : BoltzmannConstant) (s : ThermalState)
    {z : ℝ} (_hz : 0 < z) (ss pp sp : ℝ) {φ : ℝ} (_hφ : φ ∈ Ioo 0 1) :
    latticeContactEnthalpyPerSite z (k.kB * s.T) ss pp sp φ =
      chiOfContacts z (k.kB * s.T) ss pp sp * φ * (1 - φ) :=
  lattice_contact_enthalpy_per_site (mul_pos k.kB_pos s.T_pos).ne'

end


open Chemlib.Foundations.Premises Chemlib.Thermodynamics.EquationOfStateClass

/-- Lattice solution with fixed interaction parameter and molar volume per site. -/
structure FloryHugginsOsmoticEOS extends GasConstant where
  /-- Number of sites occupied by a chain. -/
  N : ℝ
  /-- Molar volume per site. -/
  v : ℝ
  /-- Contact interaction parameter. -/
  χ : ℝ
  N_pos : 0 < N
  v_pos : 0 < v

/-- Unit scales give an admissible carrier. -/
theorem FloryHugginsOsmoticEOS.nonempty : Nonempty FloryHugginsOsmoticEOS :=
  ⟨⟨⟨1, one_pos⟩, 1, 1, 0, one_pos, one_pos⟩⟩

noncomputable instance : EquationOfState FloryHugginsOsmoticEOS where
  minVolume m := m.N * m.v
  minVolume_nonneg m := (mul_pos m.N_pos m.v_pos).le
  gasConstant m := m.R
  gasConstant_pos m := m.R_pos
  pressure m T V :=
    let φ := m.N * m.v / V
    m.R / m.v * (φ * mixingFreeEnergyDeriv1 m.N m.χ φ - mixingFreeEnergy m.N m.χ φ) * T

/-- At fixed interaction parameter the osmotic isochore passes through the origin. -/
theorem FloryHugginsOsmoticEOS.internal_zero (m : FloryHugginsOsmoticEOS) {T V : ℝ}
    (ht : 0 < T) (hv : m.N * m.v < V) : internalPressure m T V = 0 := by
  let φ := m.N * m.v / V
  let d := m.R / m.v * (φ * mixingFreeEnergyDeriv1 m.N m.χ φ - mixingFreeEnergy m.N m.χ φ)
  exact internalPressure_eq_zero_of_linear_in_temp m ht hv
    (by simpa using (hasDerivAt_id' T).const_mul d :
      HasDerivAt (fun t => d * t) d T) rfl

/-- Osmotic pressure per kelvin is the thermal slope at fixed dilution. -/
theorem FloryHugginsOsmoticEOS.thermalSlope (m : FloryHugginsOsmoticEOS) {T V : ℝ}
    (ht : 0 < T) (hv : m.N * m.v < V) :
    isochoricSlope m T V = EquationOfState.pressure m T V / T :=
  isochoricSlope_eq_of_internalPressure_zero m ht hv (m.internal_zero ht hv)

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Mixing free energy per mole of lattice sites at thermal scale `RT`. -/
noncomputable def molarMixingEnergy (n χ φ : ℝ)
    (RT : Quantity MolarEnergy) : Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) ((⟨mixingFreeEnergy n χ φ⟩ : Quantity Dimensionless) * RT)

/-- Recover the scalar prediction in coherent SI coordinates. -/
@[chemlib_simp] theorem molarMixingEnergy_value (n χ φ : ℝ)
    (RT : Quantity MolarEnergy) :
    (molarMixingEnergy n χ φ RT).value = (mixingFreeEnergy n χ φ) * RT.value := by
  simp only [molarMixingEnergy, Quantity.cast_value, Quantity.mul_value]

/-- Changing the unit system preserves the model's dimensionless multiplier. -/
@[chemlib_simp] theorem molarMixingEnergy_toUnits (u : UnitScale) (n χ φ : ℝ)
    (RT : Quantity MolarEnergy) :
    toUnits u (molarMixingEnergy n χ φ RT) =
      (mixingFreeEnergy n χ φ) * toUnits u RT := by
  unfold Chemlib.Foundations.UnitSystems.toUnits
  rw [molarMixingEnergy_value]
  chemlib_units

open Chemlib.Foundations Chemlib.Thermodynamics

/-- Evaluate the lattice model at the absolute temperature of a mixture phase. -/
theorem phase_mixing_energy {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) (n χ φ : ℝ) :
    (molarMixingEnergy n χ φ (molarThermalEnergyQuantity (ChemicalMixture.thermalState p))).value =
      mixingFreeEnergy n χ φ *
        ((ChemicalMixture.thermalState p).R * (ThermodynamicPhase.temperature p).T) := by
  rw [molarMixingEnergy_value, ThermodynamicPhase.temperature_eq]
  rfl

end Chemlib.PolymerAndSoftMatter.FloryHuggins

noncomputable section

namespace Chemlib.Bridges

section FloryHugginsSolutionBridge

open Chemlib.Foundations Premises Chemlib.Thermodynamics ThermodynamicPhase
open EquationOfStateClass Chemlib.PolymerAndSoftMatter

/-- Solution in mechanical contact with a solvent bath. -/
structure FloryHugginsSolutionPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : FloryHuggins.FloryHugginsOsmoticEOS
  gas_eq : thermal.R = eos.R
  /-- Molar volume. -/
  v : ℝ
  v_pos : 0 < v
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  cv_pos : 0 < cv
  /-- Measured isobaric heat capacity increment. -/
  Δc : ℝ
  Δc_nonneg : 0 ≤ Δc
  /-- Solvent bath pressure. -/
  bath : PositivePressure
  total_pos : 0 < bath.P + EquationOfState.pressure eos thermal.T v
  below_packing : eos.N * eos.v / v < 1
  stable : 0 < FloryHuggins.mixingFreeEnergyDeriv2 eos.N eos.χ (eos.N * eos.v / v)

/-- One mole at unit activity. -/
instance : ChemicalMixture FloryHugginsSolutionPhase Unit :=
  PurePhasePoint.mixture FloryHugginsSolutionPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase FloryHugginsSolutionPhase Unit :=
  PurePhasePoint.phase FloryHugginsSolutionPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v,
      p.total_pos⟩
    ⟨P, p.v, p.v_pos, p.cv, p.cv_pos,
      p.eos.v / (p.eos.R * p.thermal.T * (p.eos.N * p.eos.v / p.v) ^ 2 *
        FloryHuggins.mixingFreeEnergyDeriv2 p.eos.N p.eos.χ (p.eos.N * p.eos.v / p.v)),
      div_pos p.eos.v_pos (mul_pos (mul_pos (mul_pos p.eos.R_pos p.thermal.T_pos)
        (pow_pos (div_pos (mul_pos p.eos.N_pos p.eos.v_pos) p.v_pos) _)) p.stable),
      p.Δc,
      p.Δc_nonneg⟩

/-- Pressure agrees with the physical EOS. -/
theorem FloryHugginsSolutionPhase.pressure_eq (p : FloryHugginsSolutionPhase) :
    (pressure p).P = p.bath.P + EquationOfState.pressure p.eos p.thermal.T p.v := rfl

/-- The polymer volume fraction lies in the open composition interval. -/
theorem FloryHugginsSolutionPhase.fraction (p : FloryHugginsSolutionPhase) :
    p.eos.N * p.eos.v / p.v ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (mul_pos p.eos.N_pos p.eos.v_pos) p.v_pos, p.below_packing⟩

end FloryHugginsSolutionBridge

end

noncomputable section

section FloryHugginsPolymerBridge

open Chemlib.Foundations Premises ChemicalMixture Chemlib.Thermodynamics
open Chemlib.PolymerAndSoftMatter

/-- A lattice sample normalized to one mole of sites. -/
structure FloryHugginsPolymerMixture where
  /-- Temperature and gas constant. -/
  thermal : ThermalState
  /-- Pure component references. -/
  standard : Fin 2 → ℝ
  /-- Sites per chain. -/
  N : ℝ
  chain : 1 ≤ N
  /-- Interaction parameter. -/
  χ : ℝ
  /-- Fraction of sites occupied by polymer. -/
  φ : ℝ
  interior : φ ∈ Set.Ioo (0 : ℝ) 1

namespace FloryHugginsPolymerMixture

open FloryHuggins

/-- Partial molar mixing energies from the two lattice directions. -/
instance : ChemicalMixture FloryHugginsPolymerMixture (Fin 2) :=
  ChemicalMixture.comap fun m =>
    let g := mixingFreeEnergy m.N m.χ m.φ
    let d := mixingFreeEnergyDeriv1 m.N m.χ m.φ
    binarySample m.thermal m.standard (1 - m.φ) (m.φ / m.N)
      (Real.exp (g - m.φ * d)) (Real.exp (m.N * (g + (1 - m.φ) * d)))
      (sub_pos.mpr m.interior.2) (div_pos m.interior.1 (one_pos.trans_le m.chain))
      (Real.exp_pos _) (Real.exp_pos _)

/-- The activity sum per lattice site reconstructs the Flory–Huggins free energy. -/
theorem mixing (m : FloryHugginsPolymerMixture) :
    moles m 0 * Real.log (activity m 0) + moles m 1 * Real.log (activity m 1) =
      mixingFreeEnergy m.N m.χ m.φ := by
  let g := mixingFreeEnergy m.N m.χ m.φ
  let d := mixingFreeEnergyDeriv1 m.N m.χ m.φ
  change (1 - m.φ) * Real.log (Real.exp (g - m.φ * d)) +
    m.φ / m.N * Real.log (Real.exp (m.N * (g + (1 - m.φ) * d))) = g
  rw [Real.log_exp, Real.log_exp, ← mul_assoc, div_mul_cancel₀ _ (one_pos.trans_le m.chain).ne']
  ring

end FloryHugginsPolymerMixture

end FloryHugginsPolymerBridge

end Chemlib.Bridges

end
