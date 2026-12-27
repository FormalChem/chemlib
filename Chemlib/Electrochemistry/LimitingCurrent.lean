/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.ChemicalEngineering.DimensionalTransport
public import Chemlib.Foundations.Premises
public import Chemlib.Electrochemistry.NernstPlanck
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Steady diffusion-limited current at a planar electrode

A single electroactive species crosses a stagnant Nernst diffusion layer of
thickness `δ` between the electrode surface (`x = 0`, concentration `cs`) and the
well-stirred bulk (`x = δ`, concentration `cb`). With a supporting electrolyte the
electric-field slope and the convective velocity both vanish, so the upstream
Nernst–Planck flux reduces to the Fickian flux `J = -D c'(x)`. Steady conservation
makes that flux uniform, the profile affine, and the Faraday current density

`i = n F D (cb - cs) / δ = n F k_m (cb - cs)`,  `k_m := D / δ`.

Depleting the surface (`cs → 0`) gives the largest attainable current, the limiting
current density `i_lim = n F D cb / δ`. The surface concentration obeys
`cs / cb = 1 - i / i_lim`, so `i ≤ i_lim` exactly when `cs ≥ 0` and `i = i_lim`
exactly when `cs = 0`; `i_lim` is the least upper bound of the attainable currents.
The mass-transfer (concentration) overpotential `η = (RT/nF) log(1 - i/i_lim)` is
nonpositive, strictly decreasing in `i`, and diverges to `-∞` as `i → i_lim⁻`.

Reference: A. J. Bard and L. R. Faulkner, *Electrochemical Methods*, 2nd ed.
(Wiley, 2001), Ch. 1.

## Physical Scope

- **Physical idealizations**: Single electroactive species crossing a stagnant Nernst
  diffusion layer of thickness `δ` between the electrode surface (`x = 0`, concentration
  `cs`) and a well-stirred bulk (`x = δ`, concentration `cb`), with a supporting electrolyte
  making migration and convection vanish.
- **Validity regime**: Positive `n`, `F`, `D`, `δ` and `cb`; the Nernst–Planck flux reduces
  to the Fickian flux and steady conservation makes it uniform, giving `i_lim = n F D cb / δ`
  at surface depletion `cs = 0`.
- **Failure modes**: Nonzero migration, convection, transient diffusion, multiple species and
  currents above `i_lim` (negative surface concentration) lie outside the model; the
  concentration overpotential is defined below `i_lim`.
- **Regime-independent results**: The migration term vanishes for every charge factor.
  Bulk and diffusivity monotonicity compare positive inputs. Overpotential identities
  require positive gas constant and absolute temperature.
-/

@[expose] public section

namespace Chemlib.Electrochemistry.LimitingCurrent

open Chemlib.ChemicalEngineering Chemlib.Electrochemistry
open Filter Topology

noncomputable section

/-- Mass-transfer coefficient `k_m = D / δ`. -/
def massTransfer (D δ : ℝ) : ℝ := D / δ

/-- Faraday current density `i = n F k_m (cb - cs) = n F D (cb - cs) / δ`. -/
def current (n F D δ cs cb : ℝ) : ℝ := n * F * massTransfer D δ * (cb - cs)

/-- Limiting current density `i_lim = n F k_m cb = n F D cb / δ`. -/
def limitingCurrent (n F D δ cb : ℝ) : ℝ := n * F * massTransfer D δ * cb

/-- Nernstian concentration overpotential written in the surface concentrations. -/
def overpotential (R T n F cs cb : ℝ) : ℝ := R * T / (n * F) * Real.log (cs / cb)

/-- Concentration overpotential as a function of the measured current. -/
def concentrationOverpotential (R T n F D δ cb i : ℝ) : ℝ :=
  R * T / (n * F) * Real.log (1 - i / limitingCurrent n F D δ cb)

/-- Supporting electrolyte: the Nernst–Planck flux at zero electric-field slope and
zero convective velocity is the pure Fickian flux, for every ionic charge factor. -/
theorem migration_vanishes (D k s g : ℝ) (_hD : 0 < D) :
    NernstPlanck.flux D k s g 0 0 = -D * g := by
  unfold NernstPlanck.flux; ring

/-- Boundary data for the diffusion layer together with the supporting-electrolyte
Nernst–Planck flux law (`k` is the carried, physically irrelevant charge factor) and
steady flux conservation. The surface is at `x = 0`, the bulk at `x = δ`. -/
structure DiffusionLayer (D δ cs cb k : ℝ) (c J : ℝ → ℝ) : Prop where
  diffusivity_pos : 0 < D
  thickness_pos : 0 < δ
  bulk_pos : 0 < cb
  surface_value : c 0 = cs
  bulk_value : c δ = cb
  concentration_continuous : ContinuousOn c (Set.Icc 0 δ)
  flux_continuous : ContinuousOn J (Set.Icc 0 δ)
  nernstPlanck : ∀ x ∈ Set.Ioo 0 δ, ∃ g, HasDerivAt c g x ∧
      J x = NernstPlanck.flux D k (c x) g 0 0
  steady : ∀ x ∈ Set.Ioo 0 δ, HasDerivAt J 0 x

variable {n F D δ cs cb k R T : ℝ} {c J : ℝ → ℝ}

/-- The supporting-electrolyte layer is a steady Fick slab, inheriting the upstream
boundary-value problem. -/
theorem toFick (h : DiffusionLayer D δ cs cb k c J) :
    FickDiffusion.SteadySlabProfile D δ cs cb c J where
  diffusivity_pos := h.diffusivity_pos
  thickness_pos := h.thickness_pos
  left_value := h.surface_value
  right_value := h.bulk_value
  concentration_continuous := h.concentration_continuous
  flux_continuous := h.flux_continuous
  fick := by
    intro x hx
    obtain ⟨g, hg, hJ⟩ := h.nernstPlanck x hx
    exact ⟨g, hg, by rw [hJ, migration_vanishes _ _ _ _ h.diffusivity_pos]⟩
  steady := h.steady

/-- The concentration profile is affine between the surface and bulk values. -/
theorem concentration_profile (h : DiffusionLayer D δ cs cb k c J) {x : ℝ}
    (hx : x ∈ Set.Icc 0 δ) : c x = cs + (cb - cs) * (x / δ) := by
  rw [FickDiffusion.concentration_eq_affine (toFick h) hx]
  unfold FickDiffusion.affineConcentration
  ring

/-- The steady diffusion flux is uniform and set by the mean concentration slope. -/
theorem flux_eq (h : DiffusionLayer D δ cs cb k c J) {x : ℝ}
    (hx : x ∈ Set.Icc 0 δ) : J x = D * (cs - cb) / δ :=
  NernstPlanck.zero_field_slab (toFick h) hx

/-- The Faraday current density consuming the species at the surface equals `current`. -/
theorem faraday_current (_hn : 0 < n) (_hF : 0 < F)
    (h : DiffusionLayer D δ cs cb k c J) {x : ℝ}
    (hx : x ∈ Set.Icc 0 δ) : -(n * F) * J x = current n F D δ cs cb := by
  rw [flux_eq h hx]
  unfold current massTransfer
  ring

/-- Mass-transfer-coefficient form of the current density. -/
theorem current_eq_massTransfer (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (_hδ : 0 < δ) (_hcb : 0 < cb) :
    current n F D δ cs cb = n * F * massTransfer D δ * (cb - cs) := rfl

/-- Explicit form of the current density `i = n F D (cb - cs) / δ`. -/
theorem current_eq (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (_hδ : 0 < δ) (_hcb : 0 < cb) :
    current n F D δ cs cb = n * F * D * (cb - cs) / δ := by
  unfold current massTransfer; ring

/-- Mass-transfer-coefficient form of the limiting current density. -/
theorem limitingCurrent_eq_massTransfer (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (_hδ : 0 < δ) (_hcb : 0 < cb) :
    limitingCurrent n F D δ cb = n * F * massTransfer D δ * cb := rfl

/-- Explicit form of the limiting current density `i_lim = n F D cb / δ`. -/
theorem limitingCurrent_eq (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (_hδ : 0 < δ) (_hcb : 0 < cb) :
    limitingCurrent n F D δ cb = n * F * D * cb / δ := by
  unfold limitingCurrent massTransfer; ring

/-- Surface depletion: the limiting current is the current at vanishing surface
concentration. -/
theorem limitingCurrent_eq_current_zero (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (_hδ : 0 < δ) (_hcb : 0 < cb) :
    limitingCurrent n F D δ cb = current n F D δ 0 cb := by
  unfold limitingCurrent current; ring

private theorem coeff_pos (hn : 0 < n) (hF : 0 < F) (hD : 0 < D) (hδ : 0 < δ) :
    0 < n * F * massTransfer D δ := by
  have hmt : 0 < massTransfer D δ := by unfold massTransfer; positivity
  positivity

/-- Positivity of the limiting current density. -/
theorem limitingCurrent_pos (hn : 0 < n) (hF : 0 < F) (hD : 0 < D) (hδ : 0 < δ)
    (hcb : 0 < cb) : 0 < limitingCurrent n F D δ cb := by
  unfold limitingCurrent massTransfer; positivity

/-- A current is at most limiting exactly when the surface concentration is nonnegative. -/
theorem le_limiting_iff_surface_nonneg (hn : 0 < n) (hF : 0 < F) (hD : 0 < D)
    (hδ : 0 < δ) (_hcb : 0 < cb) :
    0 ≤ cs ↔ current n F D δ cs cb ≤ limitingCurrent n F D δ cb := by
  have hco := coeff_pos hn hF hD hδ
  unfold current limitingCurrent
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left (by linarith) hco.le
  · intro h
    have := le_of_mul_le_mul_left h hco
    linarith

/-- The current equals the limiting current exactly at surface depletion. -/
theorem eq_limiting_iff_surface_zero (hn : 0 < n) (hF : 0 < F) (hD : 0 < D)
    (hδ : 0 < δ) (_hcb : 0 < cb) :
    cs = 0 ↔ current n F D δ cs cb = limitingCurrent n F D δ cb := by
  have hco := coeff_pos hn hF hD hδ
  unfold current limitingCurrent
  constructor
  · intro h; rw [h]; ring
  · intro h
    have := mul_left_cancel₀ hco.ne' h
    linarith

/-- Exact surface-concentration relation `cs / cb = 1 - i / i_lim`. -/
theorem surface_relation (hn : 0 < n) (hF : 0 < F) (hD : 0 < D) (hδ : 0 < δ)
    (hcb : 0 < cb) :
    cs / cb = 1 - current n F D δ cs cb / limitingCurrent n F D δ cb := by
  have hco := coeff_pos hn hF hD hδ
  have h : current n F D δ cs cb / limitingCurrent n F D δ cb = (cb - cs) / cb := by
    unfold current limitingCurrent
    rw [mul_div_mul_left _ _ hco.ne']
  rw [h, ← div_self hcb.ne', div_sub_div_same]
  congr 1
  ring

/-- `i_lim` is the least upper bound of the currents attainable over `cs ∈ (0, cb]`. -/
theorem isLUB_limitingCurrent (hn : 0 < n) (hF : 0 < F) (hD : 0 < D) (hδ : 0 < δ)
    (hcb : 0 < cb) :
    IsLUB ((fun cs => current n F D δ cs cb) '' Set.Ioc 0 cb)
      (limitingCurrent n F D δ cb) := by
  constructor
  · rintro y ⟨s, hs, rfl⟩
    exact (le_limiting_iff_surface_nonneg hn hF hD hδ hcb).1 hs.1.le
  · intro u hu
    by_contra hlt
    rw [not_le] at hlt
    have hco := coeff_pos hn hF hD hδ
    have key : ∀ t, current n F D δ t cb
        = limitingCurrent n F D δ cb - (n * F * massTransfer D δ) * t := by
      intro t; unfold current limitingCurrent; ring
    set co := n * F * massTransfer D δ with _hcodef
    set L := limitingCurrent n F D δ cb with _hLdef
    have hden : (0 : ℝ) < 2 * co := by positivity
    have hεpos : 0 < (L - u) / (2 * co) := div_pos (by linarith) hden
    have hs_pos : 0 < min cb ((L - u) / (2 * co)) := lt_min hcb hεpos
    have hs_le : min cb ((L - u) / (2 * co)) ≤ cb := min_le_left _ _
    have hmem : min cb ((L - u) / (2 * co)) ∈ Set.Ioc 0 cb := ⟨hs_pos, hs_le⟩
    have hub : current n F D δ (min cb ((L - u) / (2 * co))) cb ≤ u := hu ⟨_, hmem, rfl⟩
    rw [key] at hub
    have h1 : min cb ((L - u) / (2 * co)) ≤ (L - u) / (2 * co) := min_le_right _ _
    have h2 : co * min cb ((L - u) / (2 * co)) ≤ co * ((L - u) / (2 * co)) :=
      mul_le_mul_of_nonneg_left h1 hco.le
    have h3 : co * ((L - u) / (2 * co)) = (L - u) / 2 := by field_simp
    linarith [h2, h3, hub]

/-- `i_lim` is the greatest current attained over `cs ∈ [0, cb]`, at surface depletion. -/
theorem isGreatest_limitingCurrent (hn : 0 < n) (hF : 0 < F) (hD : 0 < D) (hδ : 0 < δ)
    (hcb : 0 < cb) :
    IsGreatest ((fun cs => current n F D δ cs cb) '' Set.Icc 0 cb)
      (limitingCurrent n F D δ cb) := by
  constructor
  · exact ⟨0, ⟨le_refl 0, hcb.le⟩, (limitingCurrent_eq_current_zero hn hF hD hδ hcb).symm⟩
  · rintro y ⟨s, hs, rfl⟩
    exact (le_limiting_iff_surface_nonneg hn hF hD hδ hcb).1 hs.1

/-- The limiting current scales linearly with the bulk concentration. -/
theorem limitingCurrent_scale_bulk (s : ℝ) (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (_hδ : 0 < δ) (_hcb : 0 < cb) (_hs : 0 < s) :
    limitingCurrent n F D δ (s * cb) = s * limitingCurrent n F D δ cb := by
  unfold limitingCurrent; ring

/-- The limiting current is strictly increasing in the bulk concentration. -/
theorem limitingCurrent_strictMono_bulk (hn : 0 < n) (hF : 0 < F) (hD : 0 < D)
    (hδ : 0 < δ) : StrictMonoOn (fun x => limitingCurrent n F D δ x) (Set.Ioi 0) := by
  have hco := coeff_pos hn hF hD hδ
  intro a _ b _ h
  simp only [limitingCurrent]
  exact mul_lt_mul_of_pos_left h hco

/-- The limiting current is strictly increasing in the diffusivity. -/
theorem limitingCurrent_strictMono_diffusivity (hn : 0 < n) (hF : 0 < F) (hδ : 0 < δ)
    (hcb : 0 < cb) : StrictMonoOn (fun x => limitingCurrent n F x δ cb) (Set.Ioi 0) := by
  intro a _ b _ h
  have e : ∀ x : ℝ, limitingCurrent n F x δ cb = n * F * cb / δ * x := fun x => by
    unfold limitingCurrent massTransfer; ring
  simp only [e]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- The limiting current strictly decreases with the diffusion-layer thickness. -/
theorem limitingCurrent_strictAntiOn_thickness (hn : 0 < n) (hF : 0 < F) (hD : 0 < D)
    (hcb : 0 < cb) : StrictAntiOn (fun x => limitingCurrent n F D x cb) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have e : ∀ t : ℝ, limitingCurrent n F D t cb = n * F * D * cb / t := fun t => by
    unfold limitingCurrent massTransfer; ring
  simp only [e]
  exact div_lt_div_of_pos_left (by positivity) hx hxy

/-- Exact thickness derivative `d i_lim / d δ = -(n F D cb) / δ²`. -/
theorem limitingCurrent_hasDerivAt_thickness (_hn : 0 < n) (_hF : 0 < F) (_hD : 0 < D)
    (hδ : 0 < δ) (_hcb : 0 < cb) :
    HasDerivAt (fun x => limitingCurrent n F D x cb) (-(n * F * D * cb) / δ ^ 2) δ := by
  have hfun : (fun x => limitingCurrent n F D x cb) = fun x : ℝ => n * F * D * cb * x⁻¹ := by
    funext x; unfold limitingCurrent massTransfer; ring
  rw [hfun, show -(n * F * D * cb) / δ ^ 2 = n * F * D * cb * (-(δ ^ 2)⁻¹) by ring]
  exact (hasDerivAt_inv hδ.ne').const_mul (n * F * D * cb)

/-- The two overpotential forms agree through the surface-concentration relation at
positive surface concentration. -/
theorem concentrationOverpotential_eq_surface (hn : 0 < n) (hF : 0 < F) (hD : 0 < D)
    (hδ : 0 < δ) (hcb : 0 < cb) (_hcs : 0 < cs) (_hR : 0 < R) (_hT : 0 < T) :
    concentrationOverpotential R T n F D δ cb (current n F D δ cs cb)
      = overpotential R T n F cs cb := by
  have hco := coeff_pos hn hF hD hδ
  have hratio : current n F D δ cs cb / limitingCurrent n F D δ cb = (cb - cs) / cb := by
    unfold current limitingCurrent
    rw [mul_div_mul_left _ _ hco.ne']
  have harg : 1 - current n F D δ cs cb / limitingCurrent n F D δ cb = cs / cb := by
    rw [hratio, ← div_self hcb.ne', div_sub_div_same]
    congr 1
    ring
  unfold concentrationOverpotential overpotential
  rw [harg]

/-- The concentration overpotential is nonpositive below the limiting current. -/
theorem concentrationOverpotential_nonpos (hn : 0 < n) (hF : 0 < F) (hR : 0 < R)
    (hT : 0 < T) (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) {i : ℝ} (hi0 : 0 ≤ i)
    (hilt : i < limitingCurrent n F D δ cb) :
    concentrationOverpotential R T n F D δ cb i ≤ 0 := by
  have hL : 0 < limitingCurrent n F D δ cb := limitingCurrent_pos hn hF hD hδ hcb
  have hpos : 0 < 1 - i / limitingCurrent n F D δ cb := by
    rw [sub_pos, div_lt_one hL]; exact hilt
  have hle : 1 - i / limitingCurrent n F D δ cb ≤ 1 := by
    have := div_nonneg hi0 hL.le; linarith
  have hlog : Real.log (1 - i / limitingCurrent n F D δ cb) ≤ 0 := Real.log_nonpos hpos.le hle
  have hc : 0 ≤ R * T / (n * F) := le_of_lt (div_pos (mul_pos hR hT) (mul_pos hn hF))
  unfold concentrationOverpotential
  exact mul_nonpos_of_nonneg_of_nonpos hc hlog

/-- The concentration overpotential strictly decreases with the current. -/
theorem concentrationOverpotential_strictAntiOn (hn : 0 < n) (hF : 0 < F) (hR : 0 < R)
    (hT : 0 < T) (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) :
    StrictAntiOn (fun i => concentrationOverpotential R T n F D δ cb i)
      (Set.Ico 0 (limitingCurrent n F D δ cb)) := by
  have hL : 0 < limitingCurrent n F D δ cb := limitingCurrent_pos hn hF hD hδ hcb
  have hc : 0 < R * T / (n * F) := div_pos (mul_pos hR hT) (mul_pos hn hF)
  intro a _ b hb hab
  simp only [concentrationOverpotential]
  refine mul_lt_mul_of_pos_left ?_ hc
  refine Real.log_lt_log ?_ ?_
  · rw [sub_pos, div_lt_one hL]; exact hb.2
  · have hdiv : a / limitingCurrent n F D δ cb < b / limitingCurrent n F D δ cb := by
      have h2 : a * (limitingCurrent n F D δ cb)⁻¹ < b * (limitingCurrent n F D δ cb)⁻¹ :=
        mul_lt_mul_of_pos_right hab (inv_pos.mpr hL)
      simpa only [div_eq_mul_inv] using h2
    linarith

/-- The concentration overpotential diverges to `-∞` as the current approaches `i_lim`. -/
theorem concentrationOverpotential_tendsto_atBot (hn : 0 < n) (hF : 0 < F) (hR : 0 < R)
    (hT : 0 < T) (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) :
    Tendsto (fun i => concentrationOverpotential R T n F D δ cb i)
      (nhdsWithin (limitingCurrent n F D δ cb) (Set.Iio (limitingCurrent n F D δ cb)))
      atBot := by
  have hL : 0 < limitingCurrent n F D δ cb := limitingCurrent_pos hn hF hD hδ hcb
  have hc : 0 < R * T / (n * F) := div_pos (mul_pos hR hT) (mul_pos hn hF)
  have hcont : Continuous (fun i : ℝ => 1 - i / limitingCurrent n F D δ cb) := by fun_prop
  have htend0 : Tendsto (fun i : ℝ => 1 - i / limitingCurrent n F D δ cb)
      (nhds (limitingCurrent n F D δ cb)) (nhds 0) := by
    have h := hcont.tendsto (limitingCurrent n F D δ cb)
    rwa [show (1 : ℝ) - limitingCurrent n F D δ cb / limitingCurrent n F D δ cb = 0
        by rw [div_self hL.ne', sub_self]] at h
  have harg : Tendsto (fun i : ℝ => 1 - i / limitingCurrent n F D δ cb)
      (nhdsWithin (limitingCurrent n F D δ cb) (Set.Iio (limitingCurrent n F D δ cb)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact htend0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with i hi
      rw [Set.mem_Ioi, sub_pos, div_lt_one hL]
      exact hi
  have hcomp := Real.tendsto_log_nhdsGT_zero.comp harg
  have hfin := hcomp.const_mul_atBot hc
  simpa only [concentrationOverpotential, Function.comp_def] using hfin

open Chemlib.Foundations.Premises

/-- A positive surface concentration keeps the current strictly below its diffusion limit. -/
theorem current_lt_limiting_of_positive_surface (f : FaradayConstant)
    (surface bulk : PositiveConcentration) (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) :
    current n f.F D δ surface.c bulk.c < limitingCurrent n f.F D δ bulk.c :=
  lt_of_le_of_ne
    ((le_limiting_iff_surface_nonneg hn f.F_pos hD hδ bulk.c_pos).mp surface.c_pos.le)
    (fun h => surface.c_pos.ne'
      ((eq_limiting_iff_surface_zero hn f.F_pos hD hδ bulk.c_pos).mpr h))

open Chemlib.Foundations.Units DimensionalTransport

/-- A stagnant layer at any prescribed surface concentration realizes the steady model. -/
theorem affineDiffusionLayer (hD : 0 < D) (hδ : 0 < δ) (hcb : 0 < cb) (cs k : ℝ) :
    DiffusionLayer D δ cs cb k (FickDiffusion.affineConcentration δ cs cb)
      (fun _ => FickDiffusion.slabFlux D δ (cs - cb)) := by
  have h := FickDiffusion.affineSolution (a := cs) (b := cb) hD hδ
  refine ⟨hD, hδ, hcb, h.left_value, h.right_value, h.concentration_continuous,
    h.flux_continuous, ?_, h.steady⟩
  intro x hx
  obtain ⟨g, hg, hJ⟩ := h.fick x hx
  exact ⟨g, hg, by rw [migration_vanishes _ _ _ _ hD, hJ]⟩

/-- Multiplying the inward molar flux by molar charge gives current per area. -/
def filmCurrentDensity (n : ℝ) (f : Quantity MolarCharge) (D : Quantity Diffusivity)
    (δ : Quantity (base .length)) (surface bulk : Quantity Concentration) :
    Quantity (base .current - Area) :=
  Quantity.cast (by dim_eq) ((n • f) * FickDiffusion.boundaryFlux D δ bulk surface)

/-- The dimensional current has the sign convention of the consuming electrode. -/
@[chemlib_simp] theorem filmCurrentDensity_value (n : ℝ) (f : Quantity MolarCharge)
    (D : Quantity Diffusivity) (δ : Quantity (base .length))
    (surface bulk : Quantity Concentration) :
    (filmCurrentDensity n f D δ surface bulk).value =
      current n f.value D.value δ.value surface.value bulk.value := by
  rw [filmCurrentDensity, Quantity.cast_value, Quantity.mul_value, Quantity.smul_value,
    FickDiffusion.boundaryFlux_value, FickDiffusion.slabFlux_eval, current, massTransfer]
  ring

open Chemlib.Foundations

/-- Equal bulk and surface concentrations give zero current. -/
@[chemlib_simp] theorem current_self (n F D δ cb : ℝ) : current n F D δ cb cb = 0 := by
  simp [current]

/-- At complete surface depletion the current is diffusion limited. -/
@[chemlib_simp] theorem current_depleted (n F D δ cb : ℝ) :
    current n F D δ 0 cb = limitingCurrent n F D δ cb := by
  simp [current, limitingCurrent]

/-- A fractional surface depletion draws the same fraction of a calibrated limiting current. -/
theorem current_of_depletion_fraction {M : Type*} [LinearTransportLaw M] (m : M)
    {n F D δ cb : ℝ} (a : ℝ) (h : LinearTransportLaw.J m cb = limitingCurrent n F D δ cb) :
    LinearTransportLaw.J m (a * cb) = current n F D δ ((1 - a) * cb) cb := by
  rw [LinearTransportLaw.flux_smul, h, limitingCurrent, current]
  ring

end
end Chemlib.Electrochemistry.LimitingCurrent
