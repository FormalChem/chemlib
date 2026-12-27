/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.ChemicalEngineering.DimensionalTransport
public import Chemlib.ChemicalEngineering.Transport
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.ChemicalPotential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Steady one-dimensional Fick diffusion

A dilute binary mixture diffuses through a plane slab of constant diffusivity.
There is no convection or reaction. The flux and concentration are continuous
up to the faces, and the differential laws hold in the interior. Flux is
positive in the direction from the left face to the right face.

For films in series, interface concentrations are shared by adjacent films.
Each film carries the same flux, and its coefficient relates that flux to its
own concentration drop. Summing the drops eliminates the internal interfaces.

## Physical Scope

- **Dimensions and positivity**: Diffusivity `D` (`m²·s⁻¹`, `diffusivity_pos : 0 < D`), slab
  thickness `L` (`m`, `thickness_pos : 0 < L`), face concentrations `a, b` and profile `c`
  (`mol·m⁻³`), and molar flux `J` (`mol·m⁻²·s⁻¹`); for `FilmsInSeries`, each film mass-transfer
  coefficient `k i` (`m·s⁻¹`) carries `0 < k i` directly in theorem hypotheses.
  Molar mobility `u` (`mol·s·kg⁻¹`), gas constant `R` (`J·mol⁻¹·K⁻¹`) and temperature `T` (`K`)
  are positive in the mobility model. The standard potential `mu0` is in `J·mol⁻¹`.
- **Model choices**: Models steady one-dimensional diffusive transport across a planar slab of
  spatially constant diffusivity with no convection and no homogeneous reaction (`steady` enforces
  zero flux derivative, `fick` enforces `J x = -D * dc/dx` on `(0, L)`, with continuity on `[0, L]`
  and Dirichlet face values `left_value`, `right_value`); `FilmsInSeries` assumes continuous
  interface concentrations and equal flux across `n` films in series.
  The mobility model assumes the linear response law `J = -u c ∂ₓμ` of irreversible
  thermodynamics. Differentiating the ideal dilute chemical potential gives Fick's law
  with the Einstein (Nernst–Einstein) identification `D := u * R * T`.
- **Validity window**: No independent dimensionless parameter (such as Péclet or Damköhler number)
  is formalized in this module; validity holds in the dilute, stagnant, nonreacting steady-state
  slab regime where `D` is independent of concentration. For the logarithm, concentration
  is expressed relative to a fixed unit concentration, with the reference absorbed into
  `mu0`. Only the open slab requires positive concentration in the mobility model.
- **Failure modes**: Violating `steady` (transient accumulation or interior reaction) or allowing
  concentration-dependent `D` invalidates the affine profile `concentration_eq_affine`, the slab
  flux formula `steadyFlux_eq`, and `steadySlabProfile_bridge`. Nevertheless, `steadyFlux_constant`
  still holds from `flux_continuous` and `steady` without `fick`, and the algebraic scaling laws
  `slabFlux_scale_diffusivity`, `slabFlux_scale_drop` and series-resistance identity
  `series_reciprocal` remain valid independently of the slab boundary-value problem.
- **Prerequisite structure**: `IsDiluteMobilityTransport` (11 local fields) implies
  `SteadySlabProfile` (8 local fields). Neither structure has a parent.
-/
@[expose] public section
namespace Chemlib.ChemicalEngineering.FickDiffusion

open Chemlib.Thermodynamics
open Set
open scoped BigOperators

open Chemlib.Foundations.Premises (GasConstant ThermalState)

noncomputable section

/-- Boundary data, Fick's local law and steady flux conservation on a slab. -/
structure SteadySlabProfile (D L a b : ℝ) (c J : ℝ → ℝ) : Prop where
  diffusivity_pos : 0 < D
  thickness_pos : 0 < L
  left_value : c 0 = a
  right_value : c L = b
  concentration_continuous : ContinuousOn c (Icc 0 L)
  flux_continuous : ContinuousOn J (Icc 0 L)
  fick : ∀ x ∈ Ioo 0 L, ∃ g, HasDerivAt c g x ∧ J x = -D * g
  steady : ∀ x ∈ Ioo 0 L, HasDerivAt J 0 x

/-- Steady linear response to an ideal dilute chemical potential gradient. -/
structure IsDiluteMobilityTransport (u R T L a b mu0 : ℝ) (c J : ℝ → ℝ) : Prop where
  mobility_pos : 0 < u
  R_pos : 0 < R
  T_pos : 0 < T
  thickness_pos : 0 < L
  left_value : c 0 = a
  right_value : c L = b
  concentration_continuous : ContinuousOn c (Icc 0 L)
  flux_continuous : ContinuousOn J (Icc 0 L)
  concentration_pos : ∀ x ∈ Ioo 0 L, 0 < c x
  mobility_flux : ∀ x ∈ Ioo 0 L, ∃ g, HasDerivAt c g x ∧
    J x = -u * c x * deriv (fun t => ChemicalPotential.chemicalPotential mu0 R T (c t)) x
  steady : ∀ x ∈ Ioo 0 L, HasDerivAt J 0 x

section Mobility

variable {u R T mu0 : ℝ} {c J : ℝ → ℝ}

/-- The positive molar gas constant of the model. -/
def IsDiluteMobilityTransport.toGasConstant {L a b : ℝ}
    (h : IsDiluteMobilityTransport u R T L a b mu0 c J) : GasConstant :=
  ⟨R, h.R_pos⟩

/-- The absolute temperature and gas constant of the model. -/
def IsDiluteMobilityTransport.toThermalState {L a b : ℝ}
    (h : IsDiluteMobilityTransport u R T L a b mu0 c J) : ThermalState :=
  ⟨⟨T, h.T_pos⟩, h.toGasConstant⟩

/-- The derivative of log concentration cancels the concentration in the mobility law. -/
theorem fick_of_chemicalPotential_gradient {x g : ℝ} (hc : 0 < c x) (hg : HasDerivAt c g x)
    (hJ : J x = -u * c x * deriv (fun t => ChemicalPotential.chemicalPotential mu0 R T (c t)) x) :
    J x = -(u * R * T) * g := by
  have hμ := (((hg.log hc.ne').const_mul (R * T)).const_add mu0).deriv
  rw [hJ]
  unfold ChemicalPotential.chemicalPotential
  rw [hμ]
  field_simp [hc.ne']

/-- The Einstein diffusivity transfers the mobility model to the slab problem. -/
theorem steadySlabProfile_of_diluteMobilityTransport {L a b : ℝ}
    (h : IsDiluteMobilityTransport u R T L a b mu0 c J) :
    SteadySlabProfile (u * R * T) L a b c J where
  diffusivity_pos := mul_pos (mul_pos h.mobility_pos h.R_pos) h.T_pos
  thickness_pos := h.thickness_pos
  left_value := h.left_value
  right_value := h.right_value
  concentration_continuous := h.concentration_continuous
  flux_continuous := h.flux_continuous
  fick := by
    intro x hx
    obtain ⟨g, hg, hJ⟩ := h.mobility_flux x hx
    exact ⟨g, hg, fick_of_chemicalPotential_gradient (h.concentration_pos x hx) hg hJ⟩
  steady := h.steady

/-- A unit slope drives a nonzero flux even with zero concentration at the left face. -/
theorem isDiluteMobilityTransport_witness :
    ∃ u R T L a b mu0 c J, IsDiluteMobilityTransport u R T L a b mu0 c J := by
  refine ⟨1, 1, 1, 1, 0, 1, 0, id, fun _ => -1, one_pos, one_pos, one_pos, one_pos,
    rfl, rfl, continuousOn_id, continuousOn_const, fun _ hx => hx.1, ?_,
    fun x _ => hasDerivAt_const x _⟩
  intro x hx
  refine ⟨1, hasDerivAt_id x, ?_⟩
  simp [ChemicalPotential.chemicalPotential, Real.deriv_log, hx.1.ne']

end Mobility

/-- Affine interpolant for the two face concentrations. -/
def affineConcentration (L a b x : ℝ) : ℝ := a + ((b - a) / L) * x

/-- Flux obtained from the local Fick law on the affine solution with drop d. -/
def slabFlux (D L d : ℝ) : ℝ := -D * deriv (affineConcentration L d 0) 0

@[chemlib_simp] theorem affineConcentration_zero (L a b : ℝ) :
    affineConcentration L a b 0 = a := by
  simp [affineConcentration]

@[chemlib_simp] theorem affineConcentration_length {L : ℝ} (hL : L ≠ 0) (a b : ℝ) :
    affineConcentration L a b L = b := by
  rw [affineConcentration, div_mul_cancel₀ _ hL, add_sub_cancel]

private theorem affine_derivative (L a b x : ℝ) :
    HasDerivAt (affineConcentration L a b) ((b - a) / L) x := by
  unfold affineConcentration
  exact (((hasDerivAt_id x).const_mul ((b - a) / L)).const_add a).congr_deriv (mul_one _)

@[chemlib_simp] theorem slabFlux_eval (D L d : ℝ) : slabFlux D L d = D * d / L := by
  rw [slabFlux, (affine_derivative ..).deriv]
  ring

@[gcongr] theorem slabFlux_le_slabFlux_of_drop_le {D L d₁ d₂ : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hd : d₁ ≤ d₂) : slabFlux D L d₁ ≤ slabFlux D L d₂ := by
  rw [slabFlux_eval, slabFlux_eval]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hD) hL

private theorem increment_of_slope {f : ℝ → ℝ} {L x m : ℝ}
    (hc : ContinuousOn f (Icc 0 L)) (hd : ∀ t ∈ Ioo 0 L, HasDerivAt f m t)
    (hx : x ∈ Icc 0 L) : f x - f 0 = m * x := by
  rcases hx.1.eq_or_lt with he | hp
  · simp [← he]
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => m) hp
    (hc.mono (Icc_subset_Icc_right hx.2))
    (fun t ht => hd t ⟨ht.1, ht.2.trans_le hx.2⟩)
  simpa only [sub_zero] using ((eq_div_iff (sub_ne_zero.mpr hp.ne')).mp hs).symm

variable {D L a b : ℝ} {c J : ℝ → ℝ}

/-- Steady conservation makes the flux uniform, including at both faces. -/
theorem steadyFlux_constant (h : SteadySlabProfile D L a b c J) {x : ℝ}
    (hx : x ∈ Icc 0 L) : J x = J 0 := by
  simpa only [zero_mul, sub_eq_zero] using increment_of_slope h.flux_continuous h.steady hx

/-- The mean concentration slope fixes the uniform slab flux. -/
theorem steadyFlux_eq (h : SteadySlabProfile D L a b c J) {x : ℝ} (hx : x ∈ Icc 0 L) :
    J x = D * (a - b) / L := by
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope c (deriv c) h.thickness_pos
    h.concentration_continuous (fun u hu => by
      obtain ⟨_, hd, _⟩ := h.fick u hu
      exact hd.differentiableAt.hasDerivAt)
  obtain ⟨g, hd, hf⟩ := h.fick t ht
  rw [hd.deriv, h.left_value, h.right_value, sub_zero] at hs
  rw [steadyFlux_constant h hx, ← steadyFlux_constant h (Ioo_subset_Icc_self ht), hf, hs]
  ring

/-- Uniform flux and positive diffusivity fix the entire concentration profile. -/
theorem concentration_eq_affine (h : SteadySlabProfile D L a b c J) {x : ℝ}
    (hx : x ∈ Icc 0 L) : c x = affineConcentration L a b x := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt c ((b - a) / L) t := by
    obtain ⟨g, hg, hf⟩ := h.fick t ht
    apply hg.congr_deriv
    apply mul_left_cancel₀ h.diffusivity_pos.ne'
    rw [steadyFlux_eq h (Ioo_subset_Icc_self ht)] at hf
    linear_combination hf
  have hi := increment_of_slope h.concentration_continuous hd hx
  rw [h.left_value] at hi
  unfold affineConcentration
  linarith only [hi]

/-- Both observables of every solution agree with their boundary-determined values. -/
theorem steadySlabProfile_bridge (h : SteadySlabProfile D L a b c J) :
    ∀ x ∈ Icc 0 L, c x = affineConcentration L a b x ∧ J x = D * (a - b) / L :=
  fun _ hx => ⟨concentration_eq_affine h hx, steadyFlux_eq h hx⟩

/-- The affine profile and its constant flux realize the boundary value problem. -/
theorem affineSolution (hD : 0 < D) (hL : 0 < L) :
    SteadySlabProfile D L a b (affineConcentration L a b) (fun _ => slabFlux D L (a - b)) where
  diffusivity_pos := hD
  thickness_pos := hL
  left_value := by simp [affineConcentration]
  right_value := by simp [affineConcentration, hL.ne']
  concentration_continuous := fun x _ => (affine_derivative L a b x).continuousAt.continuousWithinAt
  flux_continuous := continuousOn_const
  fick := fun x _ => ⟨_, affine_derivative L a b x, by rw [slabFlux_eval]; ring⟩
  steady := fun x _ => hasDerivAt_const x _

/-- Scaling the diffusivity scales the flux by the same factor. -/
theorem slabFlux_scale_diffusivity (s D L d : ℝ) :
    slabFlux (s * D) L d = s * slabFlux D L d := by simp only [slabFlux_eval]; ring

/-- Scaling the concentration drop scales the flux by the same factor. -/
theorem slabFlux_scale_drop (s D L d : ℝ) :
    slabFlux D L (s * d) = s * slabFlux D L d := by simp only [slabFlux_eval]; ring

/-- With positive driving drop the flux strictly decreases with positive thickness. -/
theorem slabFlux_strictAntiOn_thickness {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    StrictAntiOn (fun L => slabFlux D L d) (Ioi 0) := by
  intro x hx y _ hxy
  simp only [slabFlux_eval]
  exact div_lt_div_of_pos_left (mul_pos hD hd) hx hxy

/-- With positive driving drop the flux strictly increases with diffusivity. -/
theorem slabFlux_strictMono_diffusivity {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    StrictMono (fun D => slabFlux D L d) := by
  intro x y hxy
  simpa only [slabFlux_eval] using div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hd) hL

/-- Flux strictly increases with the signed concentration drop. -/
theorem slabFlux_strictMono_drop {D L : ℝ} (hD : 0 < D) (hL : 0 < L) :
    StrictMono (slabFlux D L) := by
  intro x y hxy
  simpa only [slabFlux_eval] using div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hD) hL

/-- A single slab obeys the film law with mass-transfer coefficient D / L. -/
theorem filmLaw_of_slab (h : SteadySlabProfile D L a b c J) {x : ℝ} (hx : x ∈ Icc 0 L) :
    J x = (D / L) * (a - b) := by rw [steadyFlux_eq h hx]; ring

/-- Film i joins nodes i and i+1. Sharing nodes enforces concentration continuity. -/
def FilmsInSeries (n : ℕ) (k s : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ i < n, q = k i * (s i - s (i + 1))

variable {n : ℕ} {k s : ℕ → ℝ} {q : ℝ}

private theorem film_drop (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i)
    {i : ℕ} (hi : i < n) : s i - s (i + 1) = q * (1 / k i) := by
  rw [hf i hi]
  field_simp [(hk i hi).ne']

/-- Telescoping the film drops gives the driving drop at any common flux. -/
theorem series_drop (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i) :
    s 0 - s n = q * ∑ i ∈ Finset.range n, 1 / k i := by
  rw [Finset.mul_sum]
  calc
    s 0 - s n = ∑ i ∈ Finset.range n, (s i - s (i + 1)) := by
      simpa only [neg_sub_neg] using (Finset.sum_range_sub (fun i => -s i) n).symm
    _ = _ := Finset.sum_congr rfl fun i hi => film_drop hf hk (Finset.mem_range.mp hi)

private theorem resistance_pos (hn : 0 < n) (hk : ∀ i < n, 0 < k i) :
    0 < ∑ i ∈ Finset.range n, 1 / k i :=
  Finset.sum_pos (fun i hi => one_div_pos.mpr (hk i (Finset.mem_range.mp hi)))
    ⟨0, Finset.mem_range.mpr hn⟩

/-- The series flux is determined for every driving drop, including zero. -/
theorem series_flux_eq (hn : 0 < n) (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i) :
    q = (s 0 - s n) / (∑ i ∈ Finset.range n, 1 / k i) :=
  (eq_div_iff (resistance_pos hn hk).ne').mpr (series_drop hf hk).symm

/-- A nonzero-flux measurement of the overall coefficient K gives additive resistances. -/
theorem series_reciprocal {K : ℝ} (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i)
    (hq : q ≠ 0) (hK : q = K * (s 0 - s n)) : 1 / K = ∑ i ∈ Finset.range n, 1 / k i := by
  have hK' : K ≠ 0 := fun he => hq (by simpa [he] using hK)
  rw [series_drop hf hk] at hK
  apply (div_eq_iff hK').mpr
  apply mul_left_cancel₀ hq
  linear_combination hK

/-- Every film coefficient bounds the overall coefficient from above. -/
theorem series_coefficient_le_film {K : ℝ} (hf : FilmsInSeries n k s q)
    (hk : ∀ i < n, 0 < k i) (hq : q ≠ 0) (hK : q = K * (s 0 - s n))
    {i : ℕ} (hi : i < n) : K ≤ k i := by
  apply le_of_one_div_le_one_div (hk i hi)
  rw [series_reciprocal hf hk hq hK]
  exact Finset.single_le_sum (fun j hj => (one_div_pos.mpr (hk j (Finset.mem_range.mp hj))).le)
    (Finset.mem_range.mpr hi)

/-- For forward flux the film with the smaller coefficient has the larger drop. -/
theorem slowerFilm_larger_drop (hf : FilmsInSeries n k s q) (hk : ∀ i < n, 0 < k i)
    (hq : 0 ≤ q) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : k i ≤ k j) :
    s j - s (j + 1) ≤ s i - s (i + 1) := by
  rw [film_drop hf hk hi, film_drop hf hk hj]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (hk i hi) hij) hq

end

theorem steadySlabProfile_nonempty : ∃ c J, Nonempty (SteadySlabProfile 1 1 1 0 c J) :=
  ⟨_, _, ⟨affineSolution one_pos one_pos⟩⟩

/-- The mobility law fixes the steady flux through the molar thermal energy. -/
theorem steadyFlux_of_thermalState (state : ThermalState) {u mu0 x L a b : ℝ}
    {c J : ℝ → ℝ}
    (h : IsDiluteMobilityTransport u state.R state.T L a b mu0 c J) (hx : x ∈ Icc 0 L) :
    J x = u * state.R * state.T * (a - b) / L :=
  steadyFlux_eq (steadySlabProfile_of_diluteMobilityTransport h) hx

open Chemlib.Foundations.Units DimensionalTransport

/-- The signed diffusive flux computed from the two boundary concentrations. -/
noncomputable def boundaryFlux (D : Quantity Diffusivity) (L : Quantity (base .length))
    (left right : Quantity Concentration) : Quantity MolarFlux :=
  Quantity.cast (by dim_eq) ((D / L) * (left - right))

/-- The dimensional flux agrees with the derivative of the affine profile. -/
@[chemlib_simp] theorem boundaryFlux_value (D : Quantity Diffusivity)
    (L : Quantity (base .length)) (left right : Quantity Concentration) :
    (boundaryFlux D L left right).value =
      slabFlux D.value L.value (left.value - right.value) := by
  rw [slabFlux_eval]
  exact div_mul_eq_mul_div _ _ _

/-- The same dimensional reading applies throughout any steady slab. -/
theorem steadyFlux_eq_boundaryFlux {D : Quantity Diffusivity} {L : Quantity (base .length)}
    {left right : Quantity Concentration} {c J : ℝ → ℝ}
    (h : SteadySlabProfile D.value L.value left.value right.value c J)
    {x : ℝ} (hx : x ∈ Icc 0 L.value) :
    J x = (boundaryFlux D L left right).value := by
  rw [boundaryFlux_value, slabFlux_eval, steadyFlux_eq h hx]

open Chemlib.Foundations

/-- A zero concentration drop produces no diffusive flux. -/
@[chemlib_simp] theorem slabFlux_zero_drop (D L : ℝ) : slabFlux D L 0 = 0 := by
  rw [slabFlux_eval, mul_zero, zero_div]

/-- A constant boundary concentration gives the same value throughout the slab. -/
@[chemlib_simp] theorem affineConcentration_self (L a x : ℝ) :
    affineConcentration L a a x = a := by simp [affineConcentration]

/-- An external film and a steady slab in series sustain the sum of their drops. -/
theorem film_slab_drop {M : Type*} [LinearTransportLaw M] (m : M)
    {D L a b u : ℝ} {c J : ℝ → ℝ} (h : SteadySlabProfile D L a b c J)
    (hm : 0 < LinearTransportLaw.L m) (hf : LinearTransportLaw.J m (a - u) = -J 0) :
    u - b = ((LinearTransportLaw.L m)⁻¹ + L / D) * J 0 := by
  have hs := steadyFlux_eq h (left_mem_Icc.mpr h.thickness_pos.le)
  rw [← neg_sub u a, LinearTransportLaw.flux_neg, neg_inj, LinearTransportLaw.linear] at hf
  have drop : L / D * J 0 = a - b := by
    rw [hs]
    field_simp [h.diffusivity_pos.ne', h.thickness_pos.ne']
  rw [add_mul, drop, ← hf, inv_mul_cancel_left₀ hm.ne', sub_add_sub_cancel]

open Chemlib.Foundations

/-- A homogeneous film with positive diffusivity and thickness. -/
structure Slab where
  /-- Diffusivity. -/
  D : ℝ
  /-- Thickness. -/
  L : ℝ
  hD : 0 < D
  hL : 0 < L

/-- Film conductance per area. -/
noncomputable instance : LinearTransportLaw Slab where
  L s := s.D / s.L
  J s x := s.D / s.L * x
  nonneg s := (div_pos s.hD s.hL).le
  linear _ _ := rfl


/-- The steady flux throughout the film is the response to its boundary drop. -/
theorem steady_response {D L a b : ℝ} {c J : ℝ → ℝ} (h : SteadySlabProfile D L a b c J)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    J x = LinearTransportLaw.J (Slab.mk D L h.diffusivity_pos h.thickness_pos) (a - b) := by
  rw [steadyFlux_eq h hx]
  change _ = D / L * (a - b)
  rw [div_mul_eq_mul_div]

/-- Internal reaction-diffusion resistance strictly reduces a positive ideal uptake. -/
theorem slab_uptake_reduced {φ q : ℝ} (hφ : 0 < φ) (hq : 0 < q) :
    0 < Transport.etaSlab φ * q ∧ Transport.etaSlab φ * q < q :=
  ⟨mul_pos (Transport.etaSlab_pos hφ) hq, mul_lt_of_lt_one_left hq (Transport.etaSlab_lt_one hφ)⟩

end Chemlib.ChemicalEngineering.FickDiffusion
