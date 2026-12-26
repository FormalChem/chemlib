/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.ClapeyronEquation
public import Chemlib.Thermodynamics.LeChatelierBraun
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Thermodynamics.LeverRule
public import Chemlib.Thermodynamics.GibbsConvexHull
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EquationOfStateClass
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Legendre transforms and thermodynamic stability

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; each transform takes an energy
  function, a primal domain `dom : Set ℝ`, and a nonemptiness or boundedness hypothesis at its
  point of use.
- **Physical idealizations**: Thermodynamic potentials are partial Legendre transforms — entropy
  conjugation gives the Helmholtz free energy in temperature, volume conjugation the Gibbs free
  energy in pressure — and only the scalar coordinate is transformed while the spectators stay
  fixed.
- **Validity regime**: Nonempty domains whose images are bounded above or below as required, and
  differentiability of the energy where heat capacity, pressure and compressibility are
  evaluated.
- **Failure modes**: On an empty domain the `sSup` or `sInf` value carries no thermodynamic
  meaning, and a vanishing curvature makes the compressibility formula singular.
- **Regime-independent results**: `helmholtzF_concave_in_T` and `gibbsG_concave_in_p` hold for
  every energy function on a nonempty domain, and `legendreStar_add_ge` records Young's inequality
  pointwise. Convexity in the remaining variables (`helmholtzF_convex_in_Vn`) is not available for
  an arbitrary energy function: it requires joint convexity on the product domain together with
  the finiteness hypothesis that the fixed temperature `T` lies in `temperatureDomain U domS v`
  for every spectator point `v ∈ domVn`.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.LegendreStability

open Set
open scoped Topology Pointwise
noncomputable section

variable {V N : Type*}

/-- Conjugation in the scalar variable, restricted to the given primal domain. -/
def legendreStar (u : ℝ → ℝ) (dom : Set ℝ) (t : ℝ) : ℝ :=
  sSup ((fun s => t * s - u s) '' dom)

/-- Partial transform in entropy. The spectator state may be a pair of volume and composition. -/
def helmholtzF (U : ℝ → V → ℝ) (domS : Set ℝ) (T : ℝ) (v : V) : ℝ :=
  sInf ((fun S => U S v - T * S) '' domS)

/-- Partial transform in volume at fixed temperature and composition. -/
def gibbsG (F : ℝ → ℝ → N → ℝ) (domV : Set ℝ) (T p : ℝ) (n : N) : ℝ :=
  sInf ((fun v => F T v n + p * v) '' domV)

/-- On a nonempty entropy domain these are exactly the temperatures with a finite infimum. -/
def temperatureDomain (U : ℝ → V → ℝ) (domS : Set ℝ) (v : V) : Set ℝ :=
  {T | BddBelow ((fun S => U S v - T * S) '' domS)}

theorem legendreStar_add_ge (u : ℝ → ℝ) {dom : Set ℝ} {s t : ℝ} (hs : s ∈ dom)
    (hb : BddAbove ((fun x => t * x - u x) '' dom)) :
    t * s ≤ legendreStar u dom t + u s :=
  sub_le_iff_le_add.mp (le_csSup hb (mem_image_of_mem _ hs))

theorem helmholtzF_eq_neg_legendreStar (U : ℝ → V → ℝ) (domS : Set ℝ) (T : ℝ) (v : V) :
    helmholtzF U domS T v = -legendreStar (fun s => U s v) domS T := by
  unfold helmholtzF legendreStar
  rw [← Real.sInf_neg, ← Set.image_neg_eq_neg, Set.image_image]
  simp

/-- A lower envelope of affine functions is concave on its whole finite domain. -/
private theorem concaveOn_affine_inf {X : Type*} {d : Set X} (hd : d.Nonempty)
    (c m : X → ℝ) :
    ConcaveOn ℝ {t : ℝ | BddBelow ((fun x => c x + t * m x) '' d)}
      (fun t => sInf ((fun x => c x + t * m x) '' d)) := by
  have bound {t u a b L M : ℝ} (ht : L ∈ lowerBounds ((fun x => c x + t * m x) '' d))
      (hu : M ∈ lowerBounds ((fun x => c x + u * m x) '' d))
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a * L + b * M ∈ lowerBounds ((fun x => c x + (a * t + b * u) * m x) '' d) := by
    rintro _ ⟨x, hx, rfl⟩
    calc
      _ ≤ a * (c x + t * m x) + b * (c x + u * m x) :=
        add_le_add (mul_le_mul_of_nonneg_left (ht (mem_image_of_mem _ hx)) ha)
          (mul_le_mul_of_nonneg_left (hu (mem_image_of_mem _ hx)) hb)
      _ = _ := by linear_combination c x * hab
  constructor
  · rintro t ⟨L, hL⟩ u ⟨M, hM⟩ a b ha hb hab
    exact ⟨_, bound hL hM ha hb hab⟩
  · intro t ht u hu a b ha hb hab
    exact le_csInf (hd.image _) (bound (fun _ hx => csInf_le ht hx)
      (fun _ hx => csInf_le hu hx) ha hb hab)

theorem helmholtzF_concave_in_T (U : ℝ → V → ℝ) {domS : Set ℝ} (hd : domS.Nonempty) (v : V) :
    ConcaveOn ℝ (temperatureDomain U domS v) (fun T => helmholtzF U domS T v) := by
  simpa [temperatureDomain, helmholtzF, sub_eq_add_neg] using
    concaveOn_affine_inf hd (fun s => U s v) (fun s => -s)

theorem gibbsG_concave_in_p (F : ℝ → ℝ → N → ℝ) {domV : Set ℝ} (hd : domV.Nonempty)
    (T : ℝ) (n : N) :
    ConcaveOn ℝ {p : ℝ | BddBelow ((fun v => F T v n + p * v) '' domV)}
      (fun p => gibbsG F domV T p n) :=
  concaveOn_affine_inf hd (fun v => F T v n) id

/-- Partial minimization preserves joint convexity in the remaining variables.
The product domain permits independent choices of approximately minimizing entropies. -/
theorem helmholtzF_convex_in_Vn [AddCommGroup V] [Module ℝ V] (U : ℝ → V → ℝ)
    {domS : Set ℝ} {domVn : Set V} (hd : domS.Nonempty) (T : ℝ)
    (hU : ConvexOn ℝ (domS ×ˢ domVn) (fun z => U z.1 z.2))
    (hfin : ∀ v ∈ domVn, T ∈ temperatureDomain U domS v) :
    ConvexOn ℝ domVn (helmholtzF U domS T) := by
  have mix {s r : ℝ} {v w : V} (hs : s ∈ domS) (hr : r ∈ domS) (hv : v ∈ domVn)
      (hw : w ∈ domVn) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :=
    hU.1 (x := (s, v)) ⟨hs, hv⟩ (y := (r, w)) ⟨hr, hw⟩ ha hb hab
  apply convexOn_iff_forall_pos.mpr
  constructor
  · intro v hv w hw a b ha hb hab
    exact (mix hd.some_mem hd.some_mem hv hw ha hb hab).2
  · intro v hv w hw a b ha hb hab
    simp only [smul_eq_mul]
    apply le_iff_forall_pos_lt_add.mpr
    intro ε hε
    obtain ⟨_, ⟨s, hs, rfl⟩, h₁⟩ := Real.lt_sInf_add_pos
      (hd.image (fun s => U s v - T * s)) hε
    obtain ⟨_, ⟨r, hr, rfl⟩, h₂⟩ := Real.lt_sInf_add_pos
      (hd.image (fun r => U r w - T * r)) hε
    have hmem := mix hs hr hv hw ha.le hb.le hab
    have hcv := hU.2 (x := (s, v)) ⟨hs, hv⟩ (y := (r, w)) ⟨hr, hw⟩ ha.le hb.le hab
    change U (a * s + b * r) (a • v + b • w) ≤ a * U s v + b * U r w at hcv
    change U s v - T * s < helmholtzF U domS T v + ε at h₁
    change U r w - T * r < helmholtzF U domS T w + ε at h₂
    calc
      _ ≤ U (a * s + b * r) (a • v + b • w) - T * (a * s + b * r) :=
        csInf_le (hfin _ hmem.2) (mem_image_of_mem _ hmem.1)
      _ ≤ a * (U s v - T * s) + b * (U r w - T * r) := by linarith only [hcv]
      _ < a * (helmholtzF U domS T v + ε) + b * (helmholtzF U domS T w + ε) :=
        add_lt_add (mul_lt_mul_of_pos_left h₁ ha) (mul_lt_mul_of_pos_left h₂ hb)
      _ = _ := by linear_combination ε * hab

/-- One-dimensional Fenchel–Moreau recovery on a closed convex entropy domain.
Membership of the evaluation point witnesses properness for the real-valued energy.
Only finite dual temperatures enter the supremum. -/
theorem biconjugate_eq_of_convex_lsc (U : ℝ → V → ℝ) {domS : Set ℝ} (v : V) {s : ℝ}
    (hs : s ∈ domS) (hclosed : IsClosed domS)
    (hcv : ConvexOn ℝ domS (fun x => U x v)) (hlsc : LowerSemicontinuousOn (fun x => U x v) domS) :
    U s v = sSup ((fun t => helmholtzF U domS t v + t * s) '' temperatureDomain U domS v) := by
  have lower {t c : ℝ} (h : ∀ y ∈ domS, t * y + c ≤ U y v) :
      c ∈ lowerBounds ((fun y => U y v - t * y) '' domS) := by
    rintro _ ⟨y, hy, rfl⟩
    linarith [h y hy]
  have upper : U s v ∈ upperBounds
      ((fun t => helmholtzF U domS t v + t * s) '' temperatureDomain U domS v) := by
    rintro _ ⟨t, ht, rfl⟩
    have h : helmholtzF U domS t v ≤ U s v - t * s := csInf_le ht (mem_image_of_mem _ hs)
    linarith
  apply le_antisymm
  · apply le_of_forall_lt_imp_le_of_dense
    intro z hz
    obtain ⟨t, c, h, he⟩ := hcv.exists_affine_le_of_lt_real hs hz hclosed hlsc
    have ht : t ∈ temperatureDomain U domS v := ⟨c, lower h⟩
    have hc : c ≤ helmholtzF U domS t v := le_csInf ((Set.nonempty_of_mem hs).image _) (lower h)
    exact (show z ≤ helmholtzF U domS t v + t * s by linarith).trans
      (le_csSup ⟨_, upper⟩ (mem_image_of_mem _ ht))
  · obtain ⟨t, c, h⟩ := hcv.exists_affine_le_real hclosed hlsc
    exact csSup_le (Nonempty.image _ ⟨t, c, lower h⟩) upper

/-- Constant-volume heat capacity at a regular temperature. -/
def heatCapacity (T FTT : ℝ) : ℝ := -T * FTT

theorem heatCapacity_nonneg {F : ℝ → ℝ} {I : Set ℝ} {T FTT : ℝ} (hI : IsOpen I)
    (hT : T ∈ I) (hpos : 0 < T) (hF : ContDiffOn ℝ 2 F I) (hc : ConcaveOn ℝ I F)
    (hTT : HasDerivAt (deriv F) FTT T) : 0 ≤ heatCapacity T FTT := by
  have hanti := hc.antitoneOn_deriv fun x hx =>
    (hF.contDiffAt (hI.mem_nhds hx)).differentiableAt (by decide)
  have h := hanti.derivWithin_nonpos (x := T)
  rw [derivWithin_of_isOpen hI hT, hTT.deriv] at h
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le) h

/-- Isothermal pressure as a function of volume, with temperature and composition fixed. -/
def pressure (F : ℝ → ℝ) (v : ℝ) : ℝ := -deriv F v

theorem pressure_strictAntiOn {F : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I)
    (hF : ContDiffOn ℝ 2 F I) (hpos : ∀ v ∈ I, 0 < deriv (deriv F) v) :
    StrictAntiOn (pressure F) I := by
  have h₁ : ContDiffOn ℝ 1 (deriv F) I := hF.deriv_of_isOpen hI (by decide)
  apply strictAntiOn_of_deriv_neg hc h₁.continuousOn.neg
  intro v hv
  have hv' := interior_subset hv
  have hd := ((h₁.contDiffAt (hI.mem_nhds hv')).differentiableAt one_ne_zero).hasDerivAt.neg
  exact hd.deriv ▸ neg_lt_zero.mpr (hpos v hv')

/-- Isothermal compressibility on the regular branch of the pressure law. -/
def isothermalCompressibility (v FVV : ℝ) : ℝ := 1 / (v * FVV)

theorem isothermalCompressibility_pos {v FVV : ℝ} (hv : 0 < v) (hVV : 0 < FVV) :
    0 < isothermalCompressibility v FVV := one_div_pos.mpr (mul_pos hv hVV)

/-- The local inverse is the volume response to pressure. Its derivative gives the same
compressibility as the curvature formula. The two neighborhood identities specify the inverse. -/
theorem isothermalCompressibility_localInverse {F : ℝ → ℝ} {I : Set ℝ} {v FVV : ℝ}
    (hI : IsOpen I) (hvI : v ∈ I) (hF : ContDiffOn ℝ 2 F I)
    (h₂ : HasDerivAt (deriv F) FVV v) (hv : 0 < v) (hVV : 0 < FVV) :
    HasDerivAt (pressure F) (-FVV) v ∧
    ∃ volume : ℝ → ℝ,
      (∀ᶠ w in 𝓝 v, volume (pressure F w) = w) ∧
      (∀ᶠ p in 𝓝 (pressure F v), pressure F (volume p) = p) ∧
      HasDerivAt volume (-(1 / FVV)) (pressure F v) ∧
      deriv volume (pressure F v) < 0 ∧
      isothermalCompressibility v FVV = -(1 / v) * deriv volume (pressure F v) ∧
      0 < isothermalCompressibility v FVV := by
  have h₁ : ContDiffOn ℝ 1 (deriv F) I := hF.deriv_of_isOpen hI (by decide)
  have hd : HasStrictDerivAt (pressure F) (-FVV) v :=
    ((h₁.contDiffAt (hI.mem_nhds hvI)).hasStrictDerivAt h₂ one_ne_zero).neg
  have hn : -FVV ≠ 0 := neg_ne_zero.mpr hVV.ne'
  let volume := hd.localInverse (pressure F) (-FVV) v hn
  have hinv : HasDerivAt volume (-(1 / FVV)) (pressure F v) := by
    simpa [volume, one_div] using (hd.to_localInverse hn).hasDerivAt
  refine ⟨hd.hasDerivAt, volume, hd.eventually_left_inverse hn, hd.eventually_right_inverse hn,
    hinv, ?_, ?_, isothermalCompressibility_pos hv hVV⟩
  · rw [hinv.deriv]
    exact neg_lt_zero.mpr (one_div_pos.mpr hVV)
  · simp [isothermalCompressibility, hinv.deriv, one_div, mul_comm]

open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Foundations.Premises

variable {α : Type*} [EquationOfState α]

/-- Local agreement with Helmholtz pressure identifies the isothermal slope with minus curvature. -/
theorem isothermalSlope_eq_neg_curvature (m : α) (t : PositiveTemperature) {v : ℝ}
    (_hv : EquationOfState.minVolume m < v) {F : ℝ → ℝ}
    (hp : EquationOfState.pressure m t.T =ᶠ[𝓝 v] pressure F) :
    isothermalSlope m t.T v = -deriv (deriv F) v := by
  rw [isothermalSlope, hp.deriv_eq]
  exact deriv.neg

/-- On a convex branch the pressure and Helmholtz formulas give equal positive responses. -/
theorem eos_compressibility_of_curvature (m : α) (t : PositiveTemperature) {v : ℝ}
    (hv : EquationOfState.minVolume m < v) {F : ℝ → ℝ}
    (hp : EquationOfState.pressure m t.T =ᶠ[𝓝 v] pressure F)
    (hc : 0 < deriv (deriv F) v) :
    EquationOfStateClass.isothermalCompressibility m t.T v =
      isothermalCompressibility v (deriv (deriv F) v) ∧
      0 < EquationOfStateClass.isothermalCompressibility m t.T v := by
  have hs := isothermalSlope_eq_neg_curvature m t hv hp
  refine ⟨?_, EquationOfStateClass.isothermalCompressibility_pos m t.T_pos hv
    (hs.trans_lt (neg_neg_of_pos hc))⟩
  rw [EquationOfStateClass.isothermalCompressibility, hs, mul_neg, neg_div_neg_eq]
  rfl

end
namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Negative isothermal pressure derivative of molar volume. -/
noncomputable def volumeResponse
    (kappa : Quantity InversePressure) (volume : Quantity MolarVolume) :
    Quantity (MolarVolume - Pressure) :=
  Quantity.cast (by dim_eq) (kappa * volume)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem volumeResponse_value
    (kappa : Quantity InversePressure) (volume : Quantity MolarVolume) :
    (volumeResponse kappa volume).value = kappa.value * volume.value := by
  unfold volumeResponse
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_volumeResponse (u : UnitScale)
    (kappa : Quantity InversePressure) (volume : Quantity MolarVolume) :
    toUnits u (volumeResponse kappa volume) = toUnits u kappa * toUnits u volume := by
  unfold volumeResponse
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem volumeResponse_recover
    (kappa : Quantity InversePressure) (volume : Quantity MolarVolume)
    (h : 0 < volume.value) :
    (volumeResponse kappa volume).value / volume.value = kappa.value := by
  rw [volumeResponse_value]
  have hn : volume.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

/-- A stable phase has nonnegative compression response. -/
theorem response_nonneg {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) :
    0 ≤ (volumeResponse ⟨ThermodynamicPhase.isothermalCompressibility p⟩
      (ThermodynamicPhase.molarVolumeQuantity p)).value :=
  ThermodynamicPhase.compressibility_volume_nonneg p
end ThermoUnits

end Chemlib.Thermodynamics.LegendreStability

namespace Chemlib.Thermodynamics.LegendreStability

open Chemlib.Foundations

/-- The lever-rule composition supplies a feasible upper bound on equilibrium energy. -/
theorem lever_energy_bound {L V : Type*} {k : ℕ} [ChemicalMixture L (Fin k)]
    [ChemicalMixture V (Fin k)] (l : L) (v : V) {f : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1)
    {g : (Fin k → ℝ) → ℝ} (hg : ContinuousOn g (GibbsConvexHull.Simplex k)) :
    let x := LeverRule.overallVector f (ChemicalMixture.moleFraction l)
      (ChemicalMixture.moleFraction v)
    GibbsConvexHull.lowerConvexEnvelope g x ≤ g x :=
  GibbsConvexHull.lowerConvexEnvelope_le hg (LeverRule.overall_mixture_simplex l v hf)

/-- Relaxing the second coordinate preserves positive curvature and compressibility. -/
theorem relaxed_compressibility {a b d v : ℝ} (hv : 0 < v)
    (h : (LeChatelierBraun.responseMatrix a b d).PosDef) :
    0 < 1 / (v * (a - b ^ 2 / d)) :=
  div_pos one_pos (mul_pos hv (LeChatelierBraun.two_coordinate_bounds h).1)

open Chemlib.Meta.MaxwellTactics

variable {F S P μ : Potential} {t v n : ℝ}

/-- Jacobian of the thermal and mechanical responses in Helmholtz coordinates. -/
theorem helmholtz_response_det (c : Helmholtz F S P μ) (h : MixedPartials F t v n) :
    jacobian (dX S t v n) (dY S t v n) (dX P t v n) (dY P t v n) =
      dX S t v n * dY P t v n - dX P t v n ^ 2 := by chemlib_maxwell

/-- The composition–volume Hessian minor has a symmetric cross term. -/
theorem volume_amount_minor (c : Helmholtz F S P μ) (h : MixedPartials (yAmount F) v n t) :
    jacobian (dY (-P) t v n) (dN (-P) t v n) (dY μ t v n) (dN μ t v n) =
      -(dY P t v n * dN μ t v n) - dY μ t v n ^ 2 := by chemlib_maxwell

/-- Thermal curvature and chemical susceptibility enter the fixed-volume minor. -/
theorem temperature_amount_minor (c : Helmholtz F S P μ)
    (h : MixedPartials (xAmount F) t n v) :
    jacobian (dX (-S) t v n) (dN (-S) t v n) (dX μ t v n) (dN μ t v n) =
      -(dX S t v n * dN μ t v n) - dX μ t v n ^ 2 := by chemlib_maxwell

open PhaseCoexistence

/-- With a positive volume jump the coexistence pressure rises exactly for latent heat gain. -/
theorem slope_pos_iff_latent_heat_pos {ph : Phases} {p : ℝ → ℝ} {t : ℝ}
    (h : CoexistenceAt ph p t) (ht : 0 < t) (hv : 0 < jump molarVolume ph (t, p t)) :
    0 < deriv p t ↔ 0 < jump molarEnthalpy ph (t, p t) := by
  rw [(ClapeyronEquation.clapeyron h ht hv.ne').2.2]
  exact div_pos_iff_of_pos_right (mul_pos ht hv)

end Chemlib.Thermodynamics.LegendreStability
