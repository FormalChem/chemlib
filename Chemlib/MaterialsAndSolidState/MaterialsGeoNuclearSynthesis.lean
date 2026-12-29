module

public import Chemlib.Thermodynamics.FluidPhases
public import Chemlib.MaterialsAndSolidState.GruneisenExpansion
public import Chemlib.MaterialsAndSolidState.MadelungLattice
public import Chemlib.MaterialsAndSolidState.SolidStateDiffusion
public import Chemlib.MaterialsAndSolidState.SommerfeldGas.Units
public import Chemlib.MaterialsAndSolidState.WulffConstruction
public import Chemlib.EnvironmentalAndGeochemistry.Bioaccumulation
public import Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron
public import Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing
public import Chemlib.EnvironmentalAndGeochemistry.SolubilityProduct
public import Chemlib.EnvironmentalAndGeochemistry.SurfaceComplexation
public import Chemlib.NuclearAndRadiochemistry.AlphaDecayGamowTheory
public import Chemlib.NuclearAndRadiochemistry.ComptonScatteringKinematics
public import Chemlib.NuclearAndRadiochemistry.DeuteronBoundState
public import Chemlib.NuclearAndRadiochemistry.RadiationAttenuation
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Foundations.QuantityBridge

/-! # Solid phases, environmental transport and radiation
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

set_option linter.style.longFileDefValue 800

@[expose] public section

namespace Chemlib.MaterialsAndSolidState.MaterialsGeoNuclearSynthesis

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Chemlib.Thermodynamics Chemlib.Thermodynamics.PhaseCoexistence
open GruneisenExpansion MadelungLattice SolidStateDiffusion SommerfeldGas WulffConstruction
open Chemlib.EnvironmentalAndGeochemistry Chemlib.NuclearAndRadiochemistry
open Bioaccumulation PhaseBoundaryClapeyron RadiativeForcing SolubilityProduct SurfaceComplexation
open AlphaDecayGamowTheory ComptonScatteringKinematics DeuteronBoundState RadiationAttenuation
open scoped Pointwise

/-- The electronic contribution to volume expansion relative to a reference heat capacity
can be computed directly from coherent calorimeter readings. -/
theorem electronic_expansion (m : SommerfeldGas.SommerfeldGasData) (t γ B V : ℝ)
    (ref : Quantity Entropy) (u : UnitScale) :
    volumetric γ B V (SommerfeldGas.heatCapacity m t) / ref.value =
      γ / (B * V) * (toUnits u (electronicCapacity m t) / toUnits u ref) := by
  rw [(expansion_proportional _ _ _ _).1, electronicCapacity_ratio, mul_div_assoc]

/-- The facet distance ratio cancels the inverse dilation of the Coulomb energy. -/
theorem facet_energy {n : ℕ} (c : Cluster n) {a : ℝ} (ha : 0 < a) (z e ε : ℝ)
    (hε : 0 < ε) {γ : Direction → ℝ} (m : WulffConstruction.WulffSurfaceEnergy γ)
    (hc : Continuous γ) {d : Direction} (hd : HasFacet (wulff γ) d) :
    coulombEnergy (dilate c a ha) z e ε * (support (a • wulff γ) d / γ d) =
      coulombEnergy c z e ε := by
  rw [facet_distance_ratio m hc ha hd, coulombEnergy_dilate c ha z e ε hε,
    div_mul_cancel₀ _ ha.ne']

/-- Heating between two positive phase temperatures increases activated diffusivity. -/
theorem phase_diffusion {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p q : P) {D Q : ℝ} (hd : 0 < D) (hq : 0 < Q)
    (r : Premises.GasConstant)
    (ht : (ThermodynamicPhase.temperature p).T < (ThermodynamicPhase.temperature q).T) :
    diffusivity D Q r.R (ThermodynamicPhase.temperature p).T <
      diffusivity D Q r.R (ThermodynamicPhase.temperature q).T :=
  diffusivity_strictMonoOn hd hq r.R_pos (ThermodynamicPhase.temperature p).T_pos
    (ThermodynamicPhase.temperature q).T_pos ht

/-- Rescaling a coexistence pressure derivative by the phase temperature and volume
jump recovers the enthalpy jump. -/
theorem phase_latent_heat {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p : P) {ph : Phases} {f : ℝ → ℝ}
    (h : CoexistenceAt ph f (ThermodynamicPhase.temperature p).T)
    (hv : jump molarVolume ph ((ThermodynamicPhase.temperature p).T,
      f (ThermodynamicPhase.temperature p).T) ≠ 0) :
    let t := (ThermodynamicPhase.temperature p).T
    deriv f t * (t * jump molarVolume ph (t, f t)) = jump molarEnthalpy ph (t, f t) := by
  dsimp only
  rw [pressure_slope_of_temperature _ h hv,
    div_mul_cancel₀ _ (mul_ne_zero (ThermodynamicPhase.temperature p).T_pos.ne' hv)]

/-- When two concentration readings obey uptake balance, the logarithmic forcing
for that concentration change depends only on the rate ratio. -/
theorem balanced_forcing (m : RadiativeForcing.RadiativeForcingModel) (b c : Quantity Concentration)
    (hb : 0 < b.value) (hc : 0 < c.value) {ku ke : ℝ} (he : 0 < ke)
    (h : ku * b.value - ke * c.value = 0) :
    forcing m b.value c.value = (m.contrast / m.decay) * Real.log (ku / ke) := by
  have hr := bcf_at_steady_state he hb h
  rw [forcing_log_ratio m hb hc, ← hr]
  rfl

/-- A positive saturation index implies increased surface charge when proton activity
scales with the supersaturation ratio. -/
theorem charge_above_reference (s : Sites) (p : Chemlib.Electrochemistry.GouyChapman.Parameters)
    {Q K h : ℝ} (hq : 0 < Q) (hk : 0 < K) (hh : 0 < h) (hi : 0 < saturationIndex Q K) :
    chargeOfH s p h < chargeOfH s p (h * (Q / K)) := by
  have hlt := (one_lt_div hk).mpr ((saturationIndex_pos_iff hq hk).mp hi)
  exact charge_strictMonoOn_h s p hh (mul_pos hh (div_pos hq hk)) (lt_mul_of_one_lt_right hh hlt)

/-- An alpha source behind a passive layer has a transmitted fraction strictly below one. -/
theorem shielded_transmission {k μ a R E : ℝ} (hk : 0 < k) (hm : 0 < μ) (ha : 0 < a)
    (he : 0 < E) (hr : 0 ≤ R) (hc : R < turningRadius k E)
    (m : Quantity (-base .length)) (x : Quantity (base .length))
    (hp : 0 < m.value) (hx : 0 ≤ x.value) {beam : ℝ → ℝ}
    (h : Attenuates m.value beam) (h0 : beam 0 = transmission k μ a R E) :
    0 < beam x.value ∧ beam x.value < 1 := by
  obtain ⟨ht, hu⟩ := transmission_between_zero_and_one hk hm ha he hr hc
  rw [intensity_eq_exponential h hx, h0]
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hx))
  exact ⟨mul_pos ht (Real.exp_pos _), (mul_le_of_le_one_right ht.le hl).trans_lt hu⟩

/-- At the binding threshold, a Compton recoil transfers strictly less than the
binding energy. The normalized transfer is independent of the energy unit. -/
theorem recoil_below_threshold {μ a κ R : ℝ} (hm : 0 < μ) (ha : 0 < a) (hk : 0 < κ)
    {s u px py : ℝ → ℝ}
    (hR : 0 < R) (he : ∀ t, bindingEnergy μ a κ + R = s t + u t)
    (hx : ∀ t, bindingEnergy μ a κ = s t * Real.cos t + px t)
    (hy : ∀ t, 0 = s t * Real.sin t + py t)
    (hs : ∀ t, u t ^ 2 = R ^ 2 + px t ^ 2 + py t ^ 2)
    (t : ℝ) (units : UnitScale) :
    toUnits units (⟨u t - R⟩ : Quantity Energy) /
      toUnits units (⟨bindingEnergy μ a κ⟩ : Quantity Energy) < 1 := by
  rw [← sameDimRatio_in_units, sameDimRatio_value]
  change (u t - R) / bindingEnergy μ a κ < 1
  have hE := (binding_energy_range hm ha hk).1
  rw [recoil_energy_transfer he t]
  exact (div_lt_one hE).mpr
    (sub_lt_self _ (scattered_energy_pos hE hR he hx hy hs t))

/-- A layer of positive thickness strictly reduces a positive incident intensity. -/
theorem layer_loss (m : Quantity (-base .length)) (x : Quantity (base .length))
    (hm : 0 < m.value) (hx : 0 < x.value) {beam : ℝ → ℝ}
    (h : Attenuates m.value beam) (h0 : 0 < beam 0) : beam x.value < beam 0 := by
  rw [intensity_eq_exponential h hx.le]
  apply mul_lt_of_lt_one_right h0
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  chemlib_pos

section

open Chemlib.Foundations Chemlib.Thermodynamics ThermodynamicPhase
variable {P S : Type*} [Fintype S] [ChemicalMixture P S] [ThermodynamicPhase P S]

open Chemlib.Bridges

/-- Ordering by volume agrees with ordering by pressure work at coexistence. -/
theorem workOrder (p q : P) (h : InPhaseCoexistence p q) :
    molarGibbs q - molarHelmholtz q < molarGibbs p - molarHelmholtz p ↔
      molarVolume q < molarVolume p := by
  rw [← sub_pos, coexistence_work_gap p q h, mul_pos_iff_of_pos_left (pressure p).P_pos,
    sub_pos]

/-- The bath pressure determines the sign of the residual work. -/
theorem bathWork (p : P) (b : ℝ) :
    0 < molarGibbs p - molarHelmholtz p - b * molarVolume p ↔ b < (pressure p).P := by
  rw [← excess_work, mul_pos_iff_of_pos_right (volume_pos p), excess_pressure_pos]

end

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.MaterialsAndSolidState.MaterialsGeoNuclearSynthesis
