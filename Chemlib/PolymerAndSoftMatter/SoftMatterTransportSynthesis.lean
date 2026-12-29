module

public import Chemlib.Dynamics.NeumannPoincare
public import Chemlib.Dynamics.NeumannPoincareRD
public import Chemlib.PolymerAndSoftMatter.FloryExponent
public import Chemlib.PolymerAndSoftMatter.OsmoticVirial
public import Chemlib.PolymerAndSoftMatter.RadiusOfGyration
public import Chemlib.PolymerAndSoftMatter.RouseDynamics
public import Chemlib.PolymerAndSoftMatter.SmoluchowskiCoagulation
public import Chemlib.PolymerAndSoftMatter.StepGrowth
public import Chemlib.PolymerAndSoftMatter.WettingCapillarity
public import Chemlib.Thermodynamics.PhaseClass
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.Basic

/-!
# Chain growth, diffusion and membrane transport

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

namespace Chemlib.PolymerAndSoftMatter.SoftMatterTransportSynthesis

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge
open Chemlib.Thermodynamics ThermodynamicPhase LinearTransportLaw
open OsmoticVirial WettingCapillarity

/-- At solvent balance a spherical membrane supports the Laplace osmotic pressure. -/
theorem osmotic_laplace {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p q : P) (m : OsmoticVirial.OsmoticVirialModel)
    (c : Quantity Density) (r : Quantity (base .length)) (γ : ℝ) (hr : 0 < r.value)
    (hb : m.V1 * ((pressure p).P - (pressure q).P) +
      m.R * m.T * solventPotential (chainSites m) m.χ (m.vBar * c.value) = 0)
    (hs : deriv (normalEnergy γ ((pressure p).P - (pressure q).P)
      (1 / r.value) (1 / r.value)) 0 = 0) :
    osmoticPressure m c.value = 2 * γ / r.value :=
  ((phase_pressure_gap p q m c.value).mpr hb).symm.trans (youngLaplace_sphere hr hs)

/-- A stationary convex interface raises the pressure ratio in every unit system. -/
theorem pressure_ratio {P S : Type*} [Fintype S] [ChemicalMixture P S]
    [ThermodynamicPhase P S] (p q : P) (u : UnitScale) (r : Quantity (base .length))
    {γ : ℝ} (hγ : 0 < γ) (hr : 0 < r.value)
    (hs : deriv (normalEnergy γ ((pressure p).P - (pressure q).P)
      (1 / r.value) (1 / r.value)) 0 = 0) :
    1 < toUnits u (pressureQuantity p) / toUnits u (pressureQuantity q) := by
  rw [← sameDimRatio_in_units]
  exact sphere_pressure_ratio_gt_one (pressure p) (pressure q) hγ hr hs

/-- The ideal osmotic driving force orders fluxes for a permeable membrane. -/
theorem ideal_flux_lt {M : Type*} [LinearTransportLaw M] (a : M) (ha : 0 < L a)
    (m : OsmoticVirial.OsmoticVirialModel) (x y : Quantity Density)
    (hx : 0 < x.value) (h : x.value < y.value) :
    J a (idealPressureQuantity m x).value < J a (idealPressureQuantity m y).value := by
  rw [idealPressureQuantity_si m x hx, idealPressureQuantity_si m y (hx.trans h)]
  exact strictMono_of_pos a ha (idealPressure_strictMono m h)

open StepGrowth RadiusOfGyration

/-- Increasing conversion increases the Gaussian radius at number-average chain length. -/
theorem conversion_radius {p q b : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (h : p < q) (hb : 0 < b) :
    gaussianRadius (sfDPn p) b < gaussianRadius (sfDPn q) b := by
  rw [sfDPn_eq_carothers hp, sfDPn_eq_carothers hq]
  exact gaussianRadius_strictMonoOn hb (one_div_pos.mpr (sub_pos.mpr hp.2))
    (one_div_pos.mpr (sub_pos.mpr hq.2)) (carothersDPn_strictMonoOn hp hq h)

open SmoluchowskiCoagulation

/-- Equal-sphere capture loses its size dependence even for a swollen Flory radius. -/
theorem swollen_capture (m : FloryExponent.FloryExponentModel) {N η trap : ℝ}
    (hN : 0 < N) (hη : 0 < η) (ht : 0 < trap) (k T : ℝ) :
    equalSphereKernel k T η (FloryExponent.floryRadius m 3 N) trap = 8 * k * T / (3 * η) :=
  equalSphereKernel_eq hη (FloryExponent.floryRadius_pos m (by chemlib_pos) hN) ht

/-- A linear response to the Rouse mean-square displacement scales with elapsed time. -/
theorem rouse_response {M : Type*} [LinearTransportLaw M] (a : M) {N : ℕ}
    (hN : 0 < N) (kBT friction dt : ℝ) :
    J a ((∑ i : Fin N, ∑ j : Fin N, if i = j then 2 * kBT * dt / friction else 0) /
      (N : ℝ) ^ 2) = dt * J a (2 * (kBT / (N * friction))) := by
  rw [RouseDynamics.center_of_mass_diffusion hN, mul_comm _ dt, flux_smul]

section

open Chemlib.Dynamics.NeumannPoincare Chemlib.Dynamics.NeumannPoincareRD
open MeasureTheory Filter
open scoped Topology

/-- The first spatial mode leaves the time-dependent baseline unchanged on averaging. -/
theorem profileMean {L : ℝ} (p : Data L) (i : Fin 2) (t : ℝ) :
    (∫ x, p.profile i t x ∂law L) = p.base i t :=
  (first_mode p.length (p.base i t) (p.amp i t)).1

attribute [local instance] Data.segmentSpace

/-- A linear response to the deviation from equilibrium tends to zero. -/
theorem responseLimit {l : ℝ} (p : Data l) {M : Type*} [LinearTransportLaw M] (m : M) :
    Tendsto (fun t => J m (p.flow.distance p.m t)) atTop (𝓝 0) := by
  simp only [linear]
  simpa only [mul_zero] using p.tendsto_distance.const_mul (L m)

/-- A passive response inherits the exponential upper bound on the driving drop. -/
theorem responseDecay {l : ℝ} (p : Data l) {M : Type*} [LinearTransportLaw M] (m : M)
    (t : ℝ) (ht : 0 ≤ t) :
    J m (p.flow.distance p.m t) ≤ J m (p.flow.distance p.m 0) *
      Real.exp (-min (p.D * (Real.pi / l) ^ 2) (p.kf + p.kb) * t) := by
  have h := flux_mono m (p.convergence t ht)
  simpa only [linear, mul_assoc] using h

/-- Heterogeneity persists at every finite time even as the distance tends to zero. -/
theorem persistentContrast {L : ℝ} (p : Data L) :
    (∀ t, p.flow.c 0 t ⟨0, le_rfl, p.length.le⟩ ≠ p.flow.c 0 t ⟨L, p.length.le, le_rfl⟩) ∧
      Tendsto (p.flow.distance p.m) atTop (𝓝 0) :=
  ⟨p.heterogeneous, p.tendsto_distance⟩

end

end Chemlib.PolymerAndSoftMatter.SoftMatterTransportSynthesis
