module

public import Chemlib.StatisticalMechanics.IsingPeierlsGrid
public import Chemlib.StatisticalMechanics.IsingPeierlsContours
public import Chemlib.Thermodynamics.FluidPhases
public import Chemlib.Bridges.PhaseCanonicalBridge
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.StatisticalMechanics.BoseEinsteinCondensation
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Chemlib.StatisticalMechanics.ChemicalEquilibriumStatMech
public import Chemlib.StatisticalMechanics.EnsembleBridge
public import Chemlib.StatisticalMechanics.EnsembleEquivalence
public import Chemlib.StatisticalMechanics.FokkerPlanck
public import Chemlib.StatisticalMechanics.FreeEnergyPerturbation
public import Chemlib.StatisticalMechanics.IsingPhaseTransition
public import Chemlib.StatisticalMechanics.LatticeThermodynamicLimit
public import Chemlib.StatisticalMechanics.MeanFieldMagnetization.Units
public import Chemlib.StatisticalMechanics.TransferMatrix
public import Chemlib.StatisticalMechanics.TwoLevelSystem
public import Chemlib.Thermodynamics.PhaseClass

/-! # Phase stability and statistical ensembles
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

namespace Chemlib.StatisticalMechanics.PhaseAndEnsembleSynthesis

open Chemlib.Foundations Premises Units UnitSystems QuantityBridge

open Chemlib.Thermodynamics ThermodynamicPhase Chemlib.Bridges.PhaseCanonicalBridge
open CanonicalSystem CanonicalEnsemble CanonicalMicroscopicBridge
open Filter
open scoped Topology

variable {A P S : Type*} [Fintype S] [ChemicalMixture P S]

/-- The phase free-energy excess over a reference includes the mechanical work reading. -/
theorem phaseExcess [CanonicalEnsemble A] [ThermodynamicPhase P S]
    {p : P} {a : A} (h : Corresponds p a) (u : UnitScale) (ref : Quantity MolarEnergy) :
    toUnits u (gibbsQuantity p - ref) =
      toUnits u (⟨freeEnergy a⟩ : Quantity MolarEnergy) +
        toUnits u (pressureQuantity p) * toUnits u (molarVolumeQuantity p) - toUnits u ref := by
  rw [QuantityBridge.toUnits_sub, h.gibbsReading]

/-- Nonzero Ornstein–Uhlenbeck energy fluctuations force positive isobaric capacity. -/
theorem positiveCapacity [CanonicalEnsemble A] [ThermodynamicPhase P S]
    {p : P} {a : A} (h : Corresponds p a) {r D t : ℝ}
    (hr : 0 < r) (hd : 0 < D) (ht : 0 < t)
    (hv : energyVariance a = FokkerPlanck.ouVariance r D t) : 0 < heatCapacityP p := by
  apply lt_of_lt_of_le _ (cp_ge_cv p)
  rw [h.fluctuations, hv]
  exact mul_pos (ChemicalMixture.thermalState p).R_pos
    (mul_pos (sq_pos_of_pos h.beta_pos) (FokkerPlanck.ou_variance_pos hr hd ht))

/-- Conditioning a microscopic sample on a single energy shell kills its thermal response. -/
theorem conditionedResponse (m : Sample A) (s : MicrocanonicalEnsemble.CanonicalShell A)
    (hs : FinsetCanonical.mk m.states m.nonempty m.temp⁻¹ m.energy =
      EnsembleBridge.shellCanonical s) : heatCapacity m = 0 := by
  rw [heatCapacity_eq_finset, hs, EnsembleBridge.shellCanonical_heatCapacity]

/-- A uniform energy offset changes binary free energy but preserves its entropy correction. -/
theorem shiftedBinary {β : ℝ} (hb : 0 < β) (c : Quantity Energy) :
    FreeEnergyPerturbation.freeEnergy Finset.univ β
      (fun i => EnsembleEquivalence.binaryEnergy i + c.value) =
      EnsembleEquivalence.meanEnergy EnsembleEquivalence.binaryEnergy β -
        Real.binEntropy
          (EnsembleEquivalence.meanEnergy EnsembleEquivalence.binaryEnergy β) / β + c.value := by
  rw [← EnsembleEquivalence.binary_free_energy hb.ne']
  have h := FreeEnergyPerturbation.constant_shift Finset.univ_nonempty hb
    EnsembleEquivalence.binaryEnergy c.value
  rw [sub_eq_iff_eq_add'] at h
  rw [h]
  unfold FreeEnergyPerturbation.freeEnergy FinsetEnsemble.freeEnergy EnsembleEquivalence.freeEnergy
  ring

/-- The mean-field exchange criterion is exactly the Ising temperature comparison. -/
theorem exchangeThreshold (J : Quantity Energy) (z : ℕ) (k : BoltzmannConstant)
    (t : PositiveTemperature) (u : UnitScale) :
    toUnits u (temperatureQuantity t) < toUnits u (IsingPhaseTransition.curiePoint
      ((z : ℝ) • J) k) ↔ 1 < (MeanFieldMagnetization.curiePoint J z k).value / t.T := by
  rw [IsingPhaseTransition.below_curie, Quantity.smul_value,
    MeanFieldMagnetization.reducedCoupling_eq_temperatureRatio]

/-- At zero chemical potential the density factor is the two-level population ratio. -/
theorem densityRatio (v : PositiveVolume) (k : BoltzmannConstant) (t : PositiveTemperature)
    (q : Quantity Dimensionless) (E : Quantity Energy) :
    (ChemicalEquilibriumStatMech.numberDensity v k t q E 0).value =
      q.value / v.V * (TwoLevelSystem.probability E.value (k.kB * t.T)⁻¹ true /
        TwoLevelSystem.probability E.value (k.kB * t.T)⁻¹ false) := by
  rw [ChemicalEquilibriumStatMech.numberDensity_value, ChemicalEquilibriumStatMech.density_eq,
    TwoLevelSystem.population_ratio, Quantity.zero_value, mul_zero, zero_sub]

/-- A bond and its two-level gap have the same dimensionless weight in every unit system. -/
theorem bondPopulation (k : BoltzmannConstant) (t : PositiveTemperature)
    (E : Quantity Energy) (u : UnitScale) :
    toUnits u (TransferMatrix.bondWeight k t E) =
      TwoLevelSystem.probability E.value (k.kB * t.T)⁻¹ true /
        TwoLevelSystem.probability E.value (k.kB * t.T)⁻¹ false := by
  rw [QuantityBridge.toUnits_dimensionless, TransferMatrix.bondWeight_value,
    TwoLevelSystem.population_ratio, neg_mul]

/-- Approaching condensation from above samples lattice grand potentials above the zero-μ value. -/
theorem grandNearCritical (g : BoseEinsteinCondensation.Gas)
    (v : LatticeThermodynamicLimit.Potential) (q : Quantity Energy) (hq : 0 < q.value) :
    ∀ᶠ t in 𝓝[>] g.critical, v.grand (show 0 < q.value⁻¹ by chemlib_pos) 0 ≤
      v.grand (show 0 < q.value⁻¹ by chemlib_pos) (g.chemicalPotential t) := by
  filter_upwards [g.chemicalPotential_at_critical.eventually self_mem_nhdsWithin] with t ht
  exact v.grand_antitone (inv_pos.mpr hq) (le_of_lt ht)

section

open IsingPhaseTransition Peierls

/-- Every negative marked spin supplies a contour in its perimeter layer. -/
theorem negativeLayer {L : ℕ} {s : SpinConfig L} {o : Site L} (h : s o = false) :
    filled s o ∈ layer o ((cut (filled s o)).card - 4) :=
  mem_layer.mpr ⟨(Nat.sub_add_cancel (four_le ⟨o, marked h⟩)).symm, s, h, rfl⟩

/-- Magnetization remains positive at the less ordered of two sites. -/
theorem positivePair {L : ℕ} (o v : Site L) (β J : ℝ) (h : Cold (β * J)) :
    0 < min (magnetization β J o) (magnetization β J v) := by
  have a := peierls_long_range_order o β J h
  exact lt_min (a.1.trans_le a.2) (a.1.trans_le (peierls_long_range_order v β J h).2)

open Chemlib.Bridges
variable [ThermodynamicPhase P S]

/-- Coexisting phases have the same excess work per unit volume. -/
theorem coexistenceWorkDensity (p q : P) (h : InPhaseCoexistence p q) (b : ℝ) :
    (molarGibbs p - molarHelmholtz p - b * molarVolume p) / molarVolume p =
      (molarGibbs q - molarHelmholtz q - b * molarVolume q) / molarVolume q := by
  rw [← excess_work, ← excess_work q, mul_div_cancel_right₀ _ (volume_pos p).ne',
    mul_div_cancel_right₀ _ (volume_pos q).ne', coexistence_excess p q h]

end

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.StatisticalMechanics.PhaseAndEnsembleSynthesis
