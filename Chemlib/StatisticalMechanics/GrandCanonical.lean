/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Thermodynamics.FluidPhases
public import Chemlib.StatisticalMechanics.BoseEinsteinCondensation
public import Chemlib.StatisticalMechanics.ChemicalEquilibriumStatMech
public import Chemlib.StatisticalMechanics.MultiDimLatticeLimit
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
/-!
# Finite grand canonical ensembles

## ModelAssumptions

- **Premise structure**: `IsGrandEnsemble coeff` requires nonnegative coefficients and at least
  one state of positive weight.
- **Physical idealizations**: The states and conjugate fields form finite sets. At fixed
  temperature the coefficients absorb the field-independent Boltzmann factors.
- **Validity regime**: The exponent uses the positive pairing of each dimensionless field
  with its observable. For particle counts the fields are β times relative chemical potentials.
  A coordinate derivative holds all other chemical potentials and the coefficients fixed.
- **Failure modes**: Empty support prevents normalization. Signed weights need not give
  nonnegative variances or monotone responses.
- **Regime-independent results**: Differentiating unnormalized moments requires no positivity
  assumptions. The normalized Boltzmann specialization assumes a nonempty state space and
  positive inverse temperature.
-/
@[expose] public section
namespace Chemlib.StatisticalMechanics.GrandCanonical

noncomputable section

/-- Nonnegative coefficients with nonempty positive support. -/
structure IsGrandEnsemble {ι : Type*} (coeff : ι → ℝ) : Prop where
  /-- Statistical weights are nonnegative. -/
  nonneg : ∀ s, 0 ≤ coeff s
  /-- At least one state has positive weight. -/
  supported : ∃ s, 0 < coeff s

variable {ι A : Type*} [Fintype ι] [Fintype A] {coeff : ι → ℝ}

/-- State weight in the external fields. -/
def weight (coeff : ι → ℝ) (obs : A → ι → ℝ) (η : A → ℝ) (s : ι) : ℝ :=
  coeff s * Real.exp (∑ a, η a * obs a s)

/-- Unnormalized moment of an observable. -/
def moment (coeff : ι → ℝ) (obs : A → ι → ℝ) (f : ι → ℝ) (η : A → ℝ) : ℝ :=
  ∑ s, weight coeff obs η s * f s

/-- Grand partition function. -/
def partition (coeff : ι → ℝ) (obs : A → ι → ℝ) (η : A → ℝ) : ℝ := moment coeff obs (fun _ => 1) η

/-- Natural logarithm of the grand partition function. -/
def logPartition (coeff : ι → ℝ) (obs : A → ι → ℝ) (η : A → ℝ) : ℝ :=
  Real.log (partition coeff obs η)

/-- Ensemble average. -/
def mean (coeff : ι → ℝ) (obs : A → ι → ℝ) (f : ι → ℝ) (η : A → ℝ) : ℝ :=
  moment coeff obs f η / partition coeff obs η

/-- Mean product of centered observables. -/
def covariance (coeff : ι → ℝ) (obs : A → ι → ℝ) (f g : ι → ℝ) (η : A → ℝ) : ℝ :=
  mean coeff obs (fun s => (f s - mean coeff obs f η) * (g s - mean coeff obs g η)) η

/-- Mean squared fluctuation. -/
def variance (coeff : ι → ℝ) (obs : A → ι → ℝ) (f : ι → ℝ) (η : A → ℝ) : ℝ :=
  covariance coeff obs f f η

omit [Fintype ι] in
/-- Nonnegative coefficients give nonnegative statistical weights. -/
theorem weight_nonneg (h : IsGrandEnsemble coeff) (obs : A → ι → ℝ) (η : A → ℝ) (s : ι) :
    0 ≤ weight coeff obs η s :=
  mul_nonneg (h.nonneg s) (Real.exp_pos _).le

/-- A positive statistical weight makes the partition sum positive. -/
theorem partition_pos (h : IsGrandEnsemble coeff) (obs : A → ι → ℝ) (η : A → ℝ) :
    0 < partition coeff obs η := by
  obtain ⟨s, hs⟩ := h.supported
  simp only [partition, moment, mul_one]
  exact Finset.sum_pos' (fun i _ => weight_nonneg h obs η i)
    ⟨s, Finset.mem_univ _, mul_pos hs (Real.exp_pos _)⟩

/-- Differentiate an unnormalized moment along a field curve. -/
theorem moment_hasDerivAt_curve (coeff : ι → ℝ) (obs : A → ι → ℝ) (f : ι → ℝ)
    {η : ℝ → A → ℝ} {η' : A → ℝ} {t : ℝ} (hη : ∀ a, HasDerivAt (fun z => η z a) (η' a) t) :
    HasDerivAt (fun z => moment coeff obs f (η z))
      (moment coeff obs (fun s => f s * ∑ a, η' a * obs a s) (η t)) t := by
  apply HasDerivAt.fun_sum
  intro s _
  have hd : HasDerivAt (fun z => ∑ a, η z a * obs a s) (∑ a, η' a * obs a s) t :=
    HasDerivAt.fun_sum fun a _ => (hη a).mul_const _
  convert (hd.exp.const_mul (coeff s)).mul_const (f s) using 1 <;> first | rfl | unfold weight; ring

/-- A field derivative inserts the conjugate observable into the moment. -/
theorem moment_hasDerivAt_coord [DecidableEq A] (coeff : ι → ℝ) (obs : A → ι → ℝ)
    (f : ι → ℝ) (η : A → ℝ) (a : A) :
    HasDerivAt (fun z => moment coeff obs f (Function.update η a z))
      (moment coeff obs (fun s => f s * obs a s) η) (η a) := by
  have hd (b : A) : HasDerivAt (fun z => Function.update η a z b)
      (if b = a then (1 : ℝ) else 0) (η a) := by
    by_cases hb : b = a
    · subst b
      simp only [Function.update_self, ite_true]
      exact hasDerivAt_id (η a)
    · simpa [hb] using hasDerivAt_const (η a) (η b)
  simpa [ite_mul] using moment_hasDerivAt_curve coeff obs f
    (η := fun z => Function.update η a z) (η' := fun b => if b = a then 1 else 0) hd

private theorem partition_deriv [DecidableEq A] (coeff : ι → ℝ) (obs : A → ι → ℝ)
    (η : A → ℝ) (a : A) :
    HasDerivAt (fun z => partition coeff obs (Function.update η a z))
      (moment coeff obs (obs a) η) (η a) := by
  simpa [partition] using moment_hasDerivAt_coord coeff obs (fun _ => 1) η a

/-- A log partition derivative gives the mean conjugate observable. -/
theorem logPartition_hasDerivAt_coord [DecidableEq A] (h : IsGrandEnsemble coeff)
    (obs : A → ι → ℝ) (η : A → ℝ) (a : A) :
    HasDerivAt (fun z => logPartition coeff obs (Function.update η a z))
      (mean coeff obs (obs a) η) (η a) := by
  simpa [logPartition, mean] using (partition_deriv coeff obs η a).log
    (by simpa using (partition_pos h obs η).ne')

/-- Covariance is the mean product minus the product of the means. -/
theorem covariance_eq_mean_mul_sub (h : IsGrandEnsemble coeff) (obs : A → ι → ℝ)
    (f g : ι → ℝ) (η : A → ℝ) :
    covariance coeff obs f g η = mean coeff obs (fun s => f s * g s) η -
      mean coeff obs f η * mean coeff obs g η := by
  let F := mean coeff obs f η
  let G := mean coeff obs g η
  have he : moment coeff obs (fun s => (f s - F) * (g s - G)) η =
      moment coeff obs (fun s => f s * g s) η - moment coeff obs f η * G -
      moment coeff obs g η * F + partition coeff obs η * F * G := by
    simp only [moment, partition, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  change moment coeff obs _ η / partition coeff obs η = _
  rw [he]
  dsimp only [F, G, mean]
  field_simp [(partition_pos h obs η).ne']
  ring

/-- Interchanging observables preserves covariance. -/
theorem covariance_symm (coeff : ι → ℝ) (obs : A → ι → ℝ) (f g : ι → ℝ) (η : A → ℝ) :
    covariance coeff obs f g η = covariance coeff obs g f η := by simp only [covariance, mul_comm]

/-- A grand canonical variance is nonnegative. -/
theorem variance_nonneg (h : IsGrandEnsemble coeff) (obs : A → ι → ℝ) (f : ι → ℝ) (η : A → ℝ) :
    0 ≤ variance coeff obs f η :=
  div_nonneg (Finset.sum_nonneg fun s _ =>
    mul_nonneg (weight_nonneg h obs η s) (mul_self_nonneg _)) (partition_pos h obs η).le

/-- A mean responds to a field through the corresponding covariance. -/
theorem mean_hasDerivAt_coord [DecidableEq A] (h : IsGrandEnsemble coeff)
    (obs : A → ι → ℝ) (f : ι → ℝ) (η : A → ℝ) (a : A) :
    HasDerivAt (fun z => mean coeff obs f (Function.update η a z))
      (covariance coeff obs f (obs a) η) (η a) := by
  rw [covariance_eq_mean_mul_sub h]
  have hp := (partition_pos h obs η).ne'
  have hd := (moment_hasDerivAt_coord coeff obs f η a).div (partition_deriv coeff obs η a)
    (by simpa using hp)
  simp only [Function.update_eq_self] at hd
  convert hd using 1 <;> try rfl
  unfold mean
  field_simp [hp]

/-- The two cross responses agree by covariance symmetry. -/
theorem maxwell_linkage [DecidableEq A] (h : IsGrandEnsemble coeff) (obs : A → ι → ℝ)
    (η : A → ℝ) (a b : A) :
    deriv (fun z => mean coeff obs (obs a) (Function.update η b z)) (η b) =
      deriv (fun z => mean coeff obs (obs b) (Function.update η a z)) (η a) := by
  rw [(mean_hasDerivAt_coord h obs _ η b).deriv, (mean_hasDerivAt_coord h obs _ η a).deriv,
    covariance_symm]

/-- The mean conjugate observable is monotone in its field. -/
theorem mean_monotone_coord [DecidableEq A] (h : IsGrandEnsemble coeff)
    (obs : A → ι → ℝ) (η : A → ℝ) (a : A) :
    Monotone (fun z => mean coeff obs (obs a) (Function.update η a z)) := by
  have hd (x : ℝ) : HasDerivAt (fun z => mean coeff obs (obs a) (Function.update η a z))
      (variance coeff obs (obs a) (Function.update η a x)) x := by
    simpa [variance] using mean_hasDerivAt_coord h obs (obs a) (Function.update η a x) a
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact variance_nonneg h _ _ _

/-- Coupling a positive inverse temperature to negative energy recovers the canonical
partition sum, mean and variance on a nonempty finite state space. -/
theorem boltzmann_specialization [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    partition (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -E s) (fun _ => β) =
      BoltzmannGibbs.Z β E ∧
    mean (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -E s) E (fun _ => β) =
      BoltzmannGibbs.meanE β E ∧
    variance (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -E s) E (fun _ => β) =
      BoltzmannGibbs.varE β E := by
  have hz : partition (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -E s) (fun _ => β) =
      BoltzmannGibbs.Z β E := by
    simp [partition, moment, weight, BoltzmannGibbs.Z]
  have hm (f : ι → ℝ) :
      mean (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -E s) f (fun _ => β) =
        ∑ i, BoltzmannGibbs.boltz β E i * f i := by
    rw [mean, hz, div_eq_iff (BoltzmannGibbs.Z_pos β E hβ).ne', Finset.sum_mul]
    simp [moment, weight, BoltzmannGibbs.boltz, div_mul_eq_mul_div,
      div_mul_cancel₀ _ (BoltzmannGibbs.Z_pos β E hβ).ne']
  refine ⟨hz, hm E, ?_⟩
  simp only [variance, covariance, hm, BoltzmannGibbs.varE, BoltzmannGibbs.meanE, sq]

/-- Two equally weighted states realize an ensemble with nonzero fluctuations. -/
theorem isGrandEnsemble_witness :
    IsGrandEnsemble (fun _ : Fin 2 => (1 : ℝ)) ∧
    0 < variance (fun _ : Fin 2 => (1 : ℝ)) (fun (_ : Bool) i => (i : ℝ))
      (fun i => (i : ℝ)) (fun _ => 0) ∧
    0 < covariance (fun _ : Fin 2 => (1 : ℝ)) (fun (_ : Bool) i => (i : ℝ))
      (fun i => (i : ℝ)) (fun i => (i : ℝ)) (fun _ => 0) := by
  refine ⟨⟨fun _ => zero_le_one, 0, zero_lt_one⟩, ?_⟩
  norm_num [variance, covariance, mean, partition, moment, weight, Fin.sum_univ_two]

open Chemlib.Foundations.Premises

/-- The average of the unit observable is one for a supported ensemble. -/
@[chemlib_simp] theorem mean_one (h : IsGrandEnsemble coeff) (obs : A → ι → ℝ) (η : A → ℝ) :
    mean coeff obs (fun _ => 1) η = 1 :=
  div_self (partition_pos h obs η).ne'

/-- With energy as the only constraint the grand sum reduces to the canonical sum. -/
theorem partition_boltzmann_at [Nonempty ι] (k : BoltzmannConstant)
    (t : PositiveTemperature) (E : ι → ℝ) :
    partition (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -E s)
      (fun _ => 1 / (k.kB * t.T)) = BoltzmannGibbs.Z (1 / (k.kB * t.T)) E :=
  (boltzmann_specialization E _ (one_div_pos.mpr (mul_pos k.kB_pos t.T_pos))).1

open CanonicalSystem CanonicalSystem.CanonicalEnsemble

/-- The energy-only grand ensemble has the canonical molar heat capacity. -/
theorem canonical_heatCapacityMolar (m : BoltzmannCanonical ι) (t : ThermalState)
    (hb : m.β = 1 / (t.R * t.T)) :
    heatCapacityMolar m t.R =
      variance (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -m.energy s) m.energy
        (fun _ => m.β) / (t.R * t.T ^ 2) := by
  let _ := m.nonempty
  have hp : 0 < m.β := hb.symm ▸ one_div_pos.mpr (mul_pos t.R_pos t.T_pos)
  rw [(boltzmann_specialization m.energy m.β hp).2.2]
  exact heatCapacityPerParticle_eq_div_sq m t.R_pos t.T_pos hb

/-- The canonical entropy is the grand log partition plus the energy term. -/
theorem canonical_entropy (m : BoltzmannCanonical ι) (hb : 0 < m.β) :
    canonicalEntropy m =
      logPartition (fun _ => (1 : ℝ)) (fun (_ : Unit) s => -m.energy s) (fun _ => m.β) +
      m.β * meanEnergy m := by
  let _ := m.nonempty
  rw [canonicalEntropy_eq_log_partition_add_meanEnergy m hb.ne', logPartition,
    (boltzmann_specialization m.energy m.β hb).1]
  rfl

end

open Chemlib.Foundations.Premises Chemlib.Thermodynamics.EquationOfStateClass

/-- Classical grand gas parametrized by a fixed positive mean particle count per mole. -/
structure GrandCanonicalIdealGasEOS extends BoltzmannConstant where
  /-- Mean particle number held fixed by adjusting the chemical potential. -/
  meanN : ℝ
  /-- The mean particle count is positive. -/
  meanN_pos : 0 < meanN

/-- Unit scales give an admissible carrier. -/
theorem GrandCanonicalIdealGasEOS.nonempty : Nonempty GrandCanonicalIdealGasEOS :=
  ⟨⟨⟨1, one_pos⟩, 1, one_pos⟩⟩

/-- The grand canonical ideal gas supplies a pressure law with zero excluded volume. -/
noncomputable instance : EquationOfState GrandCanonicalIdealGasEOS where
  minVolume _ := 0
  minVolume_nonneg _ := le_rfl
  gasConstant m := m.meanN * m.kB
  gasConstant_pos m := mul_pos m.meanN_pos m.kB_pos
  pressure m T V := m.meanN * m.kB * T / V

/-- The ideal pressure law has unit compressibility factor. -/
theorem GrandCanonicalIdealGasEOS.factor (m : GrandCanonicalIdealGasEOS) {T V : ℝ}
    (hT : 0 < T) (hV : 0 < V) : compressibilityFactor m T V = 1 :=
  (compressibilityFactor_eq_one_iff m hT hV).mpr (div_mul_cancel₀ _ hV.ne')

/-- Pressure times volume recovers the mean particle number in thermal units. -/
theorem GrandCanonicalIdealGasEOS.mean_from_pressure (m : GrandCanonicalIdealGasEOS) {T V : ℝ}
    (ht : 0 < T) (hv : 0 < V) :
    EquationOfState.pressure m T V * V / (m.kB * T) = m.meanN := by
  rw [div_eq_iff (mul_pos m.kB_pos ht).ne', pressure_mul_volume m ht hv,
    m.factor ht hv, one_mul]
  exact mul_assoc m.meanN m.kB T

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Grand potential from the grand partition sum. -/
@[chemlib_thermo_simp] theorem grandPotentialQuantity
    {I A : Type*} [Fintype I] [Fintype A] (c : I → ℝ) (X : A → I → ℝ)
    (η : A → ℝ) (q : Quantity Energy) :
    (⟨-q.value * logPartition c X η⟩ : Quantity Energy) =
      (-Real.log (partition c X η)) • q := by
  unfold logPartition
  chemlib_units

/-- Unit conversion for `grandPotentialQuantity`. -/
@[chemlib_simp] theorem toUnits_grandPotentialQuantity (u : UnitScale)
    {I A : Type*} [Fintype I] [Fintype A] (c : I → ℝ) (X : A → I → ℝ)
    (η : A → ℝ) (q : Quantity Energy) :
    toUnits u (⟨-q.value * logPartition c X η⟩ : Quantity Energy) =
      (-Real.log (partition c X η)) * toUnits u q := by rw [grandPotentialQuantity, toUnits_smul]

noncomputable section

open Chemlib.Foundations
open LatticeThermodynamicLimit MultiDimLatticeLimit

/-- At fixed fugacity the Bose ground mode is more populated than a classical level. -/
theorem bose_exceeds_classical {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    ChemicalEquilibriumStatMech.meanOccupation z <
      PlanckRadiation.occupation 1 1 (-Real.log z) := by
  rw [ChemicalEquilibriumStatMech.meanOccupation_eq,
    BoseEinsteinCondensation.Gas.ground_occupation hz]
  rw [lt_div_iff₀ (sub_pos.mpr hz.2)]
  have h := hz.1
  have hs : 0 < z ^ 2 := by chemlib_pos
  nlinarith

/-- Identifying the one-dimensional cube with the chain preserves grand potential per site. -/
@[chemlib_simp] theorem chain_grand (v : Potential) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (chain v).ω β μ = v.grand hβ μ := by rw [Model.ω, chain_pressure v hβ, Potential.grand]

/-- Grand activity at a molecular chemical potential. -/
def fugacityArgument (μ : Quantity Energy) (k : BoltzmannConstant) (t : PositiveTemperature) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (μ / molecularThermalEnergyQuantity k t)

/-- Coherent readings preserve the fugacity, including near Bose saturation. -/
@[chemlib_simp] theorem fugacity_reading (u : UnitScale) (μ : Quantity Energy)
    (k : BoltzmannConstant) (t : PositiveTemperature) :
    Real.exp (toUnits u (fugacityArgument μ k t)) = Real.exp (μ.value / (k.kB * t.T)) := by
  rw [fugacityArgument, toUnits_cast, toUnits_div, dimensionless_ratio_unit_invariant]
  rfl

end

end Chemlib.StatisticalMechanics.GrandCanonical

noncomputable section

namespace Chemlib.Bridges

open Chemlib.Foundations Premises Chemlib.Thermodynamics ThermodynamicPhase
open EquationOfStateClass Chemlib.StatisticalMechanics

private theorem molar_conversion {N k V NA R : ℝ} (hN : 0 < N) (hA : 0 < NA)
    (hV : 0 < V) (hR : R = NA * k) (T : ℝ) :
    N * k * T / V = R * T / (V / (N / NA)) := by
  rw [hR]
  field_simp

/-- Total volume and particle count in the grand canonical ensemble. -/
structure GrandCanonicalIdealGasPhase extends PurePhasePoint where
  /-- Underlying equation of state. -/
  eos : GrandCanonical.GrandCanonicalIdealGasEOS
  /-- Avogadro constant. -/
  NA : ℝ
  /-- The Avogadro constant is positive. -/
  NA_pos : 0 < NA
  /-- The molar gas constant equals the Avogadro constant times the Boltzmann constant. -/
  gas_eq : thermal.R = NA * eos.kB
  /-- Total gas volume. -/
  V : ℝ
  /-- The sample volume is positive. -/
  V_pos : 0 < V
  /-- Isochoric molar heat capacity. -/
  cv : ℝ
  /-- The isochoric molar heat capacity is positive. -/
  cv_pos : 0 < cv

/-- One mole at unit activity. -/
instance : ChemicalMixture GrandCanonicalIdealGasPhase Unit :=
  PurePhasePoint.mixture GrandCanonicalIdealGasPhase.toPurePhasePoint

/-- Local mechanical and thermal responses. -/
instance : ThermodynamicPhase GrandCanonicalIdealGasPhase Unit :=
  PurePhasePoint.phase GrandCanonicalIdealGasPhase.toPurePhasePoint fun p =>
    let P : PositivePressure := ⟨EquationOfState.pressure p.eos p.thermal.T p.V,
      div_pos (mul_pos (EquationOfState.gasConstant_pos p.eos) p.thermal.T_pos) p.V_pos⟩
    ⟨P, p.V / (p.eos.meanN / p.NA),
      div_pos p.V_pos (div_pos p.eos.meanN_pos p.NA_pos), p.cv, p.cv_pos,
      1 / P.P,
      one_div_pos.mpr P.P_pos,
      p.thermal.R,
      p.thermal.R_pos.le⟩

/-- Pressure agrees with the physical EOS. -/
theorem GrandCanonicalIdealGasPhase.pressure_eq (p : GrandCanonicalIdealGasPhase) :
    (pressure p).P = EquationOfState.pressure p.eos p.thermal.T p.V := rfl

/-- Dividing the total volume by the particle count in moles gives the molar gas law. -/
theorem GrandCanonicalIdealGasPhase.molar_conversion (p : GrandCanonicalIdealGasPhase) :
    molarVolume p = p.V / (p.eos.meanN / p.NA) ∧
      (pressure p).P = p.thermal.R * p.thermal.T / molarVolume p :=
  ⟨rfl, Chemlib.Bridges.molar_conversion p.eos.meanN_pos
    p.NA_pos p.V_pos p.gas_eq p.thermal.T⟩

end Chemlib.Bridges

end
