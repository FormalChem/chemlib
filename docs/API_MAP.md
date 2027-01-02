# Chemlib API Map & Domain Navigation Guide

This guide is the entry point for using `chemlib` from Lean. It lists every import
surface, the core chemistry typeclasses, the SI unit layer, the proof-automation
attributes and tactics, the full domain directory, and the compiled tutorials.
Every module name, import path, declaration, and tactic below is taken directly
from the source tree.

A Chinese translation of this guide is available at
[docs/zh-CN/API_MAP.md](zh-CN/API_MAP.md).

## 1. Quick import guide

### Everything at once

```lean
import Chemlib
```

The root facade re-exports every domain barrel together with the cross-domain
dimensional-law layer (`Chemlib.Bridges.DimensionalLaws`).

### One domain at a time

Each domain exposes an `All` barrel. Import only the domains you need:

```lean
import Chemlib.Thermodynamics.All
import Chemlib.Kinetics.All
import Chemlib.Meta.All
```

The twenty-two barrels are:

| Import | Scope |
| --- | --- |
| `Chemlib.AnalyticalChemistry.All` | analytical chemistry |
| `Chemlib.Biochemistry.All` | biochemistry |
| `Chemlib.Bridges.All` | cross-domain bridges |
| `Chemlib.ChemicalEngineering.All` | chemical engineering |
| `Chemlib.Composition.All` | reaction-network composition |
| `Chemlib.ComputationalChemistry.All` | computational chemistry |
| `Chemlib.Dynamics.All` | dynamical systems |
| `Chemlib.Electrochemistry.All` | electrochemistry |
| `Chemlib.EnvironmentalAndGeochemistry.All` | environmental and geochemistry |
| `Chemlib.Foundations.All` | mathematical foundations and SI units |
| `Chemlib.Kinetics.All` | chemical kinetics |
| `Chemlib.MaterialsAndSolidState.All` | materials and solid state |
| `Chemlib.NuclearAndRadiochemistry.All` | nuclear and radiochemistry |
| `Chemlib.OrganicAndInorganic.All` | organic and inorganic chemistry |
| `Chemlib.PolymerAndSoftMatter.All` | polymer and soft matter |
| `Chemlib.QuantumChemistry.All` | quantum chemistry |
| `Chemlib.SpectroscopyAndPhotochemistry.All` | spectroscopy and photochemistry |
| `Chemlib.StatisticalMechanics.All` | statistical mechanics |
| `Chemlib.Structure.All` | molecular structure and graph theory |
| `Chemlib.SurfaceAndCatalysis.All` | surfaces and catalysis |
| `Chemlib.Thermodynamics.All` | thermodynamics |
| `Chemlib.Meta.All` | proof automation |

`Chemlib.Foundations.All` deliberately contains no chemistry-domain dependency; the
cross-domain module `Chemlib.Bridges.DimensionalLaws` (moved out of `Foundations` in
`v0.32.0`) is not part of the `Foundations` barrel. Import that module explicitly when
you need the dimensional forms of the scalar laws (or import the root `Chemlib`, which
pulls it in).

### A single module

For the lightest dependency footprint, import one module:

```lean
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.Foundations.Units
```

## 2. Core chemistry typeclasses

Eleven carrier-parameterized typeclasses unify families of concrete models behind a
single interface. Each class fixes the minimal data of a model, proves the generic
theorems once, and then instantiates several named carriers that inherit every
generic result. For the four original classes (`AdsorptionIsotherm`,
`ActivatedRateLaw`, `EquationOfState`, `CanonicalEnsemble`), each class is declared
in a pure `*Interface` module decoupled from concrete carriers; the carrier
instances and derived observables live in the corresponding `Class` or `System`
module, which imports the interface. For the three `v0.27.0` classes
(`StoichiometricSystem`, `LinearTransportLaw`, `ReversibleInterface`), the pure
class and its generic theorems live in the `*Class` module and the carrier
instances live in the corresponding `*Interface` module, which imports the class.
For the four `v0.28.0` zero-cycle classes (`ChemicalMixture`, `ThermodynamicPhase`,
`ReactionNetworkSystem`, `QuantumHamiltonianSystem`), the class and its generic
theorems live in a `*Class` module, while the named carriers live directly in the
domain modules. The `v0.32.0` release demoted `DynamicalFlowSystem`,
`MolecularStructureSystem`, and `LinearFluxLaw` to plain structures (`DynamicalFlow`
in `Chemlib.Dynamics.FlowClass`, `MolecularStructure` in
`Chemlib.Structure.StructureClass`, and `LinearFluxLaw` in
`Chemlib.Foundations.LinearTransportClass`), and removed the former forwarding
`*Instances` compatibility modules. The eleven classes below are the kernel-admitted
core classes, verified through the Lean kernel `Expr.getUsedConstants` dependency
graph: each has at least three distinct non-trivial data carriers and at least two
external proof-term consumer modules.

| Class | Module | Carrier data | Instances |
| --- | --- | --- | --- |
| `AdsorptionIsotherm` | `Chemlib.SurfaceAndCatalysis.IsothermInterface` (carriers in `Chemlib.SurfaceAndCatalysis.IsothermClass`) | `coverage : α → ℝ → ℝ` with nonnegativity, unit bound, monotonicity, and zero-pressure laws | `LangmuirSite`, `TemkinSurface`, `CompetitiveSlice` |
| `ActivatedRateLaw` | `Chemlib.Kinetics.ActivatedRateInterface` (carriers in `Chemlib.Kinetics.ActivatedRateClass`) | `prefactor`, `barrier`, `rate` with positive prefactor and the Boltzmann-factor law `rate_eq` | `ArrheniusProcess`, `InterfacialProcess`, `ButlerVolmerAnodic` |
| `EquationOfState` | `Chemlib.Thermodynamics.EquationOfStateInterface` (carriers in `Chemlib.Thermodynamics.EquationOfStateClass`) | `minVolume`, `gasConstant`, `pressure` with nonnegative excluded volume and positive gas constant | `IdealGasEOS`, `VanDerWaalsEOS` |
| `CanonicalEnsemble` | `Chemlib.StatisticalMechanics.CanonicalInterface` (carriers in `Chemlib.StatisticalMechanics.CanonicalSystem`) | `invTemp`, `partitionZ`, `meanEnergy`, `energyVariance`, `freeEnergy`, `heatCapacity` with `partitionZ_pos`, `energyVariance_nonneg`, `heatCapacity_eq`, `freeEnergy_eq` | `BoltzmannCanonical`, `FinsetCanonical` |
| `StoichiometricSystem` | `Chemlib.Foundations.StoichiometricSystemClass` (carriers in `Chemlib.Bridges.StoichiometricSystemInterface`) | `ν : M → Matrix S R ℤ` signed species counts per reaction, `change : M → (R → ℝ) → S → ℝ`, and `balance : change m v = (castReal (ν m)).mulVec v` | `KineticStoich`, `PetriStoich`, `InternalOpenStoich`, `ReactorStoich` |
| `LinearTransportLaw` | `Chemlib.Foundations.LinearTransportClass` (carriers in `Chemlib.Bridges.LinearTransportInterface`) | `L : M → ℝ` conductance and `J : M → ℝ → ℝ` flux with `0 ≤ L m` and `J m x = L m * x`; companion `LinearFluxLaw` (a plain structure) pairs test and driving forces through `response : M → E →L[ℝ] E →L[ℝ] ℝ` | `FickSlab`, `DarcyColumn`, `ViscousPipe`, `DiffusionFilm`, `ElectrolyteMigration` |
| `ReversibleInterface` | `Chemlib.Kinetics.ReversibleClass` (carriers in `Chemlib.Kinetics.ReversibleInterface`) | `domain`, positive branches `fwd` and `rev`, and dimensionless `affinity` with `fwd / rev = exp affinity` | `ButlerVolmer`, `CurrentPair`, `MarcusPair`, `Donnan`, `Haldane`, `CycleEdge` |
| `ChemicalMixture` | `Chemlib.Foundations.ChemicalSystemClass` (carriers in `ChemicalSystemModels`, `FluidPhases`, `SolutionMixtures`, and other domain modules) | `moles`, `chemPot`, `stdChemPot`, `activity`, and `thermalState` with nonnegative moles, positive total moles, and positive activities | `ActivityMixtureState`, `IdealMixtureState`, `StablePhase`, `MargulesBinaryMixture`, `OpenReservoirMixture`, `FugacityActivityMixture`, `IdealGasMixState`, `RedoxNernstMixture`, `DebyeHuckelElectrolyteMixture`, `HenryDiluteSolutionMixture`, `RaoultVLEMixture`, `AcidBaseBufferMixture`, `FloryHugginsPolymerMixture`, `OsmoticDiluteMixture`, `IdealGasPhaseState`, `NobleAbelPhaseState`, `VanDerWaalsStablePhase`, `SecondVirialStablePhase`, `RedlichKwongStablePhase`, `BerthelotStablePhase`, `IdealVaporPhaseState`, `CanonicalIdealGasPhase`, `GrandCanonicalIdealGasPhase`, `FloryHugginsSolutionPhase`, `OsmoticVirialSolutionPhase`, `SommerfeldColdFermiPhase` |
| `ThermodynamicPhase` | `Chemlib.Thermodynamics.PhaseClass` (carriers in `FluidPhases` and other domain modules) | molar `temperature`, `pressure`, `molarVolume`, `molarInternalEnergy`, `molarEntropy`, `molarHelmholtz`, `molarEnthalpy`, `molarGibbs`, `isothermalCompressibility`, `heatCapacityP`, `heatCapacityV` with Legendre identities and `Cp ≥ Cv` | `StablePhase`, `IdealGasPhaseState`, `NobleAbelPhaseState`, `VanDerWaalsStablePhase`, `SecondVirialStablePhase`, `RedlichKwongStablePhase`, `BerthelotStablePhase`, `IdealVaporPhaseState`, `CanonicalIdealGasPhase`, `GrandCanonicalIdealGasPhase`, `FloryHugginsSolutionPhase`, `OsmoticVirialSolutionPhase`, `SommerfeldColdFermiPhase` |
| `ReactionNetworkSystem` | `Chemlib.Kinetics.ReactionNetworkClass` (carriers in `ReactionNetworkClass` consumers) | finite complex and reaction label types with `Fintype`/`DecidableEq` instances, a concrete `ReactionNetwork`, and positive `rateConst` | `ratedSystem`, `exchangeSystem`, `FirstOrderDecayNetwork`, `ParallelBranchingNetwork`, `LindemannMechanismNetwork`, `AutocatalyticNetwork`, `PairedReversibleNetwork`, `ConsecutiveSeriesNetwork`, `BrusselatorNetwork`, `LotkaVolterraNetwork`, `LangmuirHinshelwoodNetwork`, `EleyRidealNetwork` |
| `QuantumHamiltonianSystem` | `Chemlib.QuantumChemistry.Operators.HamiltonianClass` (carriers in `HamiltonianModels`, `SelfAdjoint`, and other domain modules) | `op : Q → DenselyDefinedSymmetricOp H`, `energyLowerBound`, and a quadratic-form `lowerBound` | `SemiboundedObservable`, `MatrixSystem`, `Hydrogen.Atom`, `HarmonicOscillatorHamiltonian`, `PauliZeemanHamiltonian`, `ProjectedTrialHamiltonian`, `DegeneratePerturbedHamiltonian`, `PerturbedHamiltonian`, `RigidRotorHamiltonian`, `TwoLevelRabiHamiltonian`, `SymmetryBlockHamiltonian` |

### `AdsorptionIsotherm`

Generic results include `vacancy_nonneg`, `vacancy_le_one`, `vacancy_antiOn`,
`coverage_add_vacancy`, `coverage_mem_Icc`, and `coverage_le_of_le`.

```lean
import Chemlib.SurfaceAndCatalysis.IsothermClass
open Chemlib.SurfaceAndCatalysis.IsothermClass AdsorptionIsotherm

-- Occupied and vacant fractions account for all sites, on any carrier.
example (m : TemkinSurface) (p : ℝ) : coverage m p + vacancy m p = 1 :=
  coverage_add_vacancy m p
```

### `ActivatedRateLaw`

Generic results include `rate_pos`, `log_rate_eq`, `rate_eq_prefactor_of_barrier_zero`,
`rate_le_prefactor_of_barrier_nonneg`, `rate_strictMonoOn_of_barrier_pos`,
`rate_strictAntiOn_of_barrier_neg`, and `rate_ratio_eq_exp`.

```lean
import Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

-- Every activated process has a positive rate at positive thermal energy.
example (m : ArrheniusProcess) {rt : ℝ} (hrt : 0 < rt) : 0 < rate m rt :=
  rate_pos m hrt
```

### `EquationOfState`

Derived observables are `compressibilityFactor`, `isothermalSlope`, `isochoricSlope`,
and `internalPressure`. Generic results include `compressibilityFactor_eq_one_iff`,
`pressure_eq_ideal_of_compressibility_eq_one`, `internalPressure_eq_of_hasDerivAt`,
`internalPressure_eq_zero_of_linear_in_temp`, and the carrier theorems
`idealGas_internalPressure_eq_zero`, `vdw_internalPressure_eq`, and
`vdw_critical_compressibility` (the universal value `3 / 8`).

```lean
import Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Thermodynamics.EquationOfStateClass

-- The van der Waals internal pressure is the attraction term a / V².
example (m : VanDerWaalsEOS) {T V : ℝ} (hT : 0 < T) (hV : m.b < V) :
    internalPressure m T V = m.a / V ^ 2 :=
  vdw_internalPressure_eq m hT hV
```

### `CanonicalEnsemble`

Derived observables are `heatCapacityPerParticle` and `heatCapacityMolar`. Generic
results include `heatCapacity_nonneg`, `freeEnergy_physical`, `log_partitionZ_eq`,
`heatCapacityPerParticle_nonneg`, `heatCapacityMolar_nonneg`,
`heatCapacityMolar_eq_mul_perParticle`, and `heatCapacityPerParticle_eq_div_sq`.

```lean
import Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.StatisticalMechanics.CanonicalSystem CanonicalEnsemble

-- The fluctuation-dissipation relation forces a nonnegative heat capacity.
example {ι : Type*} [Fintype ι] (m : BoltzmannCanonical ι) : 0 ≤ heatCapacity m :=
  heatCapacity_nonneg m
```

### `StoichiometricSystem`

Generic results include `change_add`, `change_smul`, `change_zero`,
`change_mem_stoichSubspace`, `change_relabel`, `conserved`,
`conservation_on_trajectory`, and the cycle identity `cycle_enthalpy_zero`.

```lean
import Chemlib.Foundations.StoichiometricSystemClass
open Chemlib.Foundations StoichiometricSystem

-- Independent changes add for any stoichiometric model.
example {M S R : Type*} [Fintype R] [StoichiometricSystem M S R]
    (m : M) (v u : R → ℝ) :
    change m (v + u) = change m v + change m u :=
  change_add m v u
```

### `LinearTransportLaw`

Generic scalar results include `flux_zero`, `flux_neg`, `flux_add`, `flux_smul`,
`dissipation_nonneg`, `flux_mono`, `strictMono_of_pos`, `series_resistance`, and
`parallel_conductance`. The companion `LinearFluxLaw` supplies the coupled
`response` pairing, `dissipation`, `symmPart`, `dissipation_nonneg_of_posSemidef`,
`reciprocity_of_symm`, and `dissipation_eq_symm_part`.

```lean
import Chemlib.Foundations.LinearTransportClass
open Chemlib.Foundations LinearTransportLaw

-- Passive scalar transport has nonnegative dissipation.
example {M : Type*} [LinearTransportLaw M] (m : M) (x : ℝ) : 0 ≤ x * J m x :=
  dissipation_nonneg m x
```

### `ReversibleInterface`

Derived observables are `netFlux`, and generic results include
`affinity_eq_log_ratio`, `netFlux_eq`, `netFlux_eq_zero_iff`, `netFlux_pos_iff`,
`netFlux_neg_iff`, `dissipation_nonneg`, `dissipation_eq_zero_iff`,
`relativeNetFlux_eq`, and the linear-response derivative
`hasDerivAt_netFlux_at_eq`.

```lean
import Chemlib.Kinetics.ReversibleClass
open Chemlib.Kinetics ReversibleInterface

-- Detailed balance makes flux and affinity have a nonnegative product.
example {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)
    (hx : x ∈ domain m) : 0 ≤ netFlux m x * affinity m x :=
  dissipation_nonneg m x hx
```

### Architecture modules (`v0.23.0`)

The `v0.23.0` architecture completion adds 22 modules: four pure typeclass
interfaces, six split core modules (now `<Module>/Basic`), and twelve domain
dimensional modules (eight relocated to `<Domain>/Units` in `v0.33.0`). The pure interfaces are decoupled from concrete carriers and are adopted
across 65 modules with 140 generic theorems.

| Pure interface | Scope |
| --- | --- |
| `Chemlib.SurfaceAndCatalysis.IsothermInterface` | `AdsorptionIsotherm` class and generic coverage laws |
| `Chemlib.Kinetics.ActivatedRateInterface` | `ActivatedRateLaw` class and generic selectivity laws |
| `Chemlib.Thermodynamics.EquationOfStateInterface` | `EquationOfState` class and generic fluid laws |
| `Chemlib.StatisticalMechanics.CanonicalInterface` | `CanonicalEnsemble` class and generic fluctuation laws |

| Split core | Scope |
| --- | --- |
| `Chemlib.Structure.SachsTheorem.Basic` | Sachs coefficient theorem and matchings in molecular graphs |
| `Chemlib.MaterialsAndSolidState.SommerfeldGas.Basic` | three-dimensional Sommerfeld gas |
| `Chemlib.Composition.SignalFlowGraphs.Basic` | linear relations and realizations of signal flow graphs |
| `Chemlib.MaterialsAndSolidState.DulongPetit.Basic` | classical equipartition and the quantum harmonic mode |
| `Chemlib.Thermodynamics.ChemicalEquilibrium.Basic` | mass action and the van 't Hoff equation |
| `Chemlib.Composition.SymmetricMonoidalNetworks.Basic` | symmetric monoidal category of open reaction networks |

| Domain dimensional module | Scope |
| --- | --- |
| `Chemlib.Thermodynamics.Units` | ideal-gas pressure, isothermal work, Gibbs energy, Mayer relation, van 't Hoff ratio |
| `Chemlib.Kinetics.DimensionalKinetics` | first-order half-life, second-order rate, Eyring prefactor, thermal speed, Arrhenius ratio |
| `Chemlib.Electrochemistry.DimensionalElectrochemistry` | thermal voltage, Nernst slope, ohmic drop, electric power, double-layer charge |
| `Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy` | photon energy, spectral frequency, rotational energy, zero-point energy, thermal photon ratio |
| `Chemlib.ChemicalEngineering.DimensionalTransport` | Fick flux, Péclet number, Poiseuille scale, residence time, Sherwood number |
| `Chemlib.Biochemistry.Units` | proton-motive force, catalytic efficiency, osmotic pressure, folding energy, turnover time |
| `Chemlib.NuclearAndRadiochemistry.Units` | activity, mean lifetime, half-life, rest energy, optical depth |
| `Chemlib.PolymerAndSoftMatter.Units` | spring constant, osmotic pressure, capillary pressure, Rouse time, viscous stress |
| `Chemlib.SurfaceAndCatalysis.Units` | turnover frequency, Langmuir exposure, surface energy, BET capacity, impingement density |
| `Chemlib.MaterialsAndSolidState.Units` | Dulong–Petit, lattice energy, critical radius, Fermi energy, thermal wavelength |
| `Chemlib.EnvironmentalAndGeochemistry.Units` | Darcy flux, seepage velocity, retarded arrival time, optical depth, barometric scale height |
| `Chemlib.AnalyticalChemistry.Units` | molar absorbance, retention time, plate height, coulometric charge, indicator thermal voltage |

Each domain `Units` or dimensional module provides `_pos`, `_toUnits`, and `_si`
lemmas for its five `Quantity`-typed laws, alongside `UnitScale` conversions and
explicit positivity guards. `CORE-FOUND-02` (`Chemlib.Bridges.DimensionalLaws`) is
`verified_with_caveats` in `v0.33.0`.

### Mathematical foundation modules (`v0.27.0`)

Six modules provide higher-level mathematical foundations for the chemistry domains:

| Module | Scope |
| --- | --- |
| `Chemlib.QuantumChemistry.Operators.Unbounded` | `DenselyDefinedSymmetricOp` on a dense complex domain: real expectations and eigenvalues, orthogonal eigenvectors, a Rayleigh lower bound from a unit-sphere energy floor, graph norm, operator closedness, and the Hellmann–Feynman derivative for a fixed domain |
| `Chemlib.QuantumChemistry.Operators.SpectralBridge` | strongly continuous `OneParamUnitaryGroup` dynamics with an explicit invariant `GeneratorDomain`: norm and amplitude preservation, energy conservation, Ehrenfest's identity for bounded observables, eigenstate phases, and the oscillator evolution derivative |
| `Chemlib.Thermodynamics.ThermodynamicManifold` | smooth `Equilibrium` field on a manifold whose pulled-back contact form `dU - T dS + P dV` vanishes: `helmholtz_differential` with `dF = -S dT - P dV`, the ideal-gas law on `Plane`, and the Legendre diffeomorphism exchanging entropy and temperature on the positive charts |
| `Chemlib.Structure.ConfigurationManifold` | smooth potential energy surface `PES` on a configuration manifold: coordinate-independent `Critical` set under diffeomorphisms, torsion periodic on its dihedral covering coordinate, and a threefold critical-point witness |
| `Chemlib.StatisticalMechanics.ThermodynamicLimit` | subadditive `StableSequence` with a linear stability bound: density limit, comparison bounds, monotonicity and convexity, and a dimer lattice-gas example with pressure identities |
| `Chemlib.Kinetics.ReactionDiffusionMeasure` | measure-space reaction–diffusion `Flow` with a weak no-flux integration rule: mass and energy balances, `energy_antitone`, relative-entropy `entropy_antitone`, and relaxation witnesses |

### Core object and theoretical-chemistry modules (`v0.28.0`)

Four zero-cycle core object classes with their instance modules:

| Module | Scope |
| --- | --- |
| `Chemlib.Foundations.ChemicalSystemClass` | `ChemicalMixture` class: moles, chemical and standard potentials, positive activities, and a shared `ThermalState`; Gibbs–Duhem follows from an explicit differential identity |
| `Chemlib.Foundations.ChemicalSystemModels` | `ActivityMixtureState` and `IdealMixtureState` carriers with mixture and activity laws |
| `Chemlib.Thermodynamics.PhaseClass` | `ThermodynamicPhase` class extending `ChemicalMixture` with molar volume, energy, entropy, Helmholtz/enthalpy/Gibbs potentials, compressibility, and `Cp ≥ Cv` |
| `Chemlib.Thermodynamics.FluidPhases` | `StablePhase` carrier, latent heat, and coexistence laws |
| `Chemlib.Kinetics.ReactionNetworkClass` | `ReactionNetworkSystem` class: finite complex and reaction label types, a concrete `ReactionNetwork`, and positive rate constants |
| `Chemlib.Kinetics.Network` | `ratedSystem` and `exchangeSystem` carriers with deficiency-zero and balance laws |
| `Chemlib.QuantumChemistry.Operators.HamiltonianClass` | `QuantumHamiltonianSystem` class: a densely defined symmetric operator, `energyLowerBound`, and a quadratic-form lower bound |
| `Chemlib.QuantumChemistry.Operators.HamiltonianModels` | `SemiboundedObservable` and finite `MatrixSystem` carriers with variational and spectral laws |

Deep theoretical-chemistry modules (all `sorry`-free, zero custom axioms):

| Module | Scope |
| --- | --- |
| `Chemlib.QuantumChemistry.Operators.KatoRellich` | relative-bounded perturbation, closedness preservation, and Kato–Rellich shift surjectivity |
| `Chemlib.QuantumChemistry.LaguerrePoly` | associated Laguerre polynomials, three-term recurrence, Laguerre ODE, weighted `L²` orthogonality and norm |
| `Chemlib.QuantumChemistry.HydrogenSpectrum` | hydrogenic radial operator with exact nuclear charge `Z`, Bohr–Balmer spectrum, virial theorem, `n²` degeneracy, and `Quantity` Rydberg–Balmer transitions |
| `Chemlib.StatisticalMechanics.LatticeThermodynamicLimit` | one-dimensional finite-range lattice gas: Ruelle stability, Fekete limit, convex pressure, and concave grand potential |
| `Chemlib.StatisticalMechanics.IsingPhaseTransition` | one-dimensional analyticity, Curie–Weiss magnetization discontinuity, and finite-box Peierls contour and series bounds |
| `Chemlib.Kinetics.DeficiencyZeroTheorem` | deficiency-zero balance, strict Horn–Jackson convexity, complex-balance uniqueness, and Lyapunov dissipation |
| `Chemlib.Kinetics.ChemicalMasterEquation` | count-space chemical master equation generator, finite-box conservation, and the Anderson–Craciun–Kurtz product-Poisson stationary distribution |
| `Chemlib.Kinetics.ChemicalMasterLargeDeviations` | Stirling large-deviation rate equal to the Horn–Jackson Lyapunov function, with `Quantity Volume` scaling |
| `Chemlib.Dynamics.ReactionDiffusionPDE` | multi-species reaction–diffusion balance, free-energy dissipation, Poincaré decay, and global exponential convergence |
| `Chemlib.Dynamics.TuringInstability` | two-species Turing instability criterion, critical diffusion-ratio bound, and discrete Neumann eigenvalue hits |
| `Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection` | SALC projector idempotence and orthogonality, Hamiltonian block diagonalization, and Laporte parity selection |

Eleven cross-module synthesis modules compose these layers: `AnalyticalProcessSynthesis`,
`MetabolicThermodynamicsSynthesis`, `ComputationalStructureSynthesis`,
`ReactionDynamicsSynthesis`, `MaterialsGeoNuclearSynthesis`, `PhysicalOrganicSynthesis`,
`SoftMatterTransportSynthesis`, `QuantumSpectroscopySynthesis`,
`PhaseAndEnsembleSynthesis`, `CatalyticInterfaceSynthesis`, and
`ThermodynamicFoundationsSynthesis` (the former `ElectrochemicalSystemsSynthesis`
forwarding module was removed in `v0.32.0`). Six companion `Units.lean` satellites
(`ClebschGordan/Units`, `AdditionTheorem/Units`, `MeanFieldMagnetization/Units`,
`Autocatalysis/Units`, `ThermalDesorption/Units`, `MatchingPolynomial/Units`; formerly
`*Quantity.lean` satellites) keep the corresponding modules within the 800-line limit;
`Chemlib.MaterialsAndSolidState.SommerfeldGas.Units` adds dimensional laws for the
Sommerfeld gas.

### Core object instances and theoretical-chemistry modules (`v0.29.0`)

Concrete instances of the four zero-cycle classes live directly in the domain modules
(`FluidPhases`, `SolutionMixtures`, `ChemicalSystemModels`, `HamiltonianModels`,
`Network`, and the domain-specific carrier modules); the `v0.29.0` forwarding
`*Instances` compatibility modules were removed in `v0.32.0` without changing any
public FQN:

| Module | Scope |
| --- | --- |
| `Chemlib.Thermodynamics.FluidPhases` | Single-component `ChemicalMixture` / `ThermodynamicPhase` carriers for ideal gas, Noble–Abel, van der Waals, second virial, Redlich–Kwong, Berthelot and Clapeyron ideal vapor on stable EOS branches |
| `Chemlib.Thermodynamics.SolutionMixtures` | `ChemicalMixture` carriers for binary Margules solution, open reservoir mixture, fugacity–activity mixture and ideal gas mixture (Dalton additivity) |
| `Chemlib.Thermodynamics.ActivityCoefficients`, `Chemlib.Thermodynamics.NonidealOpenThermodynamics` | `ChemicalMixture` carriers for Nernst redox, molal Debye–Hückel electrolyte, Henry-law dilute solution, Raoult VLE, acid–base buffer, Flory–Huggins polymer lattice and dilute osmotic polymer |
| `Chemlib.StatisticalMechanics.IdealGasAndEnsembles`, `Chemlib.StatisticalMechanics.GrandCanonical` | `ChemicalMixture` / `ThermodynamicPhase` carriers for canonical and grand-canonical ideal gases, Flory–Huggins and osmotic-virial solution phases, and the Sommerfeld cold-curve Fermi phase |
| `Chemlib.Dynamics.Brusselator`, `Chemlib.Dynamics.LotkaVolterra`, `Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood`, `Chemlib.SurfaceAndCatalysis.EleyRideal`, `Chemlib.ChemicalEngineering.ConsecutiveReactions` | `ReactionNetworkSystem` carriers for consecutive series, Brusselator (feed/sink reservoirs), Lotka–Volterra, Langmuir–Hinshelwood and Eley–Rideal networks |
| `Chemlib.Kinetics.FirstOrderRateLaws`, `Chemlib.Kinetics.ParallelReactions`, `Chemlib.Kinetics.LindemannFalloff`, `Chemlib.Kinetics.DetailedBalance`, `Chemlib.Kinetics.Autocatalysis.Units` | `ReactionNetworkSystem` carriers for first-order decay, parallel branching, Lindemann falloff, closed autocatalytic and paired reversible networks |
| `Chemlib.QuantumChemistry.Operators.HamiltonianModels`, `Chemlib.QuantumChemistry.Operators.SelfAdjoint`, `Chemlib.QuantumChemistry.HydrogenSpectrum`, `Chemlib.QuantumChemistry.SpinHalf` | `QuantumHamiltonianSystem` carriers for hydrogen shells, harmonic oscillator, Pauli–Zeeman two-level spin, Fock operator, projected Ritz trial and degenerate perturbation systems |
| `Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi`, `Chemlib.StatisticalMechanics.RigidRotor`, `Chemlib.Bridges.HamiltonianSymmetryBridge` | `QuantumHamiltonianSystem` carriers for rigid rotor, rotating-frame two-level Rabi and finite symmetry-block Hamiltonians with spectral lines |

Deep theoretical-chemistry modules (all `sorry`-free, zero custom axioms):

| Module | Scope |
| --- | --- |
| `Chemlib.StatisticalMechanics.IsingPeierlsGrid` | filled-minus-cluster geometry on a finite square grid with `Option (Site L)` exterior vertices, mod-2 east-ray parity, minimal cut, Eulerian/dual-connectivity results and occupied-left corner balance |
| `Chemlib.StatisticalMechanics.IsingPeierlsContours` | rooted non-backtracking boundary walk, keep-`A`-on-left trail encoding into `Fin ℓ × (Fin ℓ → Fin 3)`, and `peierls_long_range_order` for every finite box `L` with zero `Ensemble` hypothesis |
| `Chemlib.Kinetics.DeficiencyZeroKernel` | directed spanning in-tree weights, label-preserving edge-swap bijection for the Laplacian kernel (self-loops and parallel labels), deficiency-zero logarithmic lift and complex-balanced state existence |
| `Chemlib.Kinetics.DeficiencyZeroExistence` | Birch compactness with logarithmic boundary barrier and stoichiometric orthogonality; unconditional `deficiency_zero_theorem` existence and uniqueness of a positive complex-balanced equilibrium in every positive compatibility class |
| `Chemlib.QuantumChemistry.Operators.SelfAdjoint` | `LinearPMap.adjoint`-backed `IsSelfAdjointOp`, von Neumann shift-surjectivity criterion, Kato–Rellich self-adjointness with exact adjoint-domain identification, `CFC.sqrt`/Reid form lower bound and the `PerturbedHamiltonian` instance |
| `Chemlib.Dynamics.NeumannPoincare` | sharp one-dimensional Neumann Wirtinger/Poincaré inequality for finite cosine expansions with equality criterion, orthogonality and first-mode identities |
| `Chemlib.Dynamics.NeumannPoincareRD` | forward-time `ForwardMultiFlow` on `t ≥ 0` and an explicit spatially heterogeneous (`ε ≠ 0`) two-species reversible `A ⇌ B` solution with Neumann Green rule, unconditional `ForwardSpatialGap ((π/L)^2)` and exponential convergence |

Regression suites: `ChemlibTest/ChemTactics.lean` (98 assertions covering the
`chemlib_units` goal guard and `chemlib_simp_all` scalar solving) and
`ChemlibTest/FoundationsBridgesAPIs.lean` (public API checks for the v0.29.0 additions).

### Core object instances and theoretical-chemistry modules (`v0.30.0`)

New proved modules (all `sorry`-free, zero custom axioms):

| Module | Scope |
| --- | --- |
| `Chemlib.ComputationalChemistry.CoupledClusterField` | nilpotent BCH similarity and cluster energies over a characteristic-zero field |
| `Chemlib.ComputationalChemistry.EquivarianceD` | forces, gradients, and coordinate-plane torques in arbitrary dimension, with `d = 3` wrappers |
| `Chemlib.Dynamics.BoxNeumannPoincare` | sharp Neumann gap on a rectangular box with finite cosine-product expansions |
| `Chemlib.Dynamics.CaratheodoryFlow` | Carathéodory integral trajectories of time-dependent reaction systems with stoichiometric conservation |
| `Chemlib.Dynamics.PositiveInvariance` | nonnegative and positive mass-action trajectories, inward/tangent conditions, and exponential lower bounds |
| `Chemlib.Electrochemistry.TafelIdentifiability.UnconstrainedObserver` | local kinetic responses with unrestricted transfer coefficients for EC, VH, and VT mechanisms, and the multivariable Tafel observer |
| `Chemlib.Foundations.DirectedMatrixTree` | directed Kirchhoff tree weights, the directed Laplacian kernel, and the unique irreducible stationary law |
| `Chemlib.Kinetics.DirectedKernelBridge` | Kirchhoff weights computed by linkage class |
| `Chemlib.Kinetics.MassActionJacobian` | Fréchet derivatives and elasticities of mass-action fields on the positive orthant |
| `Chemlib.Kinetics.PetriCRNComposition` | place/T invariants and steady flux under reaction-network composition |
| `Chemlib.Kinetics.RealReactionNetwork` | `ReactionNetworkR` with real and negative-exponent complexes and integer-network embedding |
| `Chemlib.Kinetics.SiphonClosure` | greatest siphons and concentration persistence on finite species sets |
| `Chemlib.Meta.CRNTactics` | `chemlib_crn` tactic and deficiency/rank certificates for finite reaction networks |
| `Chemlib.Meta.MaxwellTactics` | `chemlib_maxwell` tactic, `chemlib_maxwell_simp` attribute, and mixed-partial symmetry certificates |
| `Chemlib.Meta.UnitConvertTactics` | `chemlib_convert` and `chemlib_bound` tactics with coherent unit scales (eV, bar, atm, Å, kJ/mol, kcal/mol, Bohr, Hartree, wavenumber) |
| `Chemlib.QuantumChemistry.HartreeFockExistence` | finite-basis Hartree–Fock minimizer on the compact Stiefel manifold |
| `Chemlib.QuantumChemistry.MolecularSymmetryAction` | orthogonal symmetry actions on molecular wavefunctions and multiplet degeneracy |
| `Chemlib.QuantumChemistry.Operators.CoulombHardy` | radial Hardy inequality, Coulomb relative bounds, and self-adjoint lower bounds |
| `Chemlib.QuantumChemistry.Operators.HamiltonianClass` | `QuantumHamiltonianSystem` class for sector-indexed families, `MatrixSystem`, and ionization-gap bounds (absorbed `HamiltonianFamily` in `v0.32.0`) |
| `Chemlib.StatisticalMechanics.IsingCenteredBox` | centered square Ising volumes and finite-box DLR states |
| `Chemlib.StatisticalMechanics.IsingGibbsCoexistence` | two DLR states on the square lattice and field splitting |
| `Chemlib.StatisticalMechanics.MultiDimLatticeLimit` | cubical-tiling thermodynamic limit, pressure convexity, and grand-density bounds |
| `Chemlib.SurfaceAndCatalysis.UnicyclicCatalyticCycle` | Christiansen turnover for the m-step unicyclic catalytic cycle, Campbell sum, and BEP rate |
| `Chemlib.Thermodynamics.ExcessGibbsPhaseEq` | NRTL/Wilson/Margules excess Gibbs models, tangent-plane distance, and envelope phase bounds |

Regression suites: `ChemlibTest/PolymerBioMaterialsAPIs.lean` (public API checks for the
v0.30.0 additions) and `ChemlibTest/TacticsCore.lean` (checks for `chemlib_convert`,
`chemlib_bound`, `chemlib_maxwell`, and `chemlib_crn`).

### Continuous analysis and structural modules (`v0.31.0`)

New proved modules (all `sorry`-free, zero custom axioms):

| Module | Scope |
| --- | --- |
| `Chemlib.Dynamics.FlowClass` | `DynamicalFlow` plain structure for forward semiflows with a nonincreasing energy, invariant-set and sublevel bounds (demoted from a core class in `v0.32.0`) |
| `Chemlib.Dynamics.PicardPositiveFlow` | local and global positive-invariant Picard–Lindelöf mass-action flows and forward-semiflow LaSalle invariance |
| `Chemlib.Dynamics.SobolevWeakPDE` | weighted real `H¹(ℝ^d)` Lax–Milgram weak reaction–diffusion estimates and implicit Euler dissipation |
| `Chemlib.QuantumChemistry.MolecularPointGroupL2` | 3D molecular point-group and fermionic `L²(ℝ^{3N})` symmetry invariance |
| `Chemlib.QuantumChemistry.Operators.CoulombSelfAdjointL2` | Kato's (1951) unconditional self-adjointness of `−Δ − Z/|x|` on `H²(ℝ³)` |
| `Chemlib.QuantumChemistry.Operators.FreeLaplacianL2` | self-adjointness of the free Laplacian on `H²(ℝ^d)` |
| `Chemlib.QuantumChemistry.Operators.Symmetric` | symmetric observable core (real expectations, eigenvector orthogonality, `@[chemlib_simp]` lemmas); absorbed `SymmetricCore` in `v0.32.0` |
| `Chemlib.Structure.StructureClass` | `MolecularStructure` plain structure for finite molecular sites with model-dependent symmetry actions (demoted from a core class in `v0.32.0`) |
| `Chemlib.Thermodynamics.GibbsConvexHull` | Carathéodory `≤ n` phase Gibbs lower convex hulls and reduced-space Hahn–Banach common-tangent hyperplanes |

Relocated and extended modules:

| Module | Scope |
| --- | --- |
| `Chemlib.Meta.CRNTactics` | `chemlib_crn` `elab`/`TacticM`/`MetaM` decision procedure for reaction-network kernel, rank, siphon, and balance certificates |
| `Chemlib.Meta.MaxwellTactics` | `chemlib_maxwell` `elab`/`MetaM` decision procedure for mixed-partial, Legendre, slope, cyclic, and Jacobian identities |
| `Chemlib.Meta.UnitConvertTactics` | `chemlib_convert` and `chemlib_interval` `elab`/`TacticM` decision procedures for coherent unit readings and rational interval bounds |
| `Chemlib.QuantumChemistry.Operators.HamiltonianModels` | concrete `QuantumHamiltonianSystem` carriers `SemiboundedObservable`, `MatrixSystem`, and diagonal oscillator models |
| `Chemlib.Thermodynamics.FluidPhases` | single-component `ChemicalMixture` / `ThermodynamicPhase` carriers on stable EOS branches |
| `Chemlib.Thermodynamics.SolutionMixtures` | `ChemicalMixture` carriers for binary Margules solutions, reservoirs, fugacity–activity, and ideal-gas mixtures |

Regression suites: `ChemlibTest/TacticsCRN.lean`, `ChemlibTest/TacticsMaxwell.lean`, and
`ChemlibTest/TacticsUnits.lean` (positive and negative-guard checks for `chemlib_crn`,
`chemlib_maxwell`, `chemlib_convert`, and `chemlib_interval`).

### Abstraction and automation modules (`v0.37.0`)

Nine low-layer `Chemlib.Foundations` abstraction modules:

| Module | Scope |
| --- | --- |
| `Chemlib.Foundations.LegendreDuality` | dual-pairing Fenchel conjugate, `fenchel_young`, `fenchel_biconjugate`, conjugate attainment and subgradient results, and inverse-derivative characterizations |
| `Chemlib.Foundations.ConjugatePotential` | conjugate variables from potential gradients, `maxwell_hessian_symm`, and scalar positive-semidefinite response |
| `Chemlib.Foundations.ExtensiveHomogeneity` | open-cone homogeneity, Euler's homogeneous theorem, finite-coordinate summations, and the Gibbs–Duhem residual |
| `Chemlib.Foundations.OnsagerResponse` | time-reversal parity matrices, response operators with Onsager–Casimir fields, dissipation symmetry, and conductance witnesses |
| `Chemlib.Foundations.ReversibleGenerator` | detailed-balance generators with positive invariant weights, weighted self-adjointness, spectral gap, trajectory relaxation, and shifted Perron root |
| `Chemlib.Foundations.RitzVariational` | Rayleigh quotient, minimum-eigenvalue bounds, trial-subspace monotonicity, stationary-point characterizations, and a two-state matrix witness |
| `Chemlib.Foundations.EntropyVariational` | finite relative entropy, the Gibbs identity, free-energy variational bounds, and the Bogoliubov upper bound |
| `Chemlib.Foundations.DissipativeChannel` | monotone scalar channels and De Donder channels with dissipation and entropy-production nonnegativity |
| `Chemlib.Foundations.FluxContinuity` | control-volume balances, steady flux continuity, and stoichiometric left-nullspace moieties |

Six substantive `Chemlib.Bridges` instantiations:

| Module | Scope |
| --- | --- |
| `Chemlib.Bridges.LegendreMaxwellBridge` | Legendre stability transform and Maxwell relations on domain potentials, with a conditional van der Waals response bound |
| `Chemlib.Bridges.EulerGibbsDuhemBridge` | Euler identities on Gibbs–Duhem potentials, ideal solutions, and catalytic rate profiles |
| `Chemlib.Bridges.ResponseSpectrumBridge` | response and reversible-spectrum instantiations on linear transport, Fick diffusion, entropy production, De Donder affinity, and detailed balance |
| `Chemlib.Bridges.VariationalBridge` | Rayleigh–Ritz and entropy variational instantiations on trial frames, projected Hamiltonians, Boltzmann distributions, and perturbation APIs |
| `Chemlib.Bridges.DissipativeChannelBridge` | Butler–Volmer, linear-transport, Fick slab, and De Donder bridges to monotone dissipative channels |
| `Chemlib.Bridges.FluxContinuityBridge` | stoichiometric, CSTR, and steady Fick slab bridges to flux-continuity theorems |

Opt-in `Chemlib.Meta` automation modules:

| Module | Scope |
| --- | --- |
| `Chemlib.Meta.PositivityPremises` | 15 low-layer `@[positivity]` extensions (ten premise projections, `Quantity.value`/`exp`/`abs`/`qpow`/`rpow`), imported by `Chemlib.Meta.Basic` and reaching 431 modules transitively |
| `Chemlib.Meta.PositivityClasses` | 10 certified class-projection `@[positivity]` extensions |
| `Chemlib.Meta.GcongrClasses` | 20 `@[gcongr]` monotonicity rules |
| `Chemlib.Meta.FunPropClasses` | 11 `@[fun_prop]` continuity and differentiability rules |
| `Chemlib.Meta.PotentialSimpSets` | `chemlib_legendre_simp` and `chemlib_euler_simp` attributes |
| `Chemlib.Meta.BalanceSimpSets` | `chemlib_balance_simp` attribute |
| `Chemlib.Meta.VariationalSimpSets` | `chemlib_variational_simp` attribute |
| `Chemlib.Meta.PotentialTactics` | `chemlib_legendre` and `chemlib_euler` tactics |
| `Chemlib.Meta.ResponseTactics` | `chemlib_dissip` tactic |
| `Chemlib.Meta.BalanceTactics` | `chemlib_balance` tactic |
| `Chemlib.Meta.AbstractionSimpSets` | `chemlib_abstraction_simp` tactic and variational registrations |

Regression suites: `ChemlibTest/AbstractionsPotential.lean`,
`ChemlibTest/AbstractionsResponse.lean`, `ChemlibTest/AbstractionsVariational.lean`,
`ChemlibTest/AbstractionsBalance.lean`, and `ChemlibTest/AutomationDensity.lean`.

### Continuum quantum chemistry and dynamics modules (`v0.39.0`)

Seventeen pure-Mathlib `v4.37.1` `Chemlib.QuantumChemistry.Continuum` modules:

| Module | Scope |
| --- | --- |
| `Chemlib.QuantumChemistry.Continuum.ClosedSemiboundedForm` | closed semibounded Hermitian forms, the Friedrichs associated self-adjoint operator, domain characterization, shift independence, and variational minimizers |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyConfig` | measure-preserving particle splitting of the many-body configuration space and coordinate marginalization |
| `Chemlib.QuantumChemistry.Continuum.ManyBodySobolevH1` | weak coordinate partial derivatives against smooth compactly supported test functions, uniqueness, and the closed-graph first-order Sobolev space with smooth density |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric` | norm-one sign-weighted permutation averages, density of the antisymmetric Sobolev subspace in the antisymmetric L² subspace, and one-body marginal density identities |
| `Chemlib.QuantumChemistry.Continuum.ManyBodySobolevL6` | coordinate-wise L⁶ embedding for the one-body marginal amplitude, L³ bounds for its square, and potential-form estimates |
| `Chemlib.QuantumChemistry.Continuum.CoulombHardy3D` | three-dimensional Coulomb Hardy inequalities with the sharp constant four for one-particle and two-particle terms |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticForm` | one-body, pair, kinetic, repulsion, and total many-body forms, Hermitian symmetry, relative bounds, and the sharp quarter-bound Coulomb potential |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian` | self-adjoint, closed, densely defined, semibounded many-body Coulomb Hamiltonian from the closed-semibounded-form interface |
| `Chemlib.QuantumChemistry.Continuum.EssentialSpectrumWeyl` | operator spectrum by resolvent equations, essential spectrum by singular Weyl sequences, weak-compact perturbation invariance, and a diagonal ℓ²(ℕ) witness |
| `Chemlib.QuantumChemistry.Continuum.InfiniteMinMax` | form Rayleigh quotient, ground energy, and Courant–Fischer trial-space min-max levels with the level-zero identity |
| `Chemlib.QuantumChemistry.Continuum.OperatorSpectralBridge` | form-to-operator spectral bridges for the Friedrichs operator and the many-body Coulomb Hamiltonian |
| `Chemlib.QuantumChemistry.Continuum.AbstractTwoStateHK` | abstract two-state potential seminorm, parallelogram and Cauchy–Schwarz laws, and quantitative stability estimates |
| `Chemlib.QuantumChemistry.Continuum.HohenbergKohnContinuum` | continuum two-state Hohenberg–Kohn stability on the full one-body potential space, quotient descent, and UCP-conditional definiteness |
| `Chemlib.QuantumChemistry.Continuum.DualPairingFenchel` | dual-pairing Fenchel conjugation, biconjugation, Fenchel–Young, lower semicontinuity, and a scalar Legendre witness |
| `Chemlib.QuantumChemistry.Continuum.LevyLiebFunctional` | constrained-search Levy–Lieb functional, ground-energy infimum identity, effective-domain Lieb convexity and weak lower semicontinuity, and Lieb-functional domination and conjugate characterizations |
| `Chemlib.QuantumChemistry.Continuum.FermionicRepresentability` | Coleman ensemble representability on finite orbital pools and explicit Harriman orbital families on an interval |
| `Chemlib.QuantumChemistry.Continuum.HellmannFeynmanVirial` | Hellmann–Feynman identities on affine Hermitian families, dilation scaling laws, virial relations, and two-state and hydrogenic witnesses |

Four pure-Mathlib `v4.37.1` `Chemlib.Dynamics.Continuum` modules:

| Module | Scope |
| --- | --- |
| `Chemlib.Dynamics.Continuum.C0Semigroup` | strongly continuous contraction semigroups, unique generator values, dissipativity, the Lumer–Phillips resolvent bound, the resolvent identity, and a Trotter power error estimate |
| `Chemlib.Dynamics.Continuum.HeatKernelSemigroup` | normalized one-dimensional Gaussian heat kernel, positivity, symmetry, unit mass, convolution composition, and L² contraction |
| `Chemlib.Dynamics.Continuum.SpectralGapConvergence` | exponential norm and squared-norm decay from dissipation inequalities, with semigroup, reversible-generator, and two-state specializations |
| `Chemlib.Dynamics.Continuum.SmoluchowskiEntropy` | interval relative entropy and Fisher information, the pointwise Gibbs bound, integration-by-parts dissipation, and conditional logarithmic Sobolev decay |

The 21 continuum catalog entries span **24** `.lean` files: **20** under
`Chemlib/QuantumChemistry/Continuum` (the 17 modules above plus the helper splits
`ManyBodyQuadraticFormCore`, `HohenbergKohnContinuumHelpers`, and `HohenbergKohnPairing`)
and **4** under `Chemlib/Dynamics/Continuum`.

Regression suites: `ChemlibTest/ContinuumManyBody.lean`, `ChemlibTest/ContinuumSpectrum.lean`, `ChemlibTest/ContinuumDFT.lean`, and `ChemlibTest/ContinuumSemigroups.lean`.

## 3. SI units and dimensional laws

### `Chemlib.Foundations.Units`

`Quantity d` pairs a real magnitude with a dimension `d : Dimension`, where
`Dimension := BaseDimension → ℚ` assigns a rational exponent to each of the seven
SI base dimensions (`length`, `mass`, `time`, `current`, `temperature`, `amount`,
`luminousIntensity`). `BaseDimension` carries `DecidableEq` and `Fintype` instances with
`card_baseDimension : Fintype.card BaseDimension = 7`. Products add exponents (`HMul` into
`Quantity (d + e)`), quotients subtract them (`HDiv` into `Quantity (d - e)`), and addition
requires matching dimensions. `Quantity d` carries `AddCommGroup`, `Module ℝ`,
`LinearOrder`, `NormedAddCommGroup`, and `NormedSpace ℝ` instances at each fixed dimension
(the normed instances are induced through `valueLinearEquiv`).

`Quantity.qpow (x : Quantity d) (q : ℚ) : Quantity (q • d)` raises a dimensioned quantity
to a rational power and scales its dimension by `q`, whereas
`Quantity.rpow (x : Quantity Dimensionless) (r : ℝ) : Quantity Dimensionless` restricts real
powers to dimensionless quantities. Both families carry value lemmas (`qpow_value`,
`rpow_value`), unit laws (`qpow_zero`, `qpow_one`, `rpow_zero`, `rpow_one`), guarded
algebraic laws (`qpow_add`, `rpow_add`, `qpow_pos`, `rpow_pos` require `0 < x.value`;
`qpow_mul`, `qpow_neg`, `rpow_mul` require `0 ≤ x.value`), and
`qpow_dimensionless_cast : q • Dimensionless = Dimensionless`. `Quantity.exp` and
`Quantity.log` act on `Quantity Dimensionless` with `exp_*` and `log_*` laws
(`exp_value`, `log_value`, `exp_pos`, `exp_add`, `log_mul`, `log_div`, `log_qpow`,
`log_rpow`, `exp_log`, `log_exp`).

Named dimension abbreviations (each tagged `@[chemlib_dim]`) include `Volume`,
`Dimensionless`, `Pressure`, `Frequency`, `InversePressure`, `AdsorptionRateConst`,
`MolarVolume`, `Concentration`, `ReactionRate`, `ElectricPotential`, `MolarEnergy`,
`Charge`, `Energy`, `Entropy`, `MolarEntropy`, `Action`, `MolarCharge`,
`ReciprocalAmount`, `Force`, `Area`, `Velocity`, `Power`, `MolarMass`, and `Density`.

Exact 2019 SI constants are provided as quantities: `avogadroConstant`,
`boltzmannConstant`, `elementaryCharge`, `planckConstant`, `gasConstant` (built from
the Avogadro and Boltzmann constants), and `faradayConstant` (built from the
Avogadro constant and the elementary charge), each with a positivity theorem.
Exponent identities such as `pressure_add_volume : Pressure + Volume = Energy` and
`molarEntropy_add_temperature : MolarEntropy + base .temperature = MolarEnergy` are
discharged by the `dim_eq` tactic. The module also supplies the SI-to-premise bridge:
`gasConstantOfUnits_R`, `boltzmannConstantOfUnits_kB`, `faradayConstantOfUnits_F`,
`planckConstantOfUnits_h`, `thermalStateOf`, `thermalStateOfQuantity_value`,
`gasConstantOfUnits_eq_avogadro_mul_boltzmann`,
`faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge`,
`molarEnergy_eq_avogadro_mul_molecularEnergy`, and `gasConstant_dimension_sub_boltzmann`.

### `Chemlib.Foundations.UnitSystems`

`UnitScale` records the positive SI magnitude of each base unit; `siScale` is the
coherent SI system. `dimScale u d` is the SI magnitude of one coherent unit of
dimension `d`, and `toUnits`/`ofUnits` convert a `Quantity` to and from a numeric
reading in a chosen system. Conversion is order-preserving (`toUnits_strictMono`,
`@[gcongr] toUnits_le_toUnits`) and distributes over products, quotients, sums, and
scalar multiples. Concrete units include `electronVolt`, `kilojoulePerMole`,
`thermochemicalCalorie`, `kilocaloriePerMole`, `barPressure`, `standardAtmosphere`,
and the parameterized `atomicUnitScale`. The module also provides bidirectional
`Premises`–`Quantity` adapters (`temperatureQuantity`, `gasConstantQuantity`,
`boltzmannQuantity`, `faradayQuantity`, `planckQuantity`,
`molarThermalEnergyQuantity`, `molecularThermalEnergyQuantity`, `toUnits_pos`,
`ofUnits_pos`), unit-scale invariance of dimensionless ratios, and the
`thermochemScale_kilocaloriePerMole` and `thermal_ratio_298_15` conversions.

`HasQuantityDerivAt {dx df : Dimension} (f : Quantity dx → Quantity df)
(f' : Quantity (df - dx)) (x : Quantity dx)` is defined as
`HasDerivAt (fun t : ℝ => (f ⟨t⟩).value) f'.value x.value`. The module proves the calculus
rules `hasQuantityDerivAt_const`, `hasQuantityDerivAt_add`, `hasQuantityDerivAt_smul`,
`hasQuantityDerivAt_mul`, `hasQuantityDerivAt_exp`, `hasQuantityDerivAt_log`,
`hasQuantityDerivAt_comp`, and the unit-scale covariance theorem
`hasQuantityDerivAt_scale_covariant`. It also defines `reactionQuotient` with
`reactionQuotient_value`, `reactionQuotient_pos` (requiring positive activities), and
`reactionQuotient_unit_invariant`.

### `Chemlib.Foundations.QuantityBridge`

`Reading u d` pairs a raw numeric value in a unit system `u` with its dimension `d`, with
`Reading.si`, `Reading.toUnits_si`, `Reading.si_value`, and `Reading.si_pos_iff`.
`sameDimRatio`, `sameDimRatio_ne_zero`, `posRatio`, `posRatio_value`, and `posRatio_pos`
provide dimensionless ratios, and `dimScale_exp`, `dimScale_log`, `dimScale_rpow`,
`dimScale_sameDimRatio`, and `dimScale_reactionQuotient` record dimensionless-reading
invariance under unit scales.

The module defines the ten base premise-to-quantity projections under the
`Chemlib.Foundations.Premises.*` namespace, each with a positivity theorem:

| Projection | Type |
| --- | --- |
| `PositiveTemperature.toQuantity` | `Quantity (base .temperature)` |
| `GasConstant.toQuantity` | `Quantity MolarEntropy` |
| `BoltzmannConstant.toQuantity` | `Quantity Entropy` |
| `FaradayConstant.toQuantity` | `Quantity MolarCharge` |
| `PlanckConstant.toQuantity` | `Quantity Action` |
| `PositiveVolume.toQuantity` | `Quantity Volume` |
| `PositivePressure.toQuantity` | `Quantity Pressure` |
| `PositiveAmount.toQuantity` | `Quantity (base .amount)` |
| `PositiveConcentration.toQuantity` | `Quantity Concentration` |
| `PositiveActivity.toQuantity` | `Quantity Dimensionless` |

Each premise also has a matching `toQuantity_pos` theorem. `pressure_add_molarVolume`,
`molarEnergy_sub_molarVolume`, and `pressure_mul_molarVolume_eq_molarEnergy` record the
pressure–molar-volume–molar-energy dimension identities.

### `Chemlib.Bridges.DimensionalLaws`

Dimensional forms of the core scalar laws, each with a `..._value` lemma relating
its magnitude to the underlying scalar law: `IdealGas` and `idealGas_iff_molar`,
`henryPressure`, `halfLife`, `molarThermalEnergy`, `thermalEnergy`,
`molarActivationRatio`, `particleActivationRatio`, `langmuirCoverage`,
`langmuirAdsorbed`, `henryConstantQ`, `arrheniusRate`, `thermalPotential`, and
`nernstPotential`.

The same module also provides dimensional forms of fluid, electrode, transport, and
equilibrium laws: the van der Waals pressure `vdwPressureQ` with its critical scales
(`vdwCriticalTempQ`, `vdwCriticalVolumeQ`, `vdwCriticalPressureQ`, and the
compressibility identity `vdwCriticalCompressibility_eq_three_eighths`); the
Butler–Volmer densities `bvForwardQ`, `bvReverseQ`, `bvCurrentQ`; the Fick slab flux
`slabFluxQ`; the diffusion-limited `limitingCurrentQ`; the Eyring frequency
`eyringGibbsRateQ`; and the van 't Hoff slope `vantHoffSlopeQ`.

`Chemlib.Bridges.DimensionalLaws` lives in `Bridges` (moved out of `Foundations` in
`v0.32.0`); import it directly or through the root `Chemlib`. The
`Chemlib.Bridges.DimensionalLawsV36` namespace adds typed `Quantity` statements and real
derivative theorems, including `chemicalPotentialQ`, `equilibriumFreeEnergyQ`,
`vantHoffSlopeQuantity`, `gibbsHelmholtz_quantity_derivative`,
`meanField_quantity_closure`, and `sommerfeldGas_quantity_closure`; see
[`DIMENSIONAL_COVERAGE.md`](DIMENSIONAL_COVERAGE.md) for the coverage ledger and exact Lean
FQNs.

### `Chemlib.Foundations.DimensionalChemistry`

Dimensionally typed formulations of seven chemistry laws with coherent-unit scaling
and explicit positivity guards: photon energy `photonEnergy`, de Broglie wavelength
`deBroglieWavelength`, decadic absorbance `beerLambert`, initial Michaelis–Menten
velocity `michaelisMenten`, electrolysis charge `faradayCharge` and amount
`faradayAmount`, Nernst–Einstein diffusivity `nernstEinstein`, and Stokes–Einstein
diffusivity `stokesEinstein`. Each law carries `_pos`, `_toUnits`, and `_si` lemmas,
together with `michaelisMenten_lt_max`, `michaelisMenten_strictMono`,
`michaelisMenten_half_max`, `faradayAmount_charge`, and the viscosity and radius
monotonicity theorems `stokesEinstein_strictAnti_viscosity` and
`stokesEinstein_strictAnti_radius`. The typed companion theorems `michaelisMentenQuantity`,
`michaelisMenten_hasQuantityDerivAt`, and `michaelisMenten_initialRate_slope` state the
Michaelis–Menten law on `Quantity` values.

See [`DIMENSIONAL_COVERAGE.md`](DIMENSIONAL_COVERAGE.md) for the complete seven-dimensional
algebra, semantic coverage ledger, and `chemlib-physlib-bridge` interop architecture.

```lean
import Chemlib.Foundations.Units
open Chemlib.Foundations.Units

-- A pressure times a volume carries the dimension of energy.
example : Pressure + Volume = Energy := by dim_eq
```

## 4. Proof automation and tactic attributes

The `Chemlib.Meta` directory supplies the simplification sets, tactics, and
discharger extensions used throughout the library.

### Simp attributes

`Chemlib.Meta.SimpSets` registers two attributes:

- `@[chemlib_dim]` — unfolds SI dimension abbreviations to their exponent maps.
- `@[chemlib_simp]` — canonical chemistry-domain normalization lemmas, including the
  `Quantity` value projections and the `..._value` bridge lemmas.
- `@[chemlib_stoich_simp]` and `@[chemlib_thermo_simp]` — stoichiometric and
  thermodynamic algebra lemmas used by `chemlib_stoich` and `chemlib_thermo`.
- `@[chemlib_maxwell_simp]` (`Chemlib.Meta.MaxwellTactics`) — simplifications for
  Jacobians, Legendre transforms, and signed partial derivatives used by `chemlib_maxwell`.
- `@[chemlib_legendre_simp]` and `@[chemlib_euler_simp]` (`Chemlib.Meta.PotentialSimpSets`)
  — opt-in simplification rules for Fenchel/Legendre duality and Euler/Gibbs–Duhem
  identities, used by `chemlib_legendre` and `chemlib_euler`.
- `@[chemlib_balance_simp]` (`Chemlib.Meta.BalanceSimpSets`) — opt-in balance and
  dissipation simplification rules used by `chemlib_balance`.
- `@[chemlib_variational_simp]` (`Chemlib.Meta.VariationalSimpSets`, populated in
  `Chemlib.Meta.AbstractionSimpSets`) — opt-in variational simplification rules used by
  `chemlib_abstraction_simp`.

### Tactics

- `dim_eq` (`Chemlib.Meta.DimEq`) proves equalities between rational dimension
  exponent maps by unfolding `@[chemlib_dim]`, reducing pointwise operations, and
  closing with `ring`.
- `chemlib_dim` (`Chemlib.Meta.Tactics`) normalizes dimension exponents or simplifies
  a quantity expression (`first | dim_eq | simp only [chemlib_simp]`).
- `chemlib_auto` (`Chemlib.Meta.Automation`) tries, in order,
  `dim_eq`, `positivity`, `fun_prop`, and `simp only [chemlib_simp]`.
- `chemlib_pos` (`Chemlib.Meta.Basic`) proves strict positivity, nonnegativity,
  or nonzeroness by exposing the positivity fields inherited from `Premises`
  structures to `positivity`, retaining positivity through `UnitScale.scale`
  conversions and retrying on the real coordinates of quantities.
- `chemlib_units` (`Chemlib.Meta.Basic`) first checks the goal with
  `isUnitEquality` / `containsReading`, rejecting non-equalities (including `≠`) and
  pure scalar equalities without a quantity, reading, or scale factor; it then proves
  a dimension identity or reduces an equality of quantities or readings to scalar
  arithmetic, clearing provably nonzero factors with `chemlib_pos`.
- `chemlib_simp_all` (`Chemlib.Meta.Basic`) simplifies with the chemistry simp
  set while discharging side conditions through `chemlib_pos`, then closes the
  remaining goal with `chemlib_pos` or the shared unit solver, retaining scalar solving
  after simplification erases the unit information.
- `chemlib_stoich` (`Chemlib.Meta.StoichTactics`) closes stoichiometric conservation,
  orthogonality, and reaction-extent goals with the `@[chemlib_stoich_simp]` rules.
- `chemlib_thermo` (`Chemlib.Meta.ThermoTactics`) simplifies Legendre-transform,
  Gibbs–Helmholtz, and Maxwell-algebra goals with the `@[chemlib_thermo_simp]` rules.
  The zero-cycle four-layer stack is `DomainSimpSets` (L0), `Basic` (L1),
  `StoichTactics` and `ThermoTactics` (L1), and the `ChemTactics` facade; the
  attribute heads `chemlib_stoich_simp` and `chemlib_thermo_simp` are registered in
  `Chemlib.Meta.DomainSimpSets`.
- `chemlib_convert` (`Chemlib.Meta.UnitConvertTactics`) expands the coherent factors of
  chemical readings in the calibrated unit scales (eV, bar, atm, Å, kJ/mol, kcal/mol,
  Bohr, Hartree, wavenumber) without expanding real powers, then closes with
  `norm_num`, `chemlib_pos`, `ring1`, or `chemlib_units`.
- `chemlib_interval` (`Chemlib.Meta.UnitConvertTactics`) proves strict or weak bounds,
  conjunctions, and open or closed chemistry intervals by solving the calibrated
  reading inequalities with `norm_num`, `chemlib_pos`, `linarith`, or `nlinarith`.
  `chemlib_crn`, `chemlib_maxwell`, `chemlib_convert`, and `chemlib_interval` are
  `elab`/`TacticM`/`MetaM` decision procedures; `chemlib_bound`, `dim_check`, and
  `unit_convert` remain `macro_rules` wrappers.
- `chemlib_bound` (`Chemlib.Meta.UnitConvertTactics`) closes numerical bounds,
  including pairs of interval endpoints and symbolic sign goals, with `norm_num`,
  `chemlib_pos`, and `nlinarith`.
- `dim_check` (`Chemlib.Meta.UnitConvertTactics`) is a `macro_rules` wrapper closing
  dimension equalities and homogeneous quantity type constraints with
  `solve | dim_eq | chemlib_units`.
- `unit_convert` (`Chemlib.Meta.UnitConvertTactics`) is a `macro_rules` wrapper normalizing
  coherent-unit conversions, including named chemistry scales, with
  `solve | chemlib_convert | chemlib_units`; its outer `chemlib_units` fallback is redundant
  with `chemlib_convert`'s internal fallback.
- `chemlib_maxwell` (`Chemlib.Meta.MaxwellTactics`) normalizes conjugate signs in
  `G(T,p,n)`, `F(T,V,n)`, `H(S,p,n)`, and `U(S,V,n)` using `@[chemlib_maxwell_simp]`,
  mixed-partial symmetry witnesses, and Jacobian identities.
- `chemlib_crn` (`Chemlib.Meta.CRNTactics`) discharges finite reaction-network
  certificates: deficiency by rank or injectivity, opposite channels, loops,
  balance, siphon, and steady-state-flux predicates.
- `chemlib_legendre` (`Chemlib.Meta.PotentialTactics`) is a `macro_rules` wrapper closing
  Fenchel/Legendre identities with `@[chemlib_legendre_simp]`, `chemlib_simp`, `ring1`,
  `linarith`, or `field_simp` plus `ring1`.
- `chemlib_euler` (`Chemlib.Meta.PotentialTactics`) is a `macro_rules` wrapper closing
  homogeneous Euler and Gibbs–Duhem residuals with `@[chemlib_euler_simp]`, `chemlib_simp`,
  `ring1`, `linarith`, or `linear_combination`.
- `chemlib_dissip` (`Chemlib.Meta.ResponseTactics`) closes scalar flux–force and quadratic
  response inequalities with `linear_transport_dissip`, `response_dissip`,
  `flux_force_nonneg`, or a `positivity` fallback.
- `chemlib_balance` (`Chemlib.Meta.BalanceTactics`) is a `macro_rules` wrapper closing
  balance and dissipation goals with `chemlib_balance_simp`, `chemlib_simp`, `ring1`,
  `linarith`, `field_simp`, or `linear_combination`.
- `chemlib_abstraction_simp` (`Chemlib.Meta.AbstractionSimpSets`) is an opt-in simplifier
  combining the legendre, euler, balance, variational, Maxwell, and chemistry simp sets.

### `positivity` extensions

Sign inference for chemistry functions is registered as `@[positivity ...]`
extensions: 35 rules in `Chemlib.Meta.Positivity`, covering among others
`Quantity.value`, `Quantity.exp`, `arrhenius`, `LangmuirIsotherm.coverage`,
`HenryLaw.henryConstant`, `bvForward`, `bvReverse`, `BoltzmannGibbs.Z`,
`dimScale`, the dimensional-law quantities `molarThermalEnergy`, `arrheniusRate`,
`henryConstantQ`, `bvForwardQ`, `limitingCurrentQ`, `eyringGibbsRateQ`, the typeclass
projections `ActivatedRateLaw.rate` and `CanonicalEnsemble.partitionZ`, and the
finite-ensemble `partition` and `weight`. `Chemlib.Meta.PositivityPremises` registers 15
low-layer extensions for the ten base `Premises` projections (`T`, `R`, `kB`, `F`, `h`,
`V`, `P`, `n`, `c`, `a`), `Quantity.value`, `Quantity.exp`, `Quantity.abs`,
`Quantity.qpow`, and `Quantity.rpow`; it is imported by `Chemlib.Meta.Basic`, so the
low-layer rules apply in every downstream module (431 transitive importers).
`Chemlib.Meta.PositivityClasses` adds 10 certified class-projection extensions for
`CanonicalEnsemble.partitionZ`, `CanonicalEnsemble.energyVariance`,
`CanonicalEnsemble.heatCapacity`, `ThermodynamicPhase.molarVolume`,
`ActivatedRateLaw.rate`, `AdsorptionIsotherm.coverage`, `EquationOfState.minVolume`,
`EquationOfState.gasConstant`, `ChemicalMixture.activity`, and `ChemicalMixture.moles`.
`Chemlib.Meta.ChemTactics` adds the
`UnitScale.scale` positivity-retention extension used by `chemlib_pos`.

### `fun_prop` rules

`Chemlib.Meta.FunPropContinuity` registers 78 continuity `@[fun_prop]` rules and
`Chemlib.Meta.FunPropDifferentiability` registers 52 differentiability `@[fun_prop]`
rules, for 130 rules in total across thirteen core chemistry functions: `arrhenius`,
`henryConstant`, `chemicalPotential`, `partitionConstant`, `coverage`,
`activatedRate`, `bvForward`, `bvReverse`, `bvCurrent`, `limitingCurrent`,
`boltzmannWeight`, `boltz`, and the van der Waals `pressure`. The
`Chemlib.Meta.FunProp` facade re-exports both rule sets and adds three combined
example theorems. `Chemlib.Meta.FunPropClasses` adds 11 `@[fun_prop]` rules for `Quantity`
constructors, values, unit conversions, `exp`, scalar multiplication and addition,
`partitionFn`, `boltzmannDist`, and linear-channel fluxes.

### `gcongr`

Monotonicity lemmas throughout the domain modules are tagged with Mathlib's
`@[gcongr]` attribute, so order goals over rates, coverages, Henry constants, and
unit conversions close with the `gcongr` tactic. `Chemlib.Meta.GcongrClasses` adds 20
`@[gcongr]` rules for quantities, unit scales, monotone and linear-transport channels,
activated rates, adsorption coverage, and partition functions.

```lean
import Chemlib.Meta.Automation
open Chemlib.Foundations.Units

-- Positive thermal energy follows from a positive absolute temperature.
example {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < Chemlib.Bridges.DimensionalLaws.thermalEnergy T := by chemlib_auto
```

## 5. Domain directory map

Twenty-one domain directories (twenty chemistry domains plus `Bridges`) and the
`Meta` automation directory each expose an `All` barrel. Module counts exclude the
`All.lean` barrel itself.

| Domain | Barrel import | Modules | Flagship theories |
| --- | --- | --- | --- |
| Analytical chemistry | `Chemlib.AnalyticalChemistry.All` | 13 | acid–base equilibria, chromatographic retention, solvent-extraction distribution, dimensional analytical laws |
| Biochemistry | `Chemlib.Biochemistry.All` | 20 | Adair protein–ligand binding, Wyman linkage, kinetic proofreading, metabolic control analysis, flux balance and flux-cone analysis, degree-of-reduction balance, enzyme temperature optimum, dimensional biochemistry laws |
| Bridges | `Chemlib.Bridges.All` | 14 | cross-domain dimensional laws, apparent activation energy from surface turnover, equilibrium measures and mixture balances, Hamiltonian symmetry bridges, stoichiometric-system and linear-transport interfaces, lattice closure iteration, Legendre–Maxwell and Euler–Gibbs–Duhem potential bridges, response–spectrum bridges, variational bridges, dissipative-channel bridges, and flux-continuity bridges |
| Chemical engineering | `Chemlib.ChemicalEngineering.All` | 13 | Fick diffusion, Henry's law, reactor balances, Hagen–Poiseuille flow, LMTD heat exchange, flash and bubble/dew points, dimensional transport laws |
| Composition | `Chemlib.Composition.All` | 10 | Petri nets, place and T-invariants, open networks, symmetric monoidal networks, wiring diagrams, signal-flow graph and symmetric-monoidal network cores |
| Computational chemistry | `Chemlib.ComputationalChemistry.All` | 14 | nudged elastic band, QM/MM energy partitioning, implicit solvation continuum, equivariance, coupled-cluster field BCH, arbitrary-dimension equivariance |
| Dynamics | `Chemlib.Dynamics.All` | 25 | LaSalle invariance, Bendixson–Dulac, detailed balance, logistic growth, Nagumo tangency, Brusselator, Lotka–Volterra, reaction–diffusion PDE, Turing instability, sharp Neumann Poincaré inequality, forward-time Neumann reaction–diffusion, box Neumann gap, Carathéodory integral trajectories, positive invariance, forward flows, positive Picard trajectories, whole-space weak reaction–diffusion, strongly continuous contraction semigroups, one-dimensional heat-kernel estimates, spectral-gap decay, and Smoluchowski entropy dissipation |
| Electrochemistry | `Chemlib.Electrochemistry.All` | 26 | Butler–Volmer, Nernst equation, Marcus theory, Gouy–Chapman, Debye–Hückel, Nernst–Planck, battery thermodynamics, Tafel identifiability package, unconstrained Tafel observer, dimensional electrochemistry laws |
| Environmental and geochemistry | `Chemlib.EnvironmentalAndGeochemistry.All` | 11 | contaminant transport, Darcy flow, phase-boundary Clapeyron, radiative forcing, dimensional environmental laws |
| Foundations | `Chemlib.Foundations.All` | 27 | Perron–Frobenius, Farkas, Motzkin transposition, Courant–Fischer, Jensen convexity, matrix-tree, directed Kirchhoff tree weights, stoichiometry, reaction balancing, SI units and unit systems, dimensional chemistry laws, chemical mixture class, Legendre duality and Fenchel bounds, conjugate potentials, extensive homogeneity and Euler identities, Onsager response operators, reversible generators, Rayleigh–Ritz and entropy variational principles, monotone dissipative channels, and flux continuity |
| Kinetics | `Chemlib.Kinetics.All` | 40 | mass action, Arrhenius law, transition-state theory, collision theory, Lindemann falloff, reaction networks, autocatalysis, parallel reactions, sensitivity control, reaction–diffusion measure, deficiency-zero theorem, deficiency-zero kernel and existence, chemical master equation and large deviations, activated-rate and reversible interfaces, reaction-network class, mass-action network instances, directed kernel bridge, mass-action Jacobian, Petri composition, real-exponent networks, siphon closure, dimensional kinetics laws |
| Materials and solid state | `Chemlib.MaterialsAndSolidState.All` | 15 | Born–Landé lattice energy, Dulong–Petit, Einstein solid and heat capacity, Avrami kinetics, solid-state diffusion, Sommerfeld and Dulong–Petit cores, dimensional materials laws |
| Nuclear and radiochemistry | `Chemlib.NuclearAndRadiochemistry.All` | 8 | decay chains, radiocarbon dating, radiation attenuation, isotope stability, dimensional nuclear laws |
| Organic and inorganic | `Chemlib.OrganicAndInorganic.All` | 11 | Hammett equation, kinetic isotope effect, carbocation hyperconjugation stability |
| Polymer and soft matter | `Chemlib.PolymerAndSoftMatter.All` | 13 | Flory–Huggins, freely jointed chain, Gaussian-chain spring, Rouse dynamics, Stokes–Einstein, osmotic virial, wetting capillarity, dimensional polymer laws |
| Quantum chemistry | `Chemlib.QuantumChemistry.All` | 54 | variational principle, Brillouin theorem, Slater determinant, perturbation series, angular momentum, Gaussian integrals, Löwdin orthogonalization, unbounded symmetric operators, spectral bridge, Kato–Rellich perturbation, self-adjointness and form bounds, Laguerre polynomials, hydrogen spectrum, Hamiltonian class and models, Hartree–Fock existence, molecular symmetry action, Coulomb Hardy bounds, discrete spectra and orbital matrices, free Laplacian, 3D Coulomb self-adjointness, molecular point-group L² symmetry, symmetric observable core, closed semibounded forms and Friedrichs operators, many-body Sobolev embeddings, Coulomb Hardy bounds, essential spectra by singular Weyl sequences, min-max levels, continuum Hohenberg–Kohn stability, Levy–Lieb density functionals, Coleman/Harriman representability, and Hellmann–Feynman/virial identities |
| Spectroscopy and photochemistry | `Chemlib.SpectroscopyAndPhotochemistry.All` | 16 | Einstein coefficients, dipole selection rules, rotational spectrum, term symbols, Stark effect, Koopmans ionization, SALC molecular-orbital selection, dimensional spectroscopy laws |
| Statistical mechanics | `Chemlib.StatisticalMechanics.All` | 36 | Boltzmann–Gibbs, canonical/grand-canonical/microcanonical ensembles, Ising chain, mean-field magnetization, equipartition, Brownian–Langevin, canonical interface, thermodynamic limit, lattice thermodynamic limit, Ising phase transition, 2D Peierls grid and contours, centered square Ising, square-lattice DLR coexistence, cubical-tiling limit |
| Molecular structure | `Chemlib.Structure.All` | 20 | chemical and molecular graphs, Pólya enumeration, Burnside orbits, Cayley–Prüfer, Wiener index, matching polynomial, Sachs theorem and Sachs theorem core, adjacency spectrum, point-group operations, configuration manifold, tetrahedral chirality, molecular structure class |
| Surfaces and catalysis | `Chemlib.SurfaceAndCatalysis.All` | 23 | Langmuir/Temkin/competitive/Fowler–Guggenheim isotherms, Langmuir–Hinshelwood, site blocking, Eyring TST, Mars–van Krevelen, Eley–Rideal, catalytic cycle, unicyclic catalytic cycle, isotherm interface, dimensional catalysis laws |
| Thermodynamics | `Chemlib.Thermodynamics.All` | 41 | van der Waals, van der Waals counterexample, Maxwell relations, chemical potential, Clausius inequality, Gibbs phase rule, Gibbs–Duhem, van 't Hoff, phase coexistence, thermodynamic manifold, equation-of-state interface, chemical-equilibrium core, thermodynamic phase class, fluid phases, solution mixtures, excess Gibbs phase equilibrium, Gibbs lower convex hull, dimensional thermodynamics laws |
| Proof automation (`Meta`) | `Chemlib.Meta.All` | 29 | simp sets, domain simp sets, `dim_eq`/`chemlib_dim`/`chemlib_auto` tactics, `chemlib_pos`/`chemlib_units`/`chemlib_simp_all`/`chemlib_stoich`/`chemlib_thermo`/`chemlib_convert`/`chemlib_interval`/`chemlib_bound`/`chemlib_maxwell`/`chemlib_crn` chemistry tactics, `positivity` and split `fun_prop` extensions, low-layer premise and class `positivity` extensions, class `gcongr` and `fun_prop` rules, opt-in potential/balance/variational simp sets, `chemlib_legendre`/`chemlib_euler`/`chemlib_dissip`/`chemlib_balance`/`chemlib_abstraction_simp` tactics, formalization-status metadata |

The Electrochemistry count includes the eleven-module `TafelIdentifiability` package:
`Chemlib.Electrochemistry.TafelIdentifiability.Main` together with its nine imported
modules, plus `UnconstrainedObserver`, imported through `Chemlib.Electrochemistry.All`.
`DimensionalLaws` now lives in `Bridges` (`Chemlib.Bridges.DimensionalLaws`) and
`DimensionalChemistry` remains in `Foundations`, imported by the `Foundations.All`
barrel. Domain counts include the pure `*Interface` and `*Class` modules, split `*Core`
modules, and domain `Units`/dimensional modules; the library has **504** Lean 4 files
under `Chemlib/` (**482** non-barrel modules and **22** domain `All.lean` barrels) plus
`Chemlib.lean`, giving **505** compiled modules, with no file over 800 lines.

## 6. Compiled tutorials

The `Examples/` directory holds fourteen self-contained tutorials. Each compiles against
the library and demonstrates a usage pattern end to end.

| Tutorial | Theme |
| --- | --- |
| `Examples/StoichiometryConservation.lean` | element conservation along compatibility classes of an open reaction network, with carbon-monoxide oxidation |
| `Examples/DimensionalConversion.lean` | converting a molar activation barrier between SI, thermochemical, and atomic units and forming the Arrhenius exponent |
| `Examples/CanonicalEnsembleThermo.lean` | partition function and molar/per-particle heat capacity of a three-level system |
| `Examples/ElectronicStructureBridge.lean` | tetrahedral chirality and electronic-structure bridges for a CHBrClF model |
| `Examples/TypeclassUnification.lean` | one lemma per typeclass applied uniformly across all four carrier families |
| `Examples/ElectrochemistryOverpotential.lean` | Butler–Volmer current vanishing at the Nernst potential and concentration polarization below the transport limit |
| `Examples/SurfaceCatalysisIsotherms.lean` | monotonicity and bounds shared by Langmuir, Temkin, and competitive coverage |
| `Examples/KineticsActivatedRates.lean` | comparing Arrhenius, interfacial, and Butler–Volmer rates through the `ActivatedRateLaw` interface |
| `Examples/ThermodynamicsPhaseAndEOS.lean` | critical compressibility, the Clausius–Clapeyron slope, and phase-equilibrium activities |
| `Examples/IntegratedChemistryPipeline.lean` | hydrogen oxidation turnover at a gas-fed electrode combining equation-of-state, isotherm, Butler–Volmer, Marcus, and canonical-ensemble carriers |
| `Examples/CatalyticSelectivityWorkflow.lean` | coverage and ensemble weighting of parallel catalytic channels |
| `Examples/ElectrochemicalCellWorkflow.lean` | from open-circuit voltage through the Nernst equation to an anodic Tafel decade |
| `Examples/NonIdealPolymerWorkflow.lean` | osmotic pressure and coil swelling in a good solvent |
| `Examples/SpectroscopyQuantumWorkflow.lean` | resonant excitation and absorbance of the excited population |


## 7. Theorem search CLI

`scripts/search_theorems.py` searches the indexed catalog (`catalog/ai_index.json`)
and the pure-AST declaration type index (`catalog/type_index.json.gz`, **24,434** kernel
declarations) without building Lean. It matches theorem names, signatures, entry
titles, and entry IDs, and can filter by domain, typeclass binder, premise structure,
or a Loogle-style `--type` pattern (constants anywhere, or `hypotheses |- conclusion
head`):

```bash
python3 -B scripts/search_theorems.py --query compressibilityFactor --class EquationOfState
python3 -B scripts/search_theorems.py --domain Kinetics --premise PositiveConcentration --limit 10
python3 -B scripts/search_theorems.py --query "bvCurrent_(eq_forward|ratio)" --regex --json
python3 -B scripts/search_theorems.py --type "IsSelfAdjointOp |- _ = _" --limit 5
```

Options: `--query` (plain text, or a regular expression with `--regex`), `--type`
(constants anywhere, or `hypotheses |- conclusion head`), `--domain`, `--class`,
`--premise`, `--limit` (default 20), and `--json` for a machine-readable array of
matches with signatures, section binders, import modules, and premise structures.
