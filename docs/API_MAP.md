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
dimensional-law layer (`Chemlib.Foundations.DimensionalLaws`).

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

`Chemlib.Foundations.All` deliberately **excludes** the cross-domain module
`Chemlib.Foundations.DimensionalLaws`, so that the `Foundations` barrel stays free
of chemistry-domain dependencies. Import that module explicitly when you need the
dimensional forms of the scalar laws (or import the root `Chemlib`, which pulls it in).

### A single module

For the lightest dependency footprint, import one module:

```lean
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.Foundations.Units
```

## 2. Core chemistry typeclasses

Four carrier-parameterized typeclasses unify families of concrete models behind a
single interface. Each class fixes the minimal data of a model, proves the generic
theorems once, and then instantiates several named carriers that inherit every
generic result. Since `v0.23.0` each class is declared in a pure `*Interface`
module decoupled from concrete carriers; the carrier instances and derived
observables live in the corresponding `Class` or `System` module, which imports the
interface.

| Class | Module | Carrier data | Instances |
| --- | --- | --- | --- |
| `AdsorptionIsotherm` | `Chemlib.SurfaceAndCatalysis.IsothermInterface` (carriers in `Chemlib.SurfaceAndCatalysis.IsothermClass`) | `coverage : α → ℝ → ℝ` with nonnegativity, unit bound, monotonicity, and zero-pressure laws | `LangmuirSite`, `TemkinSurface`, `CompetitiveSlice` |
| `ActivatedRateLaw` | `Chemlib.Kinetics.ActivatedRateInterface` (carriers in `Chemlib.Kinetics.ActivatedRateClass`) | `prefactor`, `barrier`, `rate` with positive prefactor and the Boltzmann-factor law `rate_eq` | `ArrheniusProcess`, `InterfacialProcess`, `ButlerVolmerAnodic` |
| `EquationOfState` | `Chemlib.Thermodynamics.EquationOfStateInterface` (carriers in `Chemlib.Thermodynamics.EquationOfStateClass`) | `minVolume`, `gasConstant`, `pressure` with nonnegative excluded volume and positive gas constant | `IdealGasEOS`, `VanDerWaalsEOS` |
| `CanonicalEnsemble` | `Chemlib.StatisticalMechanics.CanonicalInterface` (carriers in `Chemlib.StatisticalMechanics.CanonicalSystem`) | `invTemp`, `partitionZ`, `meanEnergy`, `energyVariance`, `freeEnergy`, `heatCapacity` with `partitionZ_pos`, `energyVariance_nonneg`, `heatCapacity_eq`, `freeEnergy_eq` | `EnsembleCore.SummableEnsemble`, `BoltzmannCanonical`, `FinsetCanonical` |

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

### Architecture modules (`v0.23.0`)

The `v0.23.0` architecture completion adds 22 modules: four pure typeclass
interfaces, six split `*Core` modules, and twelve domain `Quantity` dimensional
modules. The pure interfaces are decoupled from concrete carriers and are adopted
across 65 modules with 140 generic theorems.

| Pure interface | Scope |
| --- | --- |
| `Chemlib.SurfaceAndCatalysis.IsothermInterface` | `AdsorptionIsotherm` class and generic coverage laws |
| `Chemlib.Kinetics.ActivatedRateInterface` | `ActivatedRateLaw` class and generic selectivity laws |
| `Chemlib.Thermodynamics.EquationOfStateInterface` | `EquationOfState` class and generic fluid laws |
| `Chemlib.StatisticalMechanics.CanonicalInterface` | `CanonicalEnsemble` class and generic fluctuation laws |

| Split core | Scope |
| --- | --- |
| `Chemlib.Structure.SachsTheoremCore` | Sachs coefficient theorem and matchings in molecular graphs |
| `Chemlib.MaterialsAndSolidState.SommerfeldGasCore` | three-dimensional Sommerfeld gas |
| `Chemlib.Composition.SignalFlowGraphsCore` | linear relations and realizations of signal flow graphs |
| `Chemlib.MaterialsAndSolidState.DulongPetitCore` | classical equipartition and the quantum harmonic mode |
| `Chemlib.Thermodynamics.ChemicalEquilibriumCore` | mass action and the van 't Hoff equation |
| `Chemlib.Composition.SymmetricMonoidalNetworksCore` | symmetric monoidal category of open reaction networks |

| Domain dimensional module | Scope |
| --- | --- |
| `Chemlib.Thermodynamics.DimensionalThermodynamics` | ideal-gas pressure, isothermal work, Gibbs energy, Mayer relation, van 't Hoff ratio |
| `Chemlib.Kinetics.DimensionalKinetics` | first-order half-life, second-order rate, Eyring prefactor, thermal speed, Arrhenius ratio |
| `Chemlib.Electrochemistry.DimensionalElectrochemistry` | thermal voltage, Nernst slope, ohmic drop, electric power, double-layer charge |
| `Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy` | photon energy, spectral frequency, rotational energy, zero-point energy, thermal photon ratio |
| `Chemlib.ChemicalEngineering.DimensionalTransport` | Fick flux, Péclet number, Poiseuille scale, residence time, Sherwood number |
| `Chemlib.Biochemistry.DimensionalBiochemistry` | proton-motive force, catalytic efficiency, osmotic pressure, folding energy, turnover time |
| `Chemlib.NuclearAndRadiochemistry.DimensionalNuclear` | activity, mean lifetime, half-life, rest energy, optical depth |
| `Chemlib.PolymerAndSoftMatter.DimensionalPolymer` | spring constant, osmotic pressure, capillary pressure, Rouse time, viscous stress |
| `Chemlib.SurfaceAndCatalysis.DimensionalCatalysis` | turnover frequency, Langmuir exposure, surface energy, BET capacity, impingement density |
| `Chemlib.MaterialsAndSolidState.DimensionalMaterials` | Dulong–Petit, lattice energy, critical radius, Fermi energy, thermal wavelength |
| `Chemlib.EnvironmentalAndGeochemistry.DimensionalEnvironmental` | Darcy flux, seepage velocity, retarded arrival time, optical depth, barometric scale height |
| `Chemlib.AnalyticalChemistry.DimensionalAnalytical` | molar absorbance, retention time, plate height, coulometric charge, indicator thermal voltage |

Each domain dimensional module provides `_pos`, `_toUnits`, and `_si` lemmas for
its five `Quantity`-typed laws, alongside `UnitScale` conversions and explicit
positivity guards. `CORE-FOUND-02` (`Chemlib.Foundations.DimensionalLaws`) is
upgraded to `verified_faithful` in the same release.

## 3. SI units and dimensional laws

### `Chemlib.Foundations.Units`

`Quantity d` pairs a real magnitude with a dimension `d : Dimension`, where
`Dimension := BaseDimension → ℚ` assigns a rational exponent to each of the seven
SI base dimensions (`length`, `mass`, `time`, `current`, `temperature`, `amount`,
`luminousIntensity`). Products add exponents (`HMul` into `Quantity (d + e)`),
quotients subtract them (`HDiv` into `Quantity (d - e)`), and addition requires
matching dimensions. `Quantity d` carries `AddCommGroup`, `Module ℝ`, and
`LinearOrder` instances at each fixed dimension.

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

### `Chemlib.Foundations.DimensionalLaws`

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

`Chemlib.Foundations.DimensionalLaws` is the only module outside `Foundations.All`;
import it directly or through the root `Chemlib`.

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
`stokesEinstein_strictAnti_radius`.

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

### Tactics

- `dim_eq` (`Chemlib.Meta.DimEq`) proves equalities between rational dimension
  exponent maps by unfolding `@[chemlib_dim]`, reducing pointwise operations, and
  closing with `ring`.
- `chemlib_dim` (`Chemlib.Meta.Tactics`) normalizes dimension exponents or simplifies
  a quantity expression (`first | dim_eq | simp only [chemlib_simp]`).
- `chemlib_auto` (`Chemlib.Meta.Automation`) tries, in order,
  `dim_eq`, `positivity`, `fun_prop`, and `simp only [chemlib_simp]`.

### `positivity` extensions

Sign inference for chemistry functions is registered as `@[positivity ...]`
extensions: 35 rules in `Chemlib.Meta.Positivity`, covering among others
`Quantity.value`, `Quantity.exp`, `arrhenius`, `LangmuirIsotherm.coverage`,
`HenryLaw.henryConstant`, `bvForward`, `bvReverse`, `BoltzmannGibbs.Z`,
`dimScale`, the dimensional-law quantities `molarThermalEnergy`, `arrheniusRate`,
`henryConstantQ`, `bvForwardQ`, `limitingCurrentQ`, `eyringGibbsRateQ`, the typeclass
projections `ActivatedRateLaw.rate` and `CanonicalEnsemble.partitionZ`, and the
finite-ensemble `partition` and `weight`.

### `fun_prop` rules

`Chemlib.Meta.FunPropContinuity` registers 78 continuity `@[fun_prop]` rules and
`Chemlib.Meta.FunPropDifferentiability` registers 52 differentiability `@[fun_prop]`
rules, for 130 rules in total across thirteen core chemistry functions: `arrhenius`,
`henryConstant`, `chemicalPotential`, `partitionConstant`, `coverage`,
`activatedRate`, `bvForward`, `bvReverse`, `bvCurrent`, `limitingCurrent`,
`boltzmannWeight`, `boltz`, and the van der Waals `pressure`. The
`Chemlib.Meta.FunProp` facade re-exports both rule sets and adds three combined
example theorems.

### `gcongr`

Monotonicity lemmas throughout the domain modules are tagged with Mathlib's
`@[gcongr]` attribute, so order goals over rates, coverages, Henry constants, and
unit conversions close with the `gcongr` tactic.

```lean
import Chemlib.Meta.Automation
open Chemlib.Foundations.Units

-- Positive thermal energy follows from a positive absolute temperature.
example {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < Chemlib.Foundations.DimensionalLaws.thermalEnergy T := by chemlib_auto
```

## 5. Domain directory map

Twenty chemistry domains and the `Meta` automation directory each expose an `All`
barrel. Module counts exclude the `All.lean` barrel itself.

| Domain | Barrel import | Modules | Flagship theories |
| --- | --- | --- | --- |
| Analytical chemistry | `Chemlib.AnalyticalChemistry.All` | 12 | acid–base equilibria, chromatographic retention, solvent-extraction distribution, dimensional analytical laws |
| Biochemistry | `Chemlib.Biochemistry.All` | 13 | Adair protein–ligand binding, Wyman linkage, dimensional biochemistry laws |
| Chemical engineering | `Chemlib.ChemicalEngineering.All` | 13 | Fick diffusion, Henry's law, reactor balances, Hagen–Poiseuille flow, LMTD heat exchange, flash and bubble/dew points, dimensional transport laws |
| Composition | `Chemlib.Composition.All` | 10 | Petri nets, place and T-invariants, open networks, symmetric monoidal networks, wiring diagrams, signal-flow graph and symmetric-monoidal network cores |
| Computational chemistry | `Chemlib.ComputationalChemistry.All` | 11 | nudged elastic band, QM/MM energy partitioning, implicit solvation continuum, equivariance |
| Dynamics | `Chemlib.Dynamics.All` | 9 | LaSalle invariance, Bendixson–Dulac, detailed balance, logistic growth, Nagumo tangency |
| Electrochemistry | `Chemlib.Electrochemistry.All` | 24 | Butler–Volmer, Nernst equation, Marcus theory, Gouy–Chapman, Debye–Hückel, Nernst–Planck, battery thermodynamics, Tafel identifiability package, dimensional electrochemistry laws |
| Environmental and geochemistry | `Chemlib.EnvironmentalAndGeochemistry.All` | 11 | contaminant transport, Darcy flow, phase-boundary Clapeyron, radiative forcing, dimensional environmental laws |
| Foundations | `Chemlib.Foundations.All` | 13 | Perron–Frobenius, Farkas, Motzkin transposition, Courant–Fischer, matrix-tree, stoichiometry, SI units and unit systems, dimensional chemistry laws |
| Kinetics | `Chemlib.Kinetics.All` | 20 | mass action, Arrhenius law, transition-state theory, collision theory, Lindemann falloff, reaction networks, activated-rate interface, dimensional kinetics laws |
| Materials and solid state | `Chemlib.MaterialsAndSolidState.All` | 13 | Born–Landé lattice energy, Dulong–Petit, Einstein heat capacity, Avrami kinetics, Sommerfeld and Dulong–Petit cores, dimensional materials laws |
| Nuclear and radiochemistry | `Chemlib.NuclearAndRadiochemistry.All` | 8 | decay chains, radiocarbon dating, radiation attenuation, isotope stability, dimensional nuclear laws |
| Organic and inorganic | `Chemlib.OrganicAndInorganic.All` | 10 | Hammett equation, kinetic isotope effect, carbocation hyperconjugation stability |
| Polymer and soft matter | `Chemlib.PolymerAndSoftMatter.All` | 12 | Flory–Huggins, freely jointed chain, Gaussian-chain spring, Rouse dynamics, Stokes–Einstein, osmotic virial, wetting capillarity, dimensional polymer laws |
| Quantum chemistry | `Chemlib.QuantumChemistry.All` | 15 | variational principle, Brillouin theorem, Slater determinant, perturbation series, angular momentum, Gaussian integrals |
| Spectroscopy and photochemistry | `Chemlib.SpectroscopyAndPhotochemistry.All` | 14 | Einstein coefficients, dipole selection rules, rotational spectrum, term symbols, Stark effect, Koopmans ionization, dimensional spectroscopy laws |
| Statistical mechanics | `Chemlib.StatisticalMechanics.All` | 26 | Boltzmann–Gibbs, canonical/grand-canonical/microcanonical ensembles, Ising chain, mean-field magnetization, equipartition, Brownian–Langevin, canonical interface |
| Molecular structure | `Chemlib.Structure.All` | 13 | chemical and molecular graphs, Pólya enumeration, Burnside orbits, Sachs theorem and Sachs theorem core, adjacency spectrum, point-group operations, tetrahedral chirality |
| Surfaces and catalysis | `Chemlib.SurfaceAndCatalysis.All` | 18 | Langmuir/Temkin/competitive/Fowler–Guggenheim isotherms, Eyring TST, Mars–van Krevelen, Eley–Rideal, catalytic cycle, isotherm interface, dimensional catalysis laws |
| Thermodynamics | `Chemlib.Thermodynamics.All` | 31 | van der Waals, Maxwell relations, chemical potential, Clausius inequality, Gibbs phase rule, Gibbs–Duhem, van 't Hoff, phase coexistence, equation-of-state interface, chemical-equilibrium core, dimensional thermodynamics laws |
| Proof automation (`Meta`) | `Chemlib.Meta.All` | 10 | simp sets, `dim_eq`/`chemlib_dim`/`chemlib_auto` tactics, `positivity` and split `fun_prop` extensions, formalization-status metadata |

The Electrochemistry count includes the ten-module `TafelIdentifiability` package
(imported through `Chemlib.Electrochemistry.TafelIdentifiability.Main`). The
Foundations count includes `DimensionalLaws`, which the `Foundations.All` barrel
omits, and `DimensionalChemistry`, which the barrel imports. Domain counts include
the pure `*Interface` modules, split `*Core` modules, and domain `Quantity`
dimensional modules; the library has 347 Lean 4 modules in total (324 non-barrel modules, 22 domain `All.lean` barrels, and `Chemlib.lean`) with no file over 800 lines.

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

