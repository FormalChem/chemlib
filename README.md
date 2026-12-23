# chemlib

**A strictly audited, machine-checked core library of chemistry in Lean 4.**

`chemlib` is the stable, downward-closed foundation of the FormalChem project: a lean,
reusable set of definitions and theorems spanning theoretical, physical, computational,
and mathematical chemistry. All 263 catalog entries (5,300 registered theorems) and the
shared `Chemlib.Foundations.Premises` infrastructure module (12 audited declarations) are
kernel-checked by Lean and covered by independent dual-blind semantic reviews. It is
built on `mathlib` and depends on nothing below it.
Its role mirrors `mathlib4` in the Lean ecosystem, alongside `CSLib` and `Physlib`:
a curated layer that downstream work can import and trust.

The open, high-throughput research and incubation platform that builds on top of `chemlib`
lives in a separate repository, [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem).
See [Two-repository architecture](#two-repository-architecture) below.

---

## What is in this release (`v0.24.0`)

Release `v0.24.0` promotes 30 verified modules into the core, deepens five existing modules,
spreads the `EquationOfState` interface across ten further modules, and adopts the shared
`Premises` structures in twelve more modules. Every figure below is reproducible from a clean
checkout with the commands in [Build and verify](#build-and-verify); none is a forecast.

- **Promotions and deepening (`v0.24.0`)**: 30 modules in polymer, environmental, statistical
  mechanics, materials, thermodynamics, quantum chemistry, spectroscopy, kinetics, chemical
  engineering, electrochemistry, biochemistry, and organic chemistry are added, each with an
  independent dual-blind `verified_faithful` review. Five existing modules gain derivations and
  are re-audited: `MassAction`, `Chromatography`, `MetalDispersion`, and `HammettEquation` move to
  `L2_reduced_derivation`, and `PointGroupOperations` moves to `L0_mathematical_foundation`
  (`cartesianAction_sites` is a bridge lemma unpacking point-group membership into
  `cartesianAction`). `EquationOfState` has **11** instance modules and **12** domain
  consumers, `Chemlib.Foundations.Premises` structures appear in the public signatures of **128**
  modules, and the tree keeps **0** files over 800 lines. Six `EquationOfState` carriers record
  physical-regime caveats from the reviews. The library now has **296 Lean 4 modules** under
  `Chemlib/` (275 non-barrel modules plus 21 `All.lean` barrels), **263 active proved catalog
  entries** (**5,300 registered theorems**), **125 premise structures**, and **5,312 audited
  declarations** in total (5,300 catalog theorems + 12 shared foundation declarations). The
  derivation-depth breakdown is **55** `L0`, **20** `L1`, **63** `L2`, and **125** `L3`.
- **Architecture completion (`v0.23.0`)**: the six monoliths are split into `*Core` modules plus
  facades (`SachsTheoremCore`, `SommerfeldGasCore`, `SignalFlowGraphsCore`, `DulongPetitCore`,
  `ChemicalEquilibriumCore`, `SymmetricMonoidalNetworksCore`) with **0** files over 800 lines;
  the four core typeclasses (`AdsorptionIsotherm`, `ActivatedRateLaw`, `EquationOfState`,
  `CanonicalEnsemble`) live in pure `*Interface` modules decoupled from concrete carriers and
  are adopted across **55** modules with **86** generic theorems; `Chemlib.Foundations.Premises`
  is extended with `PositiveVolume`, `PositivePressure`, `PositiveAmount`,
  `PositiveConcentration`, `PositiveActivity`, `FluidState`, and `SolutionState` and is adopted
  in **110** signature-level modules; twelve domains add `Quantity`-typed dimensional modules
  (**27** domain `Quantity` modules across **12** domains), and `CORE-FOUND-02`
  (`Chemlib.Foundations.DimensionalLaws`) is upgraded to `verified_faithful`. That release had
  **266 Lean 4 modules** under `Chemlib/` across **21 domains**, **233 active proved catalog
  entries** (**4,599 registered theorems**), **116 premise structures** (55 `ModelAssumptions`
  and 61 domain-named), and **4,611 audited declarations** in total
  (4,599 catalog theorems + 12 shared foundation declarations).
- **Positivity guard tightening, FunProp split, and dimensional chemistry (`v0.22.1`)**:
  physical positivity guards are tightened across 11 modules, lifting `verified_faithful` from
  136 to **146** (with **65** `verified_with_caveats` and **0** `stale`); `Chemlib.Meta.FunProp`
  is split into `Chemlib.Meta.FunPropContinuity` and `Chemlib.Meta.FunPropDifferentiability`
  behind a `Chemlib.Meta.FunProp` facade with all 133 declarations preserved; the
  pure-`Foundations` module `Chemlib.Foundations.DimensionalChemistry` adds 7 dimensionally
  typed laws (30 theorems); and additive `Premises` bridges, `@[chemlib_simp]` lemmas, and 9
  typeclass carrier instances are added across 29 modules. That release had **244 Lean 4
  modules**, **211 active proved catalog entries** (**4,171 registered theorems**), and **107
  premise structures** (4,183 audited declarations in total).
- **Travel-light historical archive reset (`v0.20.0`)**: the active tree keeps a single audit
  ledger [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) with a lightweight Chinese overview
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md). The pre-v0.20 split naming maps
  and interface fingerprints, the migration note, the legacy replay ledger, and the replay
  workflow are archived at commit `52b808304b6b91afc595dc761e84673a64ac48ac` (tag `v0.19.0`).
  The compacted baseline `SA-BASELINE-COMPACT-v1` remains anchored at that commit, so routine
  validation stays fully standalone.
- **Mathlib/Physlib-style ergonomics**: `import Chemlib` re-exports all 21 domain `All.lean`
  barrels and both dimensional-law modules; a bilingual API Map
  ([English](docs/API_MAP.md) / [中文](docs/zh-CN/API_MAP.md)) covers import surfaces, core
  typeclasses, SI units, proof automation, domains, and tutorials; ten compiled tutorials live
  in [`Examples/`](Examples/); and `lake exe chemlib-cache get` / `lake exe chemlib-cache verify`
  wrap the prebuilt-cache download, verification, and installation workflow.
- **Core chemistry typeclasses**: `AdsorptionIsotherm`, `ActivatedRateLaw`, `EquationOfState`,
  and `CanonicalEnsemble` each fix the minimal carrier data of a model family, prove the generic
  theorems once, and instantiate named carriers that inherit every generic result.
  `Chemlib.Foundations.DimensionalLaws` extends the `Quantity` dimensional laws to van der Waals
  pressure, Butler–Volmer currents, slab flux, limiting current, Eyring rate, and van 't Hoff
  slope.
- **Downstream proof automation**: `Chemlib.Meta.FunPropContinuity` and
  `Chemlib.Meta.FunPropDifferentiability` register 130 `@[fun_prop]` rules (78 continuity and
  52 differentiability rules) propagating continuity and differentiability across thirteen core
  chemistry functions, re-exported through the `Chemlib.Meta.FunProp` facade, and
  `Chemlib.Meta.Positivity` provides 35 `@[positivity]` extensions in total, including 15
  downstream dimensional-law and ensemble rules; `chemlib_auto` tries `dim_eq`, `positivity`,
  `fun_prop`, and `chemlib_simp` in order.
- **Physical-domain guards**: six core modules (`LimitingCurrent`, `ContaminantTransport`,
  `FinsetEnsemble`, `TemkinIsotherm`, `HeatCapacityRelations`, `VanDerWaals`) add explicit
  physical-domain guards that close prior totalization edge cases while retaining every existing
  declaration.
- **Compacted audit baseline**: routine local and pull-request validation with
  `python3 -B scripts/check_repo.py` runs fully standalone, with no `FormalChem/FormalChem`
  checkout and no cross-repository replay. The active
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) ledger is anchored at the pre-compaction
  commit `52b808304b6b91afc595dc761e84673a64ac48ac` (tag `v0.19.0`) via
  `SA-BASELINE-COMPACT-v1`; every carried record is cross-checked against the archived ledger,
  and every post-baseline record requires strict provenance and independent dual-blind review.
  Historical `v0.5`–`v0.19` metadata remains permanently inspectable at that commit and tag.
  The two stability surfaces (Audited Scientific Catalog and Full Lean Public API) and
  semantic-versioning rules are set out in
  [`DECISION_MAKING.md`](DECISION_MAKING.md#3-api-stability-and-semantic-versioning).
- **296 Lean 4 modules** under `Chemlib/` across **21 scientific domains** with **0** files over
  800 lines: 272 catalog-entry `.lean` files (262 single-file entries plus the 10-module
  `TafelIdentifiability` directory), 21 domain aggregate entry points
  `Chemlib/<Domain>/All.lean`, the shared infrastructure module `Chemlib.Foundations.Premises`,
  and 2 uncataloged `Chemlib/Meta/` support modules (`DimEq` and `SimpSets`). The root facade
  `Chemlib.lean` re-exports all 21 domain barrels together with
  `Chemlib.Foundations.DimensionalLaws` (the only module excluded from `Foundations.All`).
  Architecture metrics are measured by `scripts/architecture_metrics.py --check-v023`.
- **263 active proved catalog entries** registered in [`formalization.yaml`](formalization.yaml)
  (**5,300 registered theorems**), plus the shared infrastructure module
  `Chemlib.Foundations.Premises` (12 audited declarations) — **5,312 audited declarations** in
  total.
- **No `sorry` and no axioms** beyond the three Lean/`mathlib` standard axioms
  `[propext, Classical.choice, Quot.sound]`, verified per declaration by
  [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh) and by the full-library
  `standard_only` audit in `scripts/check_repo.py`.
- **Zero warnings** building under `weak.linter.mathlibStandardSet = true` together with
  `warningAsError = true`.
- **Zero diagnostics** under `lake lint` (`batteries/runLinter`, driven through the single
  import entry point `Chemlib.LintAll`).
- **Complete retirement of unconsumed boilerplate `ModelAssumptions` shells (`v0.19.0`)**:
  all 27 unconsumed boilerplate `ModelAssumptions` shells (40 boilerplate declarations, 124 → 97
  premise structures at `v0.19.0`) are retired with no loss of scientific theorems; the current
  tree has **125 premise structures** — **64** `ModelAssumptions` structures and **61**
  domain-named structures, all with non-empty witnesses and **0** unconsumed boilerplate shells
  remaining. Registered theorems are reduced from 3,378 to **3,338** (**3,350 audited
  declarations** including the 12 `Chemlib.Foundations.Premises` declarations), and the v0.19.0
  full-module dual-blind re-audit (latest audit lock commit `179303b` / `478690f`) records **115**
  `verified_faithful` and **60** `verified_with_caveats` entries.
- **Eyring-TST derivation of Butler–Volmer & legacy premise-shell cleanup (`v0.17.0`)**:
  `Chemlib.Electrochemistry.ButlerVolmer` is upgraded from `L1_constitutive` to
  `L3_first_principles` (+9 public theorems deriving the general and symmetric Butler–Volmer
  equations, equilibrium zero-current criterion, charge-transfer polarization resistance
  `RT/(n F j0)`, and anodic/cathodic Tafel log-slopes directly from
  `Chemlib.Kinetics.TransitionStateTheory.eyringRate`), while 36 unused boilerplate
  `ModelAssumptions` shells (41 wrapper declarations, 160 → 124 premise structures) are retired
  with zero loss of scientific theorems.
- **Molecular symmetry chain promotion (`v0.16.0`)**: the two-module structural symmetry chain
  (`Chemlib.Structure.AutomorphismActions` and `Chemlib.Structure.PointGroupOperations`, 42
  registered theorems total) is promoted 1:1 from `FormalChem`, enabling direct retirement and
  shared reuse across four downstream symmetry modules.
- **Five additional high-fan-in foundational promotions (`v0.15.0`)**: three zero-downstream-dependency
  `fanin = 2` modules (`Chemlib.Composition.SignalFlowGraphs`,
  `Chemlib.StatisticalMechanics.MeanFieldMagnetization`, and
  `Chemlib.PolymerAndSoftMatter.RouseDynamics`) plus the two-module environmental transport chain
  (`Chemlib.EnvironmentalAndGeochemistry.DarcyFlow` and
  `Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport`, 142 registered theorems total) are
  promoted 1:1 from `FormalChem`, enabling direct retirement and shared reuse across ten downstream
  research modules.
- **Six additional high-fan-in foundational promotions (`v0.14.0`)**: six zero-downstream-dependency
  `fanin = 2` modules (`Chemlib.ComputationalChemistry.Equivariance`,
  `Chemlib.ChemicalEngineering.HagenPoiseuille`, `Chemlib.Structure.PolyaEnumeration`,
  `Chemlib.Electrochemistry.LimitingCurrent`, `Chemlib.Electrochemistry.GouyChapman`, and
  `Chemlib.Thermodynamics.EntropyProduction`, 118 registered theorems) are promoted 1:1 from
  `FormalChem`, enabling direct retirement and shared reuse across twelve importing research modules.
- **Additional high-fan-in foundational promotions (`v0.13.0`)**: five zero-downstream-dependency
  `fanin = 2` modules (`Chemlib.StatisticalMechanics.BrownianLangevin`,
  `Chemlib.Electrochemistry.NernstPlanck`, `Chemlib.Thermodynamics.ClausiusInequality`,
  `Chemlib.Dynamics.BendixsonDulac`, and `Chemlib.Kinetics.LindemannFalloff`, 101 registered
  theorems) are promoted 1:1 from `FormalChem`, enabling direct downstream retirement and
  shared reuse across ten importing research modules.
- **Downstream deduplication primitives & high-fan-in promotions (`v0.12.0`)**:
  `Chemlib.StatisticalMechanics.FinsetEnsemble` provides canonical `Finset` Boltzmann ensembles,
  Zwanzig / Gibbs–Bogoliubov variational bounds, inverse-temperature cumulant derivatives, and
  `kT`-parameterized `Fintype` conformer averaging (28 theorems); three `fanin = 3` foundational
  modules (`Chemlib.Dynamics.LaSalle`, `Chemlib.Thermodynamics.HeatCapacityRelations`, and
  `Chemlib.Thermodynamics.VanDerWaals`, 57 theorems) are promoted 1:1 from `FormalChem`.
- **Stoichiometry and open reaction-network bridges**: `Chemlib.Kinetics.StoichiometryBridge`
  and `Chemlib.Thermodynamics.StoichiometryBridge` are promoted from `FormalChem`, and
  `Chemlib.Kinetics.OpenStoichiometryBridge` unifies open-reservoir stoichiometry, Petri nets,
  and the monoid view.
- **Dimension and premise bridges in the pure foundation**: `Chemlib.Foundations.Units`
  connects SI units to symbolic premises, and `Chemlib.Foundations.UnitSystems` provides
  bidirectional `Premises`–`Quantity` adapters and unit-scale invariance.
- **Ensemble unification and physics refinements**: `Chemlib.StatisticalMechanics.EnsembleCore`
  distinguishes per-particle from molar heat capacity; `Chemlib.PolymerAndSoftMatter.GaussianChainSpring`
  states invariance under an explicit positive reference volume $V_0$; and the new
  `Chemlib.StatisticalMechanics.EnsembleBridge` unifies ensembles, thermal derivatives, and the
  chemical-equilibrium bridge.
- **Molecular, finite-basis electronic-structure, spectroscopy, and electrochemistry cores**:
  `Chemlib.Structure.MolecularCore` (molecular graph, unsaturation, tetrahedral chirality),
  `Chemlib.QuantumChemistry.ElectronicStructureCore` (bridging the Slater, Brillouin, Gaussian,
  and perturbation modules), `Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection` (rotational
  dipole selection rules and Stark perturbation convergence), and
  `Chemlib.Electrochemistry.NernstEquation` (including positive-parameter guarded Nernst
  algebraic and thermodynamic derivative laws).
- **Standalone package and AI-prover ergonomics**: the domain-independent pure tactic library
  `Chemlib.Meta.Tactics`; 21 domain aggregate entry points (e.g. `import Chemlib.Kinetics.All`);
  ten runnable end-to-end proof examples in [`Examples/`](Examples/) checked in CI by
  [`scripts/check_examples.sh`](scripts/check_examples.sh); structured per-entry metadata in
  [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) (L0–L3 derivation depth,
  primary theorem, and literature reference for all 263 entries); and a machine-readable
  AI-prover index [`catalog/ai_index.json`](catalog/ai_index.json) exported by
  [`scripts/export_ai_index.py`](scripts/export_ai_index.py).
- **Unit conversion and dimensional checking**: `Chemlib.Foundations.UnitSystems` provides
  `UnitScale`, `dimScale`, `toUnits`/`ofUnits`, one-dimensional derivative and interval
  integral conversion, the 2019 SI chemical constants, and `atomicUnitScale`, together with
  extensions to `Units` and `DimensionalLaws`.
- **Molecular graph, chirality, and ensemble core**: `Chemlib.Structure.ChemicalGraph`
  formalizes element-labelled multigraphs with bond-order handshakes and formal-charge
  conservation; `Chemlib.Structure.TetrahedralChirality` proves parity invariance and
  permutation inversion for tetrahedral stereochemistry;
  `Chemlib.StatisticalMechanics.EnsembleCore` develops the finite-state canonical ensemble
  with partition function, mean energy, energy variance, free energy, and heat capacity;
  `BoltzmannGibbs` and `HarmonicOscillatorEnsemble` are extended accordingly.
- **On-demand automation and normalization lemmas**: `Chemlib.Meta.Automation` is imported
  explicitly and provides the `chemlib_auto` tactic; downstream code can import targeted
  modules or domain barrels directly, while the root module `Chemlib.lean` re-exports all 21
  domain barrels together with `Chemlib.Foundations.DimensionalLaws`; `Chemlib.Meta.Positivity`
  has **35** `@[positivity]` rules; `@[simp]`, `@[chemlib_simp]`, and `@[gcongr]` lemmas are
  exported across `DimensionalLaws`, `ChemicalPotential`, `ArrheniusLaw`, `LangmuirIsotherm`,
  `IdealSolutionMixing`, `InterfaceKinetics`, `HenryLaw`, `ButlerVolmer`, and
  `NernstEquation`.
- **Whole-module promotion from `FormalChem`**: `Chemlib.PolymerAndSoftMatter.GaussianChainSpring`
  is the first module promoted into `chemlib` as a complete module from
  `FormalChem/FormalChem` (18 theorems). It formalizes the finite-chain Gaussian polymer
  model: the normalized end-to-end radial density, the mean-square end-to-end distance and
  its match to the freely jointed chain, configurational entropy and stretching work, the
  entropic free energy, and the linear force–extension law with its temperature dependence.
- **Cross-module normalization lemmas and bridge helpers**: `@[chemlib_simp]` and `@[gcongr]`
  lemmas are exported by `ChemicalEngineering.FickDiffusion` and
  `Electrochemistry.ElectrochemicalPotential`; `Foundations.Premises` adapters
  (`toGasConstant`, `toThermalState`) are added to `FickDiffusion`,
  `ElectrochemicalPotential`, and `BubbleDewPoint`; and four general upstream bridge lemmas
  support downstream chemistry models — `Foundations.MotzkinTransposition`
  (`exists_strict_negative_iff_cycleFree`), `Kinetics.DetailedBalance`
  (`logCycle_iff_potential_matrix`, `channelDetailedBalance_logRatio_sum`,
  `channelDetailedBalance_cycle_product`), `NuclearAndRadiochemistry.RadiationAttenuation`
  (`AttenuatesWithin`, `intensity_eq_exponential_of_within`), and
  `Biochemistry.ProteinLigandBindingAdair` (`bindingPolynomial_scale`,
  `fractionalOccupancy_scale`, `bindingPolynomial_hasDerivAt_firstMoment`).
- **Toolchain migration audit protocol and compatibility probe**: the
  `SA-MIGRATION-TOOLCHAIN` audit record type documents toolchain transitions in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md), and a non-blocking
  [`Toolchain compatibility`](.github/workflows/toolchain-compat.yml) workflow, run monthly
  and on manual dispatch, probes newer Lean/`mathlib` releases (`lake update && lake exe
  cache get && lake build && lake lint`); the production baseline remains Lean `v4.36.0` /
  `mathlib4 v4.36.0`.
- **Prebuilt cache and API documentation**: [`scripts/get_cache.py`](scripts/get_cache.py)
  downloads and SHA-256 verifies the released precompiled `.olean` cache for `Chemlib`
  (with [`scripts/cache_release.py`](scripts/cache_release.py) for release packaging); an
  independent [`docs/build`](docs/build/README.md) `doc-gen4` project builds API
  documentation for all 296 modules.
- **Major caveat elimination and theorem generalizations (introduced in `v0.10.0`)**: 31 core
  modules were upgraded (+76 net registered theorems; 30 entries promoted from
  `verified_with_caveats` to `verified_faithful`):
  - *Generalizations*: arbitrary finite chain length $n$ Bateman solution and global ODE
    uniqueness (`DecayChains`), exact low-temperature Debye $T^3$ law with closed coefficient
    $12\pi^4 R / 5$ (`DulongPetit`), arbitrary-order Boys power series and Gaussian-integral
    $F_0(T)$ evaluation (`GaussianIntegrals`), asymmetric ionic-valence Born–Landé scaling
    at fixed spacing and fixed repulsion (`BornLandeLattice`), 3D spherical radial Laplacian
    bidirectional reduction (`Transport`), 3D spherical meniscus principal-curvature derivation
    of Jurin's height (`WettingCapillarity`), multi-reaction Fréchet Gibbs equilibrium and
    non-ideal strict convexity (`ChemicalEquilibrium`), two-reservoir Carnot cycle derivation
    (`IdealGasAndEnsembles`), explicit perturbation convergence radius lower bound
    $\delta/(8B)$ (`PerturbationSeries`), open-neighborhood local $SE(3)$ vibrational
    equilibrium (`VibrationalNormalModes`), logistic Lyapunov stability and global ODE
    uniqueness (`LogisticGrowth`), and arbitrary $\beta$-C–H donor count with parabolic
    crossing geometry (`CarbocationHyperconjugationStability`).
  - *Domain guards & nontrivial witnesses*: eliminated vacuous `0/0` / `1/0` degeneracies
    across `GrandCanonical`, `EyringTST`, `ChemicalPotential`, `DebyeHuckelActivity`,
    `HarmonicOscillatorEnsemble`, and `EnsembleCore`; added non-ideal `HenryLaw` and Margules
    `ActivityCoefficients` witnesses, spin-1/2 ladder-basis and two-orbital Fock witnesses,
    and nontrivial `PetriNet` / `PlaceInvariants` / `OpenNetworks` / `WiringDiagrams`
    witnesses plus the formal `stateEquation_not_sufficient_for_reachability` counterexample.
- **100% dual-blind semantic audit coverage**: all 263 catalog entries (5,300 registered
  theorems) plus the `Foundations.Premises` infrastructure module (12 audited declarations) —
  5,312 audited declarations in total — carry a current, independent heterogeneous dual-blind
  review in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md): **195**
  `verified_faithful`, **68** `verified_with_caveats`, **0** `needs_revision`, **0**
  `stale`, and **5** retired. All 68 `verified_with_caveats` entries carry structured Schema v2 `caveats`, and
  all seven historical placeholder caveats have been upgraded to precise Schema v2
  physical-regime scope. Under the incremental watched-files freshness protocol, entries whose
  watched files did not change retain their prior valid anchor commits, while newly added,
  consolidated, and freshness re-audited entries are anchored to `e811b2c`; earlier records
  retain their pinned anchors and link directly to their pinned upstream narrative reviews and
  recorded caveats in
  [`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md).

Physical idealizations are never hidden in prose: every premise-bearing structure (125 premise
structures in the current tree: 64 `ModelAssumptions` structures and 61 domain-named
structures, all with non-empty witnesses and 0 unconsumed boilerplate shells remaining)
carries a same-file non-vacuity witness and a five-point
`## ModelAssumptions` docstring, catalogued in
[`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md), with a Chinese mirror at
[`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md).

Toolchain: Lean `v4.36.0`, `mathlib` pinned at tag `v4.36.0`. All dependency revisions are
locked in [`lake-manifest.json`](lake-manifest.json). Toolchain transitions are governed by
the `SA-MIGRATION-TOOLCHAIN` audit protocol.

---

## Two-repository architecture

FormalChem is split into two repositories with different trust models and merge cadences,
mirroring the `mathlib ↔ Tau Ceti` division in the Lean ecosystem.

| | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) (this repository) | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) |
|---|---|---|
| **Role** | Strictly audited, `mathlib`-grade stable core library | Open human + AI-agent research and incubation platform, built on `chemlib` |
| **Namespace** | `Chemlib.*` | `FormalChem.*` (plus `Papers.*`, `Conjectures.*`, `ComparatorChallenges.*`) |
| **Dependencies** | `mathlib` only; no downward external dependency | `chemlib` (pinned) + `mathlib` |
| **Admission bar** | Seven hard promotion criteria + dual-blind semantic audit + human maintainer review | CI + adversarial rubric review; fast parallel contribution |
| **Merge cadence** | Slow, deliberate, human-gated | High-throughput, open to everyone |
| **License** | Apache-2.0 | Apache-2.0 |

Because `chemlib` is a standalone repository that does not depend on `FormalChem/FormalChem`,
a reverse dependency from the core into the platform is topologically impossible. New results
are incubated in `FormalChem/FormalChem` and promoted upstream into `chemlib` only after they
meet every criterion in [`GOVERNANCE.md`](GOVERNANCE.md).

---

## Install and mapping

Add `chemlib` to your Lake project. Until Reservoir indexes the package, pin it by Git URL and tag.

| | |
|---|---|
| **GitHub** | `https://github.com/FormalChem/chemlib.git` |
| **Lake package name** | `chemlib` |
| **Lean import prefix** | `Chemlib.<Domain>.<Module>` |
| **Pinned revision** | `rev = "v0.24.0"` |
| **Reservoir scope (future)** | once `@FormalChem/chemlib` is indexed, `scope = "FormalChem"` also resolves it |

> Reservoir's daily crawler indexes a public, non-fork, OSI-licensed repository that has a
> root `lakefile.toml` and `lake-manifest.json` and at least two GitHub stars. Tag publication
> and downstream use do not wait on indexing — pin the Git URL and tag until the
> [`@FormalChem/chemlib`](https://reservoir.lean-lang.org/packages/@FormalChem/chemlib) page is live.
For now, pin the Git URL and `rev = "v0.24.0"`, and reuse the precompiled build artifacts
with [`scripts/get_cache.py`](scripts/get_cache.py) instead of rebuilding from source.
Indexing by the Reservoir crawler is still pending and is not assumed below.

### Minimal `lakefile.toml`

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.24.0"

[[lean_lib]]
name = "MyProject"
```

Once `@FormalChem/chemlib` is indexed by Reservoir, the dependency may instead be written as:

```toml
[[require]]
name = "chemlib"
scope = "FormalChem"
version = "0.24.0"
```

### Usage

```lean
import Chemlib.Foundations.Units
import Chemlib.Thermodynamics.OpenThermodynamics

open Chemlib.Foundations.Units

-- Dimensioned physical constants with machine-checked positivity.
#check (gasConstant : Quantity MolarEntropy)
#check (faradayConstant : Quantity MolarCharge)
#check gasConstant_pos      -- 0 < gasConstant.value
#check faradayConstant_pos  -- 0 < faradayConstant.value

-- Second law for open chemical reaction networks:
-- entropy production is nonnegative on the kinetics domain.
#check @Chemlib.Thermodynamics.entropyProduction_nonneg
```

`entropyProduction_nonneg` is declared under `namespace Chemlib.Thermodynamics` inside the
module `Chemlib.Thermodynamics.OpenThermodynamics`, so its fully qualified name omits the
module segment. Historical `v0.5`–`v0.19` naming maps are archived at commit
`52b808304b6b91afc595dc761e84673a64ac48ac` (tag `v0.19.0`); see the Historical Archive table in
[`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md).

Importing a domain aggregate entry point pulls in every module of that domain, for example:

```lean
import Chemlib.Kinetics.All
```

### End-to-end examples

Ten runnable, warning-free proof examples live in [`Examples/`](Examples/):

- [`Examples/StoichiometryConservation.lean`](Examples/StoichiometryConservation.lean) — element
  conservation along compatibility classes of an open reaction network.
- [`Examples/DimensionalConversion.lean`](Examples/DimensionalConversion.lean) — molar
  activation-barrier conversion between SI, thermochemical, and atomic units.
- [`Examples/CanonicalEnsembleThermo.lean`](Examples/CanonicalEnsembleThermo.lean) — partition
  function and heat capacity of a three-level canonical system.
- [`Examples/ElectronicStructureBridge.lean`](Examples/ElectronicStructureBridge.lean) — tetrahedral
  chirality and finite-basis electronic-structure bridges.
- [`Examples/TypeclassUnification.lean`](Examples/TypeclassUnification.lean) — one lemma per core
  typeclass applied uniformly across all four carrier families.
- [`Examples/ElectrochemistryOverpotential.lean`](Examples/ElectrochemistryOverpotential.lean) —
  Butler–Volmer current vanishing at the Nernst potential and concentration polarization.
- [`Examples/SurfaceCatalysisIsotherms.lean`](Examples/SurfaceCatalysisIsotherms.lean) —
  monotonicity and bounds shared by Langmuir, Temkin, and competitive coverage.
- [`Examples/KineticsActivatedRates.lean`](Examples/KineticsActivatedRates.lean) — comparing
  Arrhenius, interfacial, and Butler–Volmer rates through `ActivatedRateLaw`.
- [`Examples/ThermodynamicsPhaseAndEOS.lean`](Examples/ThermodynamicsPhaseAndEOS.lean) — critical
  compressibility, Clausius–Clapeyron slope, and phase-equilibrium activities.
- [`Examples/IntegratedChemistryPipeline.lean`](Examples/IntegratedChemistryPipeline.lean) —
  hydrogen oxidation turnover at a gas-fed electrode combining equation-of-state, isotherm,
  Butler–Volmer, Marcus, and canonical-ensemble carriers.

Each example is type-checked with `lake env lean -DwarningAsError=true` by
[`scripts/check_examples.sh`](scripts/check_examples.sh), which runs in CI.

### Machine-readable metadata for AI provers

[`catalog/ai_index.json`](catalog/ai_index.json) (regenerated by
[`scripts/export_ai_index.py`](scripts/export_ai_index.py)) lists every proved catalog entry with
its import module, primary theorem, registered declarations, premise structures, derivation
depth, and semantic-audit verdict. [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml)
records the L0–L3 derivation depth, primary theorem, and literature reference for all 263 entries.

---

## Build and verify

```bash
git clone https://github.com/FormalChem/chemlib.git
cd chemlib
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build                         # builds the 296 Chemlib modules, zero warnings
bash scripts/check_examples.sh    # type-checks the 10 end-to-end Examples/ proofs
lake lint                          # batteries/runLinter via Chemlib.LintAll, zero diagnostics

# Reuse precompiled Chemlib oleans from the matching GitHub Release (optional):
lake exe chemlib-cache get          # same verified download/install as scripts/get_cache.py
lake exe chemlib-cache verify --from-dir <dir>   # verify a local archive without installing
python3 -B scripts/get_cache.py     # underlying verifier; supports --from-dir and --verify-only

# Build the doc-gen4 API documentation locally:
cd docs/build && lake exe cache get && lake build chemlib/ChemlibLint:docs

# Full repository, axiom, assumption-ledger, and CI fault-injection checks
# (runs standalone; no FormalChem checkout required):
python3 -B -m pip install pyyaml
python3 -B scripts/check_repo.py   # compacted baseline, import closure, axiom profile, catalog and 0-stale audits
python3 -B scripts/docs_build.py --check
python3 -B scripts/export_ai_index.py --check
python3 -B scripts/self_test_ci.py
```

`check_repo.py` runs standalone: it validates the compacted audit baseline
`SA-BASELINE-COMPACT-v1` anchored at `52b808304b6b91afc595dc761e84673a64ac48ac` (tag
`v0.19.0`), every carried record against the archived ledger, the structural contract of
`lakefile.toml`, root and domain barrel completeness, source policy, import closure, kernel
axiom profiles, and public hygiene. It requires no `FormalChem/FormalChem` checkout, though it
still requires this repository's complete local Git history.
`lake build` compiles the default `Chemlib` target (including `Chemlib.lean` and all 21 domain
`All.lean` barrels).
The `lake lint` driver runs `batteries/runLinter` through the single import entry point
`Chemlib.LintAll` (`scripts/Chemlib/LintAll.lean`), which imports all 296 modules exactly
once; `check_repo.py` asserts that this entry point covers every module with no omissions,
extras, or cross-layer imports. The auxiliary `ChemlibLint` library is not part of
`defaultTargets`, so downstream consumers of `chemlib` pay no extra build cost.

---

## Governance and transparency

- [`GOVERNANCE.md`](GOVERNANCE.md) — roles, ownership, and the seven promotion criteria into the core.
- [`DECISION_MAKING.md`](DECISION_MAKING.md) — decision tiers, the Audited Scientific Catalog and Full Lean Public API stability surfaces, semantic-versioning (including pre-1.0 MINOR/PATCH rules and deprecation aliases), verification modes, and the axiom registry policy.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — how to contribute directly or promote from the open platform.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) — machine-checked dual-blind audit ledger (263 catalog entries / 5,300 registered theorems + 12 `Foundations.Premises` declarations — 5,312 audited declarations), with full caveats, incremental watched-files freshness anchors, and direct links to upstream reviews in [`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md); a lightweight Chinese overview is at [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md).
- [`docs/API_MAP.md`](docs/API_MAP.md) (中文版 [`docs/zh-CN/API_MAP.md`](docs/zh-CN/API_MAP.md)) — the API map and domain navigation guide: import surfaces, core chemistry typeclasses, SI units, proof-automation attributes and tactics, domain directory, and compiled tutorials.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) — the physical-premise ledger with non-vacuity witnesses (125 premise structures), with a Chinese mirror at [`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md).
- [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) and [`catalog/ai_index.json`](catalog/ai_index.json) — structured derivation-depth/reference metadata and the machine-readable AI-prover index.

## License

Apache-2.0. See [`LICENSE`](LICENSE). If you use `chemlib` in your research, please cite it
using the metadata in [`CITATION.cff`](CITATION.cff).

中文说明见 [`README.zh-CN.md`](README.zh-CN.md)。
