# chemlib

**A strictly audited, machine-checked core library of chemistry in Lean 4.**

`chemlib` is the stable, downward-closed foundation of the FormalChem project: a lean,
reusable set of definitions and theorems spanning theoretical, physical, computational,
and mathematical chemistry. All 175 catalog entries (3,338 registered theorems) and the
shared `Chemlib.Foundations.Premises` infrastructure module (12 declarations) are
kernel-checked by Lean and covered by independent dual-blind semantic reviews. It is
built on `mathlib` and depends on nothing below it.
Its role mirrors `mathlib4` in the Lean ecosystem, alongside `CSLib` and `Physlib`:
a curated layer that downstream work can import and trust.

The open, high-throughput research and incubation platform that builds on top of `chemlib`
lives in a separate repository, [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem).
See [Two-repository architecture](#two-repository-architecture) below.

---

## What is in this release (`v0.19.0`)

Every figure below is reproducible from a clean checkout with the commands in
[Build and verify](#build-and-verify); none is a forecast.

- **Independent verification baseline (`v0.19.0`)**: routine local and pull-request validation
  with `python3 -B scripts/check_repo.py` runs without a `FormalChem/FormalChem` checkout,
  validating the fixed immutable snapshot
  [`catalog/v05_origin_snapshot.json`](catalog/v05_origin_snapshot.json) (including its
  protected digest anchors) together with all current audit records; it still relies on this
  repository's complete local Git history. Full cross-repository history replay
  (`--with-origin`, via [`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml))
  is triggered by `workflow_call`, by `pull_request` events touching `catalog/v05_*`,
  `scripts/{audit,kernel,check_repo}.py`, or
  `.github/workflows/{origin-replay,docs-and-release}.yml`, by the monthly `schedule`, and by
  `workflow_dispatch`; on `v*` tag pushes,
  [`docs-and-release.yml`](.github/workflows/docs-and-release.yml) calls it and blocks the
  `release-cache` job (GitHub Release and `.olean` cache publication, not the Pages
  documentation build) until it succeeds. The two stability surfaces (Audited Scientific
  Catalog and Full Lean Public API) and semantic-versioning rules are set out in
  [`DECISION_MAKING.md`](DECISION_MAKING.md#3-api-stability-and-semantic-versioning).
- **193 Lean 4 modules** across **21 scientific domains**: 184 catalog entry files, six domain
  aggregate entry points `Chemlib/{Foundations,Thermodynamics,Kinetics,StatisticalMechanics,QuantumChemistry,Structure}/All.lean`,
  the shared infrastructure module `Chemlib.Foundations.Premises`, and two `Chemlib/Meta/`
  support modules (`SimpSets.lean`, `DimEq.lean`). The root module `Chemlib.lean` stays empty,
  so downstream builds pay no extra import cost.
- **175 proved catalog entries** registered in [`formalization.yaml`](formalization.yaml)
  (**3,338 registered theorems**), plus the shared infrastructure module
  `Chemlib.Foundations.Premises` (12 declarations) — **3,350 audited declarations** in total.
- **No `sorry` and no axioms** beyond the three Lean/`mathlib` standard axioms
  `[propext, Classical.choice, Quot.sound]`, verified per declaration by
  [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh); the full-library audit reports
  `all_chemlib: 11,232` declarations under the `standard_only` profile.
- **Zero warnings** building under `weak.linter.mathlibStandardSet = true` together with
  `warningAsError = true`.
- **Zero diagnostics** under `lake lint` (`batteries/runLinter`, driven through the single
  import entry point `Chemlib.LintAll`).
- **Complete retirement of unconsumed boilerplate `ModelAssumptions` shells (`v0.19.0`)**:
  all 27 unconsumed boilerplate `ModelAssumptions` shells (40 boilerplate declarations, 124 → 97
  premise structures) are retired with no loss of scientific theorems, leaving **97 premise
  structures** — **42** locally or cross-repo consumed `ModelAssumptions` structures and **55**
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
- **Dimension and premise bridges in the pure foundation**: the promoted
  `Chemlib.Foundations.UnitsBridge` connects SI units to symbolic premises, and
  `Chemlib.Foundations.UnitsAdapters` provides bidirectional `Premises`–`Quantity` adapters
  and unit-scale invariance.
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
  `Chemlib.Electrochemistry.NernstGuards` (positive-parameter guarded Nernst algebraic and
  thermodynamic derivative laws).
- **Standalone package and AI-prover ergonomics**: the domain-independent pure tactic library
  `Chemlib.Meta.Tactics`; six domain aggregate entry points (e.g. `import Chemlib.Kinetics.All`);
  four runnable end-to-end proof examples in [`Examples/`](Examples/) checked in CI by
  [`scripts/check_examples.sh`](scripts/check_examples.sh); structured per-entry metadata in
  [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) (L0–L3 derivation depth,
  primary theorem, and literature reference for all 175 entries); and a machine-readable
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
  explicitly and provides the `chemlib_auto` tactic while the root module `Chemlib.lean`
  stays empty, so downstream builds pay no extra cost; `Chemlib.Meta.Positivity` now has
  **20** `@[positivity]` rules; `@[simp]`, `@[chemlib_simp]`, and `@[gcongr]` lemmas are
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
  documentation for all 193 modules.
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
- **100% dual-blind semantic audit coverage**: all 175 catalog entries (3,338 registered
  theorems) plus the `Foundations.Premises` infrastructure module (12 declarations) — 3,350
  audited declarations in total — carry a current, independent heterogeneous dual-blind
  review in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md): **115**
  `verified_faithful`, **60** `verified_with_caveats`, **0** `needs_revision`, and **0**
  `stale`. All 60 `verified_with_caveats` entries carry structured Schema v2 `caveats`, and
  all seven historical placeholder caveats have been upgraded to precise Schema v2
  physical-regime scope. Under the incremental watched-files freshness protocol, entries whose
  watched files did not change retain their prior valid anchor commits, while newly added and
  otherwise affected entries are anchored to `ab006f8` and `179303b` / `478690f` (the two v0.19.0
  retirement commits; seven historical-caveat Schema v2 refinements are anchored to
  `7f8ee8e2`); earlier records link directly to their pinned
  upstream narrative reviews and recorded caveats in
  [`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md).

Physical idealizations are never hidden in prose: every premise-bearing structure (97 premise
structures in `v0.19.0`: 42 consumed `ModelAssumptions` structures and 55 domain-named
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
| **Pinned revision** | `rev = "v0.19.0"` |
| **Reservoir scope (future)** | once `@FormalChem/chemlib` is indexed, `scope = "FormalChem"` also resolves it |

> Reservoir's daily crawler indexes a public, non-fork, OSI-licensed repository that has a
> root `lakefile.toml` and `lake-manifest.json` and at least two GitHub stars. Tag publication
> and downstream use do not wait on indexing — pin the Git URL and tag until the
> [`@FormalChem/chemlib`](https://reservoir.lean-lang.org/packages/@FormalChem/chemlib) page is live.
For now, pin the Git URL and `rev = "v0.19.0"`, and reuse the precompiled build artifacts
with [`scripts/get_cache.py`](scripts/get_cache.py) instead of rebuilding from source.
Indexing by the Reservoir crawler is still pending and is not assumed below.

### Minimal `lakefile.toml`

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.19.0"

[[lean_lib]]
name = "MyProject"
```

Once `@FormalChem/chemlib` is indexed by Reservoir, the dependency may instead be written as:

```toml
[[require]]
name = "chemlib"
scope = "FormalChem"
version = "0.19.0"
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
module segment. See [`docs/MIGRATION_v05.md`](docs/MIGRATION_v05.md) for the full name map.

Importing a domain aggregate entry point pulls in every module of that domain, for example:

```lean
import Chemlib.Kinetics.All
```

### End-to-end examples

Four runnable, warning-free proof examples live in [`Examples/`](Examples/):

- [`Examples/DimensionalConversion.lean`](Examples/DimensionalConversion.lean) — SI unit
  conversion and the premise bridges in `Chemlib.Foundations`.
- [`Examples/StoichiometryConservation.lean`](Examples/StoichiometryConservation.lean) — open
  reaction-network stoichiometry and conservation through `Chemlib.Kinetics.All`.
- [`Examples/CanonicalEnsembleThermo.lean`](Examples/CanonicalEnsembleThermo.lean) — canonical
  ensemble thermodynamics and Gaussian-chain elasticity through `Chemlib.StatisticalMechanics.All`.
- [`Examples/ElectronicStructureBridge.lean`](Examples/ElectronicStructureBridge.lean) — molecular
  and finite-basis electronic-structure bridges together with dipole selection rules and Nernst
  guards.

Each example is type-checked with `lake env lean -DwarningAsError=true` by
[`scripts/check_examples.sh`](scripts/check_examples.sh), which runs in CI.

### Machine-readable metadata for AI provers

[`catalog/ai_index.json`](catalog/ai_index.json) (regenerated by
[`scripts/export_ai_index.py`](scripts/export_ai_index.py)) lists every proved catalog entry with
its import module, primary theorem, registered declarations, premise structures, derivation
depth, and semantic-audit verdict. [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml)
records the L0–L3 derivation depth, primary theorem, and literature reference for all 175 entries.

---

## Build and verify

```bash
git clone https://github.com/FormalChem/chemlib.git
cd chemlib
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build                         # builds the 193 Chemlib modules, zero warnings
bash scripts/check_examples.sh    # type-checks the 4 end-to-end Examples/ proofs
lake lint                          # batteries/runLinter via Chemlib.LintAll, zero diagnostics

# Reuse precompiled Chemlib oleans from the matching GitHub Release (optional):
python3 -B scripts/get_cache.py     # fetch and verify; supports --from-dir and --verify-only

# Build the doc-gen4 API documentation locally:
cd docs/build && lake exe cache get && lake build chemlib/ChemlibLint:docs

# Full repository, axiom, snapshot, assumption-ledger, and CI fault-injection checks
# (runs standalone; no FormalChem checkout required):
python3 -B -m pip install pyyaml
python3 -B scripts/check_repo.py   # fixed snapshot, import closure, axiom profile, catalog and 0-stale audits
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py

# Full cross-repository history replay (optional locally; blocking on matching PRs, monthly schedule, and v* release tags before release-cache):
git clone https://github.com/FormalChem/FormalChem.git .lake/origin   # or set FORMALCHEM_ORIGIN
python3 -B scripts/check_repo.py --with-origin
```

`check_repo.py` runs standalone by default: it validates the fixed immutable snapshot
[`catalog/v05_origin_snapshot.json`](catalog/v05_origin_snapshot.json) (including its protected
digest anchors) together with all current audit records, with no `FormalChem/FormalChem`
checkout required, though it still requires this repository's complete local Git history. Full
cross-repository history replay against a full-history checkout of `FormalChem/FormalChem`
(auto-detected from `.lake/origin`, a sibling `../FormalChem`, or any path set via
`FORMALCHEM_ORIGIN`) runs only with `--with-origin`.
[`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml) triggers it via
`workflow_call`, on `pull_request` events touching `catalog/v05_*`,
`scripts/{audit,kernel,check_repo}.py`, or
`.github/workflows/{origin-replay,docs-and-release}.yml`, on the monthly `schedule`, and on
`workflow_dispatch`; on `v*` tag pushes,
[`docs-and-release.yml`](.github/workflows/docs-and-release.yml) calls it and blocks the
`release-cache` job (GitHub Release and `.olean` cache publication, not the Pages
documentation build) until the replay succeeds.
`lake build` compiles the default `Chemlib` target only.
The `lake lint` driver runs `batteries/runLinter` through the single import entry point
`Chemlib.LintAll` (`scripts/Chemlib/LintAll.lean`), which imports all 193 modules exactly
once; `check_repo.py` asserts that this entry point covers every module with no omissions,
extras, or cross-layer imports. The auxiliary `ChemlibLint` library is not part of
`defaultTargets`, so downstream consumers of `chemlib` pay no extra build cost.

---

## Governance and transparency

- [`GOVERNANCE.md`](GOVERNANCE.md) — roles, ownership, and the seven promotion criteria into the core.
- [`DECISION_MAKING.md`](DECISION_MAKING.md) — decision tiers, the Audited Scientific Catalog and Full Lean Public API stability surfaces, semantic-versioning (including pre-1.0 MINOR/PATCH rules and deprecation aliases), verification modes, and the axiom registry policy.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — how to contribute directly or promote from the open platform.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) — machine-checked dual-blind audit ledger (175 catalog entries / 3,338 registered theorems + 12 `Foundations.Premises` declarations), with full caveats, incremental watched-files freshness anchors, and direct links to upstream reviews in [`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md).
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) — the physical-premise ledger with non-vacuity witnesses (97 premise structures), with a Chinese mirror at [`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md).
- [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) and [`catalog/ai_index.json`](catalog/ai_index.json) — structured derivation-depth/reference metadata and the machine-readable AI-prover index.

## License

Apache-2.0. See [`LICENSE`](LICENSE). If you use `chemlib` in your research, please cite it
using the metadata in [`CITATION.cff`](CITATION.cff).

中文说明见 [`README.zh-CN.md`](README.zh-CN.md)。
