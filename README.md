# chemlib

**A strictly audited, machine-checked core library of chemistry in Lean 4.**

`chemlib` is the stable, downward-closed foundation of the FormalChem project: a lean,
reusable set of definitions and theorems spanning theoretical, physical, computational,
and mathematical chemistry. All 142 catalog entries (2,799 registered theorems) and the
shared `Chemlib.Foundations.Premises` infrastructure module (12 declarations) are
kernel-checked by Lean and covered by independent dual-blind semantic reviews. It is
built on `mathlib` and depends on nothing below it.
Its role mirrors `mathlib4` in the Lean ecosystem, alongside `CSLib` and `Physlib`:
a curated layer that downstream work can import and trust.

The open, high-throughput research and incubation platform that builds on top of `chemlib`
lives in a separate repository, [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem).
See [Two-repository architecture](#two-repository-architecture) below.

---

## What is in this release (`v0.10.0`)

Every figure below is reproducible from a clean checkout with the commands in
[Build and verify](#build-and-verify); none is a forecast.

- **152 strictly audited Lean 4 modules** across **21 scientific domains**.
- **142 proved catalog entries** registered in [`formalization.yaml`](formalization.yaml),
  plus the shared infrastructure module `Chemlib.Foundations.Premises` (12 declarations).
- **No `sorry` and no axioms** beyond the three Lean/`mathlib` standard axioms
  `[propext, Classical.choice, Quot.sound]`, verified per declaration by
  [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh).
- **Zero warnings** building under `weak.linter.mathlibStandardSet = true` together with
  `warningAsError = true`.
- **Zero diagnostics** under `lake lint` (`batteries/runLinter`, driven through the single
  import entry point `Chemlib.LintAll`).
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
  documentation for all 152 modules.
- **Major caveat elimination and theorem generalizations (`v0.10.0`)**: 31 core modules were
  upgraded (+76 net registered theorems; 30 entries promoted from `verified_with_caveats` to
  `verified_faithful`), cutting `verified_with_caveats` nearly in half (**62 → 32**) while
  raising `verified_faithful` to **110 / 142 (77.5%)**:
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
- **100% dual-blind semantic audit coverage**: all 142 catalog entries (2,799 registered
  theorems) plus the `Foundations.Premises` infrastructure module (12 declarations) — 2,811
  audited declarations in total — carry a current, independent heterogeneous dual-blind
  review in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md): **110**
  `verified_faithful`, **32** `verified_with_caveats`, **0** `needs_revision`, and **0**
  `stale`. All 32 remaining `verified_with_caveats` entries carry structured Schema v2 `caveats`.
  The `v0.10.0` records are anchored to `4e6c6f4b`; earlier records link directly
  to their pinned upstream narrative reviews and recorded caveats in
  [`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md).

Physical idealizations are never hidden in prose: every premise-bearing structure carries a
same-file non-vacuity witness and a five-point `## ModelAssumptions` docstring, catalogued in
[`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md).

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
| **Pinned revision** | `rev = "v0.10.0"` |
| **Reservoir scope (future)** | once `@FormalChem/chemlib` is indexed, `scope = "FormalChem"` also resolves it |

> Reservoir's daily crawler indexes a public, non-fork, OSI-licensed repository that has a
> root `lakefile.toml` and `lake-manifest.json` and at least two GitHub stars. Tag publication
> and downstream use do not wait on indexing — pin the Git URL and tag until the
> [`@FormalChem/chemlib`](https://reservoir.lean-lang.org/packages/@FormalChem/chemlib) page is live.
For now, pin the Git URL and `rev = "v0.10.0"`, and reuse the precompiled build artifacts
with [`scripts/get_cache.py`](scripts/get_cache.py) instead of rebuilding from source.
Indexing by the Reservoir crawler is still pending and is not assumed below.

### Minimal `lakefile.toml`

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.10.0"

[[lean_lib]]
name = "MyProject"
```

Once `@FormalChem/chemlib` is indexed by Reservoir, the dependency may instead be written as:

```toml
[[require]]
name = "chemlib"
scope = "FormalChem"
version = "0.10.0"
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

---

## Build and verify

```bash
git clone https://github.com/FormalChem/chemlib.git
cd chemlib
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build                         # builds the 152 Chemlib modules, zero warnings
lake lint                          # batteries/runLinter via Chemlib.LintAll, zero diagnostics

# Reuse precompiled Chemlib oleans from the matching GitHub Release (optional):
python3 -B scripts/get_cache.py     # fetch and verify; supports --from-dir and --verify-only

# Build the doc-gen4 API documentation locally:
cd docs/build && lake exe cache get && lake build chemlib/ChemlibLint:docs

# Full repository, axiom, migration-replay, assumption-ledger, and CI fault-injection checks:
python3 -B -m pip install pyyaml
git clone https://github.com/FormalChem/FormalChem.git .lake/origin
python3 -B scripts/check_repo.py   # import closure, axiom profile, catalog and 0-stale audit replay
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py
```

`check_repo.py` replays the `v0.5.0` migration against a full-history checkout of
`FormalChem/FormalChem` (either `.lake/origin`, a sibling `../FormalChem`, or any path
set via `FORMALCHEM_ORIGIN`). `lake build` compiles the default `Chemlib` target only.
The `lake lint` driver runs `batteries/runLinter` through the single import entry point
`Chemlib.LintAll` (`scripts/Chemlib/LintAll.lean`), which imports all 152 modules exactly
once; `check_repo.py` asserts that this entry point covers every module with no omissions,
extras, or cross-layer imports. The auxiliary `ChemlibLint` library is not part of
`defaultTargets`, so downstream consumers of `chemlib` pay no extra build cost.

---

## Governance and transparency

- [`GOVERNANCE.md`](GOVERNANCE.md) — roles, ownership, and the seven promotion criteria into the core.
- [`DECISION_MAKING.md`](DECISION_MAKING.md) — decision tiers, API stability, semantic-versioning, and the axiom registry policy.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — how to contribute directly or promote from the open platform.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) — machine-checked dual-blind audit ledger (142 catalog entries / 2,723 registered theorems + 12 `Foundations.Premises` declarations), with full caveats and direct links to upstream reviews in [`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md).
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) — the physical-premise ledger with non-vacuity witnesses.

## License

Apache-2.0. See [`LICENSE`](LICENSE). If you use `chemlib` in your research, please cite it
using the metadata in [`CITATION.cff`](CITATION.cff).

中文说明见 [`README.zh-CN.md`](README.zh-CN.md)。
