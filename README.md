# chemlib

[![Release](https://img.shields.io/badge/release-v0.39.0-blue)](CHANGELOG.md)
[![Lean](https://img.shields.io/badge/Lean-4.37.1-purple)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache--2.0-green)](LICENSE)
[![Audit](https://img.shields.io/badge/audit-462%2F462%20fresh-brightgreen)](docs/SEMANTIC_AUDIT.md)

**A strictly audited, machine-checked core library of chemistry in Lean 4.**

`chemlib` is the stable, downward-closed foundation of the FormalChem project: a curated
collection of definitions and theorems spanning theoretical, physical, computational, and
mathematical chemistry. Every declaration is kernel-checked by Lean, free of `sorry` and
non-standard axioms, and covered by independent dual-blind semantic review. It is built on
`mathlib` and depends on nothing below it, playing the role of `mathlib4`, `batteries`, and
`physlib` in the Lean ecosystem: a foundation downstream projects can import and trust.

[API documentation](https://formalchem.github.io/chemlib/) · [Blueprint & dependency graph](blueprint/README.md) · [Live Blueprint](https://formalchem.github.io/chemlib/blueprint/) · [FormalChem portal](https://formalchem.github.io/) · [Changelog](CHANGELOG.md) · [中文](README.zh-CN.md) · Apache-2.0 · Lean 4.37.1

## Installation and quick start

Add `chemlib` to your `lakefile.toml`:

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.39.0"
```

Fetch the prebuilt `mathlib` oleans with `lake exe cache get`. Prebuilt `chemlib` artifacts
can be installed with `lake exe chemlib-cache get`; [`scripts/get_cache.py`](scripts/get_cache.py)
provides offline verification and installation from a local archive.

Search the indexed catalog from the command line without building Lean:

```bash
python3 -B scripts/search_theorems.py --query compressibilityFactor --class EquationOfState
python3 -B scripts/search_theorems.py --domain Kinetics --premise PositiveConcentration --limit 10
python3 -B scripts/search_theorems.py --type "IsSelfAdjointOp |- _ = _" --limit 5
```

```lean
import Chemlib.Thermodynamics.EquationOfStateInterface
import Chemlib.SurfaceAndCatalysis.IsothermInterface
import Chemlib.Foundations.Premises
import Chemlib.Foundations.Units

open Chemlib.Foundations.Units
open Chemlib.Foundations.Premises
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass

-- Dimensioned SI constants carry machine-checked positivity.
example : 0 < gasConstant.value := gasConstant_pos

-- Every equation of state inherits the generic compressibility laws.
example {α : Type*} [EquationOfState α] (m : α) (t : PositiveTemperature)
    (v : PositiveVolume) (hv : EquationOfState.minVolume m < v.V)
    (hp : 0 < EquationOfState.pressure m t.T v.V) :
    0 < compressibilityFactor m t.T v.V :=
  compressibilityFactor_pos_of_positivePressure m t v hv hp

-- Every adsorption isotherm inherits the generic coverage bounds.
example {α : Type*} [AdsorptionIsotherm α] (m : α) (q : PositivePressure) :
    AdsorptionIsotherm.coverage m q.P ∈ Set.Icc (0 : ℝ) 1 :=
  coverage_mem_Icc_of_positivePressure m q
```

## Library overview

| Metric | Value |
|---|---:|
| Lean 4 files | **504** under `Chemlib/` (**482** non-barrel modules + **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **505** compiled modules |
| Catalog entries | **462** proved (**9,376** registered theorems; **4** `retired_entries` in `formalization.yaml`, **13** historical retired-entry audit records in the ledger) |
| Audited declarations | **9,403** (9,376 catalog theorems + 27 shared `Foundations.Premises` declarations) |
| Semantic audit verdicts | **272** `verified_faithful` (58.9%), **190** `verified_with_caveats` (41.1%), **0** `stale` |
| Kernel theorems / witnesses | **11,857** kernel theorems plus **108** separate `*_nonempty` witnesses (median proof length **4** lines, `<= 2`-line share **29.08%**) |
| Witnessed premise structures | **121** |
| `sorry`, non-standard axioms, files over 800 lines | **0**, **0**, **0** |
| Bare `import Mathlib.Tactic` lines, domain bare-constant modules without `Premises` | **0**, **0** |

- **Core interfaces.** Eleven kernel-admitted carrier-parameterized typeclasses unify
  chemistry model families: `ChemicalMixture`, `ThermodynamicPhase`,
  `ReactionNetworkSystem`, `QuantumHamiltonianSystem`, `EquationOfState`,
  `CanonicalEnsemble`, `ActivatedRateLaw`, `AdsorptionIsotherm`, `StoichiometricSystem`,
  `LinearTransportLaw`, and `ReversibleInterface`. Each fixes the minimal carrier data
  of a model family, proves generic theorems once, and instantiates named carriers that
  inherit them. Admission is verified through the Lean kernel `Expr.getUsedConstants`
  dependency graph: each class has at least three distinct non-trivial data carriers
  (7–22 observed) and at least two external proof-term consumer modules (9–44 observed).
  The former `DynamicalFlowSystem`, `MolecularStructureSystem`, and `LinearFluxLaw`
  interfaces are plain structures (`DynamicalFlow`, `MolecularStructure`,
  `LinearFluxLaw`).
- **Shared premises.** [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  records physical state assumptions (positive temperature, pressure, volume, amount,
  concentration, and activity; fluid and solution states) through **13** premise
  structures (**27** audited shared declarations); the library declares **121** witnessed
  premise structures in total.
- **Dimensioned quantities.** `Chemlib.Foundations.Units` defines `Quantity d` indexed by
  rational SI dimensions over the seven-element `Fintype BaseDimension`, exact defining
  constants, unit scales, rational `qpow` and dimensionless `rpow` powers, and `exp`/`log`
  on dimensionless quantities; `Chemlib.Foundations.UnitSystems` provides `UnitScale`,
  `dimScale`, `toUnits`/`ofUnits`, `reactionQuotient`, and `HasQuantityDerivAt`;
  `Chemlib.Foundations.QuantityBridge` provides the ten `Premises.*.toQuantity` projections
  and dimensionless-reading invariance lemmas. `Chemlib.Meta` provides the `dim_eq`,
  `dim_check`, `unit_convert`, `chemlib_simp`, `positivity`, and `fun_prop` extensions.
  See [`docs/DIMENSIONAL_COVERAGE.md`](docs/DIMENSIONAL_COVERAGE.md) for the full
  dimensional algebra, semantic coverage ledger, and `chemlib-physlib-bridge` interop
  architecture.
- **Cross-domain abstractions and automation.** Nine `Chemlib.Foundations` modules
  (`LegendreDuality`, `ConjugatePotential`, `ExtensiveHomogeneity`, `OnsagerResponse`,
  `ReversibleGenerator`, `RitzVariational`, `EntropyVariational`, `DissipativeChannel`,
  `FluxContinuity`) define low-layer duality, response, variational, dissipative, and
  balance abstractions, with six substantive `Chemlib.Bridges` instantiations
  (`LegendreMaxwellBridge`, `EulerGibbsDuhemBridge`, `ResponseSpectrumBridge`,
  `VariationalBridge`, `DissipativeChannelBridge`, `FluxContinuityBridge`). Opt-in
  `Chemlib.Meta` automation adds fifteen low-layer `@[positivity]` extensions in
  `PositivityPremises` (imported through `Chemlib.Meta.Basic`, reaching **431** modules
  transitively), ten class-projection `@[positivity]` extensions in `PositivityClasses`,
  twenty `@[gcongr]` rules in `GcongrClasses`, eleven `@[fun_prop]` rules in
  `FunPropClasses`, the `chemlib_legendre_simp`, `chemlib_euler_simp`,
  `chemlib_balance_simp`, and `chemlib_variational_simp` attributes, and the
  `chemlib_legendre`, `chemlib_euler`, `chemlib_dissip`, `chemlib_balance`, and
  `chemlib_abstraction_simp` tactics without changing the global `@[simp]` set.
- **Continuum quantum chemistry and dynamics.** Seventeen pure-Mathlib `v4.37.1`
  `Chemlib.QuantumChemistry/Continuum` modules port 47 zero-`TauCeti` `FormalChem-PDE`
  contracts: `ClosedSemiboundedForm` (closed semibounded forms and the Friedrichs
  associated self-adjoint operator), `ManyBodyConfig`, `ManyBodySobolevH1`,
  `ManyBodyAntisymmetric`, `ManyBodySobolevL6`, `CoulombHardy3D`,
  `ManyBodyQuadraticForm`, `ManyBodyHamiltonian`, `EssentialSpectrumWeyl` (Weyl
  singular-sequence essential spectrum, weak-compact perturbation invariance, and an
  explicit `ℓ²(ℕ)` witness), `InfiniteMinMax`, `OperatorSpectralBridge`,
  `AbstractTwoStateHK`, `HohenbergKohnContinuum` (UCP-conditional uniqueness under an
  explicit `HasUniqueContinuation` hypothesis), `DualPairingFenchel`,
  `LevyLiebFunctional`, `FermionicRepresentability` (constructive Coleman ensembles and
  explicit Harriman orbitals), and `HellmannFeynmanVirial`. Four
  `Chemlib.Dynamics/Continuum` modules add `C0Semigroup`, `HeatKernelSemigroup`,
  `SpectralGapConvergence`, and `SmoluchowskiEntropy`. All 21 modules import only
  Mathlib and existing `Chemlib` modules, with zero extra dependencies and zero `TauCeti`
  imports. The 21 continuum catalog entries span **24** `.lean` files: **20** under
  `Chemlib/QuantumChemistry/Continuum` (the 17 modules above plus the three helper splits
  `ManyBodyQuadraticFormCore`, `HohenbergKohnContinuumHelpers`, and `HohenbergKohnPairing`)
  and **4** under `Chemlib/Dynamics/Continuum`. In `v0.39.0`, `LevyLiebFunctional` proves
  `liebFunctional_convex` and `liebFunctional_weak_lsc` on the convex effective domain
  `liebEffectiveDomain`, and `L2As`/`H1As` are `def` wrappers inheriting Mathlib Hilbert
  structures.
- **Domains.** All **22** domain directories expose an `All` barrel; `import Chemlib`
  re-exports all 22 barrels (including `Chemlib.Bridges.DimensionalLaws` through the
  `Bridges` barrel). Proof
  automation includes `dim_eq`, `chemlib_simp`, `positivity` and `fun_prop` extensions,
  `chemlib_auto`, and the chemistry tactic stack (`Chemlib.Meta.DomainSimpSets`,
  `Chemlib.Meta.Basic`, `StoichTactics`, `ThermoTactics`, `UnitConvertTactics`,
  `MaxwellTactics`, `CRNTactics`, `PotentialTactics`, `ResponseTactics`,
  `BalanceTactics`, `AbstractionSimpSets`) providing `chemlib_pos`, `chemlib_units`,
  `chemlib_simp_all`, `chemlib_stoich`, `chemlib_thermo`, `chemlib_convert`,
  `chemlib_bound`, `dim_check`, `unit_convert`, `chemlib_maxwell`, `chemlib_crn`,
  `chemlib_interval`, `chemlib_legendre`, `chemlib_euler`, `chemlib_dissip`,
  `chemlib_balance`, and `chemlib_abstraction_simp`. Four of
  these — `chemlib_crn`, `chemlib_maxwell`, `chemlib_convert`, and `chemlib_interval` —
  are genuine `TacticM`/`MetaM` decision procedures deployed in real `Chemlib/`
  theorems; the `v0.37.0` abstraction tactics are `macro_rules` wrappers, and
  `chemlib_maxwell` consumes an explicit `ContDiffAt ℝ 2` `SliceC2` witness
  and derives mixed-partial symmetry through `MaxwellRelations.mixedPartials_commute`.
- **Architecture and audit.** `Foundations` has zero reverse domain imports and zero
  transitive `MeasureTheory`/`Analysis.Fourier` imports; all **58/58** core modules
  (**28** `Foundations`, **11** `Composition`, **19** `Structure`) are `MeasureTheory`-
  and `Fourier`-free (`CoulsonFormula` and `Structure.All` are the explicit
  barrel/integral exception). `scripts/architecture_metrics.py --check` enforces the
  permanent gates: **11** admitted core classes with zero empty-field carriers, zero
  forwarding stubs, zero reverse imports, zero overlays, and zero layering leaks from the
  Lean kernel dependency graph (G10); zero `ModelAssumptions` in the kernel type index and
  source/catalog (G1, G2); zero unwhitelisted `*Core` (G4), `*Quantity` (G5), and `*Instances` (G6)
  modules; the dimensional-module whitelist (G7); zero same-file namespace reopens (G8);
  and exactly one `## Physical Scope` heading in every non-barrel module (G11,
  **482/482**). `scripts/self_test_ci.py` runs deterministic negative fixtures for these
  gates, version parity, linter-bypass patterns, shard digests, and API baseline checks.
  All **462** catalog entries carry fresh post-`v4.37.1` dual-blind audits (**272**
  `verified_faithful`, **190** `verified_with_caveats`, **0** `stale`) with **0 / 462**
  active entries relying on carried baseline records; 17 entries (14 Continuum entries and
  3 Onsager response entries) were re-anchored at
  `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` for `v0.39.0`, 21 new continuum quantum
  chemistry and dynamics entries were audited dual-blind for `v0.38.0`, 22 new abstraction
  and automation entries were audited dual-blind at
  `64ddbc94c44fd4bf22560809104e6a245adfe9eb` for `v0.37.0` (392 entries re-anchored at the
  same commit), and 11 dimensional units interop entries were re-audited dual-blind at
  `73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8` for `v0.36.0`; superseded ledger records are
  preserved in eight chronological archive shards under `docs/audit_archive/` (each below
  2 MB). `scripts/api_compat.py` enforces the public API baseline
  (`catalog/api_baseline.json.gz`, stamped `v0.39.0`: **18,110** public declarations and
  **146** public global `@[simp]` FQNs) and fails closed on a missing baseline, a missing
  `global_simp_declarations` list, or a removed global `@[simp]` entry; the `v0.39.0` tree
  exposes **18,110** public declarations (**24,434** kernel type-index declarations) and
  **146** public global `@[simp]` FQNs (**0** removed, **0** changed, **1,272** added
  relative to the `v0.34.0` baseline of **16,838** declarations; the earlier regex count
  of **147** included one `private` theorem at `Chemlib/Structure/SachsTheorem/Basic.lean:159`).
  `v0.34.0` upgrades the
  toolchain to Lean `v4.37.1` (Mathlib `v4.37.1`), removes the legacy
  `Chemlib/Megatheorems/` layer, and standardizes `## Physical Scope` headings across all
  **482** non-barrel modules. This
  is a pre-`v1.0.0` candidate: human domain-chemist review of the catalog precedes the
  `v1.0.0` freeze.
- **Theoretical-chemistry results.** The library proves unbounded self-adjoint Hamiltonians
  with full Kato–Rellich relative-bounded perturbation bounds, sector-indexed
  `QuantumHamiltonianSystem` ionization gaps, radial Coulomb Hardy and relative
  bounds, finite-basis Hartree–Fock existence, orthogonal symmetry actions on molecular
  wavefunctions, the hydrogenic radial spectrum with exact nuclear charge `Z`, one- and
  multi-dimensional finite-range lattice thermodynamic limits with cubical tiling, 2D
  Peierls contours and square-lattice Ising DLR coexistence, the deficiency-zero theorem
  and directed Kirchhoff Matrix-Tree stationary laws, real and negative-exponent
  `ReactionNetworkR` kinetics, Carathéodory integral trajectories with positive
  invariance, reaction–diffusion dissipation and Turing criteria, sharp 1D and box
  Neumann Poincaré inequalities, m-step unicyclic catalytic turnover, NRTL/Wilson/TPD
  excess-Gibbs phase equilibrium, unconstrained EC/VH/VT Tafel observers,
  general-dimension force and torque equivariance, and nilpotent coupled-cluster BCH
  similarity over a characteristic-zero field, self-adjointness of the free Laplacian
  on `H²(ℝ^d)` and Kato's (1951) unconditional self-adjointness of the three-dimensional
  Coulomb Hamiltonian `−Δ − Z/|x|` on `H²(ℝ³)`, 3D molecular point-group and fermionic
  `L²(ℝ^{3N})` invariance, Picard–Lindelöf local/global positive-invariant mass-action
  flows with forward-semiflow LaSalle invariance, weighted real `H¹(ℝ^d)` Lax–Milgram
  weak reaction–diffusion estimates with implicit Euler dissipation, and Carathéodory
  `≤ n` phase Gibbs lower convex hulls with reduced-space Hahn–Banach common-tangent
  hyperplanes. The continuum modules add closed semibounded forms and Friedrichs operators,
  many-body Sobolev and Coulomb Hardy bounds, essential spectra by singular Weyl
  sequences, continuum Hohenberg–Kohn stability (UCP-conditional), Levy–Lieb and Lieb
  density functionals, Coleman/Harriman representability, Hellmann–Feynman/virial
  identities, contraction semigroups, heat-kernel estimates, spectral-gap decay, and
  Smoluchowski entropy dissipation.

## Documentation and verification

- **Online API documentation**: [https://formalchem.github.io/chemlib/](https://formalchem.github.io/chemlib/).
- [`docs/API_MAP.md`](docs/API_MAP.md) ([中文](docs/zh-CN/API_MAP.md)) — import surfaces, core
  typeclasses, SI units, tactics, domain directory, and tutorials.
- [`docs/API_EVOLUTION.md`](docs/API_EVOLUTION.md)
  ([中文](docs/zh-CN/API_EVOLUTION.md)) — the pre-1.0 lockstep breaking-change and audit
  policy, release verification contract, and promotion rules.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)
  ([中文](docs/zh-CN/ASSUMPTION_LEDGER.md)) — every premise structure with its non-vacuity witness.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
  ([中文](docs/zh-CN/SEMANTIC_AUDIT.md)) — the dual-blind audit ledger with verdicts, caveats,
  and watched files.
- [`docs/DIMENSIONAL_COVERAGE.md`](docs/DIMENSIONAL_COVERAGE.md) — the seven-dimensional
  SI/ISQ dimensional algebra, semantic coverage ledger, and `chemlib-physlib-bridge`
  interoperability architecture.
- [`Examples/`](Examples/) — 14 compiled end-to-end tutorials; [`ChemlibTest/`](ChemlibTest/) — regression checks for public APIs (including `Automation`, `ChemTactics`, `CoreAPIRegression`, `ElectroSurfaceAPIs`, `FoundationsBridgesAPIs`, `PolymerBioMaterialsAPIs`, `QuantumStatMechAPIs`, `TacticsCRN`, `TacticsCore`, `TacticsMaxwell`, `TacticsUnits`, `ThermoKineticsAPIs`, `Typeclasses`, `UnitsAndPremises`, `UnitsInteropV36`, `AbstractionsBalance`, `AbstractionsPotential`, `AbstractionsResponse`, `AbstractionsVariational`, `AutomationDensity`, `ContinuumDFT`, `ContinuumManyBody`, `ContinuumSemigroups`, and `ContinuumSpectrum`); [Blueprint portal](https://formalchem.github.io/chemlib/blueprint/); [`CHANGELOG.md`](CHANGELOG.md) — release history.

Verify a checkout locally:

```bash
lake build                         # compile the library (strict warnings enforced in CI)
lake lint                          # batteries/runLinter via Chemlib.LintAll
lake test                          # run the ChemlibTest executable test driver
lake exe module-system             # verify all 505 compiled modules carry Lean 4.37 module data
python3 -B scripts/check_repo.py   # catalog, audit anchors, source policy, axioms, hygiene
```

`check_repo.py` runs standalone against the local Git history. Additional checks:
`python3 -B scripts/docs_build.py --check`, `python3 -B scripts/export_ai_index.py --check`,
`python3 -B scripts/build_blueprint.py --check`, `python3 -B scripts/architecture_metrics.py --check`,
`python3 -B scripts/self_test_ci.py`, `python3 -B scripts/api_compat.py --mode report`,
`bash scripts/check_examples.sh`, and `bash scripts/check_tests.sh`.
`python3 -B scripts/search_theorems.py --query <text>` and `--type <pattern>` search the
indexed catalog and pure-AST declaration type index from the command line without building Lean.

## Ecosystem, contributing, and citation

| Repository | Role |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Strictly audited, `mathlib`-grade core library (this repository) |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open research and incubation platform built on `chemlib` |
| [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | Research artifacts and experiments |

Contribution rules, promotion criteria, and review requirements are in
[`CONTRIBUTING.md`](CONTRIBUTING.md), [`GOVERNANCE.md`](GOVERNANCE.md),
[`DECISION_MAKING.md`](DECISION_MAKING.md), and [`SECURITY.md`](SECURITY.md).

If you use `chemlib` in your research, cite it with [`CITATION.cff`](CITATION.cff):

```bibtex
@software{chemlib,
  title = {chemlib: A Strictly Audited, Machine-Checked Core Library of Chemistry in Lean 4},
  author = {Hu, Keqin and {FormalChem Contributors}},
  version = {0.39.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
