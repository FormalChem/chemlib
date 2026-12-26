# chemlib

[![Release](https://img.shields.io/badge/release-v0.30.0-blue)](CHANGELOG.md)
[![Lean](https://img.shields.io/badge/Lean-4.36.0-purple)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache--2.0-green)](LICENSE)
[![Audit](https://img.shields.io/badge/audit-425%2F425%20fresh-brightgreen)](docs/SEMANTIC_AUDIT.md)

**A strictly audited, machine-checked core library of chemistry in Lean 4.**

`chemlib` is the stable, downward-closed foundation of the FormalChem project: a curated
collection of definitions and theorems spanning theoretical, physical, computational, and
mathematical chemistry. Every declaration is kernel-checked by Lean, free of `sorry` and
non-standard axioms, and covered by independent dual-blind semantic review. It is built on
`mathlib` and depends on nothing below it, playing the role of `mathlib4`, `batteries`, and
`physlib` in the Lean ecosystem: a foundation downstream projects can import and trust.

[API documentation](https://formalchem.github.io/chemlib/) · [Blueprint & dependency graph](blueprint/README.md) · [Live Blueprint](https://formalchem.github.io/chemlib/blueprint/) · [FormalChem portal](https://formalchem.github.io/) · [Changelog](CHANGELOG.md) · [中文](README.zh-CN.md) · Apache-2.0 · Lean 4.36.0

## Installation and quick start

Add `chemlib` to your `lakefile.toml`:

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.30.0"
```

Fetch the prebuilt `mathlib` oleans with `lake exe cache get`. Prebuilt `chemlib` artifacts
can be installed with `lake exe chemlib-cache get`; [`scripts/get_cache.py`](scripts/get_cache.py)
provides offline verification and installation from a local archive.

Search the indexed catalog from the command line without building Lean:

```bash
python3 -B scripts/search_theorems.py --query compressibilityFactor --class EquationOfState
python3 -B scripts/search_theorems.py --domain Kinetics --premise PositiveConcentration --limit 10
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
| Lean 4 modules | **460** under `Chemlib/` (**438** non-barrel + **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **461** compiled modules |
| Catalog entries | **425** proved (**8,825** registered theorems; **5** retired entries) |
| Audited declarations | **8,837** (8,825 catalog theorems + 12 shared `Foundations.Premises` declarations) |
| Semantic audit verdicts | **275** `verified_faithful` (64.7%), **150** `verified_with_caveats` (35.3%), **0** `stale` |
| Witnessed premise structures | **143** |
| `sorry`, non-standard axioms, files over 800 lines | **0**, **0**, **0** |
| Bare `import Mathlib.Tactic` lines, domain bare-constant modules without `Premises` | **0**, **0** |

- **Core interfaces.** Twelve carrier-parameterized typeclasses unify chemistry model
  families: `ChemicalMixture`, `ThermodynamicPhase`, `ReactionNetworkSystem`,
  `QuantumHamiltonianSystem`, `QuantumHamiltonianSystemFamily`, `EquationOfState`,
  `CanonicalEnsemble`, `ActivatedRateLaw`, `AdsorptionIsotherm`, `StoichiometricSystem`,
  `LinearTransportLaw` (with `LinearFluxLaw`), and `ReversibleInterface`. Each fixes the
  minimal carrier data of a model family, proves generic theorems once, and instantiates
  named carriers that inherit them. The twelve interface groups span **275** strict class
  modules and supply **553** generic theorems, with **222** instances (**145** in
  pure-domain modules), **66.3%** pure-domain core-class adoption, **77.3%** direct
  consumer coverage, and **1–184** domain consumer modules each.
- **Shared premises.** [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  records physical state assumptions (positive temperature, pressure, volume, amount,
  concentration, and activity; fluid and solution states) through **13** premise
  structures and appears in the public signatures of **201** modules.
- **Dimensioned quantities.** `Chemlib.Foundations.Units` defines `Quantity d` indexed by
  rational SI dimensions, exact defining constants, and unit scales; `dim_eq` discharges
  dimension identities in **349** modules, and **359** modules declare **940** `chemlib_simp`
  rules (**1,003** chemistry simp rules tracked by `domain_simp_rules_total`, covering
  `chemlib_simp`, `chemlib_stoich_simp`, and `chemlib_thermo_simp`, plus **10**
  `chemlib_maxwell_simp` rules registered in `Chemlib/Meta/ChemTactics.lean`, for
  **1,013** across all four sets). **391** domain modules across **20/20**
  domains use `Quantity` in public theorem signatures — **98.2%** of the **398** domain
  modules (**404** `Quantity` modules in total), with **100%** domain `Quantity` coverage.
- **Domains.** All **22** domain directories expose an `All` barrel; `import Chemlib`
  re-exports all 22 barrels together with `Chemlib.Foundations.DimensionalLaws`. Proof
  automation includes `dim_eq`, `chemlib_simp`, `positivity` and `fun_prop` extensions,
  `chemlib_auto`, and the chemistry tactic stack (`Chemlib.Meta.DomainSimpSets`,
  `ChemTacticsCore`, `StoichTactics`, `ThermoTactics`, `UnitConvertTactics`,
  `MaxwellTactics`, `CRNTactics`) providing `chemlib_pos`, `chemlib_units`,
  `chemlib_simp_all`, `chemlib_stoich`, `chemlib_thermo`, `chemlib_convert`,
  `chemlib_bound`, `chemlib_maxwell`, and `chemlib_crn` across **331** non-`Meta`
  modules.
- **Theoretical-chemistry results.** The library proves unbounded self-adjoint Hamiltonians
  with full Kato–Rellich relative-bounded perturbation bounds, sector-dependent
  `QuantumHamiltonianSystemFamily` ionization gaps, radial Coulomb Hardy and relative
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
  similarity over a characteristic-zero field.

## Documentation and verification

- **Online API documentation**: [https://formalchem.github.io/chemlib/](https://formalchem.github.io/chemlib/).
- [`docs/API_MAP.md`](docs/API_MAP.md) ([中文](docs/zh-CN/API_MAP.md)) — import surfaces, core
  typeclasses, SI units, tactics, domain directory, and tutorials.
- [`docs/API_EVOLUTION.md`](docs/API_EVOLUTION.md)
  ([中文](docs/zh-CN/API_EVOLUTION.md)) — the `@[deprecated]` API lifecycle, zero-regression
  compatibility contract, and promotion rules.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)
  ([中文](docs/zh-CN/ASSUMPTION_LEDGER.md)) — every premise structure with its non-vacuity witness.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
  ([中文](docs/zh-CN/SEMANTIC_AUDIT.md)) — the dual-blind audit ledger with verdicts, caveats,
  and watched files.
- [`Examples/`](Examples/) — 14 compiled end-to-end tutorials; [`ChemlibTest/`](ChemlibTest/) — regression checks for public APIs (including `ChemTactics`, `V28NewAPIs`, `V29NewAPIs`, `V30NewAPIs`, and `V30Tactics`); [Blueprint portal](https://formalchem.github.io/chemlib/blueprint/); [`CHANGELOG.md`](CHANGELOG.md) — release history.

Verify a checkout locally:

```bash
lake build                         # compile the library with warnings as errors
lake lint                          # batteries/runLinter via Chemlib.LintAll
lake exe module-system             # verify all 461 compiled modules carry Lean 4.36 module data
python3 -B scripts/check_repo.py   # catalog, audit anchors, source policy, axioms, hygiene
```

`check_repo.py` runs standalone against the local Git history. Additional checks:
`python3 -B scripts/docs_build.py --check`, `python3 -B scripts/export_ai_index.py --check`,
`python3 -B scripts/build_blueprint.py --check`, `python3 -B scripts/architecture_metrics.py --check-v030`,
`python3 -B scripts/self_test_ci.py`, and `bash scripts/check_examples.sh`.
`python3 -B scripts/search_theorems.py --query <text>` searches the indexed catalog from the
command line without building Lean.

## Ecosystem, contributing, and citation

| Repository | Role |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Strictly audited, `mathlib`-grade core library (this repository) |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open research and incubation platform built on `chemlib` |
| [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | Research artifacts and experiments |

Contribution rules, promotion criteria, and review requirements are in
[`CONTRIBUTING.md`](CONTRIBUTING.md), [`GOVERNANCE.md`](GOVERNANCE.md), and
[`DECISION_MAKING.md`](DECISION_MAKING.md).

If you use `chemlib` in your research, cite it with [`CITATION.cff`](CITATION.cff):

```bibtex
@software{chemlib,
  title = {chemlib: A Strictly Audited, Machine-Checked Core Library of Chemistry in Lean 4},
  author = {Hu, Keqin and {FormalChem Contributors}},
  version = {0.30.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
