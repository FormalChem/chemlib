# chemlib

[![Release](https://img.shields.io/badge/release-v0.31.0-blue)](CHANGELOG.md)
[![Lean](https://img.shields.io/badge/Lean-4.36.0-purple)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache--2.0-green)](LICENSE)
[![Audit](https://img.shields.io/badge/audit-424%2F424%20fresh-brightgreen)](docs/SEMANTIC_AUDIT.md)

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
rev = "v0.31.0"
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
| Lean 4 modules | **472** under `Chemlib/` (**450** non-barrel + **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **473** compiled modules |
| Catalog entries | **424** proved (**9,310** registered theorems; **5** retired entries) |
| Audited declarations | **9,322** (9,310 catalog theorems + 12 shared `Foundations.Premises` declarations) |
| Semantic audit verdicts | **270** `verified_faithful` (63.7%), **154** `verified_with_caveats` (36.3%), **0** `stale` |
| Witnessed premise structures | **143** |
| `sorry`, non-standard axioms, files over 800 lines | **0**, **0**, **0** |
| Bare `import Mathlib.Tactic` lines, domain bare-constant modules without `Premises` | **0**, **0** |

- **Core interfaces.** Fourteen carrier-parameterized typeclasses unify chemistry model
  families: `ChemicalMixture`, `ThermodynamicPhase`, `ReactionNetworkSystem`,
  `QuantumHamiltonianSystem`, `QuantumHamiltonianSystemFamily`, `EquationOfState`,
  `CanonicalEnsemble`, `ActivatedRateLaw`, `AdsorptionIsotherm`, `StoichiometricSystem`,
  `LinearTransportLaw` (with `LinearFluxLaw`), `ReversibleInterface`,
  `DynamicalFlowSystem`, and `MolecularStructureSystem`. Each fixes the minimal carrier
  data of a model family, proves generic theorems once, and instantiates named carriers
  that inherit them. The fourteen interface groups span **397** strict class modules and
  supply **687** generic theorems, with **263** instances (**249** in pure-domain
  modules, **13** foundational base instances, **0** external adapter instances, **0**
  vacuous instances), **100.00%** pure-domain core-class adoption, **99.20%** direct
  consumer coverage (**371/374** pure-domain modules with real body-reference consumers;
  **0** non-terminal unconsumed modules and **6** audited terminal leaves), and **1–196**
  domain consumer modules each.
- **Shared premises.** [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  records physical state assumptions (positive temperature, pressure, volume, amount,
  concentration, and activity; fluid and solution states) through **13** premise
  structures and appears in the public signatures of **202** modules.
- **Dimensioned quantities.** `Chemlib.Foundations.Units` defines `Quantity d` indexed by
  rational SI dimensions, exact defining constants, and unit scales; `dim_eq` discharges
  dimension identities in **343** modules, and **353** modules declare **940** `chemlib_simp`
  rules (**1,003** chemistry simp rules tracked by `domain_simp_rules_total`, covering
  `chemlib_simp`, `chemlib_stoich_simp`, and `chemlib_thermo_simp`, plus **10**
  `chemlib_maxwell_simp` rules registered in `Chemlib/Meta/ChemTactics.lean`, for
  **1,013** across all four sets). **390** domain modules across **20/20**
  domains use `Quantity` in public theorem signatures — **95.1%** of the **410** domain
  modules (**403** `Quantity` modules in total), with **100%** domain `Quantity` coverage.
- **Domains.** All **22** domain directories expose an `All` barrel; `import Chemlib`
  re-exports all 22 barrels together with `Chemlib.Foundations.DimensionalLaws`. Proof
  automation includes `dim_eq`, `chemlib_simp`, `positivity` and `fun_prop` extensions,
  `chemlib_auto`, and the chemistry tactic stack (`Chemlib.Meta.DomainSimpSets`,
  `ChemTacticsCore`, `StoichTactics`, `ThermoTactics`, `UnitConvertTactics`,
  `MaxwellTactics`, `CRNTactics`) providing `chemlib_pos`, `chemlib_units`,
  `chemlib_simp_all`, `chemlib_stoich`, `chemlib_thermo`, `chemlib_convert`,
  `chemlib_bound`, `chemlib_maxwell`, `chemlib_crn`, and `chemlib_interval` across
  **334** non-`Meta` modules. Four of these — `chemlib_crn` (**22** theorems / **11**
  modules), `chemlib_maxwell` (**22** / **10**), `chemlib_convert` (**23** / **11**),
  and `chemlib_interval` (**21** / **10**) — are genuine `TacticM`/`MetaM` decision
  procedures deployed in real `Chemlib/` theorems.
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
  similarity over a characteristic-zero field, self-adjointness of the free Laplacian
  on `H²(ℝ^d)` and Kato's (1951) unconditional self-adjointness of the three-dimensional
  Coulomb Hamiltonian `−Δ − Z/|x|` on `H²(ℝ³)`, 3D molecular point-group and fermionic
  `L²(ℝ^{3N})` invariance, Picard–Lindelöf local/global positive-invariant mass-action
  flows with forward-semiflow LaSalle invariance, weighted real `H¹(ℝ^d)` Lax–Milgram
  weak reaction–diffusion estimates with implicit Euler dissipation, and Carathéodory
  `≤ n` phase Gibbs lower convex hulls with reduced-space Hahn–Banach common-tangent
  hyperplanes.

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
- [`Examples/`](Examples/) — 14 compiled end-to-end tutorials; [`ChemlibTest/`](ChemlibTest/) — regression checks for public APIs (including `ChemTactics`, `V28NewAPIs`, `V29NewAPIs`, `V30NewAPIs`, `V30Tactics`, `V31TacticsCRN`, `V31TacticsMaxwell`, and `V31TacticsUnits`); [Blueprint portal](https://formalchem.github.io/chemlib/blueprint/); [`CHANGELOG.md`](CHANGELOG.md) — release history.

Verify a checkout locally:

```bash
lake build                         # compile the library with warnings as errors
lake lint                          # batteries/runLinter via Chemlib.LintAll
lake exe module-system             # verify all 473 compiled modules carry Lean 4.36 module data
python3 -B scripts/check_repo.py   # catalog, audit anchors, source policy, axioms, hygiene
```

`check_repo.py` runs standalone against the local Git history. Additional checks:
`python3 -B scripts/docs_build.py --check`, `python3 -B scripts/export_ai_index.py --check`,
`python3 -B scripts/build_blueprint.py --check`, `python3 -B scripts/architecture_metrics.py --check-v031`,
`python3 -B scripts/self_test_ci.py`, and `bash scripts/check_examples.sh`.
`python3 -B scripts/search_theorems.py --query <text>` and `--type <pattern>` search the
indexed catalog and pure-AST declaration type index from the command line without building Lean.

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
  version = {0.31.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
