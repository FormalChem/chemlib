# Contributing to chemlib

`chemlib` is an independent, kernel-verified Lean 4 library of chemistry foundations, built on
`mathlib` only and importing nothing below it. The current library contains **454 Lean 4
files** under `Chemlib/` (**432** non-barrel modules plus **22** domain `All.lean` barrels) and
the root `Chemlib.lean`, giving **455** compiled modules, composed of:

- **419 active proved catalog entries** registered in [`formalization.yaml`](formalization.yaml)
  (**9,116 kernel-verified theorems**; plus **13** retired entries). Those entries cover **428
  `.lean` files**: 418 single-file entries plus one directory entry,
  [`Chemlib/Electrochemistry/TafelIdentifiability`](Chemlib/Electrochemistry/TafelIdentifiability),
  which contains 11 modules (including `UnconstrainedObserver.lean`, separately registered as
  `CORE-ECHEM-04`).
- **22 domain aggregate entry points**, one `All.lean` barrel per scientific domain
  (`Chemlib/<Domain>/All.lean`, including `Chemlib/Meta/All.lean`; `Foundations/All.lean`
  intentionally excludes the cross-domain `DimensionalLaws` module). The root module
  [`Chemlib.lean`](Chemlib.lean) imports all 22 domain barrels (which include
  `Chemlib.Bridges.DimensionalLaws` through the `Bridges` barrel).
- **1 shared infrastructure module**,
  [`Chemlib/Foundations/Premises.lean`](Chemlib/Foundations/Premises.lean) (**27** audited shared
  declarations: 13 positive-state and thermodynamic premise structures plus their 14 non-vacuity
  witnesses; the file is also registered as catalog entry `CORE-FOUND-14`).
- **4 uncataloged `Chemlib/Meta/` support modules** (`Chemlib/Meta/ChemTactics.lean`,
  `Chemlib/Meta/DimEq.lean`, `Chemlib/Meta/DomainSimpSets.lean`,
  `Chemlib/Meta/SimpSets.lean`; the remaining 14 `Chemlib/Meta/` catalog entries are included in
  the catalog-entry `.lean` files above, giving `428 + 4 = 432` non-barrel modules under
  `Chemlib/`, plus 22 barrels and `Chemlib.lean`).

Every source uses the Lean 4.37 `module` system with `public import` re-exports;
`lake exe module-system` verifies that all **455** compiled `.olean` files carry
`ModuleData.isModule = true`. Every declaration is free of `sorry` and `admit` and checks under
the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The bar is integrity, not credentials: a precise statement with explicit assumptions,
kernel-checked and independently reviewed. Human researchers, Lean formalizers, and AI-assisted
contributors are held to the same standard, with no shortcuts around CI or review.

Read [`GOVERNANCE.md`](GOVERNANCE.md) for project roles, ownership, and the seven promotion
criteria; [`DECISION_MAKING.md`](DECISION_MAKING.md) for decision tiers, review requirements, and
merge authority; and [`CODE_OF_CONDUCT.md`](https://github.com/FormalChem/.github/blob/main/CODE_OF_CONDUCT.md) for participation expectations.

## Contributor and maintainer responsibilities

### External contributors

An external contributor prepares a clean module and a clear pull request. You are responsible for:

- **A clean Lean 4 module.** Follow the repository style and constraints: start each source with
  `module` and use `public import` for declarations re-exported through `All.lean` barrels; no
  `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `import all`,
  `@[csimp]`, or `@[extern]`; no bare `import Mathlib`; no imports from
  `FormalChem/FormalChem` or other external projects. Use targeted `import Mathlib.*` and
  existing `Chemlib.*` modules only. The Lake linter runs with
  `weak.linter.style.longFile = 800`, and strict warnings are enforced in CI and
  `scripts/check_repo.py` via `lake env lean -DwarningAsError=true`; keep files at or under 800
  lines (the current tree has **0** files over 800 lines and **0** bare `import Mathlib.Tactic`
  lines).
- **Proof automation.** `Chemlib/Meta/` provides `dim_eq`, `@[chemlib_simp]` rules,
  `positivity` and `fun_prop` extensions, `chemlib_auto`, and the `Chemlib.Meta.Basic` tactics
  (`chemlib_pos`, `chemlib_units`, and `chemlib_simp_all`, re-exported through the
  `Chemlib.Meta.ChemTactics` facade). Prefer these shared tools over duplicated local tactic
  code.
- **Explicit premises for premise-bearing modules.** If the module declares a physical premise
  structure (for example `*Assumptions`, `*Hypotheses`, `*Premise`, or `*Regularity`), provide a
  same-file public non-vacuity witness (a zero-argument declaration that constructs or inhabits
  the structure) and a five-point `## Physical Scope` section in the module docstring (see
  [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)). If the theorems state their
  hypotheses directly as explicit scalar or predicate assumptions, put those hypotheses in the
  theorem signatures or reuse [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  instead of adding a boilerplate wrapper structure. The current library contains **121**
  premise structures (all domain-named, with non-empty witnesses), and **432 / 432** non-barrel
  `Chemlib/**/*.lean` modules carry exactly one `## Physical Scope` section (22 domain barrels
  carry none by design).
- **Lint coverage.** Run `python3 -B scripts/new_module.py --refresh-lint` to update
  [`scripts/Chemlib/LintAll.lean`](scripts/Chemlib/LintAll.lean), the domain `All.lean` barrels,
  and [`Chemlib.lean`](Chemlib.lean) (`--sync-lintall` is accepted as an alias). Alternatively,
  start from a generated skeleton with the full command:

  ```bash
  python3 -B scripts/new_module.py --scaffold --module Chemlib.<Domain>.<Name> --id <ID> --title "<Title>" --depth L2 --reference "<Ref>"
  ```

  All five flags are required together with `--scaffold`. `--depth` accepts `L0`, `L1`, `L2`, or
  `L3`, stored in `catalog/semantic_metadata.yaml` as `L0_mathematical_foundation`,
  `L1_constitutive`, `L2_reduced_derivation`, or `L3_first_principles` respectively. The command
  creates the Lean module template `Chemlib/<Domain>/<Name>.lean`, refreshes
  `scripts/Chemlib/LintAll.lean`, the domain `All.lean` barrel and `Chemlib.lean`, and appends
  skeleton entries to both [`formalization.yaml`](formalization.yaml) and
  [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml). `LintAll.lean` must import
  every module in `Chemlib/` exactly once, in sorted order; each domain `All.lean` must import
  every module of its domain exactly once.
- **Catalog metadata — two legal paths.** You may either (1) submit the Lean module together with
  `python3 -B scripts/new_module.py --refresh-lint` and a PR description, leaving the catalog
  entries to the maintainers, or (2) use `--scaffold` to draft skeleton entries in
  `formalization.yaml` and `catalog/semantic_metadata.yaml` alongside the module template. In
  both cases the maintainers finalize the `record_id`, the `caveats_en` field, the independent
  dual-blind semantic audit record in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) (the sole
  audit YAML ledger), the Chinese coverage summary in
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md) via `scripts/docs_build.py`, and
  the derived index synchronization before merge.
- **A useful PR description.** State the concise scientific source and references for the
  result, the assumption boundaries (applicability regime, units, limitations), and disclose any
  AI-assisted tools used.

### Core Reviewers

Core Reviewers (`@FormalChem/chemlib-reviewers`; see [`GOVERNANCE.md`](GOVERNANCE.md) §2.1 and
[`DECISION_MAKING.md`](DECISION_MAKING.md) §2) are trusted domain scientists and Lean 4
maintainers authorized to review the core library, verify API ergonomics and physical fidelity,
and approve routine core updates. They are responsible for:

- **Everyday review and merge of `Chemlib/` PRs.** For Tier 0 changes (routine maintenance and
  documentation fixes), approve and merge on green CI. For Tier 1 changes (non-breaking core
  module additions and fixes), require green CI, passing Stage 1 blocking rubrics, and one
  reviewer approval, followed by the 48-hour lazy-consensus window; merge authority for Tier 0
  and Tier 1 rests with a Maintainer or an authorized Core Reviewer.
- **Review contribution to larger changes.** Tier 2 changes (core promotions and cross-module API
  evolution) and Tier 3 changes (governance, security boundaries, axiom registry, and major
  releases) require explicit merge by a human Maintainer; Core Reviewers take part in their
  review, Domain Working Group sign-off, and dual-blind review as defined in
  [`DECISION_MAKING.md`](DECISION_MAKING.md).

### Maintainers

Maintainers (`@FormalChem/maintainers`; see [`GOVERNANCE.md`](GOVERNANCE.md) §2.1 and
[`DECISION_MAKING.md`](DECISION_MAKING.md)) are stewards responsible for repository integrity,
governance, release management, CI and verification scripts, statement-lock protection, and
final merge decisions, including exclusive merge authority for Tier 2 and Tier 3 changes. They
are responsible for:

- **Independent dual-blind semantic audit.** Organize two clean-room reviews from distinct model
  families, neither of them the author's model family, and record the audit YAML in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md), which is the sole audit YAML ledger.
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md) is the Chinese overview whose
  coverage summary is refreshed by `scripts/docs_build.py` (no duplicated YAML records).
  Auditor model identity is self-attested by each reviewing agent across two distinct model
  families disjoint from the generating family; the ledger's Trust Model & Provenance
  Disclosure records this limitation, and human domain-chemist review of the catalog is
  required before the `v1.0.0` freeze.
- **Catalog, ledger, and release sync.** Finalize each contributor's `record_id` and
  `caveats_en`, synchronize the catalog and derived ledgers (such as
  [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) and
  [`catalog/ai_index.json`](catalog/ai_index.json)) before merge, and cut annotated release tags
  (`v*`).

### Current `.github/CODEOWNERS` ownership

`@FormalChem/maintainers` and `@FormalChem/chemlib-reviewers` are the governance roles defined in
[`GOVERNANCE.md`](GOVERNANCE.md) §2.1 and referenced in
[`DECISION_MAKING.md`](DECISION_MAKING.md) §2. Until those organization teams are provisioned
with explicit Write access on this repository, [`.github/CODEOWNERS`](.github/CODEOWNERS) assigns
every protected path — governance files, scripts, catalog maps, audit ledgers,
`docs/audit_archive/`, `catalog/api_baseline.json.gz`, and `/Chemlib/` — and the default
catch-all to the repository maintainer handle
`@hukq16`. Every pull request therefore requires review from `@hukq16` today. Once the teams are
provisioned, Zone 1 paths move to `@FormalChem/maintainers` and `/Chemlib/` moves to
`@FormalChem/chemlib-reviewers`, as noted in the comments of `.github/CODEOWNERS`.

## Local verification

The repository scripts require **Python 3.11 or newer** (for the standard-library `tomllib`
parser) with **PyYAML**. `scripts/check_repo.py` runs fully standalone, validating the compacted
audit baseline `SA-BASELINE-COMPACT-v1` anchored at commit
`52b808304b6b91afc595dc761e84673a64ac48ac` (tag `v0.19.0`), every carried record against the
archived ledger, the `lakefile.toml` structural contract, root and domain barrel completeness,
source policy, kernel axioms, and public hygiene. `--pre-audit` skips the Phase II audit
validation. No `FormalChem/FormalChem` checkout is needed, though the complete local Git history
is required. One-time setup:

```bash
python3 -B -m pip install pyyaml
```

Standard build, lint, and example checks:

```bash
lake exe cache get               # fetch prebuilt mathlib oleans
lake build                       # compile the library (strict warnings enforced in CI)
lake lint                        # batteries/runLinter via Chemlib.LintAll, zero diagnostics
lake test                        # run the ChemlibTest executable test driver
lake exe module-system           # verify ModuleData.isModule = true for all 455 compiled modules
bash scripts/check_examples.sh   # type-check the end-to-end Examples/ proofs
bash scripts/check_tests.sh      # type-check every ChemlibTest/ regression module
```

Development and pre-audit validation (before dual-blind audit records are written):

```bash
python3 -B scripts/check_repo.py --pre-audit
```

`--pre-audit` runs source policy, `LintAll` coverage, import closure, kernel axiom checks, the
public-hygiene scan, and the pre-audit snapshot; it skips the semantic-audit replay.

Full release-level validation (after the dual-blind audit records are in place):

```bash
python3 -B scripts/check_repo.py
python3 -B scripts/docs_build.py --check
python3 -B scripts/export_ai_index.py --check
python3 -B scripts/build_blueprint.py --check
python3 -B scripts/architecture_metrics.py --check
python3 -B scripts/self_test_ci.py
python3 -B scripts/api_compat.py --mode report
```

To inspect the axiom profile of specific declarations, call `verify_axioms.sh` with its full
argument form:

```bash
bash scripts/verify_axioms.sh <module> <decl> [<decl> ...]
```

`check_repo.py` already runs kernel axiom verification across every registered declaration.

## Pull request process and scope

- **Where changes belong.** Exploratory, domain-specific, or still-evolving work is incubated in
  [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) and promoted to `chemlib`
  once it meets all seven criteria in
  [`GOVERNANCE.md`](GOVERNANCE.md#4-promotion-criteria-into-chemlib). Open a direct PR here for a
  foundational module, a defect fix in an existing core module, or a reviewed cross-module API
  change.
- **Scope.** Keep each PR focused on one change or one module; do not mix unrelated refactors or
  formatting sweeps. Changes to `GOVERNANCE.md`, `DECISION_MAKING.md`, `CONTRIBUTING.md`, CI
  workflows, verification scripts, or the pinned toolchain follow the governance process in
  [`DECISION_MAKING.md`](DECISION_MAKING.md).
- **Branches and commits.** Work on a descriptive feature or fix branch and never push directly
  to `main`. Do not commit credentials, private paths, personal data, or large generated files.
- **PR description.** Follow [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md)
  and include the scientific source, assumption boundaries, the verification commands you ran,
  and any AI-assistance disclosure. For upstream promotions, include the source module path and
  commit SHA in `FormalChem/FormalChem`.
- **Review and merge.** Every PR receives human review from the path owners in
  [`.github/CODEOWNERS`](.github/CODEOWNERS) (currently `@hukq16` for every path; see
  [Core Reviewers](#core-reviewers), [Maintainers](#maintainers), and
  [Current `.github/CODEOWNERS` ownership](#current-githubcodeowners-ownership)), with no
  automated self-merge. Review follows the decision tiers and lazy-consensus windows in
  [`DECISION_MAKING.md`](DECISION_MAKING.md). New and promoted core modules also require the
  independent dual-blind semantic audit recorded in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md).
- **Conduct.** Be constructive in issues and reviews. Technical disagreements are resolved by
  evidence — concrete counterexamples, primary references, and kernel-checked Lean output — in
  line with [`CODE_OF_CONDUCT.md`](https://github.com/FormalChem/.github/blob/main/CODE_OF_CONDUCT.md).

## Naming and style conventions

- **Modules and namespaces.** The regular layout is one module at
  `Chemlib/<Domain>/<Module>.lean` under `namespace Chemlib.<Domain>`, matching existing
  modules. The exception is an existing multi-file directory suite, such as
  `Chemlib/Electrochemistry/TafelIdentifiability/*.lean`, which uses nested namespaces
  `Chemlib.<Domain>.<Suite>.<Module>` (for example
  `Chemlib.Electrochemistry.TafelIdentifiability.Foundations` in
  `Chemlib/Electrochemistry/TafelIdentifiability/Foundations.lean`) and is registered as a
  single directory catalog entry. New modules should follow the regular three-segment layout
  unless a multi-file suite is agreed with the maintainers in the PR.
- **Naming convention.** New theorems and lemmas use `snake_case`
  (for example `gibbs_phase_rule_add`, not `thm_3_2_b`).
- **Reuse before duplication.** Import existing `Chemlib.Foundations.*` or domain definitions
  rather than re-declaring them.
- **Assumptions are explicit and lean.** No physical approximation may be hidden inside a
  `def`. Encode coupled model regimes, balance laws, or shared hypotheses in a typed premise
  structure consumed directly by the module's theorems, with a non-vacuity witness and a
  five-point `## Physical Scope` docstring; for simple scalar hypotheses such as `0 < x`,
  state them directly in theorem signatures or reuse `Chemlib.Foundations.Premises`.
- **Honest status.** Never mark partial or unproved work as proved. Every declaration registered
  in [`formalization.yaml`](formalization.yaml) must be a real `theorem` living in the entry's
  own module.
- **Clean-room hygiene.** Nothing in the tree — code, docs, scripts, or audit records — may
  contain credentials, private paths, internal references, or personal data.

By contributing you agree that your contributions are licensed under Apache-2.0
([`LICENSE`](LICENSE)).
