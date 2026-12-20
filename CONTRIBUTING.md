# Contributing to chemlib

`chemlib` is an independent, kernel-verified Lean 4 library of chemistry foundations, built on
`mathlib` only and importing nothing below it. The current library contains **191 Lean 4
modules**: **175 proved catalog entries** registered in [`formalization.yaml`](formalization.yaml),
containing **3,378 kernel-verified theorems**, plus the shared infrastructure module
[`Chemlib/Foundations/Premises.lean`](Chemlib/Foundations/Premises.lean) (12 declarations).
Every declaration is free of `sorry` and `admit` and checks under the three standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

The bar is integrity, not credentials: a precise statement with explicit assumptions,
kernel-checked and independently reviewed. Human researchers, Lean formalizers, and AI-assisted
contributors are held to the same standard, with no shortcuts around CI or review.

Read [`GOVERNANCE.md`](GOVERNANCE.md) for project roles, ownership, and the seven promotion
criteria; [`DECISION_MAKING.md`](DECISION_MAKING.md) for decision tiers, review requirements, and
merge authority; and [`CODE_OF_CONDUCT.md`](https://github.com/FormalChem/.github/blob/main/CODE_OF_CONDUCT.md) for participation expectations.

## Contributor and maintainer responsibilities

### External contributors

An external contributor prepares a clean module and a clear pull request. You are responsible for:

- **A clean Lean 4 module.** Follow the repository style and constraints: no `sorry`, `admit`,
  `axiom`, `native_decide`, `unsafe`, `implemented_by`, `import all`, `@[csimp]`, or `@[extern]`;
  no bare `import Mathlib`; no imports from `FormalChem/FormalChem` or other external projects.
  Use targeted `import Mathlib.*` and existing `Chemlib.*` modules only.
- **Explicit premises for premise-bearing modules.** If the module declares a physical premise
  structure (for example `*Assumptions`, `*Hypotheses`, `*Premise`, or `*Regularity`), provide a
  same-file public non-vacuity witness (a zero-argument declaration that constructs or inhabits
  the structure) and a five-point `## ModelAssumptions` section in the module docstring (see
  [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)). If the theorems state their
  hypotheses directly as explicit scalar or predicate assumptions, put those hypotheses in the
  theorem signatures or reuse [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  instead of adding a boilerplate `ModelAssumptions` wrapper.
- **Lint coverage.** Run `python3 -B scripts/new_module.py --sync-lintall` to update
  [`scripts/Chemlib/LintAll.lean`](scripts/Chemlib/LintAll.lean), or start from a generated
  skeleton with `python3 -B scripts/new_module.py --scaffold`. `LintAll.lean` must import every
  module in `Chemlib/` exactly once, in sorted order.
- **A useful PR description.** State the concise scientific source and references for the
  result, the assumption boundaries (applicability regime, units, limitations), and disclose any
  AI-assisted tools used.

### Maintainers

Maintainers (`@FormalChem/maintainers`; see [`GOVERNANCE.md`](GOVERNANCE.md) and
[`.github/CODEOWNERS`](.github/CODEOWNERS)) are responsible for:

- **Independent dual-blind semantic audit.** Organize two clean-room reviews from distinct model
  families, neither of them the author's model family, and record the audit in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) and its Chinese mirror
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md).
- **Catalog, ledger, and release sync.** Synchronize the catalog and derived ledgers (such as
  [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) and
  [`catalog/ai_index.json`](catalog/ai_index.json)) after review, and cut annotated release tags
  (`v*`).

## Local verification

The repository scripts need Python 3 with PyYAML, and `scripts/check_repo.py` needs a
full-history checkout of `FormalChem/FormalChem` at `.lake/origin` (or a path set in
`FORMALCHEM_ORIGIN`). One-time setup:

```bash
python3 -B -m pip install pyyaml
git clone https://github.com/FormalChem/FormalChem.git .lake/origin   # or set FORMALCHEM_ORIGIN
```

Standard build, lint, and example checks:

```bash
lake exe cache get               # fetch prebuilt mathlib oleans
lake build                       # compile all 191 Chemlib modules with zero warnings
lake lint                        # batteries/runLinter via Chemlib.LintAll, zero diagnostics
bash scripts/check_examples.sh   # type-check the end-to-end Examples/ proofs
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
python3 -B scripts/self_test_ci.py
```

To inspect the axiom profile of specific declarations, call `verify_axioms.sh` with its full
argument form:

```bash
scripts/verify_axioms.sh --profile standard_only <module> <decl> [<decl> ...]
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
  [`.github/CODEOWNERS`](.github/CODEOWNERS), with no automated self-merge. Review follows the
  decision tiers and lazy-consensus windows in [`DECISION_MAKING.md`](DECISION_MAKING.md). New
  and promoted core modules also require the independent dual-blind semantic audit recorded in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md).
- **Conduct.** Be constructive in issues and reviews. Technical disagreements are resolved by
  evidence — concrete counterexamples, primary references, and kernel-checked Lean output — in
  line with [`CODE_OF_CONDUCT.md`](https://github.com/FormalChem/.github/blob/main/CODE_OF_CONDUCT.md).

## Naming and style conventions

- **Modules and namespaces.** Place modules at `Chemlib/<Domain>/<Module>.lean` under namespace
  `Chemlib.<Domain>`, matching existing modules.
- **Name for reading.** `gibbs_phase_rule_add`, not `thm_3_2_b`.
- **Reuse before duplication.** Import existing `Chemlib.Foundations.*` or domain definitions
  rather than re-declaring them.
- **Assumptions are explicit and lean.** No physical approximation may be hidden inside a
  `def`. Encode coupled model regimes, balance laws, or shared hypotheses in a typed premise
  structure consumed directly by the module's theorems, with a non-vacuity witness and a
  five-point `## ModelAssumptions` docstring; for simple scalar hypotheses such as `0 < x`,
  state them directly in theorem signatures or reuse `Chemlib.Foundations.Premises`.
- **Honest status.** Never mark partial or unproved work as proved. Every declaration registered
  in [`formalization.yaml`](formalization.yaml) must be a real `theorem` living in the entry's
  own module.
- **Clean-room hygiene.** Nothing in the tree — code, docs, scripts, or audit records — may
  contain credentials, private paths, internal references, or personal data.

By contributing you agree that your contributions are licensed under Apache-2.0
([`LICENSE`](LICENSE)).
