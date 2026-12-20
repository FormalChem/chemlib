# Contributing to chemlib

`chemlib` is the strictly audited core of FormalChem. The bar is integrity, not credentials:
a precise statement with honest assumptions, kernel-checked and independently reviewed. Human
researchers, Lean formalizers, and AI-assisted contributors meet the exact same bar — there are
no shortcuts around CI or independent review.

Read [`GOVERNANCE.md`](GOVERNANCE.md) for the ownership model and the seven promotion criteria,
and [`DECISION_MAKING.md`](DECISION_MAKING.md) for the decision tiers and review requirements.

## Two ways to contribute

Choosing the right path saves a round trip.

### Path A — Incubate in the open platform, then promote (recommended for most work)

Most new chemistry starts in the open platform
[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem), where contribution is
high-throughput and gated by CI and adversarial rubric review rather than by the full core bar.
When a module is stable and meets every core criterion, open a promotion PR into `chemlib`.

This path fits: new domains still settling their API, results whose dependencies are not yet in
the core, and anything exploratory. It lets the API stabilize under real use before it becomes a
pinned public surface that downstream projects depend on.

### Path B — Direct core PR

Open a PR directly against `chemlib` when you are adding a genuinely foundational module, fixing
a defect in an existing core module, or making a reviewed cross-module API change. Direct core
PRs carry the full promotion bar from their first review, so they suit focused, well-scoped
changes whose dependencies already live in the core.

## The seven-criteria promotion checklist

Every module admitted to the core — by either path — must satisfy all seven criteria in
[`GOVERNANCE.md`](GOVERNANCE.md#4-promotion-criteria-into-chemlib) **simultaneously**. Verify each
before opening the PR:

- [ ] **1 — Dual-blind semantic audit.** Two independent heterogeneous model families reviewed the
  module in clean-room sessions; the joint verdict is `verified_faithful` or
  `verified_with_caveats` with zero unresolved `needs_revision` and zero `stale`, recorded in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md).
- [ ] **2 — Kernel and axiom purity.** Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
  `native_decide`, `import all`, `@[csimp]`, `@[extern]`; every registered declaration is a real
  `theorem` and passes `scripts/verify_axioms.sh` under `standard_only`
  (`propext`, `Classical.choice`, `Quot.sound`).
- [ ] **3 — Downward closure.** Every transitive internal dependency is already in `Chemlib/`;
  zero imports from the open platform, paper suites, conjectures, or comparator challenges; no
  bare `import Mathlib`.
- [ ] **4 — Explicit premises.** Each premise-bearing structure has a same-file zero-argument
  non-vacuity witness and a five-point `## ModelAssumptions` docstring
  (see [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)).
- [ ] **5 — First-principles honesty.** Target laws are derived, not written into a `def` and
  relabelled; empirical correlations state their applicability window, units, and limitations; the
  five Stage 1 rubrics pass without `block`.
- [ ] **6 — Mathlib standard linter.** Builds clean under `weak.linter.mathlibStandardSet = true`
  with `warningAsError = true`, and passes `lake lint`.
- [ ] **7 — Full CI and catalog sync.** `lake build`, `lake lint`, `scripts/check_repo.py`
  (axioms enabled), `scripts/docs_build.py --check`, `scripts/self_test_ci.py`, and
  `formalization.yaml` all pass on the PR.

## Local verification

Run the full check suite before you open a PR. These are the same commands CI runs.

```bash
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build                         # 136 Chemlib modules, zero warnings
lake lint                          # batteries/runLinter via Chemlib.LintAll, zero diagnostics
python3 -B -m pip install pyyaml
git clone https://github.com/FormalChem/FormalChem.git .lake/origin  # or set FORMALCHEM_ORIGIN
python3 -B scripts/check_repo.py   # import closure, LintAll 136/136 coverage, axioms, audit replay
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py
```

For a single declaration's axiom profile, call `verify_axioms.sh` with its full argument form:

```bash
scripts/verify_axioms.sh --profile standard_only <module> <decl> [<decl> ...]
```

`check_repo.py` already runs kernel axiom verification across every registered declaration; do not
rely on an argument-free or module-omitting invocation.

## Conventions

- **Assumptions are explicit and lean.** Encode coupled model regimes, balance laws, or shared
  multi-theorem hypotheses in a structure (`ModelAssumptions` or a domain-specific equivalent)
  consumed directly by the module's theorems, and document the same restrictions in a five-point
  `## ModelAssumptions` docstring. For simple scalar positivity hypotheses (`0 < x`), put the
  hypotheses directly in theorem signatures or reuse `Chemlib.Foundations.Premises` instead of
  adding a wrapper structure used only by a forwarding `modelAssumptions_bridge`. A physical
  approximation baked into a definition is invisible and unauditable.
- **Name for reading.** `gibbs_phase_rule_add`, not `thm_3_2_b`.
- **Prefer reuse to duplication.** If a quantity already exists in `Foundations` or
  `Thermodynamics`, import it. Duplicated definitions are where chemistry silently diverges.
- **Register honestly.** Update [`formalization.yaml`](formalization.yaml) with the declarations
  that actually back each entry; `verified_declarations` must name declarations that live in the
  entry's own module. Never mark partial work as proved.

## Clean-room review expectations

Dual-blind review is the heart of the core bar, and it has hard procedural requirements:

- **Zero credentials, zero private context.** Reviews run from a clean public checkout with no API
  keys, tokens, or private paths. Nothing in the tree — code, docs, scripts, or audit records —
  may contain credentials, internal paths, internal references, or personal data.
- **Independence.** Each reviewer is distinct from the author and starts from a clean session with
  no access to the author's scratchpad or the other reviewer's draft verdict. For AI-assisted
  work, the two reviewing model families are distinct from each other and from the generating one.
- **Generating a proof is not an audit.** A type-checked proof can still inhabit the wrong
  statement; the statement needs independent semantic review regardless of who wrote the proof.
- **Honest ledgers.** Never edit a theorem name in an index to match a claim, and never whitewash
  or auto-upgrade an unresolved `needs_revision` finding. Fix the chemistry, then re-audit.

## Pull request checklist

- [ ] `lake build` passes with no warnings or errors.
- [ ] `lake lint` reports zero diagnostics.
- [ ] `python3 -B scripts/check_repo.py` passes with axioms enabled.
- [ ] All seven promotion criteria are satisfied and evidenced in the PR body.
- [ ] `formalization.yaml` updated; indexes regenerated from the catalog, not hand-edited.
- [ ] `## ModelAssumptions` docstring and non-vacuity witness present for every premise structure.
- [ ] New statements received independent dual-blind semantic review; the record is registered.
- [ ] No private paths, credentials, internal references, or personal data anywhere in the tree.
- [ ] No external Lean library introduced without passing the upstream evaluation and independent
  reproduction policy.

By contributing you agree that your contributions are licensed under Apache-2.0
([`LICENSE`](LICENSE)).
