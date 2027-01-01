## Summary

<!-- Concise summary of what this PR adds or changes, and why. -->

Closes #

### Upstream Promotion Reference (if promoting from `FormalChem/FormalChem`)

- **Source module path(s):** <!-- e.g., FormalChem/<Domain>/<Module>.lean, or N/A -->
- **Source commit SHA / PR in `FormalChem/FormalChem`:** <!-- e.g., FormalChem/FormalChem#<PR> @ <40-char SHA>, or N/A -->

## Contribution Kind

This repository (`FormalChem/chemlib`) hosts the strictly audited, human-gated stable core library (`Chemlib.*`). New unincubated modules, paper suites, conjectures, and comparator challenges belong in [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem/blob/main/start.md) and are promoted upstream here only after meeting all seven hard criteria in [`GOVERNANCE.md`](https://github.com/FormalChem/chemlib/blob/main/GOVERNANCE.md#4-promotion-criteria-into-chemlib).

Select all that apply:

- [ ] Upstream promotion from `FormalChem/FormalChem` (`Chemlib/<Domain>/`)
- [ ] Direct foundational core library module (`Chemlib/<Domain>/`, per `CONTRIBUTING.md`)
- [ ] Scoped fix or extension to an existing `Chemlib/<Domain>/` module
- [ ] Semantic audit update (`docs/SEMANTIC_AUDIT.md`)
- [ ] Documentation (`docs/`, root Markdown)
- [ ] Tooling / CI (`scripts/`, `.github/`)

## Verification & Integrity Checklist

Aligned with [`GOVERNANCE.md`](https://github.com/FormalChem/chemlib/blob/main/GOVERNANCE.md), [`DECISION_MAKING.md`](https://github.com/FormalChem/chemlib/blob/main/DECISION_MAKING.md), [`CONTRIBUTING.md`](https://github.com/FormalChem/chemlib/blob/main/CONTRIBUTING.md), [`docs/SEMANTIC_AUDIT.md`](https://github.com/FormalChem/chemlib/blob/main/docs/SEMANTIC_AUDIT.md), and [`docs/ASSUMPTION_LEDGER.md`](https://github.com/FormalChem/chemlib/blob/main/docs/ASSUMPTION_LEDGER.md):

- [ ] **1 — Independent dual-blind semantic audit:** Covered by two independent heterogeneous model families in clean-room sessions, recorded in `docs/SEMANTIC_AUDIT.md` with conservative joint verdict `verified_faithful` or `verified_with_caveats`, **zero** unresolved `needs_revision` findings, and **zero** `stale` drift.
- [ ] **2 — Kernel purity & `standard_only` axioms:** Zero occurrences of `sorry`, `admit`, unauthorized `axiom`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, or `@[extern]`. Every registered `proved` declaration compiles as a genuine `theorem` in its declared defining module and inspects as `standard_only` (`propext`, `Classical.choice`, `Quot.sound`) via `scripts/verify_axioms.sh`.
- [ ] **3 — Downward closure & unidirectional imports:** Every transitive internal dependency resides in `Chemlib/`; zero bare `import Mathlib` (targeted `import Mathlib.*` only); zero dependency on `FormalChem/FormalChem` (`FormalChem.*`, `Papers`, `Conjectures`, `ComparatorChallenges`, or vendored persistence libraries).
- [ ] **4 — Explicit premises & non-vacuity witness:** Every premise-bearing structure (`*Assumptions`, `*Hypotheses`, `*Premise`, `*Regularity`) has a five-point `## Physical Scope` module docstring section and a same-file public zero-binder satisfiability witness (extending `Chemlib.Foundations.Premises` where applicable), synchronized with `docs/ASSUMPTION_LEDGER.md`; every non-barrel module carries exactly one `## Physical Scope` heading (432 / 432).
- [ ] **5 — First-principles honesty & physical faithfulness:** Target physical laws are derived from stated premises rather than baked into definitions; empirical correlations and phenomenological models state applicability windows, unit conventions, explicit limitations, and primary references; all five Stage 1 blocking rubrics pass without `block`.
- [ ] **6 — Strict linter & file-length discipline:** Builds cleanly under `weak.linter.mathlibStandardSet = true`, `weak.linter.unusedVariables.analyzeTactics = true`, and `weak.linter.style.longFile = 800` (zero-import modules are explicitly verified so `weak.*` linter options are not silently skipped); strict warnings are rejected via `lake env lean -DwarningAsError=true` in CI and `scripts/check_repo.py`; file length meets the `<= 800` line ceiling in `formalchem.toml`; passes `lake lint` (`batteries/runLinter` via `Chemlib.LintAll`) with `scripts/Chemlib/LintAll.lean` covering every module.
- [ ] **7 — Full CI & catalog synchronization:** `formalization.yaml` is updated (derived index blocks regenerated, never hand-edited) and all verification commands pass cleanly:
  - `lake build`
  - `lake lint` (and `scripts/Chemlib/LintAll.lean` 100% module coverage)
  - `lake test` and `bash scripts/check_tests.sh`
  - `python3 -B scripts/check_repo.py` (with kernel axiom verification enabled; do not rely on `--skip-axioms`)
  - `python3 -B scripts/architecture_metrics.py --check`
  - `python3 -B scripts/api_compat.py --mode semver-minor`
  - `python3 -B scripts/docs_build.py --check`
  - `python3 -B scripts/self_test_ci.py`
- [ ] **Public hygiene & attribution:** Bilingual `docs/zh-CN/` mirrors updated where applicable; no external Lean library introduced without completing the upstream evaluation and independent reproduction policy; no private paths, credentials, internal references, or personal data anywhere in the tree.

## Two-Stage Short-Circuit Review Checklist (`FormalChem/FormalChem/tree/main/review/rubrics`)

Configured in [`formalchem.toml`](https://github.com/FormalChem/chemlib/blob/main/formalchem.toml) (`rubric_version = "v0.5"`, `short_circuit_on_block = true`), reusing the canonical rubrics in [`FormalChem/FormalChem/tree/main/review/rubrics`](https://github.com/FormalChem/FormalChem/tree/main/review/rubrics). Stage 1 blocking angles are evaluated first; any `block` short-circuits review immediately until resolved. Stage 2 advisory angles run only after all five Stage 1 angles pass (or pass with caveats).

### Stage 1 — Blocking

- [ ] `correctness` ([`correctness.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/correctness.md)): proof completeness, statement-to-prose fidelity, boundary/degenerate cases, no hidden postulates or vacuous premises.
- [ ] `physical-faithfulness` ([`physical-faithfulness.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/physical-faithfulness.md)): dimensional consistency, non-vacuous premise witness and `## Physical Scope` boundary, honest separation of first-principles derivations from phenomenological definitions, explicit applicability window and falsifiability.
- [ ] `reuse` ([`reuse.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/reuse.md)): reuses existing `Chemlib.*`, `Chemlib.Foundations.Premises`, `Chemlib.Foundations.Units`, and `Mathlib.*` abstractions rather than duplicating definitions.
- [ ] `scope` ([`scope.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/scope.md)): respects `CODEOWNERS` human-gated boundaries, decision tiers (`DECISION_MAKING.md`), downward-closed imports, and public API SemVer guarantees.
- [ ] `attribution` ([`attribution.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/attribution.md)): Apache-2.0 / MIT license compliance, upstream commit SHA and attribution records, no unverified preprint endorsement, clean public hygiene.

### Stage 2 — Advisory (run after Stage 1 passes)

- [ ] `api-design` ([`api-design.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/api-design.md)): Mathlib naming conventions, implicit/explicit argument ergonomics, `simp`/extensionality usability, downstream composability.
- [ ] `documentation` ([`documentation.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/documentation.md)): module header docstrings, five-point `## Physical Scope` section, alignment with `formalization.yaml`, `docs/ASSUMPTION_LEDGER.md`, and `docs/SEMANTIC_AUDIT.md`.
- [ ] `proof-quality` ([`proof-quality.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/proof-quality.md)): maintainable file length (hard ceiling `<= 800` lines, enforced by `weak.linter.style.longFile = 800` and `architecture_metrics.py --check`), robust tactics, bounded elaboration cost.
- [ ] `quality-pass` ([`quality-pass.md`](https://github.com/FormalChem/FormalChem/blob/main/review/rubrics/quality-pass.md)): holistic core readiness assessment, downstream stability, and candidate pure-math lemmas for Mathlib upstreaming.

## AI / Automated Tooling Disclosure

Per [`FormalChem/FormalChem/blob/main/docs/AI-POLICY.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/AI-POLICY.md) and [`GOVERNANCE.md`](https://github.com/FormalChem/chemlib/blob/main/GOVERNANCE.md), disclose any AI/LLM assistance and confirm clean-room separation between generation and independent dual-blind semantic audit:

- [ ] No AI/LLM assistance was used in this PR.
- [ ] AI/LLM assistance was used for drafting statements, proofs, code, or documentation (describe scope below).
- [ ] Any new or modified core statements received independent dual-blind semantic review from two distinct model families separate from statement and proof generation (record listed below).

- **Assistance scope:** <!-- e.g., none / proof tactic drafting / docstring editing / refactoring -->
- **Independent dual-blind audit record:** <!-- e.g., entry ID & commit in docs/SEMANTIC_AUDIT.md -->
