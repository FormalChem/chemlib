# chemlib Decision Making

This document specifies how technical, scientific, and governance decisions are made in
`chemlib`. It complements [`GOVERNANCE.md`](GOVERNANCE.md) (roles, ownership, and the seven
promotion criteria) and [`formalchem.toml`](formalchem.toml) (machine-readable protected paths
and review settings).

---

## 1. Core Decision Principles

1. **Evidence over opinion.** Decisions on mathematical statements, physical assumptions, and
   tooling checks are grounded in reproducible Lean verification outputs, concrete
   counterexamples, primary scientific literature, and measurable build/review impact.
2. **Proportional friction.** Routine fixes move quickly; changes to stable core APIs, scientific
   trust boundaries, and verification rules require stronger consensus and explicit human oversight.
3. **Separation of generation and verification.** No contributor — human or automated — may
   unilaterally approve their own scientific claims, semantic audits, or verification-harness edits.
4. **Public auditability.** Every Tier 2 and Tier 3 decision is recorded publicly in the
   corresponding GitHub issue, pull request, or [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
   record.

---

## 2. Decision Tiers

`chemlib` classifies repository changes into four decision tiers:

| Tier | Scope | Required Review | Lazy-Consensus Window | Merge Authority |
|---|---|---|---|---|
| **Tier 0** | Routine maintenance & documentation fixes | 1 Core Reviewer or Maintainer + green CI | None (merge on approval + green CI) | Maintainer or authorized Core Reviewer |
| **Tier 1** | Non-breaking core module additions and fixes | Green CI + Stage 1 blocking rubrics (`pass` / `pass_with_caveats`) + 1 reviewer approval | **48 hours** (may merge earlier once explicitly approved with no open objections) | Maintainer or authorized Core Reviewer |
| **Tier 2** | Core promotion & cross-module API evolution | All 7 promotion criteria (for promotions) + **mandatory dual-blind heterogeneous review** + relevant Domain Working Group sign-off | **72 hours** | Human Maintainer |
| **Tier 3** | Governance, security boundaries, axiom registry & major releases | Public RFC / issue + **mandatory dual-blind heterogeneous review** + explicit Maintainer consensus | **7 days** (public comment window) | **Human Maintainer only** (never automated) |

**Proportional review.** Tier 0 and Tier 1 are the lightweight path for routine documentation,
CI configuration, and tooling fixes that leave verification semantics unchanged: they require
green CI and path-owner approval, without dual-blind heterogeneous review, explicit Maintainer
consensus, or the 7-day public RFC comment window. Tier 1 still follows its 48-hour
lazy-consensus window and the Stage 1 blocking rubrics. Tier 2 promotions and cross-module API
evolution require mandatory dual-blind heterogeneous review and relevant Domain Working Group
sign-off under the 72-hour lazy-consensus window; the 7-day RFC comment window applies only to
Tier 3, and explicit Maintainer consensus is required only for escalated Tier 2 decisions (see
§7) and Tier 3 decisions. Every merge, at every tier, requires green CI and review from the
path owners in `.github/CODEOWNERS`.

### Tier 0 — Routine Maintenance and Documentation Fixes

- Typo corrections, broken-link repairs, formatting normalization, and non-semantic comment
  clarifications.
- Bilingual documentation parity syncs (`docs/zh-CN/` mirrors) that do not alter English
  canonical claims.
- Regenerating derived index blocks via `scripts/docs_build.py` when no underlying theorem or
  policy changes.

### Tier 1 — Non-Breaking Core Contributions

- New core modules whose promotion from the open platform is already audited, or small additive
  theorems that preserve every existing public signature.
- Adding five-point `## ModelAssumptions` docstrings, non-vacuity witnesses, or shared-premise
  consolidations that preserve all public theorem signatures verbatim.
- Build-time and tactic-performance optimizations that preserve all registered declaration names,
  types, and `standard_only` axiom profiles.

### Tier 2 — Core Promotion and Cross-Module API Evolution

- Promoting any module into `chemlib` (must satisfy all seven criteria in
  [`GOVERNANCE.md`](GOVERNANCE.md#4-promotion-criteria-into-chemlib)).
- Breaking or non-trivial public API changes inside `Chemlib/`, or shared `Foundations/` premises
  such as `Chemlib/Foundations/Premises.lean` and `Chemlib/Foundations/Units.lean`.
- Adopting a new upstream Lean library or vendored dependency after completing the upstream
  evaluation and independent reproduction policy.

### Tier 3 — Governance, Security Boundaries, Axiom Registry, and Major Releases

- Amending `GOVERNANCE.md`, `DECISION_MAKING.md`, `formalchem.toml`, or `CONTRIBUTING.md` in a
  way that changes governance rules, roles, review requirements, protected paths, or policy.
  Routine textual corrections, broken-link repairs, and factual number or description syncs in
  `GOVERNANCE.md`, `DECISION_MAKING.md`, or `CONTRIBUTING.md` that leave every governance rule
  and policy unchanged follow the Tier 0/Tier 1 lightweight path.
- Modifying `.github/CODEOWNERS`, or changing `.github/workflows/*.yml` or verification logic in
  `scripts/check_repo.py` and `scripts/verify_axioms.sh` in a way that alters verification
  semantics, trust boundaries, or protected paths. Routine documentation, CI configuration, and
  tooling maintenance that preserves verification semantics follows the Tier 0/Tier 1
  lightweight path.
- Registering a new axiom in `Chemlib/Megatheorems/registry.yaml` (see §5).
- Upgrading the pinned Lean/Mathlib toolchain (`lean-toolchain`, `lake-manifest.json`), changing
  repository structure or root namespaces, appointing/removing Maintainers, or cutting a release
  tag (such as `v0.5.0`).

---

## 3. API Stability and Semantic Versioning

`chemlib` is a public upstream dependency. Downstream consumers pin it by annotated tag and rely
on its public surface, so API changes follow semantic versioning. Two distinct stability
surfaces are versioned:

- **Audited Scientific Catalog.** Every entry registered in
  [`formalization.yaml`](formalization.yaml): each registered theorem is proved under the
  `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`), carries a current
  independent heterogeneous dual-blind semantic audit in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md), is graded `L0`–`L3` for derivation depth
  in [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml), and, where
  premise-bearing, satisfies the non-vacuity witness and five-point `## ModelAssumptions`
  constraints. Catalog registration governs scientific auditing and admission.
- **Full Lean Public API.** Every public element a downstream Lean project can import or depend
  on: all public `def`, `abbrev`, `structure`, field and constructor names, `class`, `instance`,
  `@[chemlib_simp]` and `@[chemlib_dim]` attributes, tactics, and module import paths (including
  the domain aggregate `All` entry points). The Full Lean Public API is the compatibility surface
  for downstream builds.

Version increments:

- **PATCH.** Proof refactors, tactic or build performance work, documentation, and defect fixes
  that leave every existing public signature, axiom profile, and Full Lean Public API element
  unchanged. Without changing any Lean declaration signature, pure catalog-metadata changes —
  semantic-audit re-evaluations, `L0`–`L3` derivation-depth grading updates, or `caveats`
  updates — also belong to PATCH.
- **MINOR before `v1.0.0`.** Backward-compatible additive changes — new definitions, theorems,
  modules, attributes, tactics, or import paths that remove or re-type nothing existing — raise
  MINOR. Pure proof, documentation, or defect fixes raise PATCH. A breaking Full Lean Public API
  change before `v1.0.0` should provide a deprecation alias wherever practical, document the
  migration in the Release Notes, and raise at least MINOR.
- **Standard SemVer from `v1.0.0`.** After `v1.0.0`, removing, renaming, moving, or re-typing
  any Full Lean Public API element raises MAJOR; backward-compatible additions raise MINOR; proof,
  documentation, and defect fixes raise PATCH.
- **Review and release notes.** Breaking Full Lean Public API changes require a Tier 2 review
  and are collected into a documented release with a migration note in its Release Notes (and,
  where applicable, `docs/MIGRATION_*.md`).
- **Immutable tags.** Releases are annotated tags and are never moved or rewritten; an audit
  record that cites a commit must keep that commit reachable in `main` history (merge commits,
  never hash-rewriting squashes).

---

## 4. Mandatory Heterogeneous Dual-Blind Review

All Tier 2 and Tier 3 scientific or structural changes — and every admission or promotion into
the core — require **independent heterogeneous dual-blind review**:

1. **Independence and clean-room isolation.** Reviewers must be distinct from the author (and, for
   AI-assisted work, distinct from the generating model family) and must start from a clean
   session with zero access to the author's private scratchpad or to the other reviewer's draft
   verdict.
2. **Heterogeneity.** The two independent clean-room reviews must come from **two distinct model
   families**. Independent human domain-expert review is complementary: it may supplement, but
   does not replace, the two-model-family dual-blind requirement.
3. **Structured rubric evaluation.** Each reviewer evaluates the change against the Stage 1
   blocking rubrics and schema maintained in the open platform `FormalChem/FormalChem`
   (`review/rubrics/`, `review/schema.yaml`), reused here at `rubric_version: v0.5`. Any Stage 1
   `block` short-circuits review and returns the PR to the author.
4. **Conservative joint reconciliation.** Both individual verdicts are recorded verbatim. The
   joint verdict is strictly the more conservative of the two under the ordering

   $$\texttt{needs\_revision} \;>\; \texttt{verified\_with\_caveats} \;>\; \texttt{verified\_faithful}$$

   A single `needs_revision` or Stage 1 `block` prevents admission or promotion until it is fixed
   and re-audited. The release gate is zero unresolved `needs_revision` and zero `stale`.

---

## 5. Axiom Registry Policy

`chemlib` ships with an empty active axiom set: every registered declaration is proved under the
three standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, verified per
declaration by `scripts/verify_axioms.sh --profile standard_only`.

- The only place a non-standard axiom may ever be introduced is an explicitly registered entry in
  `Chemlib/Megatheorems/registry.yaml`. As of `v0.5.0` the registry has **zero active entries**.
- Registering a new axiom is a Tier 3 decision requiring a public RFC, dual-blind review, and
  explicit human Maintainer consensus. The RFC must state the axiom, its mathematical
  justification, the declarations that depend on it, and why it cannot be discharged.
- `sorry`, `admit`, `native_decide`, `implemented_by`, `@[csimp]`, and `@[extern]` are never
  acceptable as axiom substitutes and are rejected by CI regardless of registry state.

---

## 6. Lazy Consensus

1. A proposal or pull request clearly states its Tier, scope, affected paths, and verification
   evidence.
2. During the lazy-consensus window (**48 hours** for Tier 1, **72 hours** for Tier 2, and the
   **7-day** public RFC comment window for Tier 3 only), any Maintainer, Core Reviewer, or
   domain contributor may raise a substantive
   technical objection citing concrete evidence (a physical counterexample, a violated rubric
   criterion, a dependency cycle, or a licensing gap).
3. If no substantive objection is raised and all mandatory checks and approvals are complete, the
   proposal passes at the close of the window.
4. A substantive objection pauses lazy consensus until the author resolves it or the Maintainers
   reach an explicit decision.

---

## 7. Human Merge Boundaries and Emergency Reverts

- **No automated self-merge.** No bot, CI job, or automated contributor may merge any pull request
  in this repository; `.github/CODEOWNERS` covers the entire tree.
- **Human merge required for Tier 2 and Tier 3.** All core promotions, cross-module breaking API
  changes, toolchain upgrades, axiom registrations, and releases require explicit merge action by
  a human Maintainer.
- **No CI or branch-protection bypass.** Maintainers do not bypass failing Lean builds, kernel
  axiom checks, or public-hygiene scans.
- **Consensus rule for Maintainers.** When explicit Maintainer consensus is required (Tier 3 or
  escalated Tier 2 — a Tier 2 change with an unresolved substantive objection or one escalated
  to the Maintainers by a Core Reviewer or Maintainer), approval requires agreement from at
  least two human Maintainers with zero unresolved vetoes. While the active roster has fewer
  than two members, Tier 3 decisions require the active Maintainer's sign-off plus the full
  7-day public comment window and independent dual-blind review.
- **Emergency revert.** If a merged commit introduces a credential/hygiene leak, an unsound axiom
  escape hatch, a broken CI guard, or an unauthorized statement mutation, any human Maintainer may
  revert it immediately without waiting for a lazy-consensus window, then open a public
  post-mortem issue explaining the root cause and fix.

---

## 8. Verification Modes

Repository verification has two explicitly bounded modes:

- **Standalone default (`python3 -B scripts/check_repo.py`).** Routine local and pull-request
  validation runs fully independently of `FormalChem/FormalChem`. It validates the fixed,
  immutable snapshot [`catalog/v05_origin_snapshot.json`](catalog/v05_origin_snapshot.json)
  (including its protected digest anchors) together with all current audit records, source
  policy, import closure, kernel axiom profiles, and public hygiene. It requires no external
  checkout, but it still depends on this repository's complete local Git history (the migration
  root commit and the audit anchor commits recorded in
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)), so a shallow clone is not sufficient.
- **Full history replay (`python3 -B scripts/check_repo.py --with-origin`).** Complete
  cross-repository replay against a full-history checkout of `FormalChem/FormalChem`.
  [`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml) invokes it via
  `workflow_call`, on `pull_request` events that touch `catalog/v05_*`, `scripts/audit.py`,
  `scripts/kernel.py`, `scripts/check_repo.py`, or
  `.github/workflows/{origin-replay,docs-and-release}.yml`, on the monthly `schedule`, and on
  `workflow_dispatch`. On a `v*` tag push,
  [`docs-and-release.yml`](.github/workflows/docs-and-release.yml) calls the workflow and
  blocks the `release-cache` job — GitHub Release and `.olean` cache publication — until the
  replay succeeds; the Pages documentation build is not gated by this replay.

Both modes block on any failure. The standalone mode is the normal contributor path; the replay
mode guards historical integrity at the points where repository history can change.
