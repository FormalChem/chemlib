# chemlib Governance

`chemlib` is the strictly audited core library of the FormalChem project: a machine-checked
Lean 4 foundation for theoretical, computational, and mathematical chemistry. This charter
defines project roles, repository ownership, the promotion standard that governs every module
admitted to the core, and the upstream promotion protocol from the open platform
[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem). Its structure draws on
established governance practices in the Lean 4 ecosystem — including CSLib, Mathlib, and
Physlib — adapted to the scientific verification requirements of chemistry.

For concrete decision tiers, lazy-consensus windows, and merge authority, see
[`DECISION_MAKING.md`](DECISION_MAKING.md). For machine-readable governance paths and review
configuration, see [`formalchem.toml`](formalchem.toml).

---

## 1. Guiding Principles

1. **Kernel soundness and semantic fidelity are both mandatory.** Lean's kernel certifies that
   a proof inhabits a type; independent domain and mathematical review certifies that the type
   accurately captures the intended chemistry. Neither substitutes for the other.
2. **Assumptions are data, never hidden prose.** Physical idealizations, regime boundaries, and
   unit conventions must be explicit typed hypotheses (`ModelAssumptions` or domain-specific
   premise structures) accompanied by satisfiability witnesses and documentation.
3. **Equal bar for all contributors.** Human researchers, Lean formalizers, and AI-assisted
   contributors are held to the exact same verification, review, and attribution standards
   documented in [`CONTRIBUTING.md`](CONTRIBUTING.md). There are no privileged shortcuts around
   CI or independent review.
4. **Honest status reporting.** Proved theorems and unproved specifications are strictly
   separated. Unverified upstream work is never presented as locally reproduced.
5. **Openness and permissive licensing.** All original contributions are accepted under the
   Apache-2.0 license ([`LICENSE`](LICENSE)).

---

## 2. Roles and Working Groups

### 2.1 Project Roles

- **Contributors**: Anyone opening issues, proposing core API, submitting Lean modules,
  authoring documentation, optimizing builds, or performing semantic audits.
- **Core Reviewers (`@FormalChem/chemlib-reviewers`)**: Trusted domain scientists and Lean 4
  maintainers authorized to review promotions into the core library, verify API ergonomics and
  physical fidelity, and approve routine core updates.
- **Maintainers (`@FormalChem/maintainers`)**: Stewards responsible for repository integrity,
  governance, release management, CI and verification scripts, hash-locked statement protection,
  and final merge decisions. During early growth, Core Reviewers and Maintainers may overlap
  until domain rosters expand.

### 2.2 Domain Working Groups

The library was initially split at 136 core modules in `v0.5.0` and now spans 193 modules
across 21 scientific domains. Technical review and long-term curation are organized into four
Domain Working Groups:

| Working Group | Covered Namespaces |
|---|---|
| **WG-1: Mathematical & Systems Foundations** | `Foundations`, `Dynamics`, `Composition`, `Megatheorems`, `Meta` |
| **WG-2: Core Physical & Theoretical Chemistry** | `Structure`, `QuantumChemistry`, `Thermodynamics`, `StatisticalMechanics`, `Kinetics`, `SpectroscopyAndPhotochemistry` |
| **WG-3: Chemical Subdisciplines & Computation** | `OrganicAndInorganic`, `AnalyticalChemistry`, `Biochemistry`, `NuclearAndRadiochemistry`, `ComputationalChemistry` |
| **WG-4: Materials, Interfaces & Applied Chemistry** | `SurfaceAndCatalysis`, `Electrochemistry`, `MaterialsAndSolidState`, `PolymerAndSoftMatter`, `ChemicalEngineering`, `EnvironmentalAndGeochemistry` |

Each Working Group advises on shared abstractions, premise consolidation, naming consistency,
and promotion readiness within its domains.

### 2.3 Maintainer Appointment and Stepping Down

- New Core Reviewers or Maintainers are nominated by an existing Maintainer based on sustained,
  high-integrity contributions (proof engineering, semantic auditing, or tooling stewardship)
  and confirmed under the Tier 3 decision process in [`DECISION_MAKING.md`](DECISION_MAKING.md).
- Any Maintainer or Core Reviewer may step down or move to emeritus status at any time by
  notifying the maintainer group. Inactive maintainers (no repository activity for 12 consecutive
  months without notice) may be transitioned to emeritus status following a public notice period.

---

## 3. Repository Ownership and Import Invariant

`chemlib` is a standalone repository under full human maintainer review. Unlike the open
platform, it has no openly merged zone: `.github/CODEOWNERS` covers the entire tree, and every
pull request requires review from Code Owners before merge.

```codeowners
*                                  @FormalChem/maintainers
/Chemlib/                          @FormalChem/chemlib-reviewers
/Chemlib/Megatheorems/             @FormalChem/maintainers
```

- **Full-repository human review.** Every path — source modules, scripts, governance, catalog
  maps, and configuration — is owned and merged by human maintainers. No bot or automated
  contributor may self-merge.
- **Downward-closed import invariant.** `Chemlib/` depends only on `mathlib`. It **must never**
  import from the open platform (`FormalChem.*`, `Papers`, `Conjectures`, `ComparatorChallenges`,
  or vendored persistence libraries) and must never use bare `import Mathlib`. Because `chemlib`
  does not depend on `FormalChem/FormalChem`, the reverse dependency is topologically impossible;
  `scripts/check_repo.py` additionally enforces the no-cross-layer-import rule within the tree.
- **Zero `needs_revision` policy.** No module may be merged or remain in the core while it
  carries an unresolved `needs_revision` audit finding. The audit ledger
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) is held at zero unresolved `needs_revision`
  and zero `stale` drift as a release gate.
- **Two public stability surfaces.** The **Audited Scientific Catalog** — entries registered in
  [`formalization.yaml`](formalization.yaml) under `standard_only` axiom checks, independent
  dual-blind semantic audit, `L0`–`L3` derivation-depth grading, and premise-witness
  constraints — is distinct from the **Full Lean Public API** — all public `def`, `abbrev`,
  `structure`, field and constructor names, `class`, `instance`,
  `@[chemlib_simp]`/`@[chemlib_dim]` attributes, tactics, and module import paths. Both surfaces
  are versioned under [`DECISION_MAKING.md`](DECISION_MAKING.md) §3.
- **Proportional review.** Routine documentation, CI configuration, and tooling maintenance
  that leaves verification semantics unchanged follows the Tier 0/Tier 1 lightweight review
  path (green CI plus path-owner approval, without dual-blind heterogeneous review, explicit
  Maintainer consensus, or the 7-day public RFC comment window). Tier 1 still follows its
  48-hour lazy-consensus window and the Stage 1 blocking rubrics. Tier 2 promotion and
  cross-module API changes keep the 72-hour lazy-consensus window together with mandatory
  dual-blind heterogeneous review and Domain Working Group sign-off; the 7-day RFC comment
  window applies only to Tier 3, and explicit Maintainer consensus is required only for
  escalated Tier 2 and Tier 3 decisions. Every merge, at every tier, requires green CI and
  review from the owners in `.github/CODEOWNERS`.

---

## 4. Promotion Criteria into `chemlib`

No module may enter or remain in the core library unless it satisfies **all seven hard
requirements** simultaneously. Partial compliance keeps the module in the open platform
`FormalChem/FormalChem` until every criterion is met.

1. **Independent Dual-Blind Semantic Audit (Zero `needs_revision`, Zero `stale`)**
   - The module has a current, append-only audit record in
     [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) produced by **two independent
     heterogeneous model families** operating in clean-room sessions without cross-reading and
     without author history (additional human domain-expert review is encouraged and may
     supplement, but does not waive, the two-model-family dual-blind audit requirement).
   - The conservative joint verdict is `verified_faithful` or `verified_with_caveats`, with
     **zero** unresolved `needs_revision` findings and **zero** `stale` watched-file or
     declaration-set drift.

2. **Zero Forbidden Constructs and Standard Axioms Only**
   - Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`,
     `import all`, `@[csimp]`, or `@[extern]` (outside audited megatheorem entries where
     explicitly registered in `Chemlib/Megatheorems/registry.yaml`, none of which are active by
     default).
   - Every registered declaration compiles as a genuine `theorem` inside its declared defining
     module and passes kernel axiom inspection (`scripts/verify_axioms.sh`) under `standard_only`
     (`propext`, `Classical.choice`, `Quot.sound`).

3. **Downward Closure and Unidirectional Imports**
   - Every transitive internal dependency of the module also resides in `Chemlib/`.
   - Zero imports from the open platform, paper suites, conjectures, comparator challenges, or
     vendored persistence packages, and zero bare `import Mathlib`.

4. **Explicit Typed Physical Premises, Non-Vacuity Witness, and Five-Point `## ModelAssumptions` Docstring**
   - Every physical approximation, domain restriction, and regularity hypothesis must appear
     explicitly in theorem types or in a typed premise structure (`*Assumptions`, `*Hypotheses`,
     `*Premise`, `*Regularity`).
   - **When to declare a premise structure:** New or refactored modules should declare a
     `ModelAssumptions` (or domain-specific premise) structure **only when** at least one of the
     following holds: (a) multiple substantive theorems or core definitions in the module consume
     it directly as an argument (explicitly or via `variable`), (b) a downstream module imports,
     extends, or composes it, or (c) it packages coupled physical equations, balance laws, or
     regularity predicates defining a nontrivial feasible domain. For modules whose theorems only
     require a few independent positivity or scalar domain conditions (`0 < x`), state those
     hypotheses directly in theorem signatures or reuse the shared records in
     `Chemlib.Foundations.Premises`; do not add a standalone `ModelAssumptions` wrapper paired
     only with a forwarding `modelAssumptions_bridge` theorem.
   - Every premise-bearing structure declared in the module is accompanied by a same-file public
     zero-argument satisfiability witness proving the hypotheses are jointly non-vacuous, and the
     module header docstring includes a complete `## ModelAssumptions` section documenting all
     five required points: (1) structure name and local/inherited fields, (2) encoded physical
     idealizations, (3) validity regime and dimensionless window, (4) failure modes when key
     premises are dropped, and (5) regime-independent algebraic/structural results (see
     [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)).

5. **First-Principles Honesty and Physical Faithfulness**
   - Target physical laws are derived from stated premises rather than encoded directly into a
     `def` or assumption field and mislabeled as derivations.
   - Empirical correlations and phenomenological models explicitly state their applicability
     window, unit conventions, and limitations; all five Stage 1 blocking rubrics pass without
     `block`.
   - The module participates in an explicit cross-module or downstream consumption chain: it is
     genuinely reused within `Chemlib.*` or consumed by `FormalChem.*`, rather than standing as an
     isolated formalization of a single problem with no dependent consumers.
   - The module exposes a reusable, general abstract interface. Empirical or fitted models that
     lack such an interface remain in `FormalChem/FormalChem` and are not admitted to `chemlib`.

6. **Mathlib Standard Linter Compliance (Zero Warnings)**
   - The module builds cleanly with `weak.linter.mathlibStandardSet = true`,
     `weak.linter.unusedVariables.analyzeTactics = true`, `weak.linter.style.longFile = 1500`,
     `weak.linter.style.longFileDefValue = 1500`, and `warningAsError = true`, and passes
     `lake lint` (`batteries/runLinter`, via the `Chemlib.LintAll` entry point).
   - Zero-import modules must be explicitly verified so that `weak.*` options cannot silently
     bypass linting.

7. **Full CI Green and Catalog Synchronization**
   - Full build (`lake build`), `lake lint`, `scripts/check_repo.py` (with kernel axiom
     verification enabled), `scripts/docs_build.py --check`, `scripts/self_test_ci.py`, and
     [`formalization.yaml`](formalization.yaml) metadata checks all pass cleanly on the
     promotion pull request.
   - Routine local and pull-request validation runs `python3 -B scripts/check_repo.py` fully
     independently of `FormalChem/FormalChem`, validating the fixed immutable snapshot
     [`catalog/v05_origin_snapshot.json`](catalog/v05_origin_snapshot.json) (including its
     protected digest anchors) and every current audit record; it still requires this
     repository's complete local Git history, only not an external checkout. Full
     cross-repository history replay (`python3 -B scripts/check_repo.py --with-origin`) is
     invoked by [`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml)
     through `workflow_call`, on `pull_request` events that touch `catalog/v05_*`,
     `scripts/{audit,kernel,check_repo}.py`, or
     `.github/workflows/{origin-replay,docs-and-release}.yml`, on the monthly `schedule`, and
     on `workflow_dispatch`. On a `v*` tag push,
     [`docs-and-release.yml`](.github/workflows/docs-and-release.yml) calls it and blocks the
     `release-cache` job — GitHub Release and `.olean` cache publication, not the Pages
     documentation build — until the replay succeeds.

> **Future Criterion 8 (`v0.6`).** Once the bottom-up migration of the core modules to the
> Lean 4 `module` system is complete, an eighth criterion is added: each compiled `.olean` must
> report `isModule == true`. Criteria 1–7 retain their exact numbering and content.

### Review-Standard Reuse

`chemlib` reuses the same `rubric_version: v0.5` adversarial review rubrics maintained in the
open platform `FormalChem/FormalChem` (`review/rubrics/`) — the five Stage 1 blocking angles
(`correctness`, `physical-faithfulness`, `reuse`, `scope`, `attribution`) and four Stage 2
advisory angles — and layers the dual-blind human-maintainer gate and strict linter thresholds
on top of them.

### Demotion and Regression Policy

If a subsequent change introduces an unresolved `needs_revision` audit finding, violates
downward closure, or breaks standard linter compliance, maintainers may either block the PR or —
if an existing defect is discovered post-merge — remediate it immediately or demote the affected
module (together with any dependent modules) back to the open platform until all seven criteria
are restored.

---

## 5. Upstream Promotion Protocol (`FormalChem/FormalChem` → `chemlib`)

Any module incubated in the open platform (`FormalChem.<Domain>.<Module>`), and any new
foundational module contributed directly to the core, follows this five-step protocol:

1. **Self-check in `FormalChem/FormalChem` against all seven criteria above.** The module passes
   the two-model-family dual-blind audit (zero `needs_revision`, zero `stale`), kernel and axiom
   purity, downward closure, explicit premises with non-vacuity witnesses, first-principles
   honesty, strict linter compliance, and full CI with catalog synchronization. It also confirms
   that the module has an explicit cross-module or downstream consumption chain in `Chemlib.*` or
   `FormalChem.*` and exposes a reusable, general abstract interface; empirical or fitted models
   without such an interface stay in `FormalChem/FormalChem` and are not promoted.
2. **Open a promotion PR into `chemlib`.** Move the module to `Chemlib/<Domain>/<Module>.lean`,
   rewrite its namespace to `Chemlib.<Domain>.*`, add it to `scripts/Chemlib/LintAll.lean`, and
   register it in `formalization.yaml` with a non-self-referential dual-commit
   `docs/SEMANTIC_AUDIT.md` entry. Merge after `@FormalChem/chemlib-reviewers` human review and
   green CI.
3. **Cut a new `chemlib` version tag.** Maintainers publish an immutable annotated semantic-version
   tag (for example `v0.5.1` or `v0.6.0`); on the `v*` tag push,
   [`docs-and-release.yml`](.github/workflows/docs-and-release.yml) calls
   [`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml), which runs the
   full cross-repository history replay `python3 -B scripts/check_repo.py --with-origin`
   against `FormalChem/FormalChem` and blocks the `release-cache` job (GitHub Release and
   `.olean` cache publication) until it succeeds.
4. **Sync and clean up the platform in one atomic PR.** In `FormalChem/FormalChem`: (a) raise the
   `chemlib` `rev` to the new tag and update `lake-manifest.json` (changing only the `chemlib`
   entry); (b) delete the local copy at `FormalChem/<Domain>/<Module>.lean`; (c) switch remaining
   imports and fully qualified names to `Chemlib.<Domain>.<Module>`; (d) append the path-map and
   audit-migration record.
5. **Deterministic duplicate-definition guard.** The platform's `scripts/check_repo.py` compares
   the relative sub-paths of `FormalChem/<Domain>/<Module>.lean` against
   `.lake/packages/chemlib/Chemlib/<Domain>/<Module>.lean`; if any module name exists in both
   repositories (a local copy left undeleted after promotion), CI fails immediately.

---

## 6. Open Contribution Principles and Conflict Resolution

- **Transparent public workflow.** All technical discussions, API proposals, semantic audits, and
  code reviews take place on public GitHub issues, discussions, and pull requests.
- **Attribution and upstream hygiene.** Contributions that adapt or vendor external Apache-2.0 or
  MIT libraries must follow the upstream evaluation and independent reproduction policy, with
  pinned commit SHAs and attribution records, and must contain no private paths, credentials, or
  personal data.
- **Constructive scientific disagreement.** Disagreements over mathematical definitions, physical
  approximations, or API design are resolved on technical evidence — concrete counterexamples,
  literature citations, and Lean kernel checks over authority. Unresolved Working Group disputes
  escalate to the Maintainers under [`DECISION_MAKING.md`](DECISION_MAKING.md).
- **Amendments.** Substantive changes to this charter follow the Tier 3 governance process in
  [`DECISION_MAKING.md`](DECISION_MAKING.md); routine textual corrections, link repairs, and
  factual number or description syncs that leave governance rules and policy unchanged follow
  the Tier 0/Tier 1 lightweight path.

