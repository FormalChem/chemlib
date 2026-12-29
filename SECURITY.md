# Security Policy

`chemlib` is a machine-checked Lean 4 chemistry library and the foundation of the FormalChem
project. We treat both conventional software vulnerabilities and **soundness or trust-boundary
defects** as security issues.

## Reporting a vulnerability or soundness defect

Please report privately through GitHub Security Advisories:

- <https://github.com/FormalChem/chemlib/security/advisories/new>

Do **not** open a public issue, pull request, or discussion for an unreported vulnerability or
soundness defect. If GitHub Security Advisories are unavailable to you, contact the repository
maintainers listed in [`.github/CODEOWNERS`](.github/CODEOWNERS) to request a private channel.

Please include:

- the affected release tag or commit SHA (`git rev-parse HEAD`);
- the affected file, catalog entry ID, or declaration name;
- a minimal reproduction (a Lean snippet, or the command and its unexpected output);
- the impact you believe it has, and any suggested fix or mitigation.

## In scope

- **Kernel or axiom soundness:** a registered declaration that fails to check under the three
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), or any path that admits
  `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `@[csimp]`, or `@[extern]`.
- **Verification or audit bypass:** defects in `scripts/check_repo.py`, `scripts/kernel.py`,
  `scripts/audit.py`, `scripts/architecture_metrics.py`, `scripts/api_compat.py`,
  `scripts/self_test_ci.py`, or the CI workflows that let an unaudited or stale declaration pass
  as verified, or that bypass the archive-shard digest checks or the SemVer API baseline.
- **Semantic fidelity defects:** a theorem whose statement does not mean what its catalog title,
  `## Physical Scope` section, or audit record claims, including vacuous premise structures.
- **Release and cache integrity:** tampering or verification gaps in `scripts/get_cache.py`,
  `scripts/cache_release.py`, `.olean` release archives, or the documentation build.
- **Public hygiene:** accidental disclosure of credentials, private paths, or personal data in
  the repository or its generated artifacts.

## Out of scope

- Modelling limitations that are already disclosed as caveats in `catalog/semantic_metadata.yaml`
  or `docs/SEMANTIC_AUDIT.md` (reporting a missing caveat is still welcome).
- Pure documentation typos or broken links without a security or soundness consequence.
- Vulnerabilities in upstream `mathlib`, Lean 4, or third-party tooling; please report those to
  their respective maintainers, though we welcome a note if `chemlib` needs a pinned upgrade.

## Trust model and audit disclosure

Independent semantic audits are performed by two AI auditor families distinct from the
generating model family, in clean-room sessions. Auditor model identity is **self-attested** by
each reviewing agent rather than cryptographically attested, as disclosed in
[`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md). Human domain-chemist review of the catalog
is required before the `v1.0.0` freeze.

## Supported versions

`chemlib` is pre-`v1.0.0`. Security and soundness fixes are provided for the latest published
release tag on `main`; older pre-1.0 releases are not maintained.

## Process and disclosure

We aim to acknowledge reports within **5 business days** and to provide an initial assessment
within **10 business days**. Valid reports are fixed on a private branch, verified with the
full CI suite, and disclosed in a GitHub Security Advisory and release notes after a fix is
available. Reporters are credited unless they prefer to remain anonymous. We will not pursue
action against good-faith security research that respects this policy and avoids privacy
violations or service disruption.
