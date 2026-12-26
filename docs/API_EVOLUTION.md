# API Evolution and Compatibility Contract

This document codifies how the public API of `chemlib` evolves: the `@[deprecated]`
lifecycle, the zero-regression compatibility contract between releases, and the rules
for promoting new declarations, modules, tactics, and core classes into the library.
It complements [`DECISION_MAKING.md`](../DECISION_MAKING.md) (semantic versioning and
decision tiers) and [`GOVERNANCE.md`](../GOVERNANCE.md) (the seven promotion criteria).

A Chinese translation is available at
[docs/zh-CN/API_EVOLUTION.md](zh-CN/API_EVOLUTION.md).

## 1. Compatibility surfaces

Two surfaces are versioned, as defined in [`DECISION_MAKING.md`](../DECISION_MAKING.md):

- **Audited Scientific Catalog.** Every entry registered in
  [`formalization.yaml`](../formalization.yaml): each registered theorem is proved under
  the `standard_only` axiom profile (`propext`, `Classical.choice`, `Quot.sound`), carries
  a current independent heterogeneous dual-blind semantic audit in
  [`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md), and is graded `L0`–`L3` in
  [`catalog/semantic_metadata.yaml`](../catalog/semantic_metadata.yaml).
- **Full Lean Public API.** Every public element a downstream Lean project can import or
  depend on: public `def`, `abbrev`, `structure`, field and constructor names, `class`,
  `instance`, `@[chemlib_simp]`, `@[chemlib_dim]`, `@[chemlib_stoich_simp]`,
  `@[chemlib_thermo_simp]`, and `@[chemlib_maxwell_simp]` attributes, tactic names and
  syntax, and module import paths, including the domain `All` barrels and the root
  `Chemlib` facade.

## 2. `@[deprecated]` API lifecycle

Before `v1.0.0`, every release is backward-compatible and additive. When a public
declaration must be renamed, moved, re-typed, or replaced, it follows this lifecycle:

1. **Introduce the replacement.** Add the new public declaration (or module) with its
   full catalog registration, semantic audit, and documentation. The new form must be
   proved before the old form is deprecated.
2. **Mark the old declaration deprecated.** Attach Lean's
   `@[deprecated "Use <replacement> instead. <migration note>" (since := "<version>")]`
   attribute to the old declaration. The deprecated declaration keeps its exact name,
   type, and proof, so existing downstream code continues to compile and check without
   changes; the attribute emits a warning that names the replacement.
3. **Keep an alias or forwarding definition.** Where the old declaration was a `def`,
   `abbrev`, `structure`, `class`, `instance`, or tactic, keep a forwarding alias with
   the original signature that resolves to the new definition. Attribute registrations
   (`@[chemlib_simp]` and the other domain attributes) are carried on the replacement
   lemma so that existing simp sets keep the same normal forms.
4. **Retain for at least one MINOR release.** A deprecated declaration is not removed in
   the same release that introduces its replacement. It remains kernel-checked, remains
   covered by the audit ledger, and remains listed in the API map until the removal
   release.
5. **Remove only with a documented migration.** Removal of a Full Lean Public API element
   raises at least MINOR before `v1.0.0` and MAJOR after `v1.0.0`. The removal release
   records the migration in [`CHANGELOG.md`](../CHANGELOG.md) and, where a multi-step
   migration is needed, in a `docs/MIGRATION_*.md` note. The affected catalog entry is
   recorded as `retired_entry` with an explicit `retired_into` target whose audited
   declaration set contains the mapped declarations (`scripts/audit.py` enforces this
   mapping and requires the target to be re-audited after retirement).

Deprecated declarations are not exempt from verification: they still compile under
`warningAsError = true`, still pass the Mathlib standard linter, and still pass kernel
axiom inspection. A deprecation never weakens the `standard_only` axiom profile.

## 3. Zero-regression compatibility contract

Each release must demonstrate that no previously registered declaration regressed:

- **Kernel identity of prior declarations.** Every declaration registered in the previous
  release remains present in the pinned Lean 4.36 kernel with an identical name, type,
  and `standard_only` axiom profile. For `v0.31.0`, all **8,825/8,825** `v0.30.0`
  registered declarations remain present under the `standard_only` axiom profile; the
  catalog grew additively to **9,310** registered theorems across **424** proved entries.
- **Declaration and audit coverage.** `python3 -B scripts/check_repo.py` enforces that
  every catalog entry has a fresh audit record, that the audited declaration set equals
  the registered declaration set exactly, that the watched-file closure is complete, and
  that all registered declarations use only the standard axioms.
- **Catalog and metadata synchronization.** `formalization.yaml`,
  `catalog/semantic_metadata.yaml`, `catalog/ai_index.json`, the blueprint sources, and
  both language versions of [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) and
  [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) are checked for staleness
  (`scripts/docs_build.py --check`, `scripts/export_ai_index.py --check`,
  `scripts/build_blueprint.py --check`).
- **Architecture thresholds.** `scripts/architecture_metrics.py` enforces cumulative
  structural invariants: zero files over 800 lines, zero bare `import Mathlib.Tactic`
  lines, zero domain bare-constant modules without `Premises` signatures, zero domain
  modules without `Quantity` coverage, zero non-terminal islands, and minimum core-class,
  generic-theorem, tactic, and cross-domain adoption counts
  (`--check-v031` for `v0.31.0`).
- **Metadata-only changes are PATCH.** Re-evaluating a semantic audit, updating
  `L0`–`L3` derivation depth, or editing caveats without changing any Lean declaration
  signature is a PATCH-level change; additive modules, declarations, attributes, tactics,
  or import paths are MINOR before `v1.0.0`.

## 4. Promotion rules

### 4.1 Catalog entries and modules

A module enters the core library only when it satisfies all seven criteria in
[`GOVERNANCE.md`](../GOVERNANCE.md#4-promotion-criteria-into-chemlib): a fresh
independent dual-blind semantic audit with zero `needs_revision` and zero `stale`
findings; zero forbidden constructs and `standard_only` axioms; downward-closed imports;
explicit typed premises with non-vacuity witnesses and the five-point
`## ModelAssumptions` docstring; physical faithfulness and a real consumption chain; zero
Mathlib standard linter warnings; and full CI green with catalog synchronization.

Promotion also requires:

- registration in `formalization.yaml` with the exact `verified_declarations` list;
- metadata in `catalog/semantic_metadata.yaml` (`derivation_depth`, `primary_theorem`,
  `reference`, `rationale`, `caveats_en`);
- an audit record in `docs/SEMANTIC_AUDIT.md` anchored at an immutable commit with two
  independent auditor families disjoint from the authoring family, and the same
  `record_id` and caveats mirrored in `catalog/semantic_metadata.yaml`;
- regeneration of `catalog/ai_index.json` and the blueprint sources, and an update of
  the domain barrel (`Chemlib/<Domain>/All.lean`) and `scripts/Chemlib/LintAll.lean`.

### 4.2 Core classes

A new carrier-parameterized typeclass (such as `DynamicalFlowSystem` and
`MolecularStructureSystem` in `v0.31.0`, the thirteenth and fourteenth core classes) is
promoted only when it:

- declares the class and its generic theorems in a dedicated `*Class` or interface module
  and provides at least one named carrier instance;
- adds the class to `scripts/architecture_metrics.py` (`CLASSES`), together with its
  instance count and generic-theorem count, and raises the versioned threshold check
  (`--check-v031` and successors);
- documents the class, its carrier data, and its instances in
  [`API_MAP.md`](API_MAP.md) and [`zh-CN/API_MAP.md`](zh-CN/API_MAP.md);
- adds a regression check in `ChemlibTest/` that exercises the class through at least one
  instance and one generic theorem.

### 4.3 Tactics and attributes

A new tactic or simp attribute (such as the `elab`/`TacticM` decision procedures
`chemlib_crn`, `chemlib_maxwell`, `chemlib_convert`, and `chemlib_interval` in
`v0.31.0`) is promoted only when it:

- is registered with a stable syntax name and has standalone positive and negative-guard
  (`fail_if_success`) tests in `ChemlibTest/`, together with library proofs where
  applicable (in `v0.31.0`, all four tactics are deployed in real `Chemlib/` theorems,
  with standalone tests in `ChemlibTest/V31TacticsCRN.lean`,
  `ChemlibTest/V31TacticsMaxwell.lean`, and `ChemlibTest/V31TacticsUnits.lean`);
- is listed in the tactics section of [`API_MAP.md`](API_MAP.md) and its Chinese mirror;
- is exercised by a dedicated regression suite in `ChemlibTest/` (for `v0.31.0`,
  `ChemlibTest/V31TacticsCRN.lean`, `ChemlibTest/V31TacticsMaxwell.lean`, and
  `ChemlibTest/V31TacticsUnits.lean`);
- is reflected in the architecture metric counts for chemistry tactic modules and
  chemistry simp rules.

### 4.4 Retiring catalog entries

Retirement is an explicit, audited operation: the retired entry receives a final
`retired_entry` audit record whose `retired_into` target must be an active catalog entry
audited after the retirement, and every declaration of the retired entry must map by
namespace substitution onto a declaration of the target. Retired records carry empty
declaration sets and empty watched-file sets; their history remains in the append-only
ledger.

## 5. Release checklist

Every release that changes the public surface runs, with `LEAN_NUM_THREADS=1`:

```bash
lake build
lake lint
lake exe module-system
python3 -B scripts/check_repo.py
python3 -B scripts/docs_build.py --check
python3 -B scripts/build_blueprint.py --check
python3 -B scripts/export_ai_index.py --check
python3 -B scripts/architecture_metrics.py --check-v031
python3 -B scripts/self_test_ci.py
bash scripts/check_examples.sh
```

The release must report **100%** audit coverage with zero `stale` entries, preserve the
zero-regression contract of §3, update [`CHANGELOG.md`](../CHANGELOG.md), and keep the
English and Chinese documentation mirrors consistent.
