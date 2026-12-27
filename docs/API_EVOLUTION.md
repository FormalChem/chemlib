# API Evolution and Compatibility Contract

This document codifies how the public API of `chemlib` evolves: the pre-1.0 lockstep
breaking-change and audit policy, the release verification contract, and the rules for
promoting new declarations, modules, tactics, and core classes into the library. It
complements [`DECISION_MAKING.md`](../DECISION_MAKING.md) (semantic versioning and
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

## 2. Pre-1.0 lockstep breaking-change policy

Before `v1.0.0`, `chemlib` is a pre-1.0 library and does **not** promise
backward-compatible additive-only releases, compatibility shims, forwarding aliases, or
`@[deprecated]` retention cycles. A release may rename, move, re-type, or delete public
declarations when doing so removes real architectural baggage; every breaking Full Lean
Public API change raises at least MINOR before `v1.0.0`. Breaking changes are allowed,
but they are never silent: they are delivered in lockstep with the following obligations.

1. **Same-release library synchronization.** The Lean change lands together with its
   `formalization.yaml` registration, `catalog/semantic_metadata.yaml` metadata, API map,
   blueprint sources, and generated index artifacts, so the repository is internally
   consistent at the tagged commit.
2. **Lockstep downstream migration with Lean equivalence proofs.** Downstream consumers
   pinned to the previous release migrate in the same release window. Every protected
   downstream declaration is accounted for: unchanged declarations keep their existing
   identity, while changed declarations are migrated with kernel-checked Lean
   equivalence proofs (`OldStatement ↔ NewStatement`) under the `standard_only` axiom
   profile instead of blindly refreshing fingerprint baselines.
3. **Fresh dual-blind re-audit.** Every affected catalog entry receives a new
   independent heterogeneous dual-blind audit at the new commit, with two auditor
   families disjoint from the generating model family. The release gate is zero
   unresolved `needs_revision` and zero `stale`.
4. **Explicit retirement auditing.** A catalog entry removed from `formalization.yaml`
   receives a final `retired_entry` audit record carrying:
   - `retired_into`, the active target entry;
   - `declaration_map`, mapping every previously audited declaration of the retired
     entry to `{target_entry, target_fqn}` (multi-target splits are supported);
   - `removed_declarations`, listing any declaration genuinely deleted with a reason.

   The partition `removed_declarations ∪ keys(declaration_map)` must equal the retired
   entry's previous audited declaration set exactly; every target entry must be an
   active catalog entry re-audited at or after the retirement commit; and every mapped
   declaration must be present in its target's audited declaration set
   (`scripts/audit.py` enforces all three conditions). Real surviving caveats of a
   retired entry are carried onto the receiving entry rather than dropped.
5. **Caveat synchronization.** `catalog/semantic_metadata.yaml` mirrors each active
   record's `record_id` and `caveats_en`; `scripts/check_repo.py` enforces
   `caveats_en == caveats`, so stale or false caveats are corrected in both the ledger
   and the metadata together.

After `v1.0.0`, standard semantic versioning applies: removing, renaming, moving, or
re-typing any Full Lean Public API element raises MAJOR, backward-compatible additions
raise MINOR, and proof, documentation, and defect fixes raise PATCH.

## 3. Release verification contract

Each release must demonstrate that the delivered state is kernel-clean, audited, and
internally synchronized:

- **Declaration and audit coverage.** `python3 -B scripts/check_repo.py` enforces that
  every catalog entry has a fresh audit record, that the audited declaration set equals
  the registered declaration set exactly, that the watched-file closure is complete, and
  that all registered declarations use only the standard axioms.
- **Catalog and metadata synchronization.** `formalization.yaml`,
  `catalog/semantic_metadata.yaml`, `catalog/ai_index.json`, the blueprint sources, and
  both language versions of [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) and
  [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) are checked for staleness
  (`scripts/docs_build.py --check`, `scripts/export_ai_index.py --check`,
  `scripts/build_blueprint.py --check`). `catalog/type_index.json.gz` is checked against
  the live kernel declaration index.
- **Kernel-backed architecture metrics.** `scripts/architecture_metrics.py --check-v032`
  builds its dependency graph from the Lean kernel `Expr.getUsedConstants` and enforces:
  every retained core class has at least three distinct non-trivial data carriers and at
  least two distinct external proof-term consumer modules; zero empty-field carriers;
  zero forwarding stubs; zero `Foundations -> domain` reverse imports; zero transitive
  `Mathlib.MeasureTheory` / `Mathlib.Analysis.Fourier` imports in `Foundations` core
  (**19/19**), `Composition` (**11/11**), and `Structure` core (**19/19**, with the
  explicit barrel/integral exception `Chemlib.Structure.CoulsonFormula` and
  `Chemlib.Structure.All`); and zero new `*Core` / `*Quantity` / `*Dimensional*`
  overlays. Separate `*_nonempty` witnesses are reported but excluded from the headline
  theorem count; median proof length and the `<= 2`-line proof share are reported
  alongside. The check runs in `.github/workflows/ci.yml`.
- **Layering guards and anti-gaming tests.** Lean 4.36 `assert_not_exists` and
  `assert_not_imported` guards sit in representative core modules, and a standalone CI
  `#check_assertions!` step verifies them under `warningAsError = true`.
  `scripts/self_test_ci.py` carries **12** deterministic negative fixtures covering
  proof-consumption, short-name shadowing, fake success, instance synthesis, carrier
  proliferation, witness inflation, forwarding stubs, reverse imports, `MeasureTheory`
  leaks, stale type indexes, gzip hygiene, and invalid retirement dispositions.
- **Metadata-only changes are PATCH.** Re-evaluating a semantic audit, updating
  `L0`–`L3` derivation depth, or editing caveats without changing any Lean declaration
  signature is a PATCH-level change; additive modules, declarations, attributes, tactics,
  or import paths are MINOR before `v1.0.0`.
- **Measured `v0.32.0` state.** **455** Lean files under `Chemlib/` (Δ **−17** files,
  **−1,541** non-empty LOC, **−2,517** code-only non-empty LOC relative to `v0.31.0`);
  **420** proved catalog entries with **9,116** verified catalog declarations; **11,011**
  kernel theorems plus **109** separate `*_nonempty` witnesses (median proof length
  **4** lines, `<= 2`-line share **28.91%**); **11** kernel-admitted core classes;
  **49/49** core `Foundations` / `Composition` / `Structure` modules at `MeasureTheory`
  = 0 and `Analysis.Fourier` = 0; **12** negative CI fixtures; **4** retired entries
  with **61/61** declaration mappings. This is a clean, baggage-free foundation; it does
  not yet claim full Mathlib parity.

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

A new carrier-parameterized typeclass is promoted only when it:

- declares the class and its generic theorems in a dedicated `*Class` or interface module
  and provides at least three distinct non-trivial data-carrying instances;
- has at least two distinct external proof-term consumer modules, verified through the
  Lean kernel `Expr.getUsedConstants` dependency graph with explicit carrier adjudication
  in `catalog/carriers.yaml`;
- is registered in `scripts/architecture_metrics.py` and raises the versioned threshold
  check (`--check-v032` and successors);
- documents the class, its carrier data, and its instances in
  [`API_MAP.md`](API_MAP.md) and [`zh-CN/API_MAP.md`](zh-CN/API_MAP.md);
- adds a regression check in `ChemlibTest/` that exercises the class through at least one
  instance and one generic theorem.

In `v0.32.0` the **11** kernel-admitted core classes are `ChemicalMixture`,
`ThermodynamicPhase`, `ReactionNetworkSystem`, `QuantumHamiltonianSystem`,
`EquationOfState`, `CanonicalEnsemble`, `ActivatedRateLaw`, `AdsorptionIsotherm`,
`StoichiometricSystem`, `LinearTransportLaw`, and `ReversibleInterface`. The former
`DynamicalFlowSystem`, `MolecularStructureSystem`, and `LinearFluxLaw` interfaces were
demoted to plain structures (`DynamicalFlow`, `MolecularStructure`, `LinearFluxLaw`)
because they did not meet the carrier and consumer admission bar.

### 4.3 Tactics and attributes

A new tactic or simp attribute is promoted only when it:

- is registered with a stable syntax name and has standalone positive and negative-guard
  (`fail_if_success`) tests in `ChemlibTest/`, together with library proofs where
  applicable (in `v0.32.0`, `chemlib_crn`, `chemlib_maxwell`, `chemlib_convert`, and
  `chemlib_interval` are genuine `elab`/`TacticM`/`MetaM` decision procedures deployed in
  real `Chemlib/` theorems, with standalone tests in
  `ChemlibTest/V31TacticsCRN.lean`, `ChemlibTest/V31TacticsMaxwell.lean`, and
  `ChemlibTest/V31TacticsUnits.lean`);
- is listed in the tactics section of [`API_MAP.md`](API_MAP.md) and its Chinese mirror;
- is exercised by a dedicated regression suite in `ChemlibTest/`;
- is reflected in the architecture metric counts for chemistry tactic modules and
  chemistry simp rules.

`chemlib_maxwell` consumes an explicit `SliceC2` witness (`ContDiffAt ℝ 2` on the slice)
and derives mixed-partial symmetry through `MaxwellRelations.mixedPartials_commute`; it
does not synthesize `ContDiffAt ℝ 2` automatically.

### 4.4 Retiring catalog entries

Retirement is an explicit, audited operation: the retired entry receives a final
`retired_entry` audit record whose `retired_into` target must be an active catalog entry
re-audited at or after the retirement commit. The record carries an exact
`declaration_map` (every previously audited declaration mapped to
`{target_entry, target_fqn}`) and `removed_declarations` (any genuinely deleted
declaration with a reason); the union of both must equal the retired entry's previous
audited declaration set. Retired records carry empty declaration sets and empty
watched-file sets; their history remains in the append-only ledger, and their surviving
caveats are carried onto the receiving entries.

## 5. Release checklist

Every release that changes the public surface runs, with `LEAN_NUM_THREADS=1`:

```bash
lake build
lake lint
lake exe module-system
python3 -B scripts/docs_build.py --check
python3 -B scripts/export_ai_index.py --check
python3 -B scripts/build_blueprint.py --check
python3 -B scripts/architecture_metrics.py --check-v032
python3 -B scripts/self_test_ci.py
python3 -B scripts/check_repo.py
bash scripts/check_examples.sh
```

CI additionally runs the standalone import-assertion check:

```bash
printf 'import Chemlib.LintAll\nimport Mathlib.Analysis.Calculus.Conformal.NormedSpace\nimport Mathlib.Topology.Compactification.StoneCech\n#check_assertions!\n' | lean -j1 -DwarningAsError=true --stdin
```

The release must report **100%** audit coverage with zero `stale` entries, satisfy the
release verification contract of §3, update [`CHANGELOG.md`](../CHANGELOG.md), and keep
the English and Chinese documentation mirrors consistent.
