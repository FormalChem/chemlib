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
  `instance`, the public attribute sets `@[chemlib_simp]`, `@[chemlib_dim]`,
  `@[chemlib_stoich_simp]`, `@[chemlib_thermo_simp]`, `@[chemlib_maxwell_simp]`,
  `@[chemlib_legendre_simp]`, `@[chemlib_euler_simp]`, `@[chemlib_balance_simp]`, and
  `@[chemlib_variational_simp]`, tactic names and syntax, and module import paths, including
  the domain `All` barrels and the root `Chemlib` facade. Importing
  `Chemlib.Meta.PositivityPremises`, `Chemlib.Meta.PositivityClasses`,
  `Chemlib.Meta.GcongrClasses`, or `Chemlib.Meta.FunPropClasses` registers the corresponding
  `positivity`, `gcongr`, and `fun_prop` tactic extensions.

**Propositional versus definitional stability.** Theorem and lemma statements are the primary
stability surface: a change to any public theorem type is a breaking change under the rules
below. Definitions are part of the public API only through what the module exposes: files
using `@[expose] public section` expose the bodies of their declarations to importers, so an
exposed definition's body is also part of the Full Lean Public API, whereas declarations
carrying `@[no_expose]` (or placed outside an `@[expose] public section`) keep their
statement and type stable while withholding their body as an implementation detail.

**Global `@[simp]` policy.** Global `@[simp]` declarations are part of the public
simplification surface (the `v0.34.0` baseline recorded **143** global `@[simp]` sites and
the `v0.39.0` tree has **146** public global `@[simp]` FQNs extracted from
`simpExtension.getState`; the earlier regex count of **147** included one `private` theorem
at `Chemlib/Structure/SachsTheorem/Basic.lean:159`). `scripts/api_compat.py` records the
exact FQN list in `global_simp_declarations` and fails closed in `--mode semver-minor` on a
missing baseline, a missing `global_simp_declarations` list, or a removed public global
`@[simp]` entry. Adding, removing, or changing the statement of a global `@[simp]`
declaration is a public API change reviewed under the same SemVer rules; `local`/`scoped`
simp attributes are implementation details and are not part of the public surface. The
public attribute sets (`chemlib_simp`, `chemlib_dim`, `chemlib_stoich_simp`,
`chemlib_thermo_simp`, `chemlib_maxwell_simp`, `chemlib_legendre_simp`,
`chemlib_euler_simp`, `chemlib_balance_simp`, `chemlib_variational_simp`) are likewise
versioned surfaces.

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
raise MINOR, and proof, documentation, and defect fixes raise PATCH. A declaration
scheduled for removal is first marked with `@[deprecated]` and retained for at least one
MINOR release before removal in a MAJOR release; the deprecation message names its
replacement. `scripts/api_compat.py --mode semver-minor` enforces the stamped public
declaration baseline in CI.

For the pre-`v1.0.0` series, the three `NernstPlanck` compatibility aliases marked
`@[deprecated]` (`since := "2026-12-31"`) — `NernstPlanckSystem.gas_pos`,
`NernstPlanckSystem.temperature_pos`, and `NernstPlanckSystem.faraday_pos` — are retained
until the `v1.0.0` freeze, at which point they are scheduled for removal. `FormalChem-PDE`
tracks its own toolchain (Lean `v4.36.0` + `TauCeti`) independently from the core lockstep;
only the zero-`TauCeti` ports under `Chemlib.QuantumChemistry.Continuum` and
`Chemlib.Dynamics.Continuum` follow the `chemlib` toolchain (`v4.37.1`).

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
- **Kernel-backed architecture metrics.** `scripts/architecture_metrics.py --check`
  builds its dependency graph from the Lean kernel `Expr.getUsedConstants` and enforces the
  permanent gates: **11** kernel-admitted core classes, each with at least three distinct
  non-trivial data carriers and at least two distinct external proof-term consumer modules,
  with zero empty-field carriers, zero forwarding stubs, zero `Foundations -> domain`
  reverse imports, zero transitive `Mathlib.MeasureTheory` / `Mathlib.Analysis.Fourier`
  imports in `Foundations` core (**28/28**), `Composition` (**11/11**), and `Structure` core
  (**19/19**, with the explicit barrel/integral exception
  `Chemlib.Structure.CoulsonFormula` and `Chemlib.Structure.All`), and zero new `*Core` /
  `*Quantity` / `*Dimensional*` overlays (G10); zero `ModelAssumptions` tokens in the kernel
  type index and source/catalog (G1, G2); zero unwhitelisted `*Core` (G4), `*Quantity` (G5), and
  `*Instances` (G6) modules; the dimensional-module whitelist (G7); zero same-file namespace
  reopens (G8); and exactly one `## Physical Scope` heading in every non-barrel module (G11,
  **482 / 482**). Separate `*_nonempty` witnesses are reported but excluded from the headline
  theorem count; median proof length and the `<= 2`-line proof share are reported alongside.
  The check runs in `.github/workflows/ci.yml`.

  **G9 retirement rationale.** The one-shot `v0.32 -> v0.33` shrink-only ratchet G9
  (frozen file and non-empty LOC deltas against `b692c1ae`) was retired in `v0.34.0`. G9 was
  a migration guard for the zero-baggage cleanup rather than a permanent invariant, and it
  would block legitimate additive growth; the permanent gates G1, G2, G4–G8, G10, and G11
  (including the per-module non-empty LOC `<= 800` and line-length `<= 100` limits) continue
  to bound baggage and module size without freezing the total library size.
- **Layering guards and anti-gaming tests.** Lean 4.37 `assert_not_exists` and
  `assert_not_imported` guards sit in representative core modules, and a standalone CI
  `#check_assertions!` step verifies them under `warningAsError = true`.
  `scripts/self_test_ci.py` carries a deterministic negative-fixture suite covering
  proof-consumption, short-name shadowing, fake success, instance synthesis, carrier
  proliferation, witness inflation, forwarding stubs, reverse imports, `MeasureTheory`
  leaks, stale type indexes, gzip hygiene, invalid retirement dispositions, the G11
  `## Physical Scope` gate, version parity, linter-bypass patterns, archive shard digest
  tampering, unauthorized manifest package changes, API baseline removal/mutation,
  `SA-INFRA-Premises` shrinkage, and module-mode axiom faults.
- **Metadata-only changes are PATCH.** Re-evaluating a semantic audit, updating
  `L0`–`L3` derivation depth, or editing caveats without changing any Lean declaration
  signature is a PATCH-level change; additive modules, declarations, attributes, tactics,
  or import paths are MINOR before `v1.0.0`.
- **Measured `v0.39.0` state.** **504** Lean files under `Chemlib/` (**482** non-barrel
  modules plus **22** domain `All.lean` barrels) and the root `Chemlib.lean` (**505**
  compiled modules); **462** proved catalog entries (**462 / 462** carrying unique additive
  `canonical_id` values alongside immutable `id` keys) with **9,376** registered theorems;
  **27** audited shared declarations of `Chemlib/Foundations/Premises.lean`; **121**
  premise structures; **482 / 482** non-barrel modules with exactly one `## Physical Scope`
  heading; **18,110** public API declarations (**24,434** kernel type-index declarations)
  and **146** public global `@[simp]` FQNs in the `v0.39.0` tree, with
  `catalog/api_baseline.json.gz` stamped `v0.39.0` (**18,110** declarations, **146**
  global `@[simp]` FQNs; `removed=0, changed=0, added=1,272` against the `v0.34.0` baseline
  of **16,838** declarations and **143** global `@[simp]` sites); **11,857** kernel theorems
  plus **108** separate `*_nonempty` witnesses (median proof length **4** lines,
  `<= 2`-line share **29.08%**); **11** kernel-admitted core classes; **58/58** core
  `Foundations` / `Composition` / `Structure` modules at `MeasureTheory` = 0 and
  `Analysis.Fourier` = 0; **4** `retired_entries` in `formalization.yaml` and **13**
  historical retired-entry records in the audit ledger; **272** `verified_faithful` /
  **190** `verified_with_caveats` / **0** `stale` catalog records, with **0 / 462** active
  entries relying on carried baseline records and superseded records preserved in **8**
  chronological archive shards under `docs/audit_archive/` (each below 2 MB); the **21**
  continuum catalog entries span **24** `.lean` files (**20** under
  `Chemlib/QuantumChemistry/Continuum` including the three helper splits
  `ManyBodyQuadraticFormCore`, `HohenbergKohnContinuumHelpers`, and `HohenbergKohnPairing`,
  plus **4** under `Chemlib/Dynamics/Continuum`); `.olean` cache headroom of **1024 MiB**
  total, **128 MiB** per member, and `MAX_MEMBERS = 16384` in `scripts/get_cache.py`. This
  is a pre-`v1.0.0` candidate foundation; human domain-chemist review precedes the
  `v1.0.0` freeze, and full Mathlib parity is not yet claimed.

### 3.1 Canonical IDs (`v0.35.0`)

Starting in `v0.35.0`, every active entry in [`formalization.yaml`](../formalization.yaml)
and [`catalog/ai_index.json`](../catalog/ai_index.json) carries an additive
`canonical_id` of the form `<Domain>.<Module>`, derived deterministically from `path` by
stripping the leading `Chemlib/` prefix and trailing `.lean` suffix and replacing `/` with
`.`. All **419** entries have unique `canonical_id` values with zero collisions among
themselves or with existing `id` keys; immutable historical `id` values are retained
unchanged so existing links, audit records, and downstream references remain backward
compatible. The directory-backed entry `Electrochemistry-TafelIdentifiability`
(`Chemlib/Electrochemistry/TafelIdentifiability`) maps to
`canonical_id: Electrochemistry.TafelIdentifiability` while keeping
`import_module: Chemlib.Electrochemistry.TafelIdentifiability.Main` in
`catalog/ai_index.json`. `scripts/check_repo.py` enforces presence, path consistency,
uniqueness, and non-collision with `id`; `scripts/self_test_ci.py` exercises fail-closed
negative fixtures; and `scripts/new_module.py` emits `canonical_id` for newly scaffolded
entries.

### 3.2 Pre-`v1.0.0` structural retention decisions

Two groups of modules are intentionally retained unsplit prior to `v1.0.0`:

- **Nine near-800-line modules (`780–798` physical lines).** All nine modules
  (`QuantumChemistry/ClebschGordan.lean`, `QuantumChemistry/AdditionTheorem.lean`,
  `MaterialsAndSolidState/SommerfeldGas.lean`,
  `SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean`,
  `StatisticalMechanics/MeanFieldMagnetization.lean`, `Dynamics/LotkaVolterra.lean`,
  `Meta/Positivity.lean`, `Meta/FunPropContinuity.lean`, and `Kinetics/Autocatalysis.lean`)
  pass the hard `<= 800`-line gate. Splitting them purely for line-count margin would force
  private helper declarations to become `public` across module boundaries under Lean 4's
  `module` system—expanding the pre-`v1.0.0` public API without scientific gain—and would
  mutate owning `module` attributions in `catalog/type_index.json.gz`.
- **Six whitelisted `Dimensional*.lean` overlays (`OVERLAYS`).** All six genuine
  dimensional-analysis modules whitelisted under gate G7 in
  `scripts/architecture_metrics.py` (`Foundations.DimensionalChemistry`,
  `Bridges.DimensionalLaws`, `ChemicalEngineering.DimensionalTransport`,
  `Electrochemistry.DimensionalElectrochemistry`, `Kinetics.DimensionalKinetics`, and
  `SpectroscopyAndPhotochemistry.DimensionalSpectroscopy`) remain standalone rather than
  being split or relocated before `v1.0.0`, avoiding public API expansion under Lean 4's
  `module` system and preserving `catalog/type_index.json.gz` module ownership.

### 3.3 Lean Reservoir readiness

`FormalChem/chemlib` satisfies all **4 / 4** official
[Lean Reservoir inclusion criteria](https://reservoir.lean-lang.org/inclusion-criteria):

1. public, non-fork GitHub repository (`FormalChem/chemlib`);
2. root [`lake-manifest.json`](../lake-manifest.json);
3. OSI-approved license ([`Apache-2.0`](../LICENSE));
4. at least 2 GitHub stars (`>= 2`).

These are static inclusion-checklist criteria; live Reservoir crawl and indexing are
external to the repository and not guaranteed by meeting the checklist, so canonical
installs remain explicit `git` + `rev` pinning (as shown in the README) until the repository
is indexed. Independently of Reservoir indexing, `v0.39.0` remains a pre-`v1.0.0` release
pending external human domain-chemist review of the catalog before the `v1.0.0` freeze.

### 3.4 Dimensional units interop (`v0.36.0`)

`v0.36.0` is an additive MINOR release that completes the dimensional units interop
surface with **0** removed and **0** changed declarations relative to the `v0.34.0`
baseline (`160` added public declarations; **146** public global `@[simp]` FQNs). The release
adds `Quantity.qpow`/`rpow`, `HasQuantityDerivAt`, the ten `Premises.*.toQuantity`
projections, the `dim_check` and `unit_convert` tactic wrappers, and typed quantity
statements and derivative theorems for chemical, electrochemical, kinetic, and transport
laws. Eleven affected catalog entries were re-audited dual-blind at
`73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8`; the coverage ledger, exact Lean FQNs, and the
standalone `chemlib-physlib-bridge` interoperability architecture are documented in
[`DIMENSIONAL_COVERAGE.md`](DIMENSIONAL_COVERAGE.md). `formalization.yaml` records **4**
`retired_entries`, while the audit ledger keeps **13** historical retired-entry records.

### 3.5 Abstraction layers and tactic density (`v0.37.0`)

`v0.37.0` is an additive MINOR release with **0** removed and **0** changed declarations
relative to the `v0.34.0` baseline (`478` added public declarations; **146** public
global `@[simp]` FQNs, unchanged from `v0.36.0`). The release adds nine `Chemlib.Foundations`
abstractions (Fenchel/Legendre duality, conjugate potentials, extensive homogeneity,
Onsager response, reversible generators, Rayleigh–Ritz and entropy variational
principles, monotone dissipative channels, and flux continuity), six substantive
`Chemlib.Bridges` instantiations, and opt-in `Chemlib.Meta` automation: fifteen low-layer
`@[positivity]` extensions in `Chemlib.Meta.PositivityPremises` (imported by
`Chemlib.Meta.Basic`, reaching **431** modules transitively), ten class-projection
`@[positivity]` extensions, twenty `@[gcongr]` rules, eleven `@[fun_prop]` rules, four
opt-in simplification attributes (`chemlib_legendre_simp`, `chemlib_euler_simp`,
`chemlib_balance_simp`, and `chemlib_variational_simp`), and five `macro_rules` tactics
(`chemlib_legendre`, `chemlib_euler`, `chemlib_dissip`, `chemlib_balance`, and
`chemlib_abstraction_simp`). `Chemlib/Electrochemistry/NernstPlanck.lean` marks three
compatibility aliases with `@[deprecated]`, and proof-only cleanups touch
`NernstPlanck.lean`, `TransitionStateTheory.lean`, and `SommerfeldGas.lean` without
changing any theorem statement. `scripts/api_compat.py` now fails closed when a
baseline-recorded global `@[simp]` site is removed. Twenty-two new catalog entries were
audited dual-blind at `64ddbc94c44fd4bf22560809104e6a245adfe9eb`; the ledger records 392
watch-set anchor refreshes at the same commit and **269** `verified_faithful` / **172**
`verified_with_caveats` / **0** `stale` across **441** entries.

### 3.6 Continuum quantum chemistry and dynamics (`v0.38.0`)

`v0.38.0` is an additive MINOR release with **0** removed and **0** changed declarations
relative to the `v0.34.0` baseline (`1,262` added public declarations; **146** public
global `@[simp]` FQNs, unchanged from `v0.37.0`). The release adds 21 pure-Mathlib `v4.37.1`
continuum modules with zero extra dependencies and zero `TauCeti` imports: 17
`Chemlib.QuantumChemistry.Continuum` modules (`ClosedSemiboundedForm`, `ManyBodyConfig`,
`ManyBodySobolevH1`, `ManyBodyAntisymmetric`, `ManyBodySobolevL6`, `CoulombHardy3D`,
`ManyBodyQuadraticForm`, `ManyBodyHamiltonian`, `EssentialSpectrumWeyl`,
`InfiniteMinMax`, `OperatorSpectralBridge`, `AbstractTwoStateHK`, `HohenbergKohnContinuum`,
`DualPairingFenchel`, `LevyLiebFunctional`, `FermionicRepresentability`, and
`HellmannFeynmanVirial`), including 47 zero-`TauCeti` `FormalChem-PDE` contracts, the
Weyl singular-sequence essential spectrum with weak-compact perturbation invariance and an
explicit `ℓ²(ℕ)` witness, infinite-dimensional min-max quantities, dual-pairing Fenchel
duality, the Levy–Lieb functional, constructive Coleman ensemble representability with
explicit Harriman orbitals, and Hellmann–Feynman and virial identities; and 4
`Chemlib.Dynamics.Continuum` modules (`C0Semigroup`, `HeatKernelSemigroup`,
`SpectralGapConvergence`, and `SmoluchowskiEntropy`). The continuum Hohenberg–Kohn
uniqueness statement is UCP-conditional on the explicit `HasUniqueContinuation` hypothesis
and is disclosed as such. Twenty-one new catalog entries were audited dual-blind at
`80a51fa9b5ffd2d7d7fe990b909ccec98859c5e9`; the ledger records **3** `verified_faithful` /
**18** `verified_with_caveats` / **0** `stale` for the new entries, zero anchor refreshes,
and **272** `verified_faithful` / **190** `verified_with_caveats` / **0** `stale` across
**462** entries. The closed-semibounded-form entry is registered under `CORE-QUANT-38`
because `CORE-QUANT-21` is the historical retired identifier retired into `CORE-QUANT-12`.

### 3.7 Pre-`v1.0.0` hardening and API cleanup (`v0.39.0`)

`v0.39.0` is a pre-`v1.0.0` hardening release. `catalog/api_baseline.json.gz` is now stamped
`v0.39.0` with **18,110** public declarations and **146** public global `@[simp]` FQNs
(**0** removed, **0** changed, **0** added against the stamped baseline; **1,272** added
relative to the `v0.34.0` baseline).

- **Effective-domain Lieb convexity and weak lower semicontinuity.**
  `LevyLiebFunctional` proves `liebFunctional_convex` and `liebFunctional_weak_lsc` on the
  convex effective domain `liebEffectiveDomain n q`, with `liebEffectiveDomain_convex`
  proving domain convexity and the non-empty witness
  `densityPairingFunctional_mem_liebEffectiveDomain` witnessing membership for any
  representable density. This replaces the previously unsatisfiable global boundedness
  assumption. `groundEnergy_eq_inf_levyLieb` still requires
  `hunit : ∃ ψ : H1As (n + 1) q, ‖H1As.toL2As ψ‖ = 1` and does not claim attainment;
  `CORE-QUANT-35` remains `verified_with_caveats`.
- **`L2As` / `H1As` wrapper refactor.** `L2As` and `H1As` are refactored from `abbrev` to
  `def` wrappers inheriting Mathlib `NormedAddCommGroup` / `InnerProductSpace`, eliminating
  all 8 `attribute [-instance]` lines, the priority-2000 `CoeFun` / `Norm` local instances,
  and 3 `_impl` helpers (`seminorm_eq_of_mk_eq_impl`, `seminorm_eq_of_quotient_eq_impl`,
  `theorem_4E1_stability_impl`). A downstream defeq regression test was added to
  `ChemlibTest/ContinuumManyBody.lean`; `scripts/check_repo.py` now rejects bare
  `attribute [-instance]` / `[-simp]` in `Chemlib/`.
- **Intentional pre-`v1.0.0` API cleanup disclosure.** The following 7 internal/diamond
  Continuum symbols were removed between `v0.38.0` (`e9b7882a`) and `v0.39.0` (`bd4f3cc6`)
  as an intentional pre-`v1.0.0` API cleanup before the `v1.0.0` freeze:
  - `Chemlib.QuantumChemistry.Continuum.instH1AsDualAddCommGroup`
  - `Chemlib.QuantumChemistry.Continuum.instH1AsDualContinuousAdd`
  - `Chemlib.QuantumChemistry.Continuum.instInnerProductSpaceH1As`
  - `Chemlib.QuantumChemistry.Continuum.instInnerProductSpaceL2As`
  - `Chemlib.QuantumChemistry.Continuum.seminorm_eq_of_mk_eq_impl`
  - `Chemlib.QuantumChemistry.Continuum.seminorm_eq_of_quotient_eq_impl`
  - `Chemlib.QuantumChemistry.Continuum.theorem_4E1_stability_impl`

  Zero registered catalog theorems and zero downstream `FormalChem` declarations were
  removed or altered by this cleanup.
- **Normalized kernel type and exact global simp baseline.** `catalog/api_baseline.json.gz`
  records the normalized kernel `type_sha256` of every public declaration and the exact FQN
  `global_simp_declarations` list (**146** public global `@[simp]` declarations from
  `simpExtension.getState`; the previous regex count of **147** included one `private`
  theorem at `Chemlib/Structure/SachsTheorem/Basic.lean:159`).
  `scripts/api_compat.py --mode semver-minor` fails closed on a missing baseline or missing
  `global_simp_declarations`.
- **Provenance restoration.** Root `NOTICE` (listed in `lakefile.toml` `licenseFiles`) and
  per-file `FormalChem-PDE Contributors and FormalChem Contributors` copyright headers were
  restored on all 13 ported Continuum files; `openai/math` and
  `lieb-oxford-lean-archive` attributions are recorded in `NOTICE`.
- **Release and cache workflow hardening.** `.github/workflows/docs-and-release.yml` removed
  `--pre-audit` and now runs `python3 -B scripts/check_repo.py`,
  `scripts/api_compat.py --mode semver-minor`, and `lake exe module-system`;
  `toolchain-compat.yml` is separated from current-release version checks.
  `tools/ChemlibCache/CacheMain.lean` fixes Python interpreter resolution and root
  detection; `scripts/cache_release.py` filters strictly to active `Chemlib/**` modules;
  `scripts/get_cache.py` enforces `MAX_MEMBERS = 16384`.
- **Semantic audit re-anchor.** At `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76`, 17 entries
  (14 Continuum entries and 3 Onsager response entries) were re-anchored with refreshed
  `watched_files`; `CORE-QUANT-33` corrects the UCP-conditional caveat to uniqueness of
  external potentials up to an a.e. constant, and `CORE-QUANT-35` records the
  effective-domain Lieb updates. The ledger remains at **462** entries with **272**
  `verified_faithful`, **190** `verified_with_caveats`, and **0** `stale`.
- **Pre-`v1.0.0` status.** `v0.39.0` remains a pre-`v1.0.0` release pending external human
  domain-chemist review before the `v1.0.0` freeze.

## 4. Promotion rules

### 4.1 Catalog entries and modules

A module enters the core library only when it satisfies all seven criteria in
[`GOVERNANCE.md`](../GOVERNANCE.md#4-promotion-criteria-into-chemlib): a fresh
independent dual-blind semantic audit with zero `needs_revision` and zero `stale`
findings; zero forbidden constructs and `standard_only` axioms; downward-closed imports;
explicit typed premises with non-vacuity witnesses and the five-point
`## Physical Scope` docstring; physical faithfulness and a real consumption chain; zero
Mathlib standard linter warnings; and full CI green with catalog synchronization.

Promotion also requires:

- registration in `formalization.yaml` with the exact `verified_declarations` list;
- metadata in `catalog/semantic_metadata.yaml` (`derivation_depth`, `primary_theorem`,
  `reference`, `rationale`, `caveats_en`);
- an audit record in `docs/SEMANTIC_AUDIT.md` anchored at an immutable commit with two
  independent auditor families disjoint from the authoring family, and the same
  `record_id` and caveats mirrored in `catalog/semantic_metadata.yaml` (auditor model
  identity is self-attested; human domain-chemist review precedes `v1.0.0`);
- regeneration of `catalog/ai_index.json` and the blueprint sources, and an update of
  the domain barrel (`Chemlib/<Domain>/All.lean`) and `scripts/Chemlib/LintAll.lean`.

### 4.2 Core classes

A new carrier-parameterized typeclass is promoted only when it:

- declares the class and its generic theorems in a dedicated `*Class` or interface module
  and provides at least three distinct non-trivial data-carrying instances;
- has at least two distinct external proof-term consumer modules, verified through the
  Lean kernel `Expr.getUsedConstants` dependency graph with explicit carrier adjudication
  in `catalog/carriers.yaml`;
- is registered in `scripts/architecture_metrics.py` and passes the permanent threshold
  check (`--check`);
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
  `ChemlibTest/TacticsCRN.lean`, `ChemlibTest/TacticsMaxwell.lean`, and
  `ChemlibTest/TacticsUnits.lean`);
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
python3 -B scripts/architecture_metrics.py --check
python3 -B scripts/self_test_ci.py
python3 -B scripts/api_compat.py --mode report
python3 -B scripts/check_repo.py
lake test
bash scripts/check_examples.sh
bash scripts/check_tests.sh
```

CI additionally runs the standalone import-assertion check:

```bash
printf 'import Chemlib.LintAll\nimport Mathlib.Analysis.Calculus.Conformal.NormedSpace\nimport Mathlib.Topology.Compactification.StoneCech\n#check_assertions!\n' | lake env lean -j1 -DwarningAsError=true --stdin
```

The release must report **100%** audit coverage with zero `stale` entries, satisfy the
release verification contract of §3, update [`CHANGELOG.md`](../CHANGELOG.md), and keep
the English and Chinese documentation mirrors consistent.
