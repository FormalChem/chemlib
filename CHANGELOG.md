# Changelog

## [0.39.0] - 2027-01-02

### Pre-`v1.0.0` Hardening and API Cleanup

- **Effective-domain Lieb duality.** `LevyLiebFunctional` now proves
  `liebFunctional_convex` and `liebFunctional_weak_lsc` on the convex effective domain
  `liebEffectiveDomain n q`, with `liebEffectiveDomain_convex` and the non-empty witness
  `densityPairingFunctional_mem_liebEffectiveDomain` for any representable density. This
  replaces the previously unsatisfiable global boundedness assumption.
  `groundEnergy_eq_inf_levyLieb` still requires `hunit : ∃ ψ, ‖H1As.toL2As ψ‖ = 1` and does
  not claim attainment; `CORE-QUANT-35` remains `verified_with_caveats`.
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
  removed or altered.
- **Normalized kernel type and exact global simp baseline.** `catalog/api_baseline.json.gz`
  is stamped `v0.39.0` and records the full normalized kernel `type_sha256` of every public
  declaration together with the exact FQN `global_simp_declarations` list (**146** public
  global `@[simp]` declarations from `simpExtension.getState`; the previous regex count of
  **147** included one `private` theorem at
  `Chemlib/Structure/SachsTheorem/Basic.lean:159`). `scripts/api_compat.py --mode
  semver-minor` fails closed on a missing baseline or missing `global_simp_declarations`.
- **Provenance restoration.** Root `NOTICE` (listed in `lakefile.toml` `licenseFiles`) and
  per-file `FormalChem-PDE Contributors and FormalChem Contributors` copyright headers were
  restored on all 13 ported Continuum files; `NOTICE` also records the `openai/math` and
  `lieb-oxford-lean-archive` attributions.
- **Release and cache workflow hardening.** `.github/workflows/docs-and-release.yml` removed
  `--pre-audit` and now runs `python3 -B scripts/check_repo.py`,
  `scripts/api_compat.py --mode semver-minor`, and `lake exe module-system`;
  `.github/workflows/toolchain-compat.yml` is separated from current-release version checks.
  `tools/ChemlibCache/CacheMain.lean` fixes Python interpreter resolution and root
  detection; `scripts/cache_release.py` filters strictly to active `Chemlib/**` modules;
  `scripts/get_cache.py` enforces `MAX_MEMBERS = 16384`.

### Semantic Audit, Compatibility, and Docs

- Re-anchored **17** catalog entries at `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` with
  refreshed `watched_files` and unchanged `audited_declarations`: 14 Continuum entries
  (including `CORE-QUANT-33` and `CORE-QUANT-35`) and 3 Onsager response entries
  (`M7-W7-OnsagerResponse`, `M7-W9-ResponseSpectrumBridge`, `M7-W10-ResponseTactics`).
  `CORE-QUANT-33` corrects the UCP-conditional caveat to uniqueness of external potentials
  up to an a.e. constant; `CORE-QUANT-35` records the effective-domain Lieb updates; the
  Continuum records note the `L2As`/`H1As` wrapper refactor and `NOTICE`/header restoration,
  and the response and `CORE-DYN-13` records note the docstring scope clarifications. The
  ledger remains at **462** proved catalog entries with **272** `verified_faithful`,
  **190** `verified_with_caveats`, and **0** `stale`, covering **9,376** registered theorem
  declarations.
- `scripts/api_compat.py --mode semver-minor` reports **0** removed, **0** changed, **0**
  added declarations against the `v0.39.0` stamped baseline, and **146** public global
  `@[simp]` FQNs (`simp_removed = []`); the tree exposes **18,110** public declarations
  (**24,434** kernel type-index declarations). The library has **504** Lean 4 files under
  `Chemlib/` (**482** non-barrel modules + **22** domain `All.lean` barrels) plus the root
  `Chemlib.lean`, giving **505** compiled modules; the **21** continuum catalog entries
  span **24** `.lean` files (**20** under `Chemlib/QuantumChemistry/Continuum` including the
  three helper splits `ManyBodyQuadraticFormCore`, `HohenbergKohnContinuumHelpers`, and
  `HohenbergKohnPairing`, plus **4** under `Chemlib/Dynamics/Continuum`). Live kernel
  metrics report **11,857** theorems plus **108** separate `*_nonempty` witnesses.
- Updated `README.md`, `README.zh-CN.md`, `docs/API_MAP.md`, `docs/zh-CN/API_MAP.md`,
  `docs/API_EVOLUTION.md`, `docs/zh-CN/API_EVOLUTION.md`, `docs/SEMANTIC_AUDIT.md`, and
  `docs/zh-CN/SEMANTIC_AUDIT.md`; regenerated `docs/ASSUMPTION_LEDGER.md`
  (both languages), `catalog/ai_index.json`, and the blueprint sources.
- `v0.39.0` remains a pre-`v1.0.0` release pending external human domain-chemist review of
  the catalog before the `v1.0.0` freeze.

## [0.38.0] - 2027-01-01

### Continuum Quantum Chemistry and Dynamics

- Added 17 pure-Mathlib `v4.37.1` `Chemlib.QuantumChemistry.Continuum` modules porting
  47 zero-`TauCeti` `FormalChem-PDE` contracts: `ClosedSemiboundedForm` (closed
  semibounded Hermitian forms and the Friedrichs associated self-adjoint operator),
  `ManyBodyConfig` (measure-preserving particle splitting), `ManyBodySobolevH1` (weak
  coordinate derivatives and the closed-graph Sobolev space), `ManyBodyAntisymmetric`
  (sign-weighted permutation averages and one-body marginal densities),
  `ManyBodySobolevL6` (coordinate-wise L⁶ embedding), `CoulombHardy3D`
  (three-dimensional Coulomb Hardy inequalities with constant four),
  `ManyBodyQuadraticForm` (many-body forms and relative bounds), `ManyBodyHamiltonian`
  (self-adjoint many-body Coulomb Hamiltonian), `EssentialSpectrumWeyl` (essential
  spectrum by singular Weyl sequences, weak-compact perturbation invariance, and an
  explicit `ℓ²(ℕ)` witness), `InfiniteMinMax` (Courant–Fischer min-max levels and the
  level-zero ground-energy identity), `OperatorSpectralBridge` (form-to-operator
  spectral bridges), `AbstractTwoStateHK` (abstract two-state stability estimates),
  `HohenbergKohnContinuum` (continuum Hohenberg–Kohn stability, with uniqueness
  explicitly UCP-conditional on `HasUniqueContinuation`), `DualPairingFenchel`
  (dual-pairing Fenchel duality), `LevyLiebFunctional` (constrained-search Levy–Lieb
  and Lieb functionals), `FermionicRepresentability` (constructive Coleman ensemble
  representability and explicit Harriman orbitals), and `HellmannFeynmanVirial`
  (Hellmann–Feynman and virial identities).
- Added 4 pure-Mathlib `v4.37.1` `Chemlib.Dynamics.Continuum` modules: `C0Semigroup`
  (strongly continuous contraction semigroups, generator uniqueness, Lumer–Phillips
  resolvent bound, and Trotter error estimate), `HeatKernelSemigroup` (normalized
  Gaussian heat kernel, convolution composition, and L² contraction),
  `SpectralGapConvergence` (exponential norm decay and reversible spectral-gap bounds),
  and `SmoluchowskiEntropy` (relative entropy, Fisher information, Gibbs bound,
  integration-by-parts dissipation, and conditional logarithmic Sobolev decay). The 21
  new modules add zero extra dependencies, import only Mathlib and existing `Chemlib`
  modules, and have zero `TauCeti` imports.
- Added `ChemlibTest/ContinuumManyBody.lean`, `ChemlibTest/ContinuumSpectrum.lean`,
  `ChemlibTest/ContinuumDFT.lean`, and `ChemlibTest/ContinuumSemigroups.lean`; updated
  the `Dynamics` and `QuantumChemistry` `All` barrels and
  `scripts/Chemlib/LintAll.lean`; registered 21 new proved entries in
  `formalization.yaml` under `CORE-QUANT-22` through `CORE-QUANT-38` and `CORE-DYN-10`
  through `CORE-DYN-13` (`CORE-QUANT-38` holds the closed-semibounded-form entry because
  `CORE-QUANT-21` is the historical retired identifier retired into `CORE-QUANT-12`),
  with metadata in `catalog/semantic_metadata.yaml`.

### Semantic Audit, Compatibility, and Docs

- Audited the 21 new continuum quantum chemistry and dynamics entries dual-blind at
  `80a51fa9b5ffd2d7d7fe990b909ccec98859c5e9`; the conservative reconciliation yields
  **3** `verified_faithful` and **18** `verified_with_caveats`, with merged caveats
  mirrored in `catalog/semantic_metadata.yaml`. The 21 new modules are strictly additive:
  none of the 441 prior entries changes its watched closure, so zero entries were
  re-anchored. The ledger covers **462** proved catalog entries with **272**
  `verified_faithful`, **190** `verified_with_caveats`, **0** `needs_revision`, **0**
  `stale`, and **9,376** registered theorem declarations.
- `scripts/api_compat.py --mode semver-minor` reports **0** removed and **0** changed
  declarations relative to the `v0.34.0` baseline (`catalog/api_baseline.json.gz`
  unchanged); the `v0.38.0` tree exposes **18,100** public declarations and **146**
  public global `@[simp]` FQNs (**1,262** added, **0** removed, **0** changed, **0** global
  `@[simp]` changes; re-baselined to **18,110** declarations at `v0.39.0`).
- Updated `README.md`, `README.zh-CN.md`, `docs/API_MAP.md`, `docs/zh-CN/API_MAP.md`,
  `docs/API_EVOLUTION.md`, `docs/zh-CN/API_EVOLUTION.md`, `docs/SEMANTIC_AUDIT.md`, and
  `docs/zh-CN/SEMANTIC_AUDIT.md`; regenerated `catalog/ai_index.json`,
  `docs/ASSUMPTION_LEDGER.md` (both languages), and the blueprint sources.

## [0.37.0] - 2027-01-01

### Cross-Domain Abstraction Layers and Tactic Density

- Added nine `Chemlib.Foundations` abstraction modules: `LegendreDuality` (dual-pairing
  Fenchel conjugates, `fenchel_young`, `fenchel_biconjugate`, conjugate attainment and
  subgradient results), `ConjugatePotential` (potential gradients as conjugate variables,
  `maxwell_hessian_symm`, and scalar convex response positivity), `ExtensiveHomogeneity`
  (open-cone Euler homogeneity and the Gibbs–Duhem residual), `OnsagerResponse`
  (time-reversal parity matrices, Onsager–Casimir reciprocity, dissipation symmetry, and
  conductance witnesses), `ReversibleGenerator` (detailed-balance generators, weighted
  self-adjointness, spectral gap, trajectory relaxation, and shifted Perron root),
  `RitzVariational` (Rayleigh quotient bounds, trial-subspace monotonicity, and a
  two-state matrix witness), `EntropyVariational` (finite relative entropy, the Gibbs
  identity, variational free-energy bounds, and the Bogoliubov upper bound),
  `DissipativeChannel` (monotone scalar and De Donder channels with dissipation and
  entropy-production nonnegativity), and `FluxContinuity` (control-volume balances,
  steady flux continuity, and stoichiometric left-nullspace moieties).
- Added six substantive `Chemlib.Bridges` modules instantiating these abstractions on
  domain models: `LegendreMaxwellBridge`, `EulerGibbsDuhemBridge`,
  `ResponseSpectrumBridge`, `VariationalBridge`, `DissipativeChannelBridge`, and
  `FluxContinuityBridge`.
- Added `Chemlib.Meta` automation: `PositivityPremises` registers fifteen low-layer
  `@[positivity]` extensions (the ten base `Premises` projections and `Quantity.value`,
  `exp`, `abs`, `qpow`, and `rpow`) and is imported by `Chemlib.Meta.Basic`, reaching
  **431** modules transitively; `PositivityClasses` adds ten class-projection
  `@[positivity]` extensions; `GcongrClasses` adds twenty `@[gcongr]` rules;
  `FunPropClasses` adds eleven `@[fun_prop]` rules; `PotentialSimpSets`, `BalanceSimpSets`,
  and `VariationalSimpSets` register the opt-in attributes `chemlib_legendre_simp`,
  `chemlib_euler_simp`, `chemlib_balance_simp`, and `chemlib_variational_simp`; and
  `PotentialTactics`, `ResponseTactics`, `BalanceTactics`, and `AbstractionSimpSets`
  provide the opt-in `macro_rules` tactics `chemlib_legendre`, `chemlib_euler`,
  `chemlib_dissip`, `chemlib_balance`, and `chemlib_abstraction_simp`. All new class-rule
  and tactic modules are opt-in and leave the global `@[simp]` set unchanged at **146**
  public global `@[simp]` FQNs.
- Added `ChemlibTest/AbstractionsPotential.lean`,
  `ChemlibTest/AbstractionsResponse.lean`, `ChemlibTest/AbstractionsVariational.lean`,
  `ChemlibTest/AbstractionsBalance.lean`, and `ChemlibTest/AutomationDensity.lean`;
  marked the compatibility aliases `NernstPlanckSystem.gas_pos`,
  `NernstPlanckSystem.temperature_pos`, and `NernstPlanckSystem.faraday_pos` with
  `@[deprecated]` in `Chemlib/Electrochemistry/NernstPlanck.lean`; and cleaned proofs
  only in `NernstPlanck.lean`, `TransitionStateTheory.lean`, and `SommerfeldGas.lean`
  without changing any theorem statement.

### Semantic Audit, Compatibility, and Docs

- Audited the 22 new abstraction and automation entries (`M7-W1-LegendreDuality`
  through `M7-W22-FunPropClasses`) dual-blind at
  `64ddbc94c44fd4bf22560809104e6a245adfe9eb`; the conservative reconciliation yields
  **8** `verified_faithful` and **14** `verified_with_caveats`, with merged caveats
  mirrored in `catalog/semantic_metadata.yaml`.
- Re-anchored the 392 entries whose watched closure includes `Meta/Basic.lean`,
  `Meta/PositivityPremises.lean`, `NernstPlanck.lean`, `TransitionStateTheory.lean`, or
  `SommerfeldGas.lean` at `64ddbc94c44fd4bf22560809104e6a245adfe9eb` with prior
  dual-blind verdicts and caveats preserved verbatim; 27 unaffected entries remain at
  their prior anchors. The ledger covers **441** proved catalog entries with **269**
  `verified_faithful`, **172** `verified_with_caveats`, **0** `stale`, and **9,264**
  registered theorem declarations.
- `scripts/api_compat.py --mode semver-minor` now fails closed when a baseline-recorded
  global `@[simp]` site is removed. Relative to the `v0.34.0` baseline
  (`catalog/api_baseline.json.gz` unchanged), the `v0.37.0` tree exposes **17,316**
  public declarations and **146** public global `@[simp]` FQNs (**478** added, **0** removed,
  **0** changed, **0** global `@[simp]` changes).
- Updated `README.md`, `README.zh-CN.md`, `docs/API_MAP.md`, `docs/zh-CN/API_MAP.md`,
  `docs/API_EVOLUTION.md`, `docs/zh-CN/API_EVOLUTION.md`, `docs/SEMANTIC_AUDIT.md`, and
  `docs/zh-CN/SEMANTIC_AUDIT.md`; regenerated `catalog/ai_index.json`,
  `docs/ASSUMPTION_LEDGER.md` (both languages), and the blueprint sources.

## [0.36.0] - 2026-12-31

### Dimensional Units Interoperability

- Added the rational dimension-power layer to `Chemlib.Foundations.Units`:
  `deriving DecidableEq, Fintype` on `BaseDimension` with
  `card_baseDimension : Fintype.card BaseDimension = 7`,
  `Quantity.qpow : Quantity d → ℚ → Quantity (q • d)` with `qpow_value`, `qpow_zero`,
  `qpow_one`, `qpow_add`, `qpow_mul`, `qpow_neg`, `qpow_pos`, and `qpow_dimensionless_cast`,
  and the dimensionless `Quantity.rpow : Quantity Dimensionless → ℝ → Quantity Dimensionless`
  with its guarded `rpow_*` laws; added `Quantity.exp`/`Quantity.log` on dimensionless
  quantities with `exp_*`/`log_*` laws, and `NormedAddCommGroup`/`NormedSpace ℝ` instances on
  `Quantity d` induced through `valueLinearEquiv`.
- Added `HasQuantityDerivAt` and its calculus rules (`hasQuantityDerivAt_const`, `_add`,
  `_smul`, `_mul`, `_exp`, `_log`, `_comp`) plus `hasQuantityDerivAt_scale_covariant` to
  `Chemlib.Foundations.UnitSystems`; added `reactionQuotient` with `reactionQuotient_value`,
  `reactionQuotient_pos`, and `reactionQuotient_unit_invariant`.
- Added the ten `Premises.*.toQuantity` projections and `toQuantity_pos` theorems to
  `Chemlib.Foundations.QuantityBridge`, together with `sameDimRatio_ne_zero`, `posRatio`,
  `posRatio_value`, `posRatio_pos`, and the dimensionless-reading invariance lemmas
  `dimScale_exp`, `dimScale_log`, `dimScale_rpow`, `dimScale_sameDimRatio`, and
  `dimScale_reactionQuotient`.
- Added typed linear-transport laws: `quantityFlux`, `lawQuantityFlux_value`, and
  `lawQuantityDissipation_nonneg` in `Chemlib.Foundations.LinearTransportClass`;
  `heterogeneousFlux`, `totalDissipation`, `totalDissipation_nonneg`, and the five
  `*_quantity_flux` bridges in `Chemlib.Bridges.LinearTransportInterface`.
- Added typed chemical-law statements and real derivative theorems:
  `chemicalPotentialQ`, `equilibriumFreeEnergyQ`, `vantHoffSlopeQuantity`,
  `gibbsHelmholtz_quantity_derivative`, `meanField_quantity_closure`, and
  `sommerfeldGas_quantity_closure` in `Chemlib.Bridges.DimensionalLaws`;
  `michaelisMentenQuantity`, `michaelisMenten_hasQuantityDerivAt`, and
  `michaelisMenten_initialRate_slope` in `Chemlib.Foundations.DimensionalChemistry`;
  `arrheniusQuantity`, `arrheniusQuantity_exp_deriv`, `eyringQuantity`,
  `eyringQuantity_bridge`, `autocatalysis_quantity_closure`, `thermalDesorptionRateQ`,
  `thermalDesorption_quantity_closure`, and `thermalDesorption_quantity_derivative` in
  `Chemlib.Kinetics.DimensionalKinetics`; `nernstPotentialQuantity`,
  `nernstPotentialQuantity_bridge`, and `nernst_log_derivative` in
  `Chemlib.Electrochemistry.DimensionalElectrochemistry`; and `fickFluxGradient`,
  `fickFluxGradient_hasQuantityDerivAt`, and `fickFluxGradient_profile` in
  `Chemlib.ChemicalEngineering.DimensionalTransport`.
- Added the `dim_check` and `unit_convert` tactic wrappers to `Chemlib.Meta.UnitConvertTactics`
  and routed `unit_convert` through `chemlib_convert` with a `chemlib_units` fallback.
- Added `ChemlibTest/UnitsInteropV36.lean` exercising the new quantities, derivatives, and
  tactic guards.

### Semantic Audit, Coverage, and Interop

- Re-audited the 11 dimensional units interop catalog entries (`CORE-FOUND-01`, `CORE-FOUND-02`,
  `CORE-FOUND-03`, `CORE-FOUND-05`, `CORE-FOUND-06`, `CORE-FOUND-07`, `CORE-FOUND-09`,
  `CORE-KIN-03`, `CORE-ECHEM-01`, `CORE-CHEMENG-01`, `CORE-META-15`) dual-blind at
  `73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8`; all 11 carry `verified_with_caveats` with
  consolidated physical caveats, bringing the ledger to **261** `verified_faithful` and
  **158** `verified_with_caveats` (**0** `stale`).
- Added [`docs/DIMENSIONAL_COVERAGE.md`](docs/DIMENSIONAL_COVERAGE.md) documenting the
  seven-dimensional dimensional algebra, the coverage ledger (**378** in-file quantity entries
  + **13** pure-math exemptions + **7 / 7** physical-bearing companion closures, **385**-entry
  physical-bearing denominator, and **7** flagship chemical laws with exact Lean FQNs), and
  the standalone `chemlib-physlib-bridge` interop architecture.
- Corrected retired-entry wording in `README.md`, `README.zh-CN.md`, `docs/API_EVOLUTION.md`,
  and `docs/zh-CN/API_EVOLUTION.md`: `formalization.yaml` records **4** `retired_entries`,
  while the audit ledger keeps **13** historical retired-entry records.
- Updated `docs/API_MAP.md` and `docs/zh-CN/API_MAP.md` for `dim_check`, `unit_convert`,
  `Quantity.qpow`/`rpow`, `HasQuantityDerivAt`, and the ten `Premises.toQuantity` projections;
  regenerated `catalog/ai_index.json`, `docs/ASSUMPTION_LEDGER.md` (both languages), and the
  blueprint sources.
- Public API relative to the `v0.34.0` baseline (`catalog/api_baseline.json.gz` unchanged):
  **16,998** public declarations and **146** public global `@[simp]` FQNs, with **160** added,
  **0** removed, and **0** changed declarations.

## [0.35.0] - 2026-12-30

### Additive Canonical Catalog IDs and Tooling

- Added an additive `canonical_id` (`<Domain>.<Module>`) field to all **419** active entries
  in `formalization.yaml` (**419** unique identifiers, **0** collisions with one another or
  with existing `id` values). Existing `id` keys are retained unchanged for full backward
  compatibility; the directory-backed entry `Electrochemistry-TafelIdentifiability`
  (`Chemlib/Electrochemistry/TafelIdentifiability`) maps to
  `canonical_id: Electrochemistry.TafelIdentifiability` while keeping
  `import_module: Chemlib.Electrochemistry.TafelIdentifiability.Main` in
  `catalog/ai_index.json`.
- Enforced deterministic `canonical_id` validation (`canonical_id_from_path`, uniqueness, and
  non-collision with `id`) in `scripts/check_repo.py`, added fail-closed fault-injection tests
  for missing, duplicate, and path-mismatched `canonical_id` values in
  `scripts/self_test_ci.py`, updated `scripts/new_module.py` scaffolding to emit
  `canonical_id`, and emitted `canonical_id` for all 419 entries in `catalog/ai_index.json`
  via `scripts/export_ai_index.py`.

### Compatibility, Audit Integrity, and Reservoir Readiness

- Zero `.lean` source edits (`git diff --name-only main..HEAD -- '*.lean'` empty), zero
  public API drift (`scripts/api_compat.py`: `removed=0, changed=0, added=0` against the
  `v0.34.0` baseline of **16,838** public declarations and **143** global `@[simp]` sites),
  and zero stale audit entries (**419 / 419** catalog entries plus `Foundations.Premises`
  audited, **0** stale).
- Verified **4/4** official Lean Reservoir inclusion criteria (public non-fork GitHub
  repository, root `lake-manifest.json`, `Apache-2.0` license, ≥ 2 stars; eligible for
  automatic indexing) and documented pre-`v1.0.0` structural retention decisions and Reservoir
  readiness in `docs/API_EVOLUTION.md` (and Chinese mirror).

## [0.34.1] - 2026-12-29

- Synced `docs/build/lake-manifest.json` transitive `doc-gen4@v4.37.1` pins (`MD4Lean`, `leansqlite`, `UnicodeBasic`, `BibtexQuery`) and ensured `scripts/check_repo.py` builds `ChemlibTest` before strict warning verification on changed test modules.

## [0.34.0] - 2026-12-29

### Lean and Mathlib `v4.37.1` Upgrade

- Upgraded `lean-toolchain` to `leanprover/lean4:v4.37.1` and Mathlib to `v4.37.1`
  (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`) in a single toolchain-only migration commit
  recorded as `SA-MIGRATION-TOOLCHAIN-v1`; `docs/build/` (`doc-gen4` `v4.37.1`) stays in parity.
- Applied the verified 19-file `v4.37.1` compatibility proof patch: zero theorem statement
  changes, zero weakening, zero `sorry`, and all declarations remain `standard_only`.
- Removed `warningAsError = true` from `[lean_lib.leanOptions]` in `lakefile.toml` for
  downstream compatibility; CI and `scripts/check_repo.py` enforce strict warning rejection via
  `lake env lean -DwarningAsError=true` across library, test, and example sources.

### Packaging, API, and Layer-2 Cleanup

- Added the concrete `chemlib_test` executable, `ChemlibTest/Main.lean`, and
  `testDriver = "chemlib_test"` so `lake test` runs end to end; added `scripts/check_tests.sh`.
- Removed the duplicate `public import Chemlib.Bridges.DimensionalLaws` from `Chemlib.lean`
  (already imported through `Chemlib/Bridges/All.lean`).
- Renamed `FormalizationMeta.isKernelVerified` to `FormalizationMeta.isDeclaredNonPending` and
  updated its two registered theorems and `CORE-META-01` catalog declarations.
- Removed the dead `_hU : ContDiffAt ℝ 2 U x` argument from `legendre_identities` and
  `enthalpyTP_eq_enthalpy` in `Chemlib/Thermodynamics/GibbsHelmholtz.lean`.
- Added the additive `ClausiusInequality.Temperature.toPositiveTemperature` /
  `ofPositiveTemperature` conversion bridge and two registered `@[simp]` round-trip theorems
  under `M4-W5-ClausiusInequality` (28 declarations).
- Added `ChemlibTest/CoreAPIRegression.lean` covering `v0.31`–`v0.34` APIs and renamed the
  nine version-named test suites to topic names (`ThermoKineticsAPIs`, `QuantumStatMechAPIs`,
  `ElectroSurfaceAPIs`, `FoundationsBridgesAPIs`, `PolymerBioMaterialsAPIs`, `TacticsCore`,
  `TacticsCRN`, `TacticsMaxwell`, `TacticsUnits`).
- Deleted the legacy `Chemlib/Megatheorems/` directory and its dead registry/profile code paths
  (`formalchem.toml` protected paths, `check_repo.py` registry/profile/`--registry`, and the
  kernel `verify` `active` parameter); `AxiomProfile.megatheorems` in `Meta/Status.lean` is
  preserved for metadata compatibility.
- Merged all 52 duplicate `## Physical Scope` headings so **432 / 432** non-barrel
  `Chemlib/**/*.lean` modules carry exactly one `## Physical Scope` section (22 domain barrels
  have none by design), with zero files over 800 lines.

### Semantic Audit Ledger, Archival Sharding, and Metadata Cleanup

- Recorded `SA-MIGRATION-TOOLCHAIN-v1`, `SA-INFRA-Premises-v8` (all **27** public declarations
  of `Chemlib/Foundations/Premises.lean`), and **419** fresh post-`v4.37.1` dual-blind catalog
  entry records audited at `27760afdb75f6fd333931c757fd8c47c60dc285f` by `claude_sonnet_5_5`
  and `minimax_m4`. **0 / 419** active entries rely on carried baseline records.
- Sharded all **3,515** superseded working-ledger records byte-for-byte into **8**
  chronological archive shards under `docs/audit_archive/` (each < 2 MB, maximum 1,799,862
  bytes) with a SHA-256 Shard Manifest in `docs/SEMANTIC_AUDIT.md` (main ledger 1.89 MB).
  `scripts/audit.py:load_ledger_text()` verifies every shard digest and rejects unlisted files.
- Cleaned `catalog/semantic_metadata.yaml`: removed pure refactor/migration-log caveats
  (56 entries flipped to `verified_faithful`), deduplicated stacked caveats, refreshed stale
  line/count references, and completed textbook references and rationales for all entries
  (0 `pending` references, 0 self-path references, 0 empty rationales). Final verdict split:
  **268** `verified_faithful` / **151** `verified_with_caveats` / **0** `stale`.
- Added the ledger Trust Model & Provenance Disclosure: auditor model identity is self-attested
  across model families, and human domain-chemist review precedes `v1.0.0`.

### Permanent CI Gates, Tooling, and Documentation

- Added `scripts/architecture_metrics.py --check` enforcing all permanent gates G1, G2, G4–G8,
  G10, and G11 (`## Physical Scope` exact-one per non-barrel module), replacing the one-shot
  `--check-v032`/`--check-v033`/`--check-v034` flags; the shrink-only `v0.32 -> v0.33` ratchet
  G9 is retired with rationale documented in `docs/API_EVOLUTION.md`.
- Added the automated SemVer API baseline (`scripts/api_compat.py` +
  `catalog/api_baseline.json.gz`, **16,838** public declarations, **143** global `@[simp]`
  sites), version-parity checks across `lakefile.toml`, `CITATION.cff`, `README*`, and
  `CHANGELOG.md`, an anti-linter-bypass source guard, the `MATHLIB_INHERITED_PACKAGES`
  allowlist for toolchain migrations, and the shard-aware ledger loader.
- Hardened `scripts/check_repo.py` (strict `lake env lean -DwarningAsError=true` on changed
  Lean files, `SA-INFRA-Premises` coverage growth-only unfreeze, `testDriver` assertion) and
  `scripts/self_test_ci.py` with negative fixtures for G11, version parity, linter-bypass
  patterns, shard digest tampering, unauthorized package changes, API baseline removal/mutation,
  Premises shrinkage, and module-mode axiom faults.
- Raised `scripts/get_cache.py` limits to **1024 MiB** total / **128 MiB** member for `.olean`
  cache headroom.
- Added `SECURITY.md`; updated `GOVERNANCE.md`, `CONTRIBUTING.md`, `DECISION_MAKING.md`,
  `docs/API_EVOLUTION.md` (and Chinese mirror), `docs/API_MAP.md` (and Chinese mirror),
  `.github/CODEOWNERS`, `.github/PULL_REQUEST_TEMPLATE.md`, and all issue templates to the
  current `## Physical Scope` convention, 121 premise structures, 800-line ceiling, and exact
  gate commands; fixed all broken relative links and refreshed `ChemlibTest/` suite names.
- `v0.34.0` is a pre-`v1.0.0` candidate release: human domain-chemist review precedes `v1.0.0`.

## [0.33.1] - 2026-12-28

### Fixed
- Align `lakefile.toml` package `version` with `CITATION.cff` and the release tag so the automated `.olean` release-cache and documentation workflow succeeds cleanly (no Lean source changes relative to `v0.33.0`).

## [0.33.0] - 2026-12-27

### Zero-Baggage Semantic Cleanup

This release removes the `ModelAssumptions`/`NonIdealModelAssumptions` naming layer,
flat compatibility modules, and repeated namespace reopens across `Chemlib/`, enforcing
the resulting invariants as hard CI gates while preserving every public theorem and
audited declaration.

- **Zero `ModelAssumptions` / `NonIdealModelAssumptions`:**
  - Eliminated every `ModelAssumptions` and `NonIdealModelAssumptions` declaration from
    the Lean kernel type index, source tree, and active catalog: **46 + 1** premise
    structures renamed to domain-semantic names; **3** pure-`Prop` wrappers or
    abbreviations (including `MatchingPolynomial.ModelAssumptions`) inlined or removed
    with zero weakening of any statement.
  - Standardized the `## Physical Scope` docstring heading across all **121** premise
    structures (including the shared `Chemlib.Foundations.Premises` module).
- **Module consolidation and relocation:**
  - Flat `*Core.lean` modules: **12 → 0** (split cores consolidated under
    `<Module>/Basic.lean`).
  - Flat `*Quantity.lean` modules: **8 → 0**; `CORE-THERMO-06`
    (`Chemlib/Thermodynamics/EquationOfStateQuantity.lean`) merged into `CORE-THERMO-03`
    with **10/10** declarations mapped to `Chemlib.Thermodynamics.EquationOfStateClass`.
  - Flat `*Instances.lean` modules: **1 → 0** (`ChemicalSystemInstances` renamed to
    `ChemicalSystemModels`).
  - **8** pure-unit-formula `Dimensional<Domain>.lean` modules relocated to
    `<Domain>/Units.lean`; the **6** whitelisted genuine dimensional-analysis modules
    (`Foundations.DimensionalChemistry`, `Bridges.DimensionalLaws`,
    `ChemicalEngineering.DimensionalTransport`,
    `Electrochemistry.DimensionalElectrochemistry`, `Kinetics.DimensionalKinetics`,
    `SpectroscopyAndPhotochemistry.DimensionalSpectroscopy`) are retained.
  - Same-file repeated top-level `namespace` reopens: **139 → 0**.
  - Entry IDs renamed to match modules: `M6-W2-StoichCore` → `M6-W2-Stoich`,
    `M6-W4-ElectronicStructureCore` → `M6-W4-ElectronicStructure`, and
    `M6-W4-MolecularCore` → `M6-W4-Molecular`; each retired entry ID receives a
    `retired_entry` audit record with a complete `declaration_map`.
- **Net deletion across `Chemlib/`:** **455 → 454** Lean files (**Δ −1** vs `v0.32.0`,
  **Δ −18** vs `v0.31.0`), **140,495 → 140,193** non-empty lines (**Δ −302** vs
  `v0.32.0`, **Δ −1,843** vs `v0.31.0`).
- **Hard zero-baggage gates and CI:**
  - All **10** hard zero-baggage gates **G1–G10** are enforced in
    `scripts/architecture_metrics.py --check-v033`: kernel type-index token scan (G1),
    source and active-catalog token scan (G2), forbidden `*Core` (G4), `*Quantity` (G5),
    and `*Instances` (G6) modules, dimensional-module whitelist (G7), same-file
    namespace reopens (G8), pinned `v0.32.0` file and non-empty LOC baseline delta (G9),
    and preserved `v0.32.0` architecture invariants with line-length and 800-line module
    limits (G10).
  - `scripts/self_test_ci.py` exercises the gates with deterministic negative
    fault-injection fixtures.
- **Audit and catalog state:** **419** active proved entries (**9,114** registered
  theorems, **121** witnessed premise structures, **22,825** indexed type declarations),
  re-audited dual-blind at `f219ef3f6edf4d14861e6d558389d3a153829fdd` by
  `claude_sonnet_5_5` and `minimax_m4`: **212** `verified_faithful` / **207**
  `verified_with_caveats` / **0** `needs_revision` / **0** `stale`, covering **9,126**
  audited declarations (**9,114** catalog theorems plus **12** shared
  `Chemlib.Foundations.Premises` declarations). **4** newly retired entries (**13**
  total) complete **47/47** declaration mappings with zero removed declarations; stale
  API references and source locators are synchronized between `docs/SEMANTIC_AUDIT.md`
  and `catalog/semantic_metadata.yaml`.

## [0.32.0] - 2026-12-27

### Breaking Changes & Architectural Cleanup (Goal 1)

This is a **pre-1.0 lockstep breaking release** removing legacy compatibility shells,
bolt-on compliance wrappers, transitive import pollution, and regex-based architecture
quotas, paired with lockstep migration of downstream `FormalChem`. It delivers a clean,
baggage-free foundation without prematurely claiming full Mathlib parity.

- **Net deletion across `Chemlib/`:** reduced from **472 → 455** Lean files (**Δ −17**),
  **165,701 → 163,404** total lines (**Δ −2,297**), **142,036 → 140,495** non-empty lines
  (**Δ −1,541**), and **118,495 → 115,978** code-only non-empty lines (**Δ −2,517**).
- **Deleted compatibility shells & shims:**
  - Removed all **13** pure-forwarding stub modules (`EOSPhaseInstances`, `PhaseInstances`,
    `SolutionMixtureInstances`, `CrossDomainPhaseInstances`, `DomainMixtureInstances`,
    `CrossDomainNetworkInstances`, `SpectroscopyHamiltonianInstances`,
    `KineticsNetworkInstances`, `ReactionNetworkInstances`, `QuantumModelInstances`,
    `HamiltonianInstances`, `ElectrochemicalSystemsSynthesis`,
    `CanonicalMicroscopicBridge`).
  - Removed all **18** handwritten `IdealGasEOS` compatibility shims in
    `Chemlib/Thermodynamics/EquationOfStateClass.lean`.
  - Unified `docs/API_EVOLUTION.md`, `docs/zh-CN/API_EVOLUTION.md`, and
    `DECISION_MAKING.md` around the pre-1.0 lockstep breaking-change and audit contract.
- **Core class admission & bolt-on removal:**
  - Retained **11** kernel-admitted core classes (`EquationOfState`, `CanonicalEnsemble`,
    `ActivatedRateLaw`, `AdsorptionIsotherm`, `StoichiometricSystem`, `LinearTransportLaw`,
    `ReversibleInterface`, `ChemicalMixture`, `ThermodynamicPhase`,
    `ReactionNetworkSystem`, `QuantumHamiltonianSystem`), each verified by Lean kernel
    `Expr.getUsedConstants` to have **7–22** distinct non-trivial data carriers and
    **9–43** external proof-term consumer modules.
  - Demoted `DynamicalFlowSystem` → `structure DynamicalFlow`, `MolecularStructureSystem`
    → `structure MolecularStructure`, and `LinearFluxLaw` → plain `structure LinearFluxLaw`.
  - Retired **4** modules with **61/61** audited `declaration_map` dispositions:
    - `CORE-QUANT-21` (`Operators/HamiltonianFamily.lean`, split across `HamiltonianClass`,
      `HamiltonianModels`, `Unbounded`, and `KatoRellich`, renaming `groundEnergy` →
      `energyLowerBound`);
    - `QuantumChemistry-SymmetricCore` (`Operators/SymmetricCore.lean`, merged into
      `Operators/Symmetric.lean`, with Pauli/Rabi theorems moved to `SpinHalf` and
      `TwoLevelRabi` preserving `Chemlib.QuantumChemistry.Operators.*` FQNs);
    - `CORE-BRIDGE-01` (`Bridges/DimensionalCrossDomain.lean`, merged into
      `Bridges/DimensionalLaws.lean`);
    - `M4-W9-EinsteinHeatCapacity` (`MaterialsAndSolidState/EinsteinHeatCapacity.lean`,
      unified into `StatisticalMechanics/EinsteinSolid.lean` retaining both `hν` and `ℏω`
      parameterizations and reusing 3 shared `HarmonicOscillatorEnsemble` theorems).
  - Removed all **134** bolt-on tail groups, all **22** zero-caller `chemlib_crn` tail
    theorems, empty-field carriers (`CoulombModel`, `OpenNetworkStoich`, 4 `ArrheniusProcess`
    wrappers, and 4 pure-inheritance EOS wrappers), and **18** single/low-coupling `Prop`-only
    `ModelAssumptions` wrappers; renamed `LaSalle.ModelAssumptions` → `FlowModel` and 9
    domain data models (`KineticAssayModel`, `ControlChartModel`, `EnzymeThermalModel`,
    `ProofreadingModel`, `HenryEquilibriumModel`, `TransitionStateModel`,
    `FrontierOrbitalModel`, `TwoLevelModel`, `RedoxCatalysisModel`).
- **Dependency direction & transitive import layering:**
  - Moved `DimensionalLaws`, `StoichiometricSystemInterface`, `LinearTransportInterface`,
    and `LatticeClosureIteration` from `Chemlib/Foundations/` to `Chemlib/Bridges/`
    (eliminating all **22** reverse `Foundations → domain` imports and removing
    `FOUNDATION_EXCLUSIONS`).
  - Cut `MeasureTheory` and `Analysis.Fourier` leakage across `Foundations` (**19/19**),
    `Composition` (**11/11**), and `Structure` core (**19/19**, with `CoulsonFormula` and
    `Structure.All` as explicit integral/barrel exceptions) via zero-new-file acyclic moves
    (`UnitSystems → CaratheodoryFlow`, `StoichCore → Kinetics/Network`,
    `SachsTheorem ↔ CoulsonFormula`, `PointGroupRepresentation → DimensionalMaterials` +
    `OrganometallicCatalyticCycle`), enforced by Lean 4.36 `assert_not_exists` /
    `assert_not_imported` guards and standalone CI `#check_assertions!`.
- **Mathematical semantics & kernel-backed CI metrics:**
  - Restored `[Fintype]` indexing on `ReactionNetworkSystem`; wired `chemlib_maxwell` to
    real `ContDiffAt ℝ 2` (`SliceC2`) via `MaxwellRelations.mixedPartials_commute` instead
    of assuming `MixedPartials`.
  - Replaced syntactic regex coverage quotas in `scripts/architecture_metrics.py` with
    Lean kernel `Expr.getUsedConstants` analysis (`--check-v032`, `catalog/carriers.yaml`,
    **11,011** theorems with **109** `*_nonempty` witnesses reported separately, median proof
    length **4** lines, `≤ 2`-line share **28.91%**), added **12** deterministic negative
    fixtures in `scripts/self_test_ci.py`, extended `scripts/audit.py` for multi-target
    `declaration_map` retirements, and hardened `check_repo.py` / `kernel.py` (`type_index`
    live freshness check, generic `.gz` hygiene scan, deterministic gzip OS byte `0xff`).
- **Audit & catalog state:** **420** active proved entries (**9,116** registered theorems,
  **123** witnessed premise structures, **22,848** indexed type declarations), **212**
  `verified_faithful` / **208** `verified_with_caveats` / **0** `stale`, **4** newly retired
  entries (**9** total).

## [0.31.0] - 2026-12-27

### Added

- **Nine new proved modules (161 registered theorems)** extending the continuous
  analysis and structural backbones (all `sorry`-free, standard axioms only):
  - **Dynamics.** `FlowClass` introduces the **13th core class** `DynamicalFlowSystem`
    for forward semiflows with a nonincreasing energy; `PicardPositiveFlow` proves
    local and global positive-invariant Picard–Lindelöf mass-action flows and
    forward-semiflow LaSalle invariance; `SobolevWeakPDE` proves weighted real
    `H¹(ℝ^d)` Lax–Milgram weak reaction–diffusion estimates and implicit Euler
    dissipation.
  - **Quantum chemistry.** `Operators/FreeLaplacianL2` proves self-adjointness of the
    free Laplacian on `H²(ℝ^d)`; `Operators/CoulombSelfAdjointL2` proves Kato's (1951)
    unconditional self-adjointness of the three-dimensional Coulomb Hamiltonian
    `−Δ − Z/|x|` on `H²(ℝ³)`; `MolecularPointGroupL2` proves 3D molecular point-group
    and fermionic `L²(ℝ^{3N})` invariance; `Operators/SymmetricCore` separates the
    symmetric observable core from `Symmetric`.
  - **Structure and thermodynamics.** `StructureClass` introduces the **14th core
    class** `MolecularStructureSystem` for finite molecular sites with
    model-dependent symmetry actions; `Thermodynamics/GibbsConvexHull` proves
    Carathéodory `≤ n` phase Gibbs lower convex hulls with a reduced-space
    Hahn–Banach common-tangent hyperplane.
- **Genuine `TacticM`/`MetaM` chemistry decision procedures** in
  `Chemlib/Meta/CRNTactics.lean` (`chemlib_crn`, 22 theorems across 11 modules),
  `Chemlib/Meta/MaxwellTactics.lean` (`chemlib_maxwell`, 22 / 10), and
  `Chemlib/Meta/UnitConvertTactics.lean` (`chemlib_convert`, 23 / 11; and
  `chemlib_interval`, 21 / 10), with regression suites
  `ChemlibTest/V31TacticsCRN.lean`, `ChemlibTest/V31TacticsMaxwell.lean`, and
  `ChemlibTest/V31TacticsUnits.lean`.
- **Declaration type index and Loogle-style search.** `catalog/type_index.json.gz`
  indexes **23,795** public declarations, and `scripts/search_theorems.py --type`
  filters by constants anywhere or `hypotheses |- conclusion head` patterns without
  building Lean.
- **Relocated core model modules.** `Operators/HamiltonianModels`,
  `Thermodynamics/FluidPhases`, and `Thermodynamics/SolutionMixtures` host the
  concrete Hamiltonian, single-component phase, and solution-mixture carriers; the
  former instance modules remain compatibility re-exports.

### Changed

- Catalog totals: **472** Lean 4 files under `Chemlib/` (**450** non-barrel modules,
  **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **473**
  compiled modules; **424** proved entries (**9,310** registered theorems; **5**
  retired entries), **9,322** audited declarations, and **143** witnessed premise
  structures. Ten adapter catalog entries were removed from `formalization.yaml`
  after their declarations were absorbed into existing entries.
- Semantic audit coverage: **270** `verified_faithful` (63.7%), **154**
  `verified_with_caveats` (36.3%), **0** `needs_revision`, and **0** `stale`; all
  **424** entries are fresh at commit
  `ea902b2f543e3d5af183ccfe04a2a6ebbd940c44`, with 9 new entries, 6 modified core
  entries, 177 modified entries, 155 dependency-only entries and 8 declaration-list
  refresh entries independently dual-blind reviewed by cross-family auditor pairs,
  and 69 unchanged entries carried forward. Prior caveats are preserved verbatim.
- Architecture metrics: **14** core classes with **263** instances (**249** in
  pure-domain modules, **13** foundational base instances, **0** external adapter
  instances, **0** vacuous instances) across **397** strict class modules and **687**
  generic theorems; **100.00%** pure-domain core-class adoption (**374/374**) and
  **99.20%** direct consumer coverage (**371/374**; **0** non-terminal unconsumed,
  **6** audited terminal leaves); **0** unconnected `ModelAssumptions`; **343**
  `dim_eq` modules; **353** `chemlib_simp` modules (**940** rules) and **1,003**
  chemistry simp rules overall plus **10** `chemlib_maxwell_simp` rules (**1,013**
  across all four sets); **334** non-`Meta` modules using chemistry tactics; **403**
  `Quantity` modules (**390** domain modules across **20/20** domains, **95.1%** of
  the **410** domain modules); **202** modules with `Premises` in public signatures;
  **1,507** cross-domain import edges; **17** modules without non-barrel consumers
  and **0** non-terminal islands; **0** files over 800 lines and **0** bare
  `import Mathlib.Tactic` lines; enforced by `scripts/architecture_metrics.py
  --check-v031`.
- Zero-regression verification: all **8,825/8,825** `v0.30.0` registered
  declarations remain present in the **9,310**-declaration catalog under the
  `standard_only` axiom profile.

## [0.30.0] - 2026-12-26

### Added

- **24 new proved modules (372 registered theorems)** extending the continuous and
  analytical backbones (all `sorry`-free, standard axioms only):
  - **Dynamics.** `BoxNeumannPoincare` proves the sharp Neumann gap on a rectangular
    box; `CaratheodoryFlow` constructs Carathéodory integral trajectories of
    time-dependent reaction systems with stoichiometric conservation; `PositiveInvariance`
    proves nonnegative and positive mass-action trajectories through inward/tangent
    conditions and exponential lower bounds.
  - **Quantum and computational chemistry.** `HartreeFockExistence` proves a finite-basis
    Hartree–Fock minimizer on the compact Stiefel manifold; `MolecularSymmetryAction`
    gives orthogonal symmetry actions on molecular wavefunctions and multiplet
    degeneracy; `CoulombHardy` proves the radial Hardy inequality and relative Coulomb
    bounds; `HamiltonianFamily` introduces the **12th core class**
    `QuantumHamiltonianSystemFamily` for sector-dependent Hilbert spaces (2 instances,
    17 generic theorems); `CoupledClusterField` proves nilpotent BCH similarity and
    cluster energies over a characteristic-zero field; `EquivarianceD` gives forces,
    gradients, and coordinate-plane torques in arbitrary dimension.
  - **Kinetics, networks, and foundations.** `DirectedMatrixTree` proves directed
    Kirchhoff tree weights, the Laplacian kernel, and the unique irreducible stationary
    law; `DirectedKernelBridge` computes Kirchhoff weights by linkage class;
    `MassActionJacobian` gives Fréchet derivatives and elasticities of mass-action
    fields on the positive orthant; `PetriCRNComposition` relates place/T invariants
    and steady flux under composition; `RealReactionNetwork` defines `ReactionNetworkR`
    with real and negative-exponent complexes; `SiphonClosure` constructs greatest
    siphons and concentration persistence.
  - **Thermodynamics and statistical mechanics.** `ExcessGibbsPhaseEq` covers
    NRTL/Wilson/Margules excess Gibbs models, tangent-plane distance, and envelope phase
    bounds; `IsingCenteredBox` proves centered square Ising volumes and finite-box DLR
    states; `IsingGibbsCoexistence` proves two DLR states on the square lattice;
    `MultiDimLatticeLimit` proves the cubical-tiling thermodynamic limit and pressure
    convexity.
  - **Electrochemistry and catalysis.** `UnconstrainedObserver` covers local kinetic
    responses with unrestricted transfer coefficients for EC, VH, and VT mechanisms
    and the multivariable Tafel observer; `UnicyclicCatalyticCycle` proves
    Christiansen turnover for the m-step unicyclic catalytic cycle.
- **Three tactic modules** adding `chemlib_convert` and `chemlib_bound`
  (`Chemlib.Meta.UnitConvertTactics`), `chemlib_maxwell`
  (`Chemlib.Meta.MaxwellTactics`, with the `chemlib_maxwell_simp` attribute), and
  `chemlib_crn` (`Chemlib.Meta.CRNTactics`), plus the
  `ChemlibTest/V30NewAPIs.lean` and `ChemlibTest/V30Tactics.lean` regression suites.
- **Theorem search CLI.** `scripts/search_theorems.py` searches the indexed catalog by
  name, signature, domain, typeclass binder, or premise structure without building
  Lean, with `--regex`, `--json`, and `--limit` options.
- **API lifecycle documentation.** `docs/API_EVOLUTION.md` and
  `docs/zh-CN/API_EVOLUTION.md` codify the `@[deprecated]` API lifecycle, the
  zero-regression compatibility contract, and the promotion rules.

### Changed

- Catalog totals: **460** Lean 4 files under `Chemlib/` (**438** non-barrel modules,
  **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **461**
  compiled modules; **425** proved entries (**8,825** registered theorems; **5**
  retired entries), **8,837** audited declarations, and **143** witnessed premise
  structures.
- Semantic audit coverage: **275** `verified_faithful` (64.7%), **150**
  `verified_with_caveats` (35.3%), **0** `needs_revision`, and **0** `stale`; all
  **425** entries are fresh at commit
  `3b6a8c73d5c16b8ffac2cf47862ea26b808b390c`, with 24 new entries, 125 modified
  entries and 174 dependency-only entries independently dual-blind reviewed by
  cross-family auditor pairs, and 102 unchanged entries carried forward.
- Architecture metrics: **12** core classes with **222** instances (**145** in
  pure-domain modules) across **275** strict class modules and **553** generic
  theorems; **404** `Quantity` modules (**391** domain modules across **20/20**
  domains, **100%** domain coverage); **349** `dim_eq` modules; **359**
  `@[chemlib_simp]` modules (**940** rules) and **1,003** chemistry simp rules overall
  (`chemlib_simp`, `chemlib_stoich_simp`, and `chemlib_thermo_simp` rules tracked by
  `domain_simp_rules_total`, plus **10** `chemlib_maxwell_simp` rules registered in
  `Chemlib/Meta/ChemTactics.lean`, for **1,013** across all four sets);
  **331** non-`Meta` modules using chemistry tactics; **1,356** cross-domain import
  edges; **17** modules without non-barrel consumers and **0** non-terminal islands;
  **0** files over 800 lines, **0** bare `import Mathlib.Tactic` lines, and **0**
  domain bare-constant modules without `Premises`; **66.3%** pure-domain core-class
  adoption and **77.3%** direct consumer coverage, enforced by
  `scripts/architecture_metrics.py --check-v030`.
- Zero-regression verification: all **8,123/8,123** `v0.29.0` registered declarations
  are identical in the Lean 4.36 kernel.

## [0.29.0] - 2026-12-26

### Added

- **Mass concrete core-class instantiation.** The four zero-cycle core classes now
  carry **63** instances (`ThermodynamicPhase` `1 → 13`, `ChemicalMixture` `3 → 26`
  — **14** multi-species mixtures plus **12** single-component phase helpers,
  `QuantumHamiltonianSystem` `2 → 12`, and `ReactionNetworkSystem` `2 → 12`), bringing
  all **11** core classes to **149** instances in total (up from 94). This is **+55** declarations and **+43** non-unit domain models, bringing
  the library to **169** strict class modules and **447** generic theorems with
  **25** modules without non-barrel consumers (zero new islands) and **1,264** direct
  cross-domain import edges, enforced by `scripts/architecture_metrics.py --check-v029`.
- **Four unconditional deep theoretical-chemistry milestones** (all `sorry`-free,
  standard axioms only):
  - **2D Ising Peierls** (`IsingPeierlsGrid` + `IsingPeierlsContours`): arbitrary
    finite-box contour extraction (`Option (Site L)` exterior fill, mod-2 east-ray
    parity, minimal cut, keep-`A`-on-left trail encoding into `Fin ℓ × (Fin ℓ → Fin 3)`),
    proving `peierls_long_range_order` and `peierls_long_range_order_units` for every
    finite box `L` with zero `Ensemble` hypothesis.
  - **Feinberg–Horn–Jackson deficiency-zero existence** (`DeficiencyZeroKernel` +
    `DeficiencyZeroExistence`): directed spanning in-tree edge-swap involution for
    `N.laplacian k ψ = 0` (handling self-loops and parallel labels), deficiency-zero
    linear lift, and Birch compactness plus a logarithmic boundary barrier proving an
    unconditional `∃!` positive complex-balanced equilibrium in every positive
    stoichiometric compatibility class (`deficiency_zero_theorem`).
  - **Unbounded self-adjoint operators and full Kato–Rellich** (`Operators/SelfAdjoint`):
    Mathlib `LinearPMap.adjoint`-backed `IsSelfAdjointOp`, von Neumann
    shift-surjectivity criterion, exact adjoint-domain identification
    `adjointDomain (A + B) = domain A`, exact Kato–Rellich semiboundedness lower bound
    `c - max (b/(1-a)) (a|c|+b)` via `CFC.sqrt` and Reid's inequality, and the
    `PerturbedHamiltonian` `QuantumHamiltonianSystem` instance.
  - **1D Neumann Poincaré and forward-time heterogeneous reaction–diffusion PDE**
    (`NeumannPoincare` + `NeumannPoincareRD`): sharp 1D Neumann Wirtinger/Poincaré
    inequality with equality criterion for finite cosine expansions, `ForwardMultiFlow`
    on `t ≥ 0`, and an explicit spatially heterogeneous (`ε ≠ 0`) two-species reversible
    `A ⇌ B` solution proving the Neumann `green` rule for arbitrary differentiable
    tests, an unconditional `ForwardSpatialGap ((π/L)^2)`, and exponential convergence.
- **`chemlib_units` goal guard and regression suite.** Ported the `isUnitEquality` /
  `containsReading` goal guard into `Chemlib/Meta/ChemTacticsCore.lean`, rejecting
  non-equalities and pure scalar equalities while preserving all **258/258** existing
  domain `chemlib_units` calls unchanged and keeping `SimpSets.lean` / `Positivity.lean`
  untouched; **98** regression assertions in `ChemlibTest/ChemTactics.lean` plus
  `ChemlibTest/V29NewAPIs.lean`.

### Changed

- Catalog totals: **436** Lean 4 modules under `Chemlib/` (**414** non-barrel modules,
  **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **437**
  compiled modules; **401** proved entries (**8,123** registered theorems; **5**
  retired entries), **8,135** audited declarations, and **143** witnessed premise
  structures.
- Semantic audit coverage: **278** `verified_faithful` (69.3%), **123**
  `verified_with_caveats` (30.7%), **0** `needs_revision`, and **0** `stale`; all
  **401** entries are fresh at commit
  `37177d2948d268a13d1828de9b4d11bafa83c4d7`, with 15 new and 10 modified entries
  dual-blind reviewed by `claude_opus_5_6` and `kimi_k3_1_pro`, 325 untouched entries
  re-audited by `claude_sonnet_5_6` and `minimax_m4`, and 51 untouched entries carried
  forward unchanged.
- Architecture metrics: **11** core classes with **149** instances across **169**
  strict class modules and **447** generic theorems; **366** `Quantity` modules
  (**355** domain modules across **20/20** domains); **298** `dim_eq` modules; **309**
  `@[chemlib_simp]` modules (**736** rules) and **799** chemistry simp rules overall;
  **268** non-`Meta` modules using chemistry tactics; **1,264** cross-domain import
  edges; **25** modules without non-barrel consumers; **0** files over 800 lines,
  **0** bare `import Mathlib.Tactic` lines, and **0** domain bare-constant modules
  without `Premises`.
- Zero-regression verification: all **7,900/7,900** `v0.28.0` registered declarations
  are identical in the Lean 4.36 kernel.

## [0.28.0] - 2026-12-25

### Added

- **Unified core object typeclass backbone.** Four new zero-cycle classes —
  `ChemicalMixture` (`Foundations/ChemicalSystemClass`), `ThermodynamicPhase`
  (`Thermodynamics/PhaseClass`), `ReactionNetworkSystem`
  (`Kinetics/ReactionNetworkClass`), and `QuantumHamiltonianSystem`
  (`QuantumChemistry/Operators/HamiltonianClass`) — with standalone instance and
  bridge modules, bringing the library to **11** core classes, **159** strict class
  modules, and **385** generic theorems. Twelve cross-module synthesis modules
  connect domains and reduce modules without non-barrel consumers to **25**, with
  **1,229** direct cross-domain import edges.
- **Dimensional `Quantity` coverage.** Domain modules with public `Quantity`
  theorem signatures rise from 21.8% (71/325) to **96.7%** (351/363) across all
  **20/20** chemistry domains (**362** `Quantity` modules in total), supported by
  six companion `*Quantity.lean` satellites that keep every file within the
  800-line limit.
- **Zero-cycle four-layer chemistry tactic stack.** `Meta/DomainSimpSets`,
  `Meta/ChemTacticsCore`, `Meta/StoichTactics`, and `Meta/ThermoTactics` provide
  `chemlib_pos`, `chemlib_units`, `chemlib_simp_all`, `chemlib_stoich`, and
  `chemlib_thermo`; they are adopted across **267** non-`Meta` modules, **296**
  `dim_eq` modules, and **799** chemistry simp rules (`SimpSets.lean` and
  `Positivity.lean` are unchanged).
- **Deep theoretical-chemistry results** (all `sorry`-free, zero custom axioms):
  - Quantum chemistry: `Operators/KatoRellich` (relative-bounded perturbation
    stability), `LaguerrePoly`, and `HydrogenSpectrum` (exact nuclear charge `Z`,
    Bohr–Balmer spectrum, virial theorem, `n²` degeneracy, and `Quantity`
    Rydberg–Balmer transitions).
  - Statistical mechanics: `LatticeThermodynamicLimit` (one-dimensional
    finite-range Ruelle stability, Fekete limit, convex pressure and concave grand
    potential) and `IsingPhaseTransition` (one-dimensional analyticity, Curie–Weiss
    discontinuity, finite-box Peierls contour and series bounds).
  - Kinetics and reaction networks: `DeficiencyZeroTheorem`,
    `ChemicalMasterEquation` (Anderson–Craciun–Kurtz product-Poisson stationary
    distribution), and `ChemicalMasterLargeDeviations` (Stirling large-deviation
    rate equal to the Horn–Jackson Lyapunov function).
  - Reaction–diffusion and spectroscopy: `Dynamics/ReactionDiffusionPDE`,
    `Dynamics/TuringInstability`, and
    `SpectroscopyAndPhotochemistry/MolecularOrbitalSelection` (SALC projection
    orthogonality, Hamiltonian block diagonalization, Laporte parity selection).
- `ChemlibTest/V28NewAPIs` regression coverage for the new public APIs.

### Changed

- Catalog totals: **421** Lean modules under `Chemlib/` (**399** non-barrel
  modules, **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving
  **422** compiled modules; **386** proved entries (**7,900** registered
  theorems; **5** retired entries), **7,912** audited declarations, and **142**
  witnessed premise structures.
- Semantic audit coverage: **274** `verified_faithful` (71.0%), **112**
  `verified_with_caveats` (29.0%), **0** `needs_revision`, and **0** `stale`;
  all **386** entries are fresh at commit
  `958ffbd5c9c00b26c292a41d0bd400ac43404430`, with the 43 new and 239
  additive-modified entries independently dual-blind reviewed and the 61 expanded
  watch closures refreshed without changing any prior verdict or caveat.
- Architecture metrics: **11** core classes across **159** strict class modules
  with **385** generic theorems; **362** `Quantity` modules (**351** domain
  modules across **20/20** domains); **296** `dim_eq` modules; **309**
  `@[chemlib_simp]` modules (**736** rules) and **799** chemistry simp rules
  overall; **267** non-`Meta` modules using chemistry tactics; **1,229**
  cross-domain import edges; **25** modules without non-barrel consumers;
  **0** files over 800 lines, **0** bare `import Mathlib.Tactic` lines, and **0**
  domain bare-constant modules without `Premises`.
- Zero-regression verification: all **6,736/6,736** `v0.27.1` registered
  declarations are definitionally equal in the Lean 4.36 kernel.

## [0.27.1] - 2026-12-24

### Fixed

- Exposed the `Chemlib.Composition.SymmetricMonoidalNetworks` definitions and category
  instances (cospan composition, monoidal and symmetric structures, Frobenius operations)
  so Lean 4.36 native module consumers can refer to them across module boundaries.
- Added regression coverage for the exposed APIs in `ChemlibTest/V27NewAPIs.lean`.

## [0.27.0] - 2026-12-24

### Added

- **31 proved catalog entries** with independent dual-blind `verified_faithful` reviews:
  - Deep-math modules: `Unbounded`, `SpectralBridge`, `ThermodynamicManifold`,
    `ConfigurationManifold`, `ThermodynamicLimit`, and `ReactionDiffusionMeasure`.
  - Interface, bridge, and tactic modules: `ChemTactics`, `KineticsSurfaceBridge`,
    `StoichiometricSystemClass`, `LinearTransportClass`, and `ReversibleClass`.
  - Promoted chemistry modules: `EnzymeTemperatureOptimum`, `KineticProofreading`,
    `DegreeOfReductionBalance`, `Brusselator`, `LotkaVolterra`, `ParallelReactions`,
    `Autocatalysis`, `SensitivityControl`, `SolidStateDiffusion`, `LangmuirHinshelwood`,
    `SiteBlocking`, `VanDerWaalsCounterexample`, `FBA`, `FluxCone`,
    `MetabolicControlAnalysis`, `ReactionBalancing`, `LowdinOrthogonalization`,
    `CayleyPrufer`, `WienerIndex`, and `MatchingPolynomial`.
- `Chemlib/Meta/ChemTactics` with the `chemlib_pos`, `chemlib_units`, and `chemlib_simp_all`
  tactics for sign witnesses, dimensioned equalities, and chemical simplification.
- Native Lean 4.36 `module` system across all library sources with `public import`
  re-exports, plus `lake exe module-system` verifying `ModuleData.isModule = true` for every
  compiled `.olean`.
- `ChemlibTest/V27NewAPIs` regression coverage for the new public APIs and tactics.

### Changed

- Catalog totals: **378** compiled Lean modules (**355** non-barrel modules, **22** domain
  `All.lean` barrels, and `Chemlib.lean`), **343** proved entries (**6,736** registered
  theorems) plus **5** retired entries, **6,748** audited declarations, and **138** witnessed
  premise structures.
- Semantic audit coverage: **262** `verified_faithful` (76.4%), **81**
  `verified_with_caveats` (23.6%), and **0** `stale`; all active entries and
  `Chemlib.Foundations.Premises` were re-audited at the completed Lean 4.36 module state.
- `ThermodynamicCrossDomain` (`CORE-BRIDGE-02`) is upgraded to `verified_faithful`. Caveats are
  narrowed for `NernstEquation`, `TafelKinetics`, `InterfaceKinetics`, `ArrheniusLaw`,
  `CollisionTheory`, `ReversibleFirstOrder`, `EquilibriumFromKinetics`, `StoichCore`,
  `ButlerVolmer`, `NernstPlanck`, `LimitingCurrent`, `VanDerWaals`, `Network`,
  `DetailedBalance`, `RelaxationStability`, `LindemannFalloff`, `TransitionStateTheory`, and
  `AngularMomentum` to reflect the newly proved closures (including the zero-field GHK limit,
  the Marcus inverted-region direction, variable-prefactor Arrhenius sensitivity, exact-SI and
  activity-coefficient Nernst witnesses, and temperature-only Helmholtz terms in the van der
  Waals caloric laws).
- Architecture metrics: **7** core interface groups spanning **89** modules with **155**
  generic theorems and **9–15** domain consumers each; **90** `Quantity` modules (**81** domain
  modules across **16** domains); **115** `@[chemlib_simp]` modules (**266** rules); **76**
  `dim_eq` modules; **7** representation-theory modules; **2** manifold modules; **690**
  cross-domain import edges; **0** files over 800 lines, **0** bare `import Mathlib.Tactic`
  lines, and **0** domain bare-constant modules without `Premises`.

## [0.26.0] - 2026-12-24

### Added

- Seven Mathlib/PhysLib-grade additions: `QuantityBridge`, `StoichiometricSystemInterface`,
  `LinearTransportInterface`, `EquationOfStateQuantity`, `NonidealSolution`,
  `NonidealOpenThermodynamics`, and `NernstQuantityBridge`.
- Reusable reversible-kinetics laws and transient Lindemann bounds; finite-state canonical
  microscopic response; quantum operator foundations for evolution, Rayleigh quotients,
  symmetry, and uncertainty; point-group representations; spectroscopy selection rules; and
  dimensional and thermodynamic cross-domain bridges.
- Fourteen end-to-end `Examples/` tutorials and expanded `ChemlibTest/` API coverage.

### Changed

- Catalog totals: **347** Lean modules (324 non-barrel modules, 22 domain `All.lean` barrels,
  and `Chemlib.lean`), **312** proved entries (**6,107** registered theorems), **6,119**
  audited declarations, and **130** witnessed premise structures.
- The semantic audit covers all entries: **230** `verified_faithful`, **82**
  `verified_with_caveats`, **0** stale; four core typeclasses provide **140** generic theorems.
- Minor compatibility note: `Chemlib.Meta.Status.Domain` gained the `bridges` constructor.

All notable changes to `chemlib` are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.25.0] - 2026-12-23

### Added

- **30 promoted modules** with independent dual-blind `verified_faithful` reviews:
  - Thermodynamics: `LiebYngvason`, `FirstLawCycle`, `Thermochemistry`,
    `CaratheodoryIntegrability`.
  - Statistical mechanics: `RigidRotor`, `ChemicalEquilibriumStatMech`,
    `EnsembleEquivalence`, `TransferMatrix`, `FokkerPlanck`.
  - Quantum chemistry: `ClebschGordan`, `AdditionTheorem`, `WignerEckart`.
  - Analytical chemistry: `MethodValidationStatistics`, `QualityControlCharts`,
    `WeightedCalibrationRegression`.
  - Biochemistry: `EnergyChargeCoupling`, `PHRateProfile`, `ZeroOrderUltrasensitivity`.
  - Computational chemistry: `DistanceGeometryEmbedding`, `GraphCanonicalization`,
    `MetropolisMonteCarlo`.
  - Chemical engineering: `ConsecutiveReactions`, `ConversionSelectivity`.
  - Spectroscopy and photochemistry: `ExcitonCoupling`, `ResonanceEnergyTransfer`.
  - Surface and catalysis: `AdsorptionRelaxation`, `SurfaceDiffusion`.
  - `ActivationVolume` (kinetics), `RotatingDisk` (electrochemistry), and `CoulsonFormula`
    (structure).
- **`CORE-THERMO-05`**: `CaratheodoryIntegrabilityCore` is split out of
  `CaratheodoryIntegrability` as a standalone core entry with exact fully qualified names
  preserved.
- **API ergonomics for core interfaces** (strictly additive):
  - `AdsorptionIsotherm.ofPositivePressure` and `extendZeroPressure` construct and extend
    isotherms from positive-pressure data, with positive-pressure and `Quantity Pressure`
    coverage lemmas.
  - Shared-`invTemp` two-ensemble `CanonicalEnsemble` bridges relate partition-function
    ratios to Helmholtz free-energy differences, including `ThermalState` formulations.
  - `Premises` and `Quantity` bridges across `EquationOfStateInterface`,
    `ActivatedRateInterface`, `IsothermInterface`, and `CanonicalInterface`.
  - `Premises` constructors and bridges in `EquilibriumConversion`, `FloryExponent`,
    `SmoluchowskiCoagulation`, and `DeDonderAffinity`.

### Changed

- Catalog totals: **327** Lean modules (306 non-barrel plus 21 `All.lean` barrels),
  **294** proved catalog entries (**5,929** registered theorems) plus **5** retired entries,
  **5,941** audited declarations, and **130** witnessed premise structures.
- Semantic audit coverage: **226** `verified_faithful`, **68** `verified_with_caveats`,
  **0** `stale`; fresh dual-blind audit records cover all 31 new entries and all 123
  affected existing entries.
- Architecture metrics: **105** generic theorems across the four core typeclasses,
  **135** signature-level `Premises` modules, and **30** domain `Quantity` modules across
  **12** domains.

## [0.24.0] - 2026-12-23

### Added

- **30 promoted modules** across polymer and soft matter, environmental and geochemistry,
  statistical mechanics, materials, thermodynamics, quantum chemistry, spectroscopy,
  kinetics, chemical engineering, electrochemistry, biochemistry, and organic and inorganic
  chemistry.
- **Derivation deepening** for five existing modules: `MassAction`, `Chromatography`,
  `MetalDispersion`, and `HammettEquation` move to `L2_reduced_derivation`;
  `PointGroupOperations` moves to `L0_mathematical_foundation`.
- **Interface spread**: `EquationOfState` is adopted across ten further modules, and
  `Chemlib.Foundations.Premises` is adopted in twelve more modules.
- Five-point `ModelAssumptions` documentation and physical-regime caveats for the relevant
  carriers.

### Changed

- Catalog totals: **296** Lean modules, **263** proved catalog entries (**5,300** registered
  theorems), **125** premise structures, and **5,312** audited declarations.
- Semantic audit coverage: **195** `verified_faithful`, **68** `verified_with_caveats`,
  **0** `stale`.

## [0.23.0] - 2026-12-23

### Added

- Four core typeclasses (`EquationOfState`, `CanonicalEnsemble`, `ActivatedRateLaw`,
  `AdsorptionIsotherm`) in pure `*Interface` modules decoupled from concrete carriers.
- Six `*Core` modules split from monoliths with facade re-exports: `SachsTheoremCore`,
  `SommerfeldGasCore`, `SignalFlowGraphsCore`, `DulongPetitCore`,
  `ChemicalEquilibriumCore`, and `SymmetricMonoidalNetworksCore`.
- Twelve domain `Quantity` dimensional modules.
- Seven positive-state structures in `Chemlib.Foundations.Premises`: `PositiveVolume`,
  `PositivePressure`, `PositiveAmount`, `PositiveConcentration`, `PositiveActivity`,
  `FluidState`, and `SolutionState`.

### Changed

- `CORE-FOUND-02` (`Chemlib.Foundations.DimensionalLaws`) is upgraded to
  `verified_faithful`.
- Catalog totals: **266** Lean modules across **21** domains, **233** proved catalog entries
  (**4,599** registered theorems), **116** premise structures, and **4,611** audited
  declarations; **0** files over 800 lines.

## [0.22.1] - 2026-12-23

### Changed

- Aligned `lakefile.toml`, `CITATION.cff`, and README release metadata with the `v0.22.1`
  tag.

## [0.22.0] - 2026-12-23

### Added

- `Chemlib.Meta.FunPropContinuity` and `Chemlib.Meta.FunPropDifferentiability` behind the
  `Chemlib.Meta.FunProp` facade, preserving all 133 declarations.
- `Chemlib.Foundations.DimensionalChemistry` with seven dimensionally typed laws (30
  theorems).
- Additive `Premises` bridges, `@[chemlib_simp]` lemmas, and nine typeclass carrier
  instances across 29 modules.

### Changed

- Physical positivity guards tightened across 11 modules; `verified_faithful` rises from 136
  to **146** (with **65** `verified_with_caveats` and **0** `stale`).
- Catalog totals: **244** Lean modules, **211** proved catalog entries (**4,171** registered
  theorems), **107** premise structures, and **4,183** audited declarations.

## [0.21.0] - 2026-12-23

### Added

- 31 proved catalog entries with dual-blind semantic audits (**22** `verified_faithful`,
  **9** `verified_with_caveats`).
- Expanded core typeclasses and `Quantity` dimensional laws.

### Changed

- Five legacy patch modules are folded into their unified modules with no loss of
  declarations: `UnitsBridge` into `Units`, `UnitsAdapters` into `UnitSystems`,
  `DimensionalLawsExt` into `DimensionalLaws`, `PositivityExt` into `Positivity`, and
  `NernstGuards` into `NernstEquation`.
- Zero bare `import Mathlib.Tactic` lines; catalog totals: **241** Lean modules, **208**
  proved catalog entries (**4,081** registered theorems), and **107** premise structures.

## [0.20.0] - 2026-12-23

### Added

- Single active audit ledger (`docs/SEMANTIC_AUDIT.md`) with a Chinese overview
  (`docs/zh-CN/SEMANTIC_AUDIT.md`) and the compacted baseline
  `SA-BASELINE-COMPACT-v1` anchored at commit
  `52b808304b6b91afc595dc761e84673a64ac48ac` (tag `v0.19.0`).
- Bilingual API Map (`docs/API_MAP.md`, `docs/zh-CN/API_MAP.md`), compiled `Examples/`
  tutorials, `chemlib-cache` command-line workflow, and root facade `Chemlib.lean`.
- Core chemistry typeclasses, `Chemlib.Foundations.Premises` infrastructure, and proof
  automation (`dim_eq`, `positivity`, `fun_prop`, `chemlib_auto`).

### Changed

- Pre-v0.20 split naming maps, interface fingerprints, migration notes, and legacy replay
  workflow archived at commit `52b808304b6b91afc595dc761e84673a64ac48ac` (tag `v0.19.0`).
- Catalog totals at release: **182** proved catalog entries (**3,542** registered theorems).

[0.27.1]: https://github.com/FormalChem/chemlib/compare/v0.27.0...v0.27.1
[0.27.0]: https://github.com/FormalChem/chemlib/compare/v0.26.0...v0.27.0
[0.26.0]: https://github.com/FormalChem/chemlib/compare/v0.25.0...v0.26.0
[0.25.0]: https://github.com/FormalChem/chemlib/compare/v0.24.0...v0.25.0
[0.24.0]: https://github.com/FormalChem/chemlib/compare/v0.23.0...v0.24.0
[0.23.0]: https://github.com/FormalChem/chemlib/compare/v0.22.1...v0.23.0
[0.22.1]: https://github.com/FormalChem/chemlib/compare/v0.22.0...v0.22.1
[0.22.0]: https://github.com/FormalChem/chemlib/compare/v0.21.0...v0.22.0
[0.21.0]: https://github.com/FormalChem/chemlib/compare/v0.20.0...v0.21.0
[0.20.0]: https://github.com/FormalChem/chemlib/compare/v0.19.0...v0.20.0
