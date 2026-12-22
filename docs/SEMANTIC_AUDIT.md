# Semantic Audit Ledger (`FormalChem/chemlib`)

> Bilingual overview: [中文版](zh-CN/SEMANTIC_AUDIT.md)

<!-- generated:coverage:begin -->
This ledger records independent dual-blind semantic audits covering all **182 proved catalog entries** (3,560 registered theorems) and the **`Chemlib.Foundations.Premises`** infrastructure module (12 shared declarations) in `FormalChem/chemlib`.

## Coverage Summary

- **Catalog entries audited**: **182 / 182 (100%)** — **118** `verified_faithful`, **64** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`
- **Infrastructure modules audited**: **1 / 1** (`Chemlib/Foundations/Premises.lean`, 12 declarations, `verified_faithful`)
- **Total audited declarations**: **3,572** (3,560 catalog theorems + 12 shared foundation declarations)
<!-- generated:coverage:end -->

## Historical Archive

The pre-compaction history of this repository remains permanently inspectable in Git. This active ledger is a compacted baseline anchored at the pre-compaction `main` commit and release tag below; every carried record is verified against the archived ledger by SHA-256 and by field-by-field comparison.

| Archive anchor | Commit / tag | Record |
|---|---|---|
| Compaction baseline (`COMPACT_BASELINE`) | `52b808304b6b91afc595dc761e84673a64ac48ac` | Pre-compaction `main`; the full legacy audit engine passed 100% at this commit |
| Release tag | `v0.19.0` (`edecf69b5b6e9dc0d804b58326deafbba0a2fb1d`) | Last release cut before the v0.20 travel-light reset |
| Archived audit ledger | `docs/SEMANTIC_AUDIT.md` at `52b808304b6b91afc595dc761e84673a64ac48ac` | SHA-256 `90035699f3071055240b80c9bca788a104f01c7339f755c2ab3c54fa8fe64a39` |
| Archived historical metadata | `catalog/v05_fqn_map.json`, `catalog/v05_module_map.json`, `catalog/v05_origin_snapshot.json`, `catalog/interface_fingerprints.json`, `docs/MIGRATION_v05.md`, `.github/workflows/origin-replay.yml` | Removed from the active tree; inspectable at `52b808304b6b91afc595dc761e84673a64ac48ac` or tag `v0.19.0` |

## Baseline Record

```yaml
record_id: SA-BASELINE-COMPACT-v1
audit_kind: baseline
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
archived_tag: v0.19.0
archived_ledger_sha256: 90035699f3071055240b80c9bca788a104f01c7339f755c2ab3c54fa8fe64a39
carried_records_count: 176
```

## Active Audit Records

The 176 active records below are carried over from `52b808304b6b91afc595dc761e84673a64ac48ac` with their original identifiers, audited commits, verdicts, auditors, declarations, and any recorded caveats or provenance preserved verbatim. Each sets `supersedes: null` as the root of the forward audit chain and records `baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac`. Watched files are re-derived from the current transitive import graph (module or suite files, reachable `Chemlib/**/*.lean` modules, `lean-toolchain`, and `lake-manifest.json`). New or updated post-baseline records must carry full strict provenance and an independent dual-blind review.

### `SA-CORE-META-01-v2` (Chemlib/Meta/Status.lean)

```yaml
record_id: SA-CORE-META-01-v2
audit_kind: catalog_entry
entry_id: CORE-META-01
module: Chemlib/Meta/Status.lean
watched_files:
- Chemlib/Meta/Status.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 4
audited_declarations:
- Chemlib.Meta.isKernelVerified_proved_standard
- Chemlib.Meta.isKernelVerified_pending_false
- Chemlib.Meta.isDeclaredStandardProved_iff
- Chemlib.Meta.isDeclaredStandardProved_megatheorems_false
```

### `SA-CORE-FOUND-01-v4` (Chemlib/Foundations/Units.lean)

```yaml
record_id: SA-CORE-FOUND-01-v4
audit_kind: catalog_entry
entry_id: CORE-FOUND-01
module: Chemlib/Foundations/Units.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 60
audited_declarations:
- Chemlib.Foundations.Units.concentration_add_volume
- Chemlib.Foundations.Units.reactionRate_add_time
- Chemlib.Foundations.Units.electricPotential_add_charge
- Chemlib.Foundations.Units.avogadroConstant_pos
- Chemlib.Foundations.Units.boltzmannConstant_pos
- Chemlib.Foundations.Units.elementaryCharge_pos
- Chemlib.Foundations.Units.planckConstant_pos
- Chemlib.Foundations.Units.gasConstant_pos
- Chemlib.Foundations.Units.faradayConstant_pos
- Chemlib.Foundations.Units.gasConstant_value_eq
- Chemlib.Foundations.Units.faradayConstant_value_eq
- Chemlib.Foundations.Units.Quantity.add_value
- Chemlib.Foundations.Units.Quantity.sub_value
- Chemlib.Foundations.Units.Quantity.mul_value
- Chemlib.Foundations.Units.Quantity.div_value
- Chemlib.Foundations.Units.Quantity.add_sub_cancel
- Chemlib.Foundations.Units.pressure_add_volume
- Chemlib.Foundations.Units.amount_add_molarVolume
- Chemlib.Foundations.Units.amount_add_molarEntropy_add_temperature
- Chemlib.Foundations.Units.dimensionless_sub_frequency
- Chemlib.Foundations.Units.entropy_add_temperature
- Chemlib.Foundations.Units.molarEntropy_add_temperature
- Chemlib.Foundations.Units.molarEnergy_sub_molarEnergy
- Chemlib.Foundations.Units.molarEnergy_sub_molarCharge
- Chemlib.Foundations.Units.reciprocalAmount_add_energy
- Chemlib.Foundations.Units.Quantity.value_injective
- Chemlib.Foundations.Units.Quantity.valueAddEquiv_apply
- Chemlib.Foundations.Units.Quantity.valueLinearEquiv_apply
- Chemlib.Foundations.Units.Quantity.valueOrderIso_apply
- Chemlib.Foundations.Units.Quantity.le_iff
- Chemlib.Foundations.Units.Quantity.lt_iff
- Chemlib.Foundations.Units.Quantity.pos_iff
- Chemlib.Foundations.Units.Quantity.nonneg_iff
- Chemlib.Foundations.Units.Quantity.zero_value
- Chemlib.Foundations.Units.Quantity.neg_value
- Chemlib.Foundations.Units.Quantity.smul_value
- Chemlib.Foundations.Units.Quantity.nsmul_value
- Chemlib.Foundations.Units.Quantity.zsmul_value
- Chemlib.Foundations.Units.Quantity.cast_rfl
- Chemlib.Foundations.Units.Quantity.cast_cast
- Chemlib.Foundations.Units.Quantity.cast_zero
- Chemlib.Foundations.Units.Quantity.cast_add
- Chemlib.Foundations.Units.Quantity.cast_sub
- Chemlib.Foundations.Units.Quantity.cast_neg
- Chemlib.Foundations.Units.Quantity.cast_smul
- Chemlib.Foundations.Units.Quantity.one_value
- Chemlib.Foundations.Units.Quantity.inv_value
- Chemlib.Foundations.Units.Quantity.pow_value
- Chemlib.Foundations.Units.Quantity.zpow_value
- Chemlib.Foundations.Units.Quantity.abs_value
- Chemlib.Foundations.Units.Quantity.exp_value
- Chemlib.Foundations.Units.Quantity.log_value
- Chemlib.Foundations.Units.Quantity.exp_pos
- Chemlib.Foundations.Units.Quantity.abs_nonneg
- Chemlib.Foundations.Units.Quantity.mul_pos_value
- Chemlib.Foundations.Units.Quantity.div_pos_value
- Chemlib.Foundations.Units.Quantity.inv_pos_value
- Chemlib.Foundations.Units.force_sub_area
- Chemlib.Foundations.Units.energy_sub_time
- Chemlib.Foundations.Units.molarMass_add_concentration
```

### `SA-M1-Network-v3` (Chemlib/Kinetics/Network.lean)

```yaml
record_id: SA-M1-Network-v3
audit_kind: catalog_entry
entry_id: M1-Network
module: Chemlib/Kinetics/Network.lean
watched_files:
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: Structured caveats backfilled from pinned pre-split audit prose (no source change since 55797e8d)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'Permits parallel reactions, projected self-loops, isolated complexes, and distinct labels carrying
  identical complex vectors; `S0Subspace` is defined as `stoichSubspace ∩ {x : x|_σ = 0}`; `HasNoIsolatedComplexes`
  is a bookkeeping incidence predicate rather than graph connectivity or weak reversibility; literature
  conventions requiring nonempty siphons must add `σ.Nonempty`.'
provenance:
  independent_of_author: true
  review_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
  backfilled_from_upstream_prose: true
  backfill_origin_commit: 2bba3ddb9f57c41160c17241b1bb4ba2137c9399
audited_declarations_count: 8
audited_declarations:
- Chemlib.Kinetics.ReactionNetwork.columnMap_single
- Chemlib.Kinetics.ReactionNetwork.incidenceMap_single
- Chemlib.Kinetics.ReactionNetwork.complexMap_incidenceColumn
- Chemlib.Kinetics.ReactionNetwork.sum_incidenceColumn
- Chemlib.Kinetics.ReactionNetwork.sum_incidenceMap
- Chemlib.Kinetics.ReactionNetwork.isSiphon_iff
- Chemlib.Kinetics.ReactionNetwork.SblindSubspace_le_S0Subspace
- Chemlib.Kinetics.ReactionNetwork.embeddedNetwork_hasNoIsolatedComplexes
```

### `SA-M1-MassAction-v3` (Chemlib/Kinetics/MassAction.lean)

```yaml
record_id: SA-M1-MassAction-v3
audit_kind: catalog_entry
entry_id: M1-MassAction
module: Chemlib/Kinetics/MassAction.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_normalization_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 8
audited_declarations:
- Chemlib.Kinetics.ReactionNetwork.sum_laplacian
- Chemlib.Kinetics.ReactionNetwork.massActionVF_eq_sum
- Chemlib.Kinetics.ReactionNetwork.massActionVF_apply
- Chemlib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
- Chemlib.Kinetics.monomial_zero
- Chemlib.Kinetics.monomial_one
- Chemlib.Kinetics.monomial_single
- Chemlib.Kinetics.ReactionNetwork.sourceFluxMap_apply
```

### `SA-M1-Simplex-v4` (Chemlib/SurfaceAndCatalysis/Simplex.lean)

```yaml
record_id: SA-M1-Simplex-v4
audit_kind: catalog_entry
entry_id: M1-Simplex
module: Chemlib/SurfaceAndCatalysis/Simplex.lean
watched_files:
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 6
audited_declarations:
- Chemlib.SurfaceAndCatalysis.dropVacancy_withVacancy
- Chemlib.SurfaceAndCatalysis.withVacancy_dropVacancy
- Chemlib.SurfaceAndCatalysis.sum_withVacancy
- Chemlib.SurfaceAndCatalysis.withVacancy_closed_iff
- Chemlib.SurfaceAndCatalysis.withVacancy_open_iff
- Chemlib.SurfaceAndCatalysis.reducedOpenSimplex_witness
```

### `SA-M1-ButlerVolmer-v5` (Chemlib/Electrochemistry/ButlerVolmer.lean)

```yaml
record_id: SA-M1-ButlerVolmer-v5
audit_kind: catalog_entry
entry_id: M1-ButlerVolmer
module: Chemlib/Electrochemistry/ButlerVolmer.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 Eyring-TST first-principles derivation upgrade (L1 -> L3, +9 theorems) and boilerplate
  ModelAssumptions shell retirement (26 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-step outer-sphere charge transfer with a common equilibrium barrier and Eyring prefactor, fixed
  activities, and no mass-transport resistance, double-layer corrections, or multistep pathways.
- The linear shift of the transition-state barrier with overpotential uses a constant transfer coefficient
  (0 < alpha < 1 for the physical anodic/cathodic ordering); large-overpotential logarithmic slopes use
  natural logarithms of current magnitude.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 26
audited_declarations:
- Chemlib.Electrochemistry.bvForward_pos
- Chemlib.Electrochemistry.bvReverse_pos
- Chemlib.Electrochemistry.bv_ratio
- Chemlib.Electrochemistry.bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_strictMono
- Chemlib.Electrochemistry.hasDerivAt_bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_anodic_rel_error
- Chemlib.Electrochemistry.bv_barriers_eq_iff
- Chemlib.Electrochemistry.bv_eyring_shift
- Chemlib.Electrochemistry.bv_eyring_rates_eq_iff
- Chemlib.Electrochemistry.bvEyringCurrent_eq
- Chemlib.Electrochemistry.bvEyringCurrent_symmetric
- Chemlib.Electrochemistry.bvEyringCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_resistance
- Chemlib.Electrochemistry.bvCurrent_anodic_logSlope
- Chemlib.Electrochemistry.bvCurrent_cathodic_logSlope
- Chemlib.Electrochemistry.bvForward_zero_eta
- Chemlib.Electrochemistry.bvReverse_zero_eta
- Chemlib.Electrochemistry.bvForward_zero_k0
- Chemlib.Electrochemistry.bvReverse_zero_k0
- Chemlib.Electrochemistry.bvForward_le_bvForward_of_eta
- Chemlib.Electrochemistry.bvReverse_le_bvReverse_of_eta
- Chemlib.Electrochemistry.bvCurrent_zero_i0
- Chemlib.Electrochemistry.bvCurrent_le_bvCurrent_of_eta
- Chemlib.Electrochemistry.bvCurrent_lt_bvCurrent_of_eta
```

### `SA-M1-Flow-v3` (Chemlib/Dynamics/Flow.lean)

```yaml
record_id: SA-M1-Flow-v3
audit_kind: catalog_entry
entry_id: M1-Flow
module: Chemlib/Dynamics/Flow.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_normalization_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 5
audited_declarations:
- Chemlib.Dynamics.isGlobalForwardSolution_iff_ici
- Chemlib.Dynamics.hornJacksonEnergy_nonneg
- Chemlib.Dynamics.IsForwardSolutionIci.apply_zero
- Chemlib.Dynamics.IsGlobalForwardSolution.apply_zero
- Chemlib.Dynamics.hornJacksonEnergy_self
```

### `SA-M1-A3-v2` (Chemlib/Thermodynamics/OpenThermodynamics.lean)

```yaml
record_id: SA-M1-A3-v2
audit_kind: catalog_entry
entry_id: M1-A3
module: Chemlib/Thermodynamics/OpenThermodynamics.lean
watched_files:
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
- Chemlib.Thermodynamics.entropyProduction_nonneg
- Chemlib.Thermodynamics.entropyProduction_eq_zero_iff
- Chemlib.Thermodynamics.cycle_affinity_eq_external
- Chemlib.Thermodynamics.wegscheider_closed_loop
- Chemlib.Thermodynamics.wegscheider_closed_loop_zpow
- Chemlib.Thermodynamics.entropyProduction_balance
- Chemlib.Thermodynamics.free_energy_balance
- Chemlib.Thermodynamics.free_energy_balance_equilibrium
```

### `SA-M2-Stoichiometry-v2` (Chemlib/Foundations/Stoichiometry.lean)

```yaml
record_id: SA-M2-Stoichiometry-v2
audit_kind: catalog_entry
entry_id: M2-Stoichiometry
module: Chemlib/Foundations/Stoichiometry.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- Chemlib.Foundations.Stoichiometry.castRat_apply
- Chemlib.Foundations.Stoichiometry.castReal_apply
- Chemlib.Foundations.Stoichiometry.ratCastReal_castRat
- Chemlib.Foundations.Stoichiometry.stoichSubspace_eq_span_cols
- Chemlib.Foundations.Stoichiometry.mem_conservationSubspace_iff
- Chemlib.Foundations.Stoichiometry.dotProduct_eq_zero_of_mem_conservationSubspace
- Chemlib.Foundations.Stoichiometry.elementBalanced_iff_mul_eq_zero
- Chemlib.Foundations.Stoichiometry.mul_eq_zero_iff_range_le_ker
- Chemlib.Foundations.Stoichiometry.elementBalanced_iff_range_le_ker
- Chemlib.Foundations.Stoichiometry.finrank_conservationSubspace_add_rank
- Chemlib.Foundations.Stoichiometry.conservation_on_compatClass
- Chemlib.Foundations.Stoichiometry.element_conservation_on_compatClass
- Chemlib.Foundations.Stoichiometry.fullStoichMatrix_internal_flux
- Chemlib.Foundations.Stoichiometry.fullStoichMatrix_balance_blocks
- Chemlib.Foundations.Stoichiometry.openSystem_full_conservation
```

### `SA-M2-Farkas-v2` (Chemlib/Foundations/Farkas.lean)

```yaml
record_id: SA-M2-Farkas-v2
audit_kind: catalog_entry
entry_id: M2-Farkas
module: Chemlib/Foundations/Farkas.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
- Chemlib.Foundations.Farkas.farkas_eq
- Chemlib.Foundations.Farkas.isClosed_nonnegImage
- Chemlib.Foundations.Farkas.farkas_le
- Chemlib.Foundations.Farkas.exists_rat_kernel_approx
- Chemlib.Foundations.Farkas.exists_rat_kernel_pos_of_real
- Chemlib.Foundations.Farkas.exists_nat_kernel_pos_of_real
- Chemlib.Foundations.Farkas.gordan_int
- Chemlib.Foundations.Farkas.stiemke_int
```

### `SA-M2-LegendreStability-v2` (Chemlib/Thermodynamics/LegendreStability.lean)

```yaml
record_id: SA-M2-LegendreStability-v2
audit_kind: catalog_entry
entry_id: M2-LegendreStability
module: Chemlib/Thermodynamics/LegendreStability.lean
watched_files:
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 10
audited_declarations:
- Chemlib.Thermodynamics.LegendreStability.legendreStar_add_ge
- Chemlib.Thermodynamics.LegendreStability.helmholtzF_eq_neg_legendreStar
- Chemlib.Thermodynamics.LegendreStability.helmholtzF_concave_in_T
- Chemlib.Thermodynamics.LegendreStability.gibbsG_concave_in_p
- Chemlib.Thermodynamics.LegendreStability.helmholtzF_convex_in_Vn
- Chemlib.Thermodynamics.LegendreStability.biconjugate_eq_of_convex_lsc
- Chemlib.Thermodynamics.LegendreStability.heatCapacity_nonneg
- Chemlib.Thermodynamics.LegendreStability.pressure_strictAntiOn
- Chemlib.Thermodynamics.LegendreStability.isothermalCompressibility_pos
- Chemlib.Thermodynamics.LegendreStability.isothermalCompressibility_localInverse
```

### `SA-M2-GibbsDuhem-v2` (Chemlib/Thermodynamics/GibbsDuhem.lean)

```yaml
record_id: SA-M2-GibbsDuhem-v2
audit_kind: catalog_entry
entry_id: M2-GibbsDuhem
module: Chemlib/Thermodynamics/GibbsDuhem.lean
watched_files:
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 7
audited_declarations:
- Chemlib.Thermodynamics.GibbsDuhem.euler_homogeneous_one
- Chemlib.Thermodynamics.GibbsDuhem.intensiveResidual_apply
- Chemlib.Thermodynamics.GibbsDuhem.internalEnergy_fderiv_apply
- Chemlib.Thermodynamics.GibbsDuhem.euler_internalEnergy
- Chemlib.Thermodynamics.GibbsDuhem.gibbsDuhem_intensiveResidual
- Chemlib.Thermodynamics.GibbsDuhem.gibbsDuhem_differential
- Chemlib.Thermodynamics.GibbsDuhem.freeEnergy_hasFDerivAt
```

### `SA-M2-GibbsPhaseRule-v2` (Chemlib/Thermodynamics/GibbsPhaseRule.lean)

```yaml
record_id: SA-M2-GibbsPhaseRule-v2
audit_kind: catalog_entry
entry_id: M2-GibbsPhaseRule
module: Chemlib/Thermodynamics/GibbsPhaseRule.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
audited_declarations:
- Chemlib.Thermodynamics.GibbsPhaseRule.finrank_state
- Chemlib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply
- Chemlib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply
- Chemlib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace
- Chemlib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt
- Chemlib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain
- Chemlib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int
- Chemlib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

### `SA-M3-AcidBase-v3` (Chemlib/AnalyticalChemistry/AcidBase.lean)

```yaml
record_id: SA-M3-AcidBase-v3
audit_kind: catalog_entry
entry_id: M3-AcidBase
module: Chemlib/AnalyticalChemistry/AcidBase.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_transitive_closure_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_256k: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 25
audited_declarations:
- Chemlib.AnalyticalChemistry.AcidBase.hOfPH_pos
- Chemlib.AnalyticalChemistry.AcidBase.pH_hOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hOfPH_pH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_hOfPH
- Chemlib.AnalyticalChemistry.AcidBase.cbExactOfH_iff_chargeBalance
- Chemlib.AnalyticalChemistry.AcidBase.henderson_hasselbalch
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_cbAcidPairOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_cbExactOfPH
- Chemlib.AnalyticalChemistry.AcidBase.vanSlykeFull_pos
- Chemlib.AnalyticalChemistry.AcidBase.strictMono_cbExactOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_vanSlykeFull_at_Ka
- Chemlib.AnalyticalChemistry.AcidBase.deriv_vanSlykeFull_at_Ka_ne_zero
- Chemlib.AnalyticalChemistry.AcidBase.tendsto_vanSlykeFull_atTop
- Chemlib.AnalyticalChemistry.AcidBase.tendsto_vanSlykeFull_nhdsGT_zero
- Chemlib.AnalyticalChemistry.AcidBase.vanSlykeAcidPair_le_max
- Chemlib.AnalyticalChemistry.AcidBase.vanSlykeAcidPair_eq_max_iff
- Chemlib.AnalyticalChemistry.AcidBase.pH_eq_pKa_iff
- Chemlib.AnalyticalChemistry.AcidBase.acidWaterNetwork_detailedBalance_iff
- Chemlib.AnalyticalChemistry.AcidBase.alpha_of_massAction_balance
- Chemlib.AnalyticalChemistry.AcidBase.cbExactOfH_of_electroneutrality
- Chemlib.AnalyticalChemistry.AcidBase.hendersonHasselbalch_of_species_equilibrium
- Chemlib.AnalyticalChemistry.AcidBase.ka_of_chemicalPotential_equilibrium
- Chemlib.AnalyticalChemistry.AcidBase.existsUnique_equilibrium_H_of_cb
- Chemlib.AnalyticalChemistry.AcidBase.firstPrinciples_acidBase_witness
- Chemlib.AnalyticalChemistry.AcidBase.modelAssumptions_nonempty
```

### `SA-M3-Chromatography-v2` (Chemlib/AnalyticalChemistry/Chromatography.lean)

```yaml
record_id: SA-M3-Chromatography-v2
audit_kind: catalog_entry
entry_id: M3-Chromatography
module: Chemlib/AnalyticalChemistry/Chromatography.lean
watched_files:
- Chemlib/AnalyticalChemistry/Chromatography.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
- Chemlib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin
- Chemlib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter
- Chemlib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin
- Chemlib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff
- Chemlib.AnalyticalChemistry.Chromatography.hMin_pos
- Chemlib.AnalyticalChemistry.Chromatography.vanDeemter_pos
- Chemlib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter
- Chemlib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt
- Chemlib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv
- Chemlib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos
- Chemlib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter
- Chemlib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left
- Chemlib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right
- Chemlib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N
- Chemlib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha
- Chemlib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k
- Chemlib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt
- Chemlib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff
- Chemlib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

### `SA-M3-FloryHuggins-v3` (Chemlib/PolymerAndSoftMatter/FloryHuggins.lean)

```yaml
record_id: SA-M3-FloryHuggins-v3
audit_kind: catalog_entry
entry_id: M3-FloryHuggins
module: Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (24 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 24
audited_declarations:
- Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy
- Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv1
- Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv2
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_nonneg_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_pos_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_neg_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.phiCrit_mem_Ioo
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_sub_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiCrit_le_chiSpinodal
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_eq_chiCrit_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv3_phiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.phiCrit_one
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiCrit_one
- Chemlib.PolymerAndSoftMatter.FloryHuggins.convexOn_fhFreeEnergy_of_le_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.strictConvexOn_fhFreeEnergy_of_lt_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.exists_spinodal_interval_of_chiCrit_lt
- Chemlib.PolymerAndSoftMatter.FloryHuggins.lattice_contact_enthalpy_per_site
- Chemlib.PolymerAndSoftMatter.FloryHuggins.floryMeanField_ratio_eq
- Chemlib.PolymerAndSoftMatter.FloryHuggins.stirling_log_choose_per_site_tendsto
- Chemlib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_combinatorial_entropy_tendsto
- Chemlib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_freeEnergy_thermodynamic_limit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.singlePhase_unique_min_of_lt_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.commonTangent_requires_supercritical_chi
- Chemlib.PolymerAndSoftMatter.FloryHuggins.firstPrinciples_floryHuggins_witness
```

### `SA-M3-Marcus-v2` (Chemlib/Electrochemistry/Marcus.lean)

```yaml
record_id: SA-M3-Marcus-v2
audit_kind: catalog_entry
entry_id: M3-Marcus
module: Chemlib/Electrochemistry/Marcus.lean
watched_files:
- Chemlib/Electrochemistry/Marcus.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 25
audited_declarations:
- Chemlib.Electrochemistry.Marcus.reorgEnergy_pos
- Chemlib.Electrochemistry.Marcus.G_R_at_qP_sub_qR
- Chemlib.Electrochemistry.Marcus.G_P_at_qR_sub_qP
- Chemlib.Electrochemistry.Marcus.crossing_iff_eq_qTS
- Chemlib.Electrochemistry.Marcus.marcusBarrier_from_parabolas
- Chemlib.Electrochemistry.Marcus.marcusBarrier_nonneg
- Chemlib.Electrochemistry.Marcus.marcusBarrier_eq_zero_iff
- Chemlib.Electrochemistry.Marcus.hasDerivAt_marcusBarrier
- Chemlib.Electrochemistry.Marcus.transferCoeff_mem_Ioo_iff
- Chemlib.Electrochemistry.Marcus.transferCoeff_selfExchange
- Chemlib.Electrochemistry.Marcus.transferCoeff_activationless
- Chemlib.Electrochemistry.Marcus.transferCoeff_neg_iff
- Chemlib.Electrochemistry.Marcus.marcusRate_pos
- Chemlib.Electrochemistry.Marcus.marcusRate_le_A
- Chemlib.Electrochemistry.Marcus.marcusRate_eq_A_iff
- Chemlib.Electrochemistry.Marcus.marcusRate_normal_strictMono
- Chemlib.Electrochemistry.Marcus.marcusRate_inverted_strictAnti
- Chemlib.Electrochemistry.Marcus.marcus_cross_barrier
- Chemlib.Electrochemistry.Marcus.marcus_cross_relation
- Chemlib.Electrochemistry.Marcus.log_crossFactor_denominator
- Chemlib.Electrochemistry.Marcus.log_crossFactor_eq
- Chemlib.Electrochemistry.Marcus.crossFactor_pos_le_one
- Chemlib.Electrochemistry.Marcus.crossFactor_eq_one_iff
- Chemlib.Electrochemistry.Marcus.marcus_cross_le_sqrt
- Chemlib.Electrochemistry.Marcus.marcus_cross_eq_sqrt_iff
```

### `SA-M3-Reactors-v3` (Chemlib/ChemicalEngineering/Reactors.lean)

```yaml
record_id: SA-M3-Reactors-v3
audit_kind: catalog_entry
entry_id: M3-Reactors
module: Chemlib/ChemicalEngineering/Reactors.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 19
audited_declarations:
- Chemlib.ChemicalEngineering.Reactors.tauPFR_lt_tauCSTR
- Chemlib.ChemicalEngineering.Reactors.tauPFR_conversion_strictMonoOn
- Chemlib.ChemicalEngineering.Reactors.tauCSTR_conversion_strictMonoOn
- Chemlib.ChemicalEngineering.Reactors.conversion_PFR_gt_CSTR
- Chemlib.ChemicalEngineering.Reactors.tauPFRFirstOrder_eq
- Chemlib.ChemicalEngineering.Reactors.tauNCSTRFirstOrder_eq
- Chemlib.ChemicalEngineering.Reactors.tauPFRFirstOrder_lt_tauNCSTRFirstOrder
- Chemlib.ChemicalEngineering.Reactors.tauNCSTRFirstOrder_strictAnti
- Chemlib.ChemicalEngineering.Reactors.tendsto_tauNCSTRFirstOrder_atTop
- Chemlib.ChemicalEngineering.Reactors.semenov_mul_exp_le
- Chemlib.ChemicalEngineering.Reactors.semenov_eq_iff
- Chemlib.ChemicalEngineering.Reactors.semenov_no_steady_of_gt
- Chemlib.ChemicalEngineering.Reactors.semenov_unique_steady_of_eq
- Chemlib.ChemicalEngineering.Reactors.semenov_two_steady_of_lt
- Chemlib.ChemicalEngineering.Reactors.cstr_spaceTime_eq_tauCSTR
- Chemlib.ChemicalEngineering.Reactors.pfr_spaceTime_eq_tauPFR
- Chemlib.ChemicalEngineering.Reactors.steadyPFR_lt_steadyCSTR_of_balance_and_monotone_rate
- Chemlib.ChemicalEngineering.Reactors.isSteadyCSTRBalance_witness
- Chemlib.ChemicalEngineering.Reactors.isSteadyPFRProfile_witness
```

### `SA-M3-Transport-v4` (Chemlib/ChemicalEngineering/Transport.lean)

```yaml
record_id: SA-M3-Transport-v4
audit_kind: catalog_entry
entry_id: M3-Transport
module: Chemlib/ChemicalEngineering/Transport.lean
watched_files:
- Chemlib/ChemicalEngineering/Transport.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 24
audited_declarations:
- Chemlib.ChemicalEngineering.Transport.etaSlab_pos
- Chemlib.ChemicalEngineering.Transport.etaSlab_lt_one
- Chemlib.ChemicalEngineering.Transport.etaSlab_strictAntiOn
- Chemlib.ChemicalEngineering.Transport.tendsto_etaSlab_nhdsGT_zero
- Chemlib.ChemicalEngineering.Transport.tendsto_phi_mul_etaSlab_atTop
- Chemlib.ChemicalEngineering.Transport.etaSphere_eq_frac
- Chemlib.ChemicalEngineering.Transport.etaSphere_pos
- Chemlib.ChemicalEngineering.Transport.etaSphere_lt_one
- Chemlib.ChemicalEngineering.Transport.etaSphere_strictAntiOn
- Chemlib.ChemicalEngineering.Transport.etaSphere_eq_helper_div
- Chemlib.ChemicalEngineering.Transport.tendsto_etaSphere_nhdsGT_zero
- Chemlib.ChemicalEngineering.Transport.tendsto_phi_mul_etaSphere_atTop
- Chemlib.ChemicalEngineering.Transport.slabConcentrationProfile_isSolution
- Chemlib.ChemicalEngineering.Transport.slabReactionDiffusion_unique
- Chemlib.ChemicalEngineering.Transport.slabEffectiveness_eq_etaSlab
- Chemlib.ChemicalEngineering.Transport.isSlabReactionDiffusion_witness
- Chemlib.ChemicalEngineering.Transport.sphereReducedProfile_isSolution
- Chemlib.ChemicalEngineering.Transport.sphereReactionDiffusion_unique
- Chemlib.ChemicalEngineering.Transport.sphereEffectiveness_eq_etaSphere
- Chemlib.ChemicalEngineering.Transport.isSphereReactionDiffusion_witness
- Chemlib.ChemicalEngineering.Transport.radial_laplacian_reduction
- Chemlib.ChemicalEngineering.Transport.radial_reaction_diffusion_iff
- Chemlib.ChemicalEngineering.Transport.sphereReactionDiffusion_iff_radial
- Chemlib.ChemicalEngineering.Transport.sphere_volume_average_eq_reduced
```

### `SA-M3-DecayChains-v4` (Chemlib/NuclearAndRadiochemistry/DecayChains.lean)

```yaml
record_id: SA-M3-DecayChains-v4
audit_kind: catalog_entry
entry_id: M3-DecayChains
module: Chemlib/NuclearAndRadiochemistry/DecayChains.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 27
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.DecayChains.serialChain_total_conserved
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN1
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN2
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_total_conserved
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN3
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_resonantN2
- Chemlib.NuclearAndRadiochemistry.DecayChains.batemanN3Res_zero
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN3Res
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonant_total_conserved
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_initial
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonantN2_zero
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_nonneg
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonant_nonneg
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeakTime_pos
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeak_time_iff
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeak_mono
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeak_antitone
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonantPeakTime
- Chemlib.NuclearAndRadiochemistry.DecayChains.tendsto_transient_equilibrium
- Chemlib.NuclearAndRadiochemistry.DecayChains.tendsto_activity_ratio
- Chemlib.NuclearAndRadiochemistry.DecayChains.activityRatio_eq_of_rates
- Chemlib.NuclearAndRadiochemistry.DecayChains.activityRatio_tendsto_one
- Chemlib.NuclearAndRadiochemistry.DecayChains.activityRatio_diverges_of_gt
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_initial_population
- Chemlib.NuclearAndRadiochemistry.DecayChains.chainRate_unique
- Chemlib.NuclearAndRadiochemistry.DecayChains.serialChain_unique
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_bateman
```

### `SA-M3-IsotopeAndStability-v3` (Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean)

```yaml
record_id: SA-M3-IsotopeAndStability-v3
audit_kind: catalog_entry
entry_id: M3-IsotopeAndStability
module: Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: Structured caveats backfilled from pinned pre-split audit prose (no source change since 55797e8d)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Three physical submodels (Bethe–Weizsäcker isobaric parabola without pairing term, Rayleigh distillation
  ODE, and single-mode ZPE KIE ratio) carry separate theorem-level hypotheses with no unified `Nonempty`
  declaration; in the mass parabola (`43–45, 95–99, 118–122`), `m_n - m_H` has no lower bound so formal
  parameters admit a negative continuous vertex `Z* < 0`, a branch not covered by the registered integer-minimum
  theorems (physical usage stays in `Z* ∈ [0, ⌊A⌋]`).
- docstring discloses the omitted pairing term (even-mass parity), that adjacent integer charges may tie
  in the smooth model, the closed-reservoir instantaneous-equilibrium Rayleigh assumption, and the TS
  loses the reaction-coordinate mode with force constant preserved. All matched; no `ModelAssumptions`
  structure is registered, consistent with the explicit-hypothesis style. No overclaim.
provenance:
  independent_of_author: true
  review_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
  backfilled_from_upstream_prose: true
  backfill_origin_commit: 2bba3ddb9f57c41160c17241b1bb4ba2137c9399
audited_declarations_count: 18
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_eq_quadratic
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_strictConvex
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_sub_betaStableZ
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_ge
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_eq_iff
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_int_min_le_floor_ceil
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.bwMass_int_min_at_floor
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.rayleighR_hasDerivAt
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.rayleighR_unique
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.rayleighR_strictMono
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.rayleighR_strictAnti
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.rayleighR_const
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.kieRatio_gt_one
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.kieRatio_strictAnti_T
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.tendsto_kieRatio_atZero
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.tendsto_kieRatio_atTop
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.kieRatio_forceConstant
- Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.freq_order_of_mass_order
```

### `SA-M3-MolecularGraph-v3` (Chemlib/Structure/MolecularGraph.lean)

```yaml
record_id: SA-M3-MolecularGraph-v3
audit_kind: catalog_entry
entry_id: M3-MolecularGraph
module: Chemlib/Structure/MolecularGraph.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_normalization_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 13
audited_declarations:
- Chemlib.Structure.MolecularGraph.cycleRank_nonneg
- Chemlib.Structure.MolecularGraph.cycleRank_eq_zero_of_isAcyclic
- Chemlib.Structure.MolecularGraph.alkane_hydrogenCount
- Chemlib.Structure.MolecularGraph.tree_leaves_bound
- Chemlib.Structure.MolecularGraph.nat_truncation_single_vertex
- Chemlib.Structure.MolecularGraph.isTree_of_connected_and_card
- Chemlib.Structure.MolecularGraph.isTree_of_connected_and_hydrogenCount
- Chemlib.Structure.MolecularGraph.walk_parity
- Chemlib.Structure.MolecularGraph.even_closed_walk
- Chemlib.Structure.MolecularGraph.C5_not_twoColorable
- Chemlib.Structure.MolecularGraph.C6_twoColorable
- Chemlib.Structure.MolecularGraph.hydrogenCount_eq
- Chemlib.Structure.MolecularGraph.totalIHD_eq_of_isAcyclic
```

### `SA-M3-VariationalPrinciple-v2` (Chemlib/QuantumChemistry/VariationalPrinciple.lean)

```yaml
record_id: SA-M3-VariationalPrinciple-v2
audit_kind: catalog_entry
entry_id: M3-VariationalPrinciple
module: Chemlib/QuantumChemistry/VariationalPrinciple.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
- Chemlib.QuantumChemistry.VariationalPrinciple.rayleigh_ge_groundEnergy
- Chemlib.QuantumChemistry.VariationalPrinciple.localExtremum_is_eigenvector
- Chemlib.QuantumChemistry.VariationalPrinciple.rayleigh_eq_groundEnergy_iff
- Chemlib.QuantumChemistry.VariationalPrinciple.groundEnergy_attained
- Chemlib.QuantumChemistry.VariationalPrinciple.stationaryPoint_is_eigenvector
- Chemlib.QuantumChemistry.VariationalPrinciple.excited_state_bound
- Chemlib.QuantumChemistry.VariationalPrinciple.secular_two
- Chemlib.QuantumChemistry.VariationalPrinciple.hellmann_feynman
```

### `SA-M3-BoltzmannGibbs-v4` (Chemlib/StatisticalMechanics/BoltzmannGibbs.lean)

```yaml
record_id: SA-M3-BoltzmannGibbs-v4
audit_kind: catalog_entry
entry_id: M3-BoltzmannGibbs
module: Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 7f8ee8e299322b518db4e7ee9d30ec3e5bf814f8
scope: v0.11.0 Schema v2 re-audit replacing legacy placeholder caveat with explicit physical-regime scope
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Finite nonempty microstate space with natural thermal units k_B = 1, beta = 1/T, and fixed volume; all
  identities are finite-sum canonical-ensemble algebra rather than continuum phase-space or thermodynamic-limit
  results.
- heatCapacity is the constant-volume fluctuation quantity beta^2 * Var(E), and entropy_le_boltz proves
  maximum entropy only among distributions on the same finite type sharing the exact mean energy.
- freeEnergy uses totalized division at beta = 0 and carries thermodynamic meaning only for beta > 0 (or
  beta != 0 as explicitly required by the theorems).
provenance:
  independent_of_author: true
  review_commit: 7f8ee8e299322b518db4e7ee9d30ec3e5bf814f8
audited_declarations_count: 24
audited_declarations:
- Chemlib.StatisticalMechanics.BoltzmannGibbs.Z_pos
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_pos
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio_strictAnti
- Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
- Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff
- Chemlib.StatisticalMechanics.BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ
- Chemlib.StatisticalMechanics.BoltzmannGibbs.entropy_le_boltz
- Chemlib.StatisticalMechanics.BoltzmannGibbs.meanE_hasDerivAt
- Chemlib.StatisticalMechanics.BoltzmannGibbs.varE_nonneg
- Chemlib.StatisticalMechanics.BoltzmannGibbs.varE_eq_zero_iff
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_nonneg
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_zero_iff
- Chemlib.StatisticalMechanics.BoltzmannGibbs.logZ_hasDerivAt
- Chemlib.StatisticalMechanics.BoltzmannGibbs.logZ_second_deriv
- Chemlib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_eq_energy_sub_entropy
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_derivT
- Chemlib.StatisticalMechanics.BoltzmannGibbs.Z_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.meanE_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.varE_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_const
```

### `SA-M3-IdealGasAndEnsembles-v4` (Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean)

```yaml
record_id: SA-M3-IdealGasAndEnsembles-v4
audit_kind: catalog_entry
entry_id: M3-IdealGasAndEnsembles
module: Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
watched_files:
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 15
audited_declarations:
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.sackurTetrode_extensive
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.gibbs_gap
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.mixing_entropy_corrected
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.adiabat_pvGamma
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.adiabaticT_strictAnti
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.carnot_efficiency_le
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.carnot_reversible_eq
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.carnot_efficiency_le_of_clausius
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.meanN_hasDerivAt
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.grandVarN_nonneg
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.grandVarN_eq_zero_iff
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.HeatEngineCycle.efficiency_gap
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.HeatEngineCycle.carnot_bound
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.HeatEngineCycle.carnot_eq_iff
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.heatEngineCycle_witness
```

### `SA-M4-W1-IdealSolutionMixing-v6` (Chemlib/Thermodynamics/IdealSolutionMixing.lean)

```yaml
record_id: SA-M4-W1-IdealSolutionMixing-v6
audit_kind: catalog_entry
entry_id: M4-W1-IdealSolutionMixing
module: Chemlib/Thermodynamics/IdealSolutionMixing.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (29 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 29
audited_declarations:
- Chemlib.Thermodynamics.IdealSolutionMixing.moleFraction_pos
- Chemlib.Thermodynamics.IdealSolutionMixing.sum_moleFraction_eq_one
- Chemlib.Thermodynamics.IdealSolutionMixing.moleFraction_le_one
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_eq_RT_mul_sum_log
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_nonpos
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_neg_of_two_components
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_eq_zero_iff
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_eq_neg_gibbs_div_T
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_pos
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.raoultPressure_pos
- Chemlib.Thermodynamics.IdealSolutionMixing.raoultPressure_lt_pure
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_eq_sum_mul_div
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_between_extremes
- Chemlib.Thermodynamics.IdealSolutionMixing.moleFraction_strictMono_in_component
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbs_eq_sum_chemicalPotentials_of_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_of_extensive_chemicalPotentials
- Chemlib.Thermodynamics.IdealSolutionMixing.idealGibbs_unique_of_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.exists_extensive_idealGibbs
- Chemlib.Thermodynamics.IdealSolutionMixing.idealSolution_gibbsDuhem_isothermal_isobaric
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_eq_neg_deriv_gibbsMixing_T
- Chemlib.Thermodynamics.IdealSolutionMixing.enthalpyMixing_eq_zero_of_gibbsHelmholtz
- Chemlib.Thermodynamics.IdealSolutionMixing.volumeMixing_eq_zero_of_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.raoultPressure_of_phaseEquilibrium
- Chemlib.Thermodynamics.IdealSolutionMixing.firstPrinciples_idealSolution_witness
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_single
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_single
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_anti_temp
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_mono_pStar
```

### `SA-M4-W1-ArrheniusLaw-v5` (Chemlib/Kinetics/ArrheniusLaw.lean)

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v5
audit_kind: catalog_entry
entry_id: M4-W1-ArrheniusLaw
module: Chemlib/Kinetics/ArrheniusLaw.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (28
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single elementary step with temperature-independent prefactor and activation energy; curved Arrhenius
  plots from temperature-dependent prefactors, tunneling, or multi-step mechanisms are excluded.
- The Kramers derivation models one-dimensional overdamped drift-diffusion with a harmonic reactant well
  and inverted-parabola barrier, excluding underdamped turnover and memory friction.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 28
audited_declarations:
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_pos
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_eq_preExp_mul_exp
- Chemlib.Kinetics.ArrheniusLaw.log_arrhenius
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_deriv_hasDerivAt
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictAntiOn_of_neg
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_lt_preExp
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_two_temperatures
- Chemlib.Kinetics.ArrheniusLaw.activationEnergy_recovered
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictConvexOn_below_inflection
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictConcaveOn_above_inflection
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero
- Chemlib.Kinetics.ArrheniusLaw.boltzmannEnergyDensity_normalized
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_of_boltzmann_threshold_integral
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_unique_of_differential_law
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_of_differential_law_of_tendsto
- Chemlib.Kinetics.ArrheniusLaw.kramers_steady_flux_integral
- Chemlib.Kinetics.ArrheniusLaw.kramers_harmonic_escape_eq_arrhenius
- Chemlib.Kinetics.ArrheniusLaw.kramers_barrier_activation_energy
- Chemlib.Kinetics.ArrheniusLaw.firstPrinciples_arrhenius_witness
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_zero_barrier
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_zero_prefactor
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_mono_prefactor
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_anti_barrier
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_mono_temp
```

### `SA-M4-W1-SpinHalf-v3` (Chemlib/QuantumChemistry/SpinHalf.lean)

```yaml
record_id: SA-M4-W1-SpinHalf-v3
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: Chemlib/QuantumChemistry/SpinHalf.lean
watched_files:
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.QuantumChemistry.SpinHalf.pauli_isHermitian
- Chemlib.QuantumChemistry.SpinHalf.pauli_trace_zero
- Chemlib.QuantumChemistry.SpinHalf.pauli_sq
- Chemlib.QuantumChemistry.SpinHalf.pauli_anticommute
- Chemlib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator
- Chemlib.QuantumChemistry.SpinHalf.spin_state_dimension
- Chemlib.QuantumChemistry.SpinHalf.sigma1_eigen_pair
- Chemlib.QuantumChemistry.SpinHalf.sigma2_eigen_pair
- Chemlib.QuantumChemistry.SpinHalf.sigma3_eigen_pair
- Chemlib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq
- Chemlib.QuantumChemistry.SpinHalf.spin_half_spectrum
- Chemlib.QuantumChemistry.SpinHalf.blochVector_dot_self
- Chemlib.QuantumChemistry.SpinHalf.bloch_sphere_surjective
- Chemlib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference
- Chemlib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal
```

### `SA-M4-W1-Equipartition-v3` (Chemlib/StatisticalMechanics/Equipartition.lean)

```yaml
record_id: SA-M4-W1-Equipartition-v3
audit_kind: catalog_entry
entry_id: M4-W1-Equipartition
module: Chemlib/StatisticalMechanics/Equipartition.lean
watched_files:
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.StatisticalMechanics.Equipartition.gaussZ_eq
- Chemlib.StatisticalMechanics.Equipartition.gaussMoment2_eq
- Chemlib.StatisticalMechanics.Equipartition.gaussZ_pos
- Chemlib.StatisticalMechanics.Equipartition.gaussMoment2_pos
- Chemlib.StatisticalMechanics.Equipartition.equipartition_per_degree
- Chemlib.StatisticalMechanics.Equipartition.equipartition_dofSum
- Chemlib.StatisticalMechanics.Equipartition.equipartition_ratio_independent_of_T
- Chemlib.StatisticalMechanics.Equipartition.equipartition_strictMono_in_T
- Chemlib.StatisticalMechanics.Equipartition.idealGasMeanEnergy_eq
- Chemlib.StatisticalMechanics.Equipartition.idealGasHeatCapacity
- Chemlib.StatisticalMechanics.Equipartition.harmonic_kinetic_eq_potential
- Chemlib.StatisticalMechanics.Equipartition.harmonicMeanEnergy_eq
- Chemlib.StatisticalMechanics.Equipartition.harmonicHeatCapacity
- Chemlib.StatisticalMechanics.Equipartition.dulongPetit
- Chemlib.StatisticalMechanics.Equipartition.dofSumEnergy_nonneg
```

### `SA-M4-W1-LangmuirIsotherm-v5` (Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean)

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v5
audit_kind: catalog_entry
entry_id: M4-W1-LangmuirIsotherm
module: Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (31 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 31
audited_declarations:
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_eq_of_site_balance
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_half_saturation_unique
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictMonoOn
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_zero
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictConcaveOn
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.inv_coverage_eq
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_over_vacancy
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_lineweaverBurk
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.lineweaverBurk_identifies_capacity
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.competitive_coverage_eq_of_site_balance
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_sum_lt_one
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.tendsto_inv_adsorbedAmount_eq_intercept
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionField_eq_zero_iff
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_solution_formula
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_existsUnique
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_tendsto_coverage
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_asymptoticallyStable
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.singleSite_boltzmann_eq_coverage
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.grandPotential_hasDerivAt_coverage
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_eq_boltzmann_site
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.firstPrinciples_langmuir_witness
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.modelAssumptions_nonempty
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_zero_pressure
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_zero_K
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_zero_pressure
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_mono_pressure
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_mono_K
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_mono_pressure
```

### `SA-M4-W1-NernstEquation-v8` (Chemlib/Electrochemistry/NernstEquation.lean)

```yaml
record_id: SA-M4-W1-NernstEquation-v8
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isothermal reversible electrochemical cell at zero net current with ideal-solution activities referenced
  to unit activity, excluding kinetic overpotentials, liquid-junction potentials, ohmic drop, and non-ideal
  activity coefficients.
- Several algebraic and derivative identities rely on Lean totalized division outside the positive-parameter
  hypotheses.
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 30
audited_declarations:
- Chemlib.Electrochemistry.NernstEquation.nernst_eq_standard_add_log_inv
- Chemlib.Electrochemistry.NernstEquation.nernst_at_unit_quotient
- Chemlib.Electrochemistry.NernstEquation.nernst_strictAntiOn
- Chemlib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log
- Chemlib.Electrochemistry.NernstEquation.nernst_slope_pos
- Chemlib.Electrochemistry.NernstEquation.equilibrium_constant_from_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_eq_zero_iff
- Chemlib.Electrochemistry.NernstEquation.nernst_conc_cell
- Chemlib.Electrochemistry.NernstEquation.nernst_temperature_slope
- Chemlib.Electrochemistry.NernstEquation.nernst_eq_gibbs
- Chemlib.Electrochemistry.NernstEquation.nernst_temperatureCoefficient_of_gibbs
- Chemlib.Electrochemistry.NernstEquation.nernst_pressureCoefficient_of_gibbs
- Chemlib.Electrochemistry.NernstEquation.nernst_strictMono_in_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_additive_in_log
- Chemlib.Electrochemistry.NernstEquation.nernst_le_standard_of_quotient_ge_one
- Chemlib.Electrochemistry.NernstEquation.cellEMF_of_electrochem_balance
- Chemlib.Electrochemistry.NernstEquation.nernst_of_ideal_electrochem_balance
- Chemlib.Electrochemistry.NernstEquation.nernst_gauge_invariant
- Chemlib.Electrochemistry.NernstEquation.nernst_of_openThermodynamics_zeroCurrent
- Chemlib.Electrochemistry.NernstEquation.equilibriumConstant_of_zeroPotential
- Chemlib.Electrochemistry.NernstEquation.gibbsHelmholtz_enthalpy_of_cellPotential
- Chemlib.Electrochemistry.NernstEquation.firstPrinciples_nernst_witness
- Chemlib.Electrochemistry.NernstEquation.modelAssumptions_nonempty
- Chemlib.Electrochemistry.NernstEquation.nernst_le_nernst_of_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_lt_nernst_of_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_le_nernst_of_Q
- Chemlib.Electrochemistry.NernstEquation.nernst_lt_nernst_of_Q
- Chemlib.Electrochemistry.NernstEquation.equilibriumConstantFromE0_zero
- Chemlib.Electrochemistry.NernstEquation.cellPotentialOfGibbs_zero
- Chemlib.Electrochemistry.NernstEquation.equilibriumConstantFromE0_le_of_E0
```

### `SA-M4-W1-StokesEinstein-v3` (Chemlib/PolymerAndSoftMatter/StokesEinstein.lean)

```yaml
record_id: SA-M4-W1-StokesEinstein-v3
audit_kind: catalog_entry
entry_id: M4-W1-StokesEinstein
module: Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (23
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Single sphere in a Newtonian fluid under linear Stokes drag and harmonic confinement; diffusivity is
  inferred from the stationary-variance to relaxation-time ratio with positive trap stiffness.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 23
audited_declarations:
- Chemlib.PolymerAndSoftMatter.StokesEinstein.stokesDrag_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.terminalVelocity_eq_mobility_mul_force
- Chemlib.PolymerAndSoftMatter.StokesEinstein.mobility_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionCoefficient_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einstein_relation
- Chemlib.PolymerAndSoftMatter.StokesEinstein.stokesEinstein
- Chemlib.PolymerAndSoftMatter.StokesEinstein.meanSquareDisplacement_eq_six_mul_D_mul
- Chemlib.PolymerAndSoftMatter.StokesEinstein.meanSquareDisplacement_strictMono_t
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusion_strictMono_T
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusion_strictAnti_radius
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusion_strictAnti_viscosity
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionTime_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionTime_strictAnti_D
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einsteinRadius_identifies_radius
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einsteinRadius_strictAnti_D
- Chemlib.PolymerAndSoftMatter.StokesEinstein.trapVariance_of_equipartition
- Chemlib.PolymerAndSoftMatter.StokesEinstein.overdampedTrap_solution_formula
- Chemlib.PolymerAndSoftMatter.StokesEinstein.overdampedTrap_relaxationTime_iff
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einstein_relation_of_driftDiffusion_zeroFlux
- Chemlib.PolymerAndSoftMatter.StokesEinstein.stokesEinstein_of_zeroFlux_and_stokesDrag
- Chemlib.PolymerAndSoftMatter.StokesEinstein.perAxisMSD_of_heatKernel_variance
- Chemlib.PolymerAndSoftMatter.StokesEinstein.firstPrinciples_stokesEinstein_witness
- Chemlib.PolymerAndSoftMatter.StokesEinstein.modelAssumptions_nonempty
```

### `SA-M4-W1-HeatExchangerLMTD-v3` (Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean)

```yaml
record_id: SA-M4-W1-HeatExchangerLMTD-v3
audit_kind: catalog_entry
entry_id: M4-W1-HeatExchangerLMTD
module: Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
watched_files:
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (23
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Steady heat exchange with constant heat capacities and constant overall heat-transfer coefficient; phase
  change, variable thermophysical properties, and temperature-crossing profiles are excluded, with the
  logarithmic mean evaluated at positive terminal temperature differences.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 23
audited_declarations:
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_mul_log_sub
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_continuous_extension
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_continuousOn
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_pos
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_symm
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.geom_le_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_le_arith
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_strict_between
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.geom_eq_logMean_iff
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_eq_arith_iff
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_strictMono_in_y
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_hasDerivAt
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.requiredArea_factors
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.requiredArea_strictAntiOn_U
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.requiredArea_strictAntiOn_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_overall_energy_balance
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_deltaT_profile
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_duty_eq_UA_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_area_eq_requiredArea
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.cocurrent_duty_eq_UA_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.cocurrent_area_eq_requiredArea
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_solution_exists
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.firstPrinciples_lmtd_witness
```

### `SA-M4-W2-BurnsideOrbits-v3` (Chemlib/Structure/BurnsideOrbits.lean)

```yaml
record_id: SA-M4-W2-BurnsideOrbits-v3
audit_kind: catalog_entry
entry_id: M4-W2-BurnsideOrbits
module: Chemlib/Structure/BurnsideOrbits.lean
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Structure.BurnsideOrbits.fixedPointCount_one
- Chemlib.Structure.BurnsideOrbits.fixedPointCount_le_card
- Chemlib.Structure.BurnsideOrbits.orbit_card_eq_card_div_stabilizer
- Chemlib.Structure.BurnsideOrbits.stabilizer_card_dvd
- Chemlib.Structure.BurnsideOrbits.burnside_average
- Chemlib.Structure.BurnsideOrbits.orbitCount_pos
- Chemlib.Structure.BurnsideOrbits.fixedBy_prod
- Chemlib.Structure.BurnsideOrbits.orbit_prod
- Chemlib.Structure.BurnsideOrbits.card_orbit_prod
- Chemlib.Structure.BurnsideOrbits.mem_stabilizer_prod
- Chemlib.Structure.BurnsideOrbits.fixedPointSum_prod
- Chemlib.Structure.BurnsideOrbits.orbitCount_prod
- Chemlib.Structure.BurnsideOrbits.twoSitePatterns_card
- Chemlib.Structure.BurnsideOrbits.twoSitePatterns_cover
- Chemlib.Structure.BurnsideOrbits.twoSitePatterns_antichain
```

### `SA-M4-W2-HammettEquation-v5` (Chemlib/OrganicAndInorganic/HammettEquation.lean)

```yaml
record_id: SA-M4-W2-HammettEquation-v5
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: Chemlib/OrganicAndInorganic/HammettEquation.lean
watched_files:
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.OrganicAndInorganic.HammettEquation.log10_exp
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_pos
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_zero
- Chemlib.OrganicAndInorganic.HammettEquation.hammett_relation
- Chemlib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates
- Chemlib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy
- Chemlib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_add
```

### `SA-M4-W2-RotationalSpectrum-v5` (Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean)

```yaml
record_id: SA-M4-W2-RotationalSpectrum-v5
audit_kind: catalog_entry
entry_id: M4-W2-RotationalSpectrum
module: Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (19
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-constant rigid linear rotor Hamiltonian H = B L^2 in hbar = 1 units, excluding centrifugal distortion,
  rovibrational coupling, asymmetric tops, and internal rotation; the Delta J = +/- 1 selection rule is
  supplied externally and lineIntensity is a degeneracy-weighted Boltzmann population proxy.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 19
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.energy_zero
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.energy_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.linePosition_eq
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_nat_max_of_local_peak
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lines_equally_spaced
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineSpacing_pos
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_pos
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_hasDerivAt
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.peakQuantum_stationary
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_deriv_pos_of_lt_peak
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_deriv_neg_of_peak_lt
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_strictMonoOn_physical
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_strictAntiOn_physical
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_ratio
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_ratio_ge_one_iff
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_hamiltonian_eigenvalue
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_degeneracy
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_transition_energy
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.isRigidRotorMultiplet_witness
```

### `SA-M4-W2-RadiocarbonDating-v3` (Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean)

```yaml
record_id: SA-M4-W2-RadiocarbonDating-v3
audit_kind: catalog_entry
entry_id: M4-W2-RadiocarbonDating
module: Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Single closed reservoir decaying exponentially; reservoir variation, contamination, and multi-reservoir
  exchange are excluded, and the calibration curve is a stylized piecewise construction exhibiting plateau
  non-injectivity rather than an empirical dataset.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_pos
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_zero
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_strictAntiOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_activity
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_eq_meanLife_mul_log
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_half_life
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_zero
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_pos
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_strictAntiOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_plateau
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_left_strictMonoOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_right_strictMonoOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_not_injective
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_hasDerivAt
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_linear_uncertainty
```

### `SA-M4-W2-JensenConvexity-v3` (Chemlib/Foundations/JensenConvexity.lean)

```yaml
record_id: SA-M4-W2-JensenConvexity-v3
audit_kind: catalog_entry
entry_id: M4-W2-JensenConvexity
module: Chemlib/Foundations/JensenConvexity.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Foundations.JensenConvexity.jensen
- Chemlib.Foundations.JensenConvexity.secant_bound
- Chemlib.Foundations.JensenConvexity.convex_of_deriv2_nonneg
- Chemlib.Foundations.JensenConvexity.deriv2_nonneg_of_convex
- Chemlib.Foundations.JensenConvexity.convex_iff_deriv2_nonneg
- Chemlib.Foundations.JensenConvexity.local_min_is_global
- Chemlib.Foundations.JensenConvexity.strict_unique_min
- Chemlib.Foundations.JensenConvexity.jensen_uniform
- Chemlib.Foundations.JensenConvexity.convex_zero
- Chemlib.Foundations.JensenConvexity.convex_smul_sq
- Chemlib.Foundations.JensenConvexity.strict_convex_sq
- Chemlib.Foundations.JensenConvexity.convex_add_linear
- Chemlib.Foundations.JensenConvexity.convex_sum
- Chemlib.Foundations.JensenConvexity.convex_max
- Chemlib.Foundations.JensenConvexity.convex_sq
```

### `SA-M4-W2-LogisticGrowth-v5` (Chemlib/Dynamics/LogisticGrowth.lean)

```yaml
record_id: SA-M4-W2-LogisticGrowth-v5
audit_kind: catalog_entry
entry_id: M4-W2-LogisticGrowth
module: Chemlib/Dynamics/LogisticGrowth.lean
watched_files:
- Chemlib/Dynamics/LogisticGrowth.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (19
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Deterministic continuous-time logistic growth with constant positive rate and carrying capacity on the
  forward time half-line; delayed, stochastic, and spatially extended variants are excluded, and solutions
  with negative initial data can blow up at finite time.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 19
audited_declarations:
- Chemlib.Dynamics.LogisticGrowth.logisticDenominator_pos
- Chemlib.Dynamics.LogisticGrowth.logisticDenominator_ge
- Chemlib.Dynamics.LogisticGrowth.logistic_zero
- Chemlib.Dynamics.LogisticGrowth.logistic_eq_zero_of_x0_eq_zero
- Chemlib.Dynamics.LogisticGrowth.logistic_eq_capacity
- Chemlib.Dynamics.LogisticGrowth.logistic_pos
- Chemlib.Dynamics.LogisticGrowth.logistic_lt_capacity
- Chemlib.Dynamics.LogisticGrowth.logistic_gt_capacity
- Chemlib.Dynamics.LogisticGrowth.logistic_hasDerivAt
- Chemlib.Dynamics.LogisticGrowth.logistic_strictMono
- Chemlib.Dynamics.LogisticGrowth.logistic_strictAnti
- Chemlib.Dynamics.LogisticGrowth.logistic_tendsto
- Chemlib.Dynamics.LogisticGrowth.equilibrium_zero
- Chemlib.Dynamics.LogisticGrowth.equilibrium_capacity
- Chemlib.Dynamics.LogisticGrowth.solution_unique
- Chemlib.Dynamics.LogisticGrowth.carryingCapacity_lyapunov_stable
- Chemlib.Dynamics.LogisticGrowth.zero_equilibrium_unstable
- Chemlib.Dynamics.LogisticGrowth.logisticODE_unique
- Chemlib.Dynamics.LogisticGrowth.logisticODE_pos_of_init_pos
```

### `SA-M4-W3-LeverRule-v3` (Chemlib/Thermodynamics/LeverRule.lean)

```yaml
record_id: SA-M4-W3-LeverRule-v3
audit_kind: catalog_entry
entry_id: M4-W3-LeverRule
module: Chemlib/Thermodynamics/LeverRule.lean
watched_files:
- Chemlib/Thermodynamics/LeverRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Thermodynamics.LeverRule.leverFractions_sum
- Chemlib.Thermodynamics.LeverRule.leverFractionV_eq_one_sub
- Chemlib.Thermodynamics.LeverRule.leverFractionL_eq_overall
- Chemlib.Thermodynamics.LeverRule.leverFractionV_eq_overall
- Chemlib.Thermodynamics.LeverRule.leverFractionL_pos
- Chemlib.Thermodynamics.LeverRule.leverFractionL_lt_one
- Chemlib.Thermodynamics.LeverRule.leverFractionV_pos
- Chemlib.Thermodynamics.LeverRule.leverFractionV_lt_one
- Chemlib.Thermodynamics.LeverRule.leverFraction_ratio
- Chemlib.Thermodynamics.LeverRule.leverFractionL_endpoint_vapour
- Chemlib.Thermodynamics.LeverRule.leverFractionL_endpoint_liquid
- Chemlib.Thermodynamics.LeverRule.phaseFractions_unique
- Chemlib.Thermodynamics.LeverRule.overallComposition_mem_interval
- Chemlib.Thermodynamics.LeverRule.overallVector_from_component_balance
- Chemlib.Thermodynamics.LeverRule.leverFractionL_eq_amountFraction
```

### `SA-M4-W3-CollisionTheory-v5` (Chemlib/Kinetics/CollisionTheory.lean)

```yaml
record_id: SA-M4-W3-CollisionTheory-v5
audit_kind: catalog_entry
entry_id: M4-W3-CollisionTheory
module: Chemlib/Kinetics/CollisionTheory.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Dilute classical two-species Maxwell-Boltzmann hard-sphere gas with speed-independent cross section;
  orientational dynamics, long-range forces, and multi-body collisions are excluded.
- The reaction-probability interpretation requires a nonnegative energy threshold and pairs the hard-sphere
  collision flux with a one-dimensional exponential energy tail.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Kinetics.CollisionTheory.reducedMass_pos
- Chemlib.Kinetics.CollisionTheory.reducedMass_symm
- Chemlib.Kinetics.CollisionTheory.reducedMass_lt_left
- Chemlib.Kinetics.CollisionTheory.meanRelativeSpeed_eq_closedForm
- Chemlib.Kinetics.CollisionTheory.meanRelativeSpeed_pos
- Chemlib.Kinetics.CollisionTheory.meanRelativeSpeed_scaling
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_eq_velocityIntegral
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_eq_density_mul_flux
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_symm
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_linear_in_density
- Chemlib.Kinetics.CollisionTheory.rateCoefficient_strictMono_temperature
- Chemlib.Kinetics.CollisionTheory.reactionProbability_eq
- Chemlib.Kinetics.CollisionTheory.thresholdRateCoefficient_eq
- Chemlib.Kinetics.CollisionTheory.stericFactor_le_one_of_crossSection_le
- Chemlib.Kinetics.CollisionTheory.stericFactor_of_arrhenius
```

### `SA-M4-W3-TafelKinetics-v9` (Chemlib/Electrochemistry/TafelKinetics.lean)

```yaml
record_id: SA-M4-W3-TafelKinetics-v9
audit_kind: catalog_entry
entry_id: M4-W3-TafelKinetics
module: Chemlib/Electrochemistry/TafelKinetics.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-step one-electron Butler-Volmer kinetics with constant transfer coefficient in (0, 1) and positive
  exchange current; the affine Tafel law is asymptotic at large anodic overpotential.
- Mass-transport limitations, multistep rate-determining-step shifts, porous-electrode dispersion, and
  surface-coverage effects are excluded.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Electrochemistry.TafelKinetics.bvCurrent_eq_forward_scaled
- Chemlib.Electrochemistry.TafelKinetics.bvCurrent_pos
- Chemlib.Electrochemistry.TafelKinetics.bvCurrent_ratio_tendsto_one
- Chemlib.Electrochemistry.TafelKinetics.reverse_branch_negligible
- Chemlib.Electrochemistry.TafelKinetics.reverse_branch_strictAnti_overpotential
- Chemlib.Electrochemistry.TafelKinetics.branches_intersect_at_zero
- Chemlib.Electrochemistry.TafelKinetics.tafelLog_eq_affine
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_eq
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_pos
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_strictAnti_transfer
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_strictMono_temperature
- Chemlib.Electrochemistry.TafelKinetics.tafelLine_decade_shift
- Chemlib.Electrochemistry.TafelKinetics.tafelLine_decade_shift_iff
- Chemlib.Electrochemistry.TafelKinetics.exchangeCurrentFromIntercept_eq
- Chemlib.Electrochemistry.TafelKinetics.tafelRelativeError_le
```

### `SA-M4-W3-DeterminantExpansion-v3` (Chemlib/QuantumChemistry/DeterminantExpansion.lean)

```yaml
record_id: SA-M4-W3-DeterminantExpansion-v3
audit_kind: catalog_entry
entry_id: M4-W3-DeterminantExpansion
module: Chemlib/QuantumChemistry/DeterminantExpansion.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Unnormalized Slater determinants over an arbitrary commutative ring using an unconjugated bilinear row
  pairing; complex conjugation, 1/sqrt(n!) normalization, and Hermitian inner products are outside scope.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_permutation_expansion
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_antisymmetry
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_transposition_flips_sign
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_duplicate_orbitals
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_zero_row
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_transpose
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_identity
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_mul
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_scale_orbital
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_row_expansion
- Chemlib.QuantumChemistry.DeterminantExpansion.cofactor_column_expansion
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_block_triangular
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_spin_blocks
- Chemlib.QuantumChemistry.DeterminantExpansion.overlapMatrix_det_eq
- Chemlib.QuantumChemistry.DeterminantExpansion.slaterDeterminant_linear_dependent_orbitals
```

### `SA-M4-W3-StoichiometricMonoid-v3` (Chemlib/Composition/StoichiometricMonoid.lean)

```yaml
record_id: SA-M4-W3-StoichiometricMonoid-v3
audit_kind: catalog_entry
entry_id: M4-W3-StoichiometricMonoid
module: Chemlib/Composition/StoichiometricMonoid.lean
watched_files:
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Composition.StoichiometricMonoid.netOfComplex_add
- Chemlib.Composition.StoichiometricMonoid.netOfComplex_injective
- Chemlib.Composition.StoichiometricMonoid.complexMonomial_mul
- Chemlib.Composition.StoichiometricMonoid.complexMonomial_injective
- Chemlib.Composition.StoichiometricMonoid.reactionLinearForm_add
- Chemlib.Composition.StoichiometricMonoid.reactionLinearForm_zero
- Chemlib.Composition.StoichiometricMonoid.compose_assoc
- Chemlib.Composition.StoichiometricMonoid.compose_empty_left
- Chemlib.Composition.StoichiometricMonoid.compose_empty_right
- Chemlib.Composition.StoichiometricMonoid.elementCount_add
- Chemlib.Composition.StoichiometricMonoid.elementCount_zero
- Chemlib.Composition.StoichiometricMonoid.elementCount_neg
- Chemlib.Composition.StoichiometricMonoid.reactionBalanced_iff
- Chemlib.Composition.StoichiometricMonoid.reactionBalanced_compose
- Chemlib.Composition.StoichiometricMonoid.elementBalanced_iff_column_balanced
```

### `SA-M4-W3-CompetitiveLangmuir-v6` (Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean)

```yaml
record_id: SA-M4-W3-CompetitiveLangmuir-v6
audit_kind: catalog_entry
entry_id: M4-W3-CompetitiveLangmuir
module: Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_competitiveCoverage
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_eq_competitiveCoverage
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_of_siteBalance
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_eq_of_siteBalance
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_pos
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_pos
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage_sum_lt_one
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_div_coverage2_eq_coverageRatio
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.henryConstant_eq
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.normalizedSelectivity_eq_henryRatio
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_strictMono_pressure
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_strictAnti_competitor
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_strictMono_pressure
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_strictAnti_competitor
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_langmuir_of_zero_competitor
```

### `SA-Electrochemistry-TafelIdentifiability-v9` (Chemlib/Electrochemistry/TafelIdentifiability)

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v9
audit_kind: catalog_entry
entry_id: Electrochemistry-TafelIdentifiability
module: Chemlib/Electrochemistry/TafelIdentifiability
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/TafelIdentifiability/AssumptionLedger.lean
- Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/EvidenceBounds.lean
- Chemlib/Electrochemistry/TafelIdentifiability/Foundations.lean
- Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/Main.lean
- Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/NonUniqueness.lean
- Chemlib/Electrochemistry/TafelIdentifiability/README.md
- Chemlib/Electrochemistry/TafelIdentifiability/README.zh-CN.md
- Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (240 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Finite-point collision theorems (CollisionWithin, approx_*_collision, cardinal_tafel_non_identifiable,
  localTafelSlope_not_unique_within_eps) allow the two mechanism witnesses to be evaluated at different
  overpotentials; equality of current curves at a common (c, eta) is established only for the reversible
  Volmer-Heyrovsky duality pair.
- A few registered theorem signatures carry unused hypotheses (such as _hη2/_hr in consistent_window_*,
  _hc in frumkinVT_nonneg_g_alpha_bounds, and _hε in tafel_120_from_volmer_assumptions); these do not
  create vacuous premises.
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 240
audited_declarations:
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.decadeVoltage_pos
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_eq_of_hasDerivAt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.hasDerivAt_log_of_hasDerivAt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.hasDerivAt_log10Current_eq_inv_localTafelSlope
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.localTafelSlope_eq_decadeVoltage_div_alpha
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.localTafelSlope_pos
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_120
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_60
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_40
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_30
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.log_ten_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_decadeVoltage_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_tafel_120_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_tafel_40_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_tafel_30_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_const_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_pow
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_div
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_bvForward
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_bvReverse
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_eq_of_eq_fun
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_eq_of_hasDerivAt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_const_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_pow
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_div
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_eq_of_eq_fun
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_overpotential_shift
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_reverse_correction
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reverse_correction_pos
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reverse_correction_le_of_exp_le
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich_eq_ratio
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich_lt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK1p_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK1m_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK2p_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK2m_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK1p
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK1m
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK2p
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK2m
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_rate_balance
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_unique
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_eq_closed_form
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_factor_backReaction
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_eq_zero_at_eq
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_pos_of_eta_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhIrrev2Current_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhIrrev2Current_eta
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhIrrev2Current_c
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.reactionOrder_vhIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhSteadyCurrent_of_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhIrrev2Current_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhIrrev2Current_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhSteadyCurrent_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecK1p_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecK1m_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_rate_balance
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_unique
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_eq_closed_form
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_eq_zero_at_eq
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_factor_backReaction
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_pos_of_eta_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Current_eq_kc_mul_theta
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Current_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.hasDerivAt_ecIrrev2Current_eta
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.hasDerivAt_ecIrrev2Current_c
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.reactionOrder_ecIrrev2Current_eq_ratio
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.reactionOrder_ecIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecIrrev2Current_strictAnti
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Current_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecIrrev2Current_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecSteadyCurrent_of_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.hasDerivAt_ecIrrev2Theta
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Theta_deriv_peak_lt_quarter
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_solves_balance
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_unique
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyCurrent_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.hasDerivAt_vtSteadyTheta
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.apparentAlpha_vtSteadyCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtQETheta_eq_of_site_balance
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.apparentAlpha_vtQECurrent
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.reactionOrder_vtQECurrent
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtQETheta_eq_half_at
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtQETheta_eq_quarter_at
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_lt_qe
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_qe_error_bound
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_tendsto_one_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyCurrent_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.apparentAlpha_vtSteadyCurrent_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_qe_tendsto
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyAlpha_qe_tendsto
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinPhi
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_deriv_eq
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_deriv_ge
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_lower_lipschitz
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_strictMonoOn
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_tendsto_atBot_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_tendsto_atTop_one
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_existsUnique
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhiInv_spec
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhiInv_lipschitz
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.continuous_frumkinPhiInv
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinPhiInv
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_spec
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_existsUnique
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_lipschitz_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.continuous_frumkinTheta_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.continuousOn_frumkinTheta_c
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinTheta_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinTheta_c
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_tendsto_one_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_eq_half_iff
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_eq_half_at
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_eq_langmuir_of_g_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_equilibrium_deriv_peak
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_equilibrium_deriv_peak_eq_iff_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinActivity_eq_of_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinVTCurrent_eq
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinECCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.reactionOrder_frumkinECCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVTCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.reactionOrder_frumkinVTCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVHCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.reactionOrder_frumkinVHCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_alpha_half_coverage
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_alpha_half_coverage_symmetric
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_matched_coverage_anchor
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_temkin_window
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinECCurrent_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinVTCurrent_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinVHCurrent_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinECCurrent_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVTCurrent_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVHCurrent_tendsto_beta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_coupled_ec_existsUnique
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinCoupledECTheta_spec
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_coupled_ec_tendsto_qe
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_eq_of_site_balance
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStateMultistepCurrent_pos
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.hasDerivAt_twoStatePreTheta_eta
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.hasDerivAt_twoStatePreTheta_c
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_twoStateMultistep
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.reactionOrder_twoStateMultistep
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_twoStateMultistep_lt_stoich
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_tendsto_one_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_twoStateMultistep_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeStateTheta2_eq
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeStateTheta2_eq_of_site_balance
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_threeStateMultistep
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_vs_twoState_alpha_diff
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_vs_twoState_alpha_le
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_zero_slope_error_with_large_theta1
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_zero_slope_error_example
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_120_from_volmer_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_120_from_heyrovsky_sat_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_120_from_highCoverage_vh
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_60_from_ec_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_60_from_temkin_vt_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_60_from_temkin_vh_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_40_from_vh_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_30_from_vt_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_30_from_vt_coupled_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.consistent_window_ec_60
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.consistent_window_vh_40
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_symmetricBarrier_shifts_singleStep_and_vh_limit
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_lowCoverage_bends_vt_qe
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_quasiEquilibrium_vh_gap
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_idealLangmuir_matched_coverage_vt
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_irreversibleRDS_inflates_alpha
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_noMassTransport_deflates_alpha
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.idealLangmuir_reduces_frumkin_to_langmuir
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.nonideal_repulsive_vt_matches_ideal_iff
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.backReaction_error_le_of_negligible
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.kouteckyLevich_relative_drop_of_smallMassTransport
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDualityVolmer_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDualityHeyrovskySat_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_current_eq
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_apparentAlpha_eq
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_reactionOrder_eq
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_theta_sum_one
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_theta_strict_separation
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_highEta_limits
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_120_three_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_60_three_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_40_three_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_collision_coverages
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_30_two_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_60_ec_vs_temkinVT
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_40_vh_vs_vt
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_120_vh_duality
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.cardinal_tafel_non_identifiable
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.localTafelSlope_not_unique_within_eps
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.singleStepBVForward_alpha_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_singleStepBVForward_of_alpha_ge_one
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_singleStepBVForward_of_slope_le_decadeVoltage
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.ecIrrev2_alpha_strict_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_ecIrrev2_of_alpha_ge_one
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.vhIrrev2_alpha_strict_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vhIrrev2_of_alpha_ge_two
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vhIrrev2_of_prior_beta_bound
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.vtSteady_alpha_strict_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vtSteady_of_alpha_ge_two
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vtQE_of_alpha_ge_two
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.frumkinVT_nonneg_g_alpha_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.twoStateMultistep_stoich_lower_bound
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.reversible_falsification_with_backReaction_budget
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_reversible_of_alpha_ge_adjusted_bound
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.ecSteady_alpha_lt_backReaction_budget
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.vhSteady_alpha_lt_backReaction_budget
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.equal_2d_currents_indistinguishable_by_alpha_and_order
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.reactionOrder_separates_temkinVH_from_ec_and_temkinVT
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.reactionOrder_separates_temkinEC_from_vh_irrev2
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.highEta_separates_chemical_from_electrochemical_rds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.highEta_eventually_separates_kinetic_currents
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.coverage_separates_complementary_regimes
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.equilibrium_peak_separates_langmuir_from_repulsive_frumkin
- Chemlib.Electrochemistry.TafelIdentifiability.vh_duality_breaks_only_with_coverage
- Chemlib.Electrochemistry.TafelIdentifiability.sixty_mV_degeneracy_resolution
- Chemlib.Electrochemistry.TafelIdentifiability.forty_mV_degeneracy_resolution
- Chemlib.Electrochemistry.TafelIdentifiability.one_twenty_mV_degeneracy_resolution
- Chemlib.Electrochemistry.TafelIdentifiability.tafel_evidence_summary
- Chemlib.Electrochemistry.TafelIdentifiability.modelAssumptions_bridge
- Chemlib.Electrochemistry.TafelIdentifiability.benchmarkObservables_grounded
- Chemlib.Electrochemistry.TafelIdentifiability.benchmark_five_observable_separation
- Chemlib.Electrochemistry.TafelIdentifiability.benchmark_minimal_separating_observable
- Chemlib.Electrochemistry.TafelIdentifiability.modelAssumptions_nonempty
```

### `SA-M4-W5-FickDiffusion-v6` (Chemlib/ChemicalEngineering/FickDiffusion.lean)

```yaml
record_id: SA-M4-W5-FickDiffusion-v6
audit_kind: catalog_entry
entry_id: M4-W5-FickDiffusion
module: Chemlib/ChemicalEngineering/FickDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 23
audited_declarations:
- Chemlib.ChemicalEngineering.FickDiffusion.steadyFlux_constant
- Chemlib.ChemicalEngineering.FickDiffusion.steadyFlux_eq
- Chemlib.ChemicalEngineering.FickDiffusion.concentration_eq_affine
- Chemlib.ChemicalEngineering.FickDiffusion.affineSolution
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_scale_diffusivity
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_scale_drop
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictAntiOn_thickness
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictMono_diffusivity
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictMono_drop
- Chemlib.ChemicalEngineering.FickDiffusion.filmLaw_of_slab
- Chemlib.ChemicalEngineering.FickDiffusion.series_drop
- Chemlib.ChemicalEngineering.FickDiffusion.series_flux_eq
- Chemlib.ChemicalEngineering.FickDiffusion.series_reciprocal
- Chemlib.ChemicalEngineering.FickDiffusion.series_coefficient_le_film
- Chemlib.ChemicalEngineering.FickDiffusion.slowerFilm_larger_drop
- Chemlib.ChemicalEngineering.FickDiffusion.modelAssumptions_nonempty
- Chemlib.ChemicalEngineering.FickDiffusion.fick_of_chemicalPotential_gradient
- Chemlib.ChemicalEngineering.FickDiffusion.modelAssumptions_of_diluteMobilityTransport
- Chemlib.ChemicalEngineering.FickDiffusion.isDiluteMobilityTransport_witness
- Chemlib.ChemicalEngineering.FickDiffusion.affineConcentration_zero
- Chemlib.ChemicalEngineering.FickDiffusion.affineConcentration_length
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_eval
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_le_slabFlux_of_drop_le
```

### `SA-M4-W5-HenryLaw-v6` (Chemlib/ChemicalEngineering/HenryLaw.lean)

```yaml
record_id: SA-M4-W5-HenryLaw-v6
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: Chemlib/ChemicalEngineering/HenryLaw.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 25
audited_declarations:
- Chemlib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_pos
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant
- Chemlib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap
- Chemlib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
- Chemlib.ChemicalEngineering.HenryLaw.dilute_pressure
- Chemlib.ChemicalEngineering.HenryLaw.henry_ratio_independent
- Chemlib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing
- Chemlib.ChemicalEngineering.HenryLaw.infinite_dilution_limit
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy
- Chemlib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio
- Chemlib.ChemicalEngineering.HenryLaw.distribution_independent
- Chemlib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released
- Chemlib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_zero_pRef
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_self_potential
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_le_henryConstant_of_pRef
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_lt_henryConstant_of_pRef
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_le_henryConstant_of_liq
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_le_henryConstant_of_gas
- Chemlib.ChemicalEngineering.HenryLaw.nonIdeal_bridge
- Chemlib.ChemicalEngineering.HenryLaw.nonIdeal_infinite_dilution_limit
- Chemlib.ChemicalEngineering.HenryLaw.nonIdeal_witness
```

### `SA-M4-W5-PetriNet-v5` (Chemlib/Composition/PetriNet.lean)

```yaml
record_id: SA-M4-W5-PetriNet-v5
audit_kind: catalog_entry
entry_id: M4-W5-PetriNet
module: Chemlib/Composition/PetriNet.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (17 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 17
audited_declarations:
- Chemlib.Composition.PetriNet.enabled_iff_input_le
- Chemlib.Composition.PetriNet.fire_state
- Chemlib.Composition.PetriNet.fire_deterministic
- Chemlib.Composition.PetriNet.fire_add
- Chemlib.Composition.PetriNet.fires_append
- Chemlib.Composition.PetriNet.reachable_trans
- Chemlib.Composition.PetriNet.fires_add
- Chemlib.Composition.PetriNet.reachable_add
- Chemlib.Composition.PetriNet.fires_stateEquation
- Chemlib.Composition.PetriNet.reachable_mem_stoichCoset
- Chemlib.Composition.PetriNet.pInvariant_conserved
- Chemlib.Composition.PetriNet.fires_cycle_iff_tInvariant
- Chemlib.Composition.PetriNet.reaction_enabled_iff
- Chemlib.Composition.PetriNet.reaction_incidence_column
- Chemlib.Composition.PetriNet.reaction_reachable_mem_stoichSubspace
- Chemlib.Composition.PetriNet.nontrivial_firing_witness
- Chemlib.Composition.PetriNet.stateEquation_not_sufficient_for_reachability
```

### `SA-M4-W5-WiringDiagrams-v5` (Chemlib/Composition/WiringDiagrams.lean)

```yaml
record_id: SA-M4-W5-WiringDiagrams-v5
audit_kind: catalog_entry
entry_id: M4-W5-WiringDiagrams
module: Chemlib/Composition/WiringDiagrams.lean
watched_files:
- Chemlib/Composition/WiringDiagrams.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (16 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 16
audited_declarations:
- Chemlib.Composition.WiringDiagrams.relabel_id
- Chemlib.Composition.WiringDiagrams.relabel_comp
- Chemlib.Composition.WiringDiagrams.substitute_assoc
- Chemlib.Composition.WiringDiagrams.substitute_unit_left
- Chemlib.Composition.WiringDiagrams.substitute_unit_right
- Chemlib.Composition.WiringDiagrams.substitute_interchange
- Chemlib.Composition.WiringDiagrams.substitute_relabel
- Chemlib.Composition.WiringDiagrams.eval_identity
- Chemlib.Composition.WiringDiagrams.eval_relabel
- Chemlib.Composition.WiringDiagrams.eval_substitute
- Chemlib.Composition.WiringDiagrams.shapeFunctor_map_id
- Chemlib.Composition.WiringDiagrams.shapeFunctor_map_comp
- Chemlib.Composition.WiringDiagrams.shapeFunctor_map_edge
- Chemlib.Composition.WiringDiagrams.shapeFunctor_route
- Chemlib.Composition.WiringDiagrams.eval_iff_shape_route
- Chemlib.Composition.WiringDiagrams.path_length_le_three
```

### `SA-M4-W5-FirstIntegrals-v3` (Chemlib/Dynamics/FirstIntegrals.lean)

```yaml
record_id: SA-M4-W5-FirstIntegrals-v3
audit_kind: catalog_entry
entry_id: M4-W5-FirstIntegrals
module: Chemlib/Dynamics/FirstIntegrals.lean
watched_files:
- Chemlib/Dynamics/FirstIntegrals.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Dynamics.FirstIntegrals.hasDerivAt_along_trajectory
- Chemlib.Dynamics.FirstIntegrals.firstIntegral_constant
- Chemlib.Dynamics.FirstIntegrals.trajectory_mapsTo_level
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_lieDerivative_zero
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_energy_conserved
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_energy_at_limit
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_strict_extremum_no_attraction_or_repulsion
- Chemlib.Dynamics.FirstIntegrals.oscillator_energy_conserved
- Chemlib.Dynamics.FirstIntegrals.oscillatorCircle_isTrajectory
- Chemlib.Dynamics.FirstIntegrals.oscillator_trajectory_unique
- Chemlib.Dynamics.FirstIntegrals.oscillator_orbit_eq_level
- Chemlib.Dynamics.FirstIntegrals.massSpring_orbit_eq_level_and_periodic
- Chemlib.Dynamics.FirstIntegrals.lyapunov_antitone
- Chemlib.Dynamics.FirstIntegrals.lyapunov_periodic_stationary
- Chemlib.Dynamics.FirstIntegrals.lyapunov_no_nonconstant_periodic
```

### `SA-M4-W5-LinearSystems-v4` (Chemlib/Dynamics/LinearSystems.lean)

```yaml
record_id: SA-M4-W5-LinearSystems-v4
audit_kind: catalog_entry
entry_id: M4-W5-LinearSystems
module: Chemlib/Dynamics/LinearSystems.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Dynamics.LinearSystems.fundamental_zero
- Chemlib.Dynamics.LinearSystems.fundamental_add
- Chemlib.Dynamics.LinearSystems.exponential_isUnit
- Chemlib.Dynamics.LinearSystems.exponential_inverse
- Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt
- Chemlib.Dynamics.LinearSystems.trajectory_globalForward
- Chemlib.Dynamics.LinearSystems.solution_eq_exponential
- Chemlib.Dynamics.LinearSystems.complexify_exponential
- Chemlib.Dynamics.LinearSystems.generalizedEigenvector_trajectory
- Chemlib.Dynamics.LinearSystems.eigenvector_trajectory
- Chemlib.Dynamics.LinearSystems.segment_eq_exponential
- Chemlib.Dynamics.LinearSystems.lyapunovStable_iff_bounded
- Chemlib.Dynamics.LinearSystems.lyapunovStable_iff_spectrum
- Chemlib.Dynamics.LinearSystems.unstable_iff_spectrum
- Chemlib.Dynamics.LinearSystems.asymptoticallyStable_iff_spectrum
```

### `SA-M4-W5-ScalarFlows-v4` (Chemlib/Dynamics/ScalarFlows.lean)

```yaml
record_id: SA-M4-W5-ScalarFlows-v4
audit_kind: catalog_entry
entry_id: M4-W5-ScalarFlows
module: Chemlib/Dynamics/ScalarFlows.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Dynamics.ScalarFlows.forwardSegment_iff
- Chemlib.Dynamics.ScalarFlows.trajectories_eqOn_of_meet
- Chemlib.Dynamics.ScalarFlows.trajectories_preserve_order
- Chemlib.Dynamics.ScalarFlows.stationary_of_reaches_zero
- Chemlib.Dynamics.ScalarFlows.orbit_trichotomy
- Chemlib.Dynamics.ScalarFlows.orbit_monotone_or_antitone
- Chemlib.Dynamics.ScalarFlows.stationary_of_return
- Chemlib.Dynamics.ScalarFlows.periodic_trajectory_constant
- Chemlib.Dynamics.ScalarFlows.simple_zero_isolated
- Chemlib.Dynamics.ScalarFlows.local_exponential_estimate
- Chemlib.Dynamics.ScalarFlows.lyapunovStable_of_deriv_neg
- Chemlib.Dynamics.ScalarFlows.nearby_forward_existence
- Chemlib.Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg
- Chemlib.Dynamics.ScalarFlows.unstable_of_deriv_pos
- Chemlib.Dynamics.ScalarFlows.asymptoticallyStable_iff_deriv_neg
```

### `SA-M4-W5-ElectrochemicalPotential-v6` (Chemlib/Electrochemistry/ElectrochemicalPotential.lean)

```yaml
record_id: SA-M4-W5-ElectrochemicalPotential-v6
audit_kind: catalog_entry
entry_id: M4-W5-ElectrochemicalPotential
module: Chemlib/Electrochemistry/ElectrochemicalPotential.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 23
audited_declarations:
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_shift_phi
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_difference_shift_invariant
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_antisymm
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_add
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_unique
- Chemlib.Electrochemistry.ElectrochemicalPotential.equilibrium_galvani
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_eq_iff_galvani
- Chemlib.Electrochemistry.ElectrochemicalPotential.uniform_of_zero_gradient
- Chemlib.Electrochemistry.ElectrochemicalPotential.uniform_iff_chemical_compensation
- Chemlib.Electrochemistry.ElectrochemicalPotential.uniform_at_constant_phi
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochemFun_hasDerivAt
- Chemlib.Electrochemistry.ElectrochemicalPotential.equilibrium_gradient_balance
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnan_log_ratio
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnan_equilibrium_composition
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnanRatio_shift_invariant
- Chemlib.Electrochemistry.ElectrochemicalPotential.idealElectrochem_balance_iff
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnan_of_idealElectrochemEquilibrium
- Chemlib.Electrochemistry.ElectrochemicalPotential.isIdealElectrochemEquilibrium_witness
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_zero_potential
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_zero_charge
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_self
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnanRatio_self
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_le_electrochem_of_mu_le
```

### `SA-M4-W5-FirstOrderRateLaws-v4` (Chemlib/Kinetics/FirstOrderRateLaws.lean)

```yaml
record_id: SA-M4-W5-FirstOrderRateLaws-v4
audit_kind: catalog_entry
entry_id: M4-W5-FirstOrderRateLaws
module: Chemlib/Kinetics/FirstOrderRateLaws.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (16
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The integrated solution is stated over real time for arbitrary real rate and initial value; physical
  exponential decay and unique half-life statements require positive rate and positive initial concentration.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 16
audited_declarations:
- Chemlib.Kinetics.FirstOrderRateLaws.integrating_factor_constant
- Chemlib.Kinetics.FirstOrderRateLaws.integrated_rate_law
- Chemlib.Kinetics.FirstOrderRateLaws.solution_existsUnique
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_after_interval
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_pos
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_strictAnti
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_tendsto_zero
- Chemlib.Kinetics.FirstOrderRateLaws.log_concentration_affine
- Chemlib.Kinetics.FirstOrderRateLaws.log_concentration_hasDerivAt
- Chemlib.Kinetics.FirstOrderRateLaws.rate_eq_neg_log_secant
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_after_half_life
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_iff
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_independent_of_initial
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_after_n_half_lives
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_iff_arrhenius
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_iff_arrhenius_of_pos_temp
```

### `SA-M4-W5-DulongPetit-v7` (Chemlib/MaterialsAndSolidState/DulongPetit.lean)

```yaml
record_id: SA-M4-W5-DulongPetit-v7
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: Chemlib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (19 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 19
audited_declarations:
- Chemlib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant
- Chemlib.MaterialsAndSolidState.DulongPetit.dulongPetit_molar_heat_capacity
- Chemlib.MaterialsAndSolidState.DulongPetit.modePartition_eq_tsum
- Chemlib.MaterialsAndSolidState.DulongPetit.modeMeanEnergy_eq_neg_deriv_log_partition
- Chemlib.MaterialsAndSolidState.DulongPetit.hasDerivAt_modeMeanEnergy
- Chemlib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one
- Chemlib.MaterialsAndSolidState.DulongPetit.molarEinstein_lt_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_zero
- Chemlib.MaterialsAndSolidState.DulongPetit.molarPhonon_lt_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_zero
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_lt_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_zero
- Chemlib.MaterialsAndSolidState.DulongPetit.integral_debyeKernel
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_rescale
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_cubic_integral
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_cubic
```

### `SA-M4-W5-AngularMomentum-v5` (Chemlib/QuantumChemistry/AngularMomentum.lean)

```yaml
record_id: SA-M4-W5-AngularMomentum-v5
audit_kind: catalog_entry
entry_id: M4-W5-AngularMomentum
module: Chemlib/QuantumChemistry/AngularMomentum.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (16
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Exact algebraic su(2) representation theory in natural units (hbar = 1) on finite-dimensional irreducible
  complex spaces, without inner-product or orthonormality assumptions.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 16
audited_declarations:
- Chemlib.QuantumChemistry.AngularMomentum.spinHalf_cartesian
- Chemlib.QuantumChemistry.AngularMomentum.projection_raising
- Chemlib.QuantumChemistry.AngularMomentum.projection_lowering
- Chemlib.QuantumChemistry.AngularMomentum.ladder_commutator
- Chemlib.QuantumChemistry.AngularMomentum.casimir_factorization
- Chemlib.QuantumChemistry.AngularMomentum.casimir_raising
- Chemlib.QuantumChemistry.AngularMomentum.casimir_lowering
- Chemlib.QuantumChemistry.AngularMomentum.exists_highest_weight
- Chemlib.QuantumChemistry.AngularMomentum.descendant_weight
- Chemlib.QuantumChemistry.AngularMomentum.raising_descendant
- Chemlib.QuantumChemistry.AngularMomentum.quantized_ladder
- Chemlib.QuantumChemistry.AngularMomentum.casimir_descendant
- Chemlib.QuantumChemistry.AngularMomentum.irreducible_ladder_basis
- Chemlib.QuantumChemistry.AngularMomentum.projection_spectrum
- Chemlib.QuantumChemistry.AngularMomentum.casimir_scalar
- Chemlib.QuantumChemistry.AngularMomentum.spinHalf_ladderBasis_witness
```

### `SA-M4-W5-SlaterDeterminant-v3` (Chemlib/QuantumChemistry/SlaterDeterminant.lean)

```yaml
record_id: SA-M4-W5-SlaterDeterminant-v3
audit_kind: catalog_entry
entry_id: M4-W5-SlaterDeterminant
module: Chemlib/QuantumChemistry/SlaterDeterminant.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.QuantumChemistry.SlaterDeterminant.occupation_coefficient_eq_det
- Chemlib.QuantumChemistry.SlaterDeterminant.electron_permutation
- Chemlib.QuantumChemistry.SlaterDeterminant.electron_exchange
- Chemlib.QuantumChemistry.SlaterDeterminant.repeated_orbitals
- Chemlib.QuantumChemistry.SlaterDeterminant.overlap_eq_det
- Chemlib.QuantumChemistry.SlaterDeterminant.self_overlap_eq_gram_det
- Chemlib.QuantumChemistry.SlaterDeterminant.orthonormal_normalized
- Chemlib.QuantumChemistry.SlaterDeterminant.zero_iff_dependent
- Chemlib.QuantumChemistry.SlaterDeterminant.pauli_iff_repeated
- Chemlib.QuantumChemistry.SlaterDeterminant.orbital_transform
- Chemlib.QuantumChemistry.SlaterDeterminant.unitary_phase
- Chemlib.QuantumChemistry.SlaterDeterminant.orthogonal_sign
- Chemlib.QuantumChemistry.SlaterDeterminant.two_electron_exchange_decomposition
- Chemlib.QuantumChemistry.SlaterDeterminant.antisymmetric_sector_span
- Chemlib.QuantumChemistry.SlaterDeterminant.spin_shell_overfilled
```

### `SA-M4-W5-KoopmansIonization-v4` (Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean)

```yaml
record_id: SA-M4-W5-KoopmansIonization-v4
audit_kind: catalog_entry
entry_id: M4-W5-KoopmansIonization
module: Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 17
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.orbitalEnergy_eq_core_add_coulombSubExchange
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.orbitalEnergy_excluding_self
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.sum_orbitalEnergy_eq_core_add_two_mul_repulsion
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.sum_orbitalEnergy_eq_determinantEnergy_add_repulsion
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_eq_sum_orbitalEnergy_sub_repulsion
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_eq_neg_orbitalEnergy
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.attachmentEnergy_eq_neg_orbitalEnergy
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.repulsionEnergy_insert
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_anti
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_strictAnti
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_homo_le_occupied
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_relaxed_le_koopmans
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_empty
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_singleton
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_pair
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.modelAssumptions_nonempty
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.interacting_modelAssumptions_witness
```

### `SA-M4-W5-MicrocanonicalEnsemble-v4` (Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean)

```yaml
record_id: SA-M4-W5-MicrocanonicalEnsemble-v4
audit_kind: catalog_entry
entry_id: M4-W5-MicrocanonicalEnsemble
module: Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
watched_files:
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 19
audited_declarations:
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.probability_outside_shell
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.equal_a_priori
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.shell_probability_normalized
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.boltzmann_entropy
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.independent_probability_mul
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.independent_entropy_add
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.entropyProfile_hasDerivAt
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_eq_inv_entropy_deriv
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_pos_of_count_growth
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_spectrum_unbounded
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_shell_card
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_entropy_interpolation
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_temperature
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_nonempty
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.inverseTemperature_unique
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.inverseTemperature_eq_inv_kT
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_bridge
```

### `SA-M4-W5-DegreeSequences-v4` (Chemlib/Structure/DegreeSequences.lean)

```yaml
record_id: SA-M4-W5-DegreeSequences-v4
audit_kind: catalog_entry
entry_id: M4-W5-DegreeSequences
module: Chemlib/Structure/DegreeSequences.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Structure.DegreeSequences.degreeSum_eq_twice_edges
- Chemlib.Structure.DegreeSequences.even_oddDegree_count
- Chemlib.Structure.DegreeSequences.graphical_even_sum
- Chemlib.Structure.DegreeSequences.not_graphical_of_odd_sum
- Chemlib.Structure.DegreeSequences.subset_degree_bound
- Chemlib.Structure.DegreeSequences.graphical_prefix_bounds
- Chemlib.Structure.DegreeSequences.graphical_of_prefix_bounds
- Chemlib.Structure.DegreeSequences.erdos_gallai
- Chemlib.Structure.DegreeSequences.havel_hakimi
- Chemlib.Structure.DegreeSequences.havel_hakimi_normal_form
- Chemlib.Structure.DegreeSequences.graphical_degree_lt_card
- Chemlib.Structure.DegreeSequences.graphical_relabel
- Chemlib.Structure.DegreeSequences.molecularGraphical_iff
- Chemlib.Structure.DegreeSequences.molecular_erdos_gallai
- Chemlib.Structure.DegreeSequences.hydrogenCount_of_realization
```

### `SA-M4-W5-ArrheniusLaw-v6` (Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean)

```yaml
record_id: SA-M4-W5-ArrheniusLaw-v6
audit_kind: catalog_entry
entry_id: M4-W5-ArrheniusLaw
module: Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logRate_affine_inverseTemperature
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logRate_strictAnti_inverseTemperature
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.energy_from_two_measurements
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.energy_unique_of_two_measurements
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.recoveredEnergy_pos
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.tenDegreeRatio_eq
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.tenDegreeRatio_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logElementaryRate_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.coverage_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logCoverage_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logProduct_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logSurfaceRate_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.apparentEnergy_eq
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.apparentEnergy_lowCoverage
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.apparentEnergy_saturation
```

### `SA-M4-W5-MaxwellRelations-v2` (Chemlib/Thermodynamics/MaxwellRelations.lean)

```yaml
record_id: SA-M4-W5-MaxwellRelations-v2
audit_kind: catalog_entry
entry_id: M4-W5-MaxwellRelations
module: Chemlib/Thermodynamics/MaxwellRelations.lean
watched_files:
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- Chemlib.Thermodynamics.MaxwellRelations.firstPartial_eq_deriv
- Chemlib.Thermodynamics.MaxwellRelations.secondPartial_eq_deriv
- Chemlib.Thermodynamics.MaxwellRelations.hessian_symmetric
- Chemlib.Thermodynamics.MaxwellRelations.hessian_antisymmetricPart_zero
- Chemlib.Thermodynamics.MaxwellRelations.mixedPartials_commute
- Chemlib.Thermodynamics.MaxwellRelations.stateFunction_iff_symmetric
- Chemlib.Thermodynamics.MaxwellRelations.stateFunction_iff_crossPartials
- Chemlib.Thermodynamics.MaxwellRelations.internalEnergy_differential
- Chemlib.Thermodynamics.MaxwellRelations.helmholtz_differential
- Chemlib.Thermodynamics.MaxwellRelations.enthalpy_differential
- Chemlib.Thermodynamics.MaxwellRelations.gibbs_differential
- Chemlib.Thermodynamics.MaxwellRelations.maxwell_internalEnergy
- Chemlib.Thermodynamics.MaxwellRelations.maxwell_helmholtz
- Chemlib.Thermodynamics.MaxwellRelations.maxwell_enthalpy
- Chemlib.Thermodynamics.MaxwellRelations.maxwell_gibbs
- Chemlib.Thermodynamics.MaxwellRelations.modelAssumptions_nonempty
```

### `SA-M4-W7-LatticeClosureIteration-v3` (Chemlib/Foundations/LatticeClosureIteration.lean)

```yaml
record_id: SA-M4-W7-LatticeClosureIteration-v3
audit_kind: catalog_entry
entry_id: M4-W7-LatticeClosureIteration
module: Chemlib/Foundations/LatticeClosureIteration.lean
watched_files:
- Chemlib/Foundations/LatticeClosureIteration.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Foundations.LatticeClosureIteration.strict_orbit_length_le
- Chemlib.Foundations.LatticeClosureIteration.iterate_fixed_of_height
- Chemlib.Foundations.LatticeClosureIteration.iterate_bot_eq_lfp
- Chemlib.Foundations.LatticeClosureIteration.iterate_top_eq_gfp
- Chemlib.Foundations.LatticeClosureIteration.powerset_height_bound
- Chemlib.Foundations.LatticeClosureIteration.reachStep_fixed_iff
- Chemlib.Foundations.LatticeClosureIteration.reach_iterate_isLeast
- Chemlib.Foundations.LatticeClosureIteration.siphon_sUnion
- Chemlib.Foundations.LatticeClosureIteration.siphonStep_fixed_iff
- Chemlib.Foundations.LatticeClosureIteration.siphon_gfp_isGreatest
- Chemlib.Foundations.LatticeClosureIteration.existsUnique_maximal_siphon
- Chemlib.Foundations.LatticeClosureIteration.siphon_iterate_eq_gfp
- Chemlib.Foundations.LatticeClosureIteration.species_closure_laws
- Chemlib.Foundations.LatticeClosureIteration.reaction_closure_laws
- Chemlib.Foundations.LatticeClosureIteration.closed_sets_dual_iso
```

### `SA-M4-W7-RadiationAttenuation-v5` (Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean)

```yaml
record_id: SA-M4-W7-RadiationAttenuation-v5
audit_kind: catalog_entry
entry_id: M4-W7-RadiationAttenuation
module: Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (17
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Narrow-beam geometry in a homogeneous absorber with constant linear attenuation coefficient and no scattering
  buildup; physical attenuation holds at nonnegative depth with positive incident intensity and attenuation.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 17
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.exponential_solves_balance
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.intensity_eq_exponential
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.intensity_strictAntiOn
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.reduction_depth_iff
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.half_value_layer_iff
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.tenth_value_layer_iff
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.interaction_probability
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.interaction_probability_eq_loss
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.loss_hasDerivAt_density
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.free_path_density_first_moment
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.mean_free_path
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.mixture_coefficient_mass_weighted
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.homogeneous_layers
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.two_layer_intensity
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.multilayer_optical_depth
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.intensity_eq_exponential_of_within
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.normalized_intensity_eq_exp_of_within
```

### `SA-M4-W6-RandomWalkDiffusion-v3` (Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean)

```yaml
record_id: SA-M4-W6-RandomWalkDiffusion-v3
audit_kind: catalog_entry
entry_id: M4-W6-RandomWalkDiffusion
module: Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
watched_files:
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.rightCount_hasLaw
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_eq_count
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_probability
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.step_mean
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.step_variance
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_mean
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_variance
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.meanSquareDisplacement
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusivity_eq
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.meanSquareDisplacement_time
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusionLimit
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_eq_gaussianPDF
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_integral
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_spaceDerivative
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_diffusionEquation
```

### `SA-M4-W10-RadiativeForcing-v4` (Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean)

```yaml
record_id: SA-M4-W10-RadiativeForcing-v4
audit_kind: catalog_entry
entry_id: M4-W10-RadiativeForcing
module: Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 7f8ee8e299322b518db4e7ee9d30ec3e5bf814f8
scope: v0.11.0 Schema v2 re-audit replacing legacy placeholder caveat with explicit physical-regime scope
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Global-mean, annual-mean, clear-sky single saturated band model with a sharp unit-optical-depth edge
  in an exponential absorption wing and constant spectral flux contrast; clouds, stratospheric adjustment,
  and spectral overlap are omitted.
- The logarithmic forcing law holds only while the unit-optical-depth edge remains in the exponential
  wing and breaks down in optically thin or wing-departure regimes.
- The 5.35 W/m^2 CO2 coefficient enters as an empirical calibration hypothesis (after Myhre et al. 1998)
  rather than being derived from atmospheric radiative transfer.
provenance:
  independent_of_author: true
  review_commit: 7f8ee8e299322b518db4e7ee9d30ec3e5bf814f8
audited_declarations_count: 16
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.opticalDepth_of_boltzmann_ratio
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.existsUnique_unitDepth
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.edge_shift
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_eq_contrast_mul_shift
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_log_ratio
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.co2_forcing
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_add
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_strictMono
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.marginal_forcing_strictAnti
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.fixed_increment_strictAnti
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_mul_concentration
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.doubling_forcing
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.doubling_baseline_independent
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.co2_doubling_bounds
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.modelAssumptions_nonempty
```

### `SA-M4-W10-DiffusionControlled-v6` (Chemlib/Kinetics/DiffusionControlled.lean)

```yaml
record_id: SA-M4-W10-DiffusionControlled-v6
audit_kind: catalog_entry
entry_id: M4-W10-DiffusionControlled
module: Chemlib/Kinetics/DiffusionControlled.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Kinetics.DiffusionControlled.radialCurrent_constant
- Chemlib.Kinetics.DiffusionControlled.exterior_concentration
- Chemlib.Kinetics.DiffusionControlled.exterior_solution_exists
- Chemlib.Kinetics.DiffusionControlled.absorbing_concentration
- Chemlib.Kinetics.DiffusionControlled.absorbing_flux
- Chemlib.Kinetics.DiffusionControlled.smoluchowski_rate
- Chemlib.Kinetics.DiffusionControlled.relativeDiffusivity_add
- Chemlib.Kinetics.DiffusionControlled.stokesEinstein_relativeDiffusivity
- Chemlib.Kinetics.DiffusionControlled.equivalentSphere_encounterRate
- Chemlib.Kinetics.DiffusionControlled.radiation_surfaceConcentration
- Chemlib.Kinetics.DiffusionControlled.collinsKimball_rate
- Chemlib.Kinetics.DiffusionControlled.encounter_captureProbability
- Chemlib.Kinetics.DiffusionControlled.observedRate_eq_encounterRate_mul_probability
- Chemlib.Kinetics.DiffusionControlled.reactionControlled_limit
- Chemlib.Kinetics.DiffusionControlled.diffusionControlled_limit
```

### `SA-M4-W10-AvramiKinetics-v3` (Chemlib/MaterialsAndSolidState/AvramiKinetics.lean)

```yaml
record_id: SA-M4-W10-AvramiKinetics-v3
audit_kind: catalog_entry
entry_id: M4-W10-AvramiKinetics
module: Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_transitive_closure_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_256k: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 17
audited_declarations:
- Chemlib.MaterialsAndSolidState.AvramiKinetics.extendedVolume_eq
- Chemlib.MaterialsAndSolidState.AvramiKinetics.poissonOverlap_solution
- Chemlib.MaterialsAndSolidState.AvramiKinetics.continuousNucleation_law
- Chemlib.MaterialsAndSolidState.AvramiKinetics.sphericalGrowth_law
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_zero
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_strictMonoOn
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_tendsto_one
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_bounds
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_hasDerivAt
- Chemlib.MaterialsAndSolidState.AvramiKinetics.rate_hasDerivAt
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_inflection
- Chemlib.MaterialsAndSolidState.AvramiKinetics.rate_unique_maximum
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_eq_half_iff
- Chemlib.MaterialsAndSolidState.AvramiKinetics.avramiPlot_affine
- Chemlib.MaterialsAndSolidState.AvramiKinetics.avramiPlot_slope
- Chemlib.MaterialsAndSolidState.AvramiKinetics.modelAssumptions_nonempty
- Chemlib.MaterialsAndSolidState.AvramiKinetics.spherical_growth_modelAssumptions_witness
```

### `SA-M4-W10-BornLandeLattice-v5` (Chemlib/MaterialsAndSolidState/BornLandeLattice.lean)

```yaml
record_id: SA-M4-W10-BornLandeLattice-v5
audit_kind: catalog_entry
entry_id: M4-W10-BornLandeLattice
module: Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
watched_files:
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (21
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Rigid ionic lattice of point charges with a fixed Madelung constant and single inverse-power repulsion
  (exponent > 1); covalency, dispersion, zero-point motion, polarization, and lattice-shape relaxation
  are excluded.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 21
audited_declarations:
- Chemlib.MaterialsAndSolidState.BornLandeLattice.potential_hasDerivAt
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibriumSpacing_pos
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibriumSpacing_power
- Chemlib.MaterialsAndSolidState.BornLandeLattice.stationary_iff_eq_equilibrium
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_repulsion
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_strict_global_min
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_energy
- Chemlib.MaterialsAndSolidState.BornLandeLattice.bornLande_molar_energy
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_curvature_hasDerivAt
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_curvature_pos
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_bulkModulus
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_bulkModulus_pos
- Chemlib.MaterialsAndSolidState.BornLandeLattice.rocksalt_bulkModulus
- Chemlib.MaterialsAndSolidState.BornLandeLattice.cohesiveEnergy_madelung_scale
- Chemlib.MaterialsAndSolidState.BornLandeLattice.cohesiveEnergy_charge_scale
- Chemlib.MaterialsAndSolidState.BornLandeLattice.ionic_symmetric
- Chemlib.MaterialsAndSolidState.BornLandeLattice.ionic_bornLande
- Chemlib.MaterialsAndSolidState.BornLandeLattice.ionic_fixed_spacing_scale
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibriumSpacing_scale
- Chemlib.MaterialsAndSolidState.BornLandeLattice.equilibrium_energy_scale
- Chemlib.MaterialsAndSolidState.BornLandeLattice.ionic_fixed_repulsion_scale
```

### `SA-M4-W8-CarbocationHyperconjugationStability-v5` (Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean)

```yaml
record_id: SA-M4-W8-CarbocationHyperconjugationStability-v5
audit_kind: catalog_entry
entry_id: M4-W8-CarbocationHyperconjugationStability
module: Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean
watched_files:
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (22 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 22
audited_declarations:
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.exactShift_balance
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.secondOrderShift_formula
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.secondOrderShift_error_bound
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.secondOrderShift_neg
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.betaCH_counts
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.betaCH_strictMono
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.donorStabilization_eq
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.donorStabilization_strictMono
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.stabilization_difference
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.seriesStability_strictMono
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.methyl_primary_secondary_tertiary
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.hydrideAffinity_balance
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.hydrideAffinity_series
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.rearrangement_downhill_iff
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.hammond_downhill_rearrangement
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.donorStabilization_increment
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.donorStabilization_eq_iff
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.donorStabilization_reference_series
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.crossing_strictAnti_drivingForce
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.crossing_distance_balance
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.crossing_distance_order
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.rearrangement_crossing
```

### `SA-M4-W10-OsmoticVirial-v5` (Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean)

```yaml
record_id: SA-M4-W10-OsmoticVirial-v5
audit_kind: catalog_entry
entry_id: M4-W10-OsmoticVirial
module: Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (18 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 18
audited_declarations:
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_eq_freeEnergy_sub
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_hasDerivAt_totalFreeEnergy
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_eq_iff_equilibrium
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_zero
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.logTail_abs_le
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial_factored
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_remainder_bound
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_pos_iff
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_zero_iff
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_neg_iff
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_hasDerivAt_zero
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.reducedPressure_tendsto_inv_molarMass
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_div_ideal_tendsto_one
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_nonempty
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_physical
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_bridge
```

### `SA-M4-W10-WettingCapillarity-v5` (Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean)

```yaml
record_id: SA-M4-W10-WettingCapillarity-v5
audit_kind: catalog_entry
entry_id: M4-W10-WettingCapillarity
module: Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (17 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 17
audited_declarations:
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.contactEnergy_firstVariation
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngEquation_of_localMin
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.contactAngle_of_localMin
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.filmEnergyChange_eq
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.completeWetting_iff
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.completeWetting_iff_angle_zero
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.partialWetting_iff
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngEquation_of_partialWetting
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.parallelArea_firstVariation
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.sweptVolume_hasDerivAt
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.normalEnergy_firstVariation
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngLaplace_iff_stationary
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngLaplace_principalRadii
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngLaplace_sphere
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.jurin_height
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.sphericalMeniscus_geometry
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.sphericalMeniscus_jurin
```

### `SA-M4-W10-CatalyticCycle-v4` (Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean)

```yaml
record_id: SA-M4-W10-CatalyticCycle-v4
audit_kind: catalog_entry
entry_id: M4-W10-CatalyticCycle
module: Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.loading_conserved
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_flux_and_loading
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_coverages_iff
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_rate_formula
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.existsUnique_steady_rate
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.turnover_direction
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.zero_iff_detailed_balance
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.equilibrium_constant_product
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.operating_product_ratio
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.cycle_flux_direction
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.campbell_sum_of_homogeneous
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_rate_unique
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.cycle_campbell_sum
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.twoStep_scaling
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.twoStep_campbell_sum
```

### `SA-M4-W10-EleyRideal-v8` (Chemlib/SurfaceAndCatalysis/EleyRideal.lean)

```yaml
record_id: SA-M4-W10-EleyRideal-v8
audit_kind: catalog_entry
entry_id: M4-W10-EleyRideal
module: Chemlib/SurfaceAndCatalysis/EleyRideal.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (16 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 16
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_eq
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_of_siteEquilibrium
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_linear_pB
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_strictMono_pB
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_tendsto_atTop_pB
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pB_eq_one
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_strictMonoOn_pA
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_lt_saturation
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_tendsto_saturation
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_hasDerivAt_pA
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pA_eq
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pA_tendsto_one
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pA_tendsto_zero
- Chemlib.SurfaceAndCatalysis.EleyRideal.langmuirHinshelwoodRate_tendsto_zero
- Chemlib.SurfaceAndCatalysis.EleyRideal.eventually_langmuirHinshelwoodRate_lt_rate
- Chemlib.SurfaceAndCatalysis.EleyRideal.eleyRideal_witness
```

### `SA-M4-W9-OpenNetworks-v5` (Chemlib/Composition/OpenNetworks.lean)

```yaml
record_id: SA-M4-W9-OpenNetworks-v5
audit_kind: catalog_entry
entry_id: M4-W9-OpenNetworks
module: Chemlib/Composition/OpenNetworks.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Composition.OpenNetworks.glue_boundary
- Chemlib.Composition.OpenNetworks.glue_universal
- Chemlib.Composition.OpenNetworks.glue_left_injective
- Chemlib.Composition.OpenNetworks.glue_right_injective
- Chemlib.Composition.OpenNetworks.compose_stoich
- Chemlib.Composition.OpenNetworks.tensor_stoich
- Chemlib.Composition.OpenNetworks.compose_assoc
- Chemlib.Composition.OpenNetworks.compose_left_unit
- Chemlib.Composition.OpenNetworks.compose_right_unit
- Chemlib.Composition.OpenNetworks.tensor_assoc
- Chemlib.Composition.OpenNetworks.tensor_left_unit
- Chemlib.Composition.OpenNetworks.tensor_right_unit
- Chemlib.Composition.OpenNetworks.tensor_braiding
- Chemlib.Composition.OpenNetworks.braiding_involutive
- Chemlib.Composition.OpenNetworks.interchange
```

### `SA-M4-W9-DebyeHuckelActivity-v6` (Chemlib/Electrochemistry/DebyeHuckelActivity.lean)

```yaml
record_id: SA-M4-W9-DebyeHuckelActivity-v6
audit_kind: catalog_entry
entry_id: M4-W9-DebyeHuckelActivity
module: Chemlib/Electrochemistry/DebyeHuckelActivity.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (21 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 21
audited_declarations:
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_nonneg
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_linear
- Chemlib.Electrochemistry.DebyeHuckelActivity.neutralComponents_add
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_one_one
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_one_two
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_two_two
- Chemlib.Electrochemistry.DebyeHuckelActivity.atmospherePotential_tendsto
- Chemlib.Electrochemistry.DebyeHuckelActivity.chargingEnergy_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.log_singleIonActivity
- Chemlib.Electrochemistry.DebyeHuckelActivity.log_meanActivity
- Chemlib.Electrochemistry.DebyeHuckelActivity.log10_meanActivity
- Chemlib.Electrochemistry.DebyeHuckelActivity.meanActivityAt_eq_exp
- Chemlib.Electrochemistry.DebyeHuckelActivity.meanActivityAt_tendsto_one
- Chemlib.Electrochemistry.DebyeHuckelActivity.meanActivityAt_strictAntiOn
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_mul_charge_sq_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_sq_eq_pb_screening
- Chemlib.Electrochemistry.DebyeHuckelActivity.screenedPotential_isLinearizedSphericalPB
- Chemlib.Electrochemistry.DebyeHuckelActivity.linearizedSphericalPB_unique
- Chemlib.Electrochemistry.DebyeHuckelActivity.isLinearizedSphericalPB_witness
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_eq_of_nonneg
```

### `SA-M4-W13-PhaseBoundaryClapeyron-v4` (Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean)

```yaml
record_id: SA-M4-W13-PhaseBoundaryClapeyron-v4
audit_kind: catalog_entry
entry_id: M4-W13-PhaseBoundaryClapeyron
module: Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 7
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.pressure_slope_pos_iff
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_pressure_strictMonoOn
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.idealVapour_log_slope_finiteLiquid
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_two_temperatures
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_realizable
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_nonempty
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_two_temperatures_witness
```

### `SA-M4-W9-CourantFischer-v3` (Chemlib/Foundations/CourantFischer.lean)

```yaml
record_id: SA-M4-W9-CourantFischer-v3
audit_kind: catalog_entry
entry_id: M4-W9-CourantFischer
module: Chemlib/Foundations/CourantFischer.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Foundations.CourantFischer.rayleigh_at_eigenvector
- Chemlib.Foundations.CourantFischer.spectral_tail_maximum
- Chemlib.Foundations.CourantFischer.spectral_head_minimum
- Chemlib.Foundations.CourantFischer.exists_rayleigh_ge
- Chemlib.Foundations.CourantFischer.exists_rayleigh_le
- Chemlib.Foundations.CourantFischer.subspace_extrema
- Chemlib.Foundations.CourantFischer.courant_fischer_min_max
- Chemlib.Foundations.CourantFischer.courant_fischer_max_min
- Chemlib.Foundations.CourantFischer.compression_rayleigh
- Chemlib.Foundations.CourantFischer.compression_interlacing
- Chemlib.Foundations.CourantFischer.principal_interlacing
- Chemlib.Foundations.CourantFischer.principal_interlacing_codim_one
- Chemlib.Foundations.CourantFischer.rayleigh_directional_derivative
- Chemlib.Foundations.CourantFischer.rayleigh_stationary_iff
- Chemlib.Foundations.CourantFischer.stationary_values_eq_spectrum
```

### `SA-M4-W9-MatrixTree-v3` (Chemlib/Foundations/MatrixTree.lean)

```yaml
record_id: SA-M4-W9-MatrixTree-v3
audit_kind: catalog_entry
entry_id: M4-W9-MatrixTree
module: Chemlib/Foundations/MatrixTree.lean
watched_files:
- Chemlib/Foundations/MatrixTree.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Foundations.MatrixTree.incidence_transpose_mulVec
- Chemlib.Foundations.MatrixTree.laplacian_quadratic_form
- Chemlib.Foundations.MatrixTree.laplacian_quadratic_nonneg
- Chemlib.Foundations.MatrixTree.laplacian_kernel_iff
- Chemlib.Foundations.MatrixTree.kernel_finrank
- Chemlib.Foundations.MatrixTree.kernel_eq_span_componentIndicators
- Chemlib.Foundations.MatrixTree.incidence_minor_trichotomy
- Chemlib.Foundations.MatrixTree.abs_minor_eq_one_iff_spanningTree
- Chemlib.Foundations.MatrixTree.cauchy_binet_gram
- Chemlib.Foundations.MatrixTree.principal_cofactor_eq_treeCount
- Chemlib.Foundations.MatrixTree.cofactor_eq_treeCount
- Chemlib.Foundations.MatrixTree.charpoly_linear_coeff_minors
- Chemlib.Foundations.MatrixTree.charpoly_linear_coeff_treeCount
- Chemlib.Foundations.MatrixTree.laplacian_hermitian
- Chemlib.Foundations.MatrixTree.treeCount_eq_eigenvalue_product
```

### `SA-M4-W9-PerronFrobenius-v2` (Chemlib/Foundations/PerronFrobenius.lean)

```yaml
record_id: SA-M4-W9-PerronFrobenius-v2
audit_kind: catalog_entry
entry_id: M4-W9-PerronFrobenius
module: Chemlib/Foundations/PerronFrobenius.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- Chemlib.Foundations.PerronFrobenius.exists_perron
- Chemlib.Foundations.PerronFrobenius.irreducible_vector_pos
- Chemlib.Foundations.PerronFrobenius.irreducible_root_pos
- Chemlib.Foundations.PerronFrobenius.irreducible_eigenspace_finrank
- Chemlib.Foundations.PerronFrobenius.complexEigenvalue_iff
- Chemlib.Foundations.PerronFrobenius.exists_spectral_radius
- Chemlib.Foundations.PerronFrobenius.irreducible_left_vector
- Chemlib.Foundations.PerronFrobenius.irreducible_rootMultiplicity
- Chemlib.Foundations.PerronFrobenius.irreducible_perron
- Chemlib.Foundations.PerronFrobenius.primitive_irreducible
- Chemlib.Foundations.PerronFrobenius.primitive_perron
- Chemlib.Foundations.PerronFrobenius.projector_idempotent
- Chemlib.Foundations.PerronFrobenius.projector_rank
- Chemlib.Foundations.PerronFrobenius.primitive_powers_tendsto
- Chemlib.Foundations.PerronFrobenius.primitive_spectral_gap
- Chemlib.Foundations.PerronFrobenius.modelAssumptions_nonempty
```

### `SA-M4-W9-EinsteinHeatCapacity-v5` (Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean)

```yaml
record_id: SA-M4-W9-EinsteinHeatCapacity-v5
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinHeatCapacity
module: Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 16
audited_declarations:
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.oscillator_hasSum
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.partition_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.finitePartition_tendsto
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.logPartition_hasDerivAt
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.oscillatorEnergy_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.internalEnergy_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.internalEnergy_hasDerivAt
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_pos
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_strictMonoOn
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_lt_classical
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_tendsto_classical
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_eq_decay
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_decay_ratio
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_tendsto_zero
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.modelAssumptions_nonempty
```

### `SA-M4-W9-FreelyJointedChain-v2` (Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean)

```yaml
record_id: SA-M4-W9-FreelyJointedChain-v2
audit_kind: catalog_entry
entry_id: M4-W9-FreelyJointedChain
module: Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.bond_squaredLength
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.independent_product
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.cross_moment_zero
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.endpoint_mean_zero
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.component_second_moment
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.endpoint_mean_square
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.rms_eq
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.endpoint_characteristic
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.joint_gaussian_limit
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.component_gaussian_limit
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.component_characteristic
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialDensity_hasDerivAt
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialMode_stationary
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialMode_unique_max
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialMode_lt_rms
```

### `SA-M4-W9-EinsteinCoefficients-v6` (Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean)

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v6
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinCoefficients
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 18
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.modelAssumptions_nonempty
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor_pos
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponential_gt_one
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponential_injective
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity_pos
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.reduced_balance
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.equilibrium_density
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planck_match_constraint
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.coefficients_of_two_planck_matches
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.density_eq_planck_of_coefficients
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_density
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_match_iff
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.calibrated_wien_lt_planck
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_cannot_match_two_temperatures
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_cannot_match_all_temperatures
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.twoLevel_boltzmann_ratio
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity_eq_modeDensity_mul_meanOccupation
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.equilibrium_of_boltzmann_and_harmonicMode
```

### `SA-M4-W9-VibrationalNormalModes-v5` (Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean)

```yaml
record_id: SA-M4-W9-VibrationalNormalModes-v5
audit_kind: catalog_entry
entry_id: M4-W9-VibrationalNormalModes
module: Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 30
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.rigid_finrank_nonlinear
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.rigid_finrank_linear
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.mem_vibrationalSubspace
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.vibrational_finrank_nonlinear
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.vibrational_finrank_linear
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.weightedHessian_isHermitian
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.generalized_iff_GF
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.generalized_iff_weighted
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.generalized_eigenvalue_nonneg
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.normalBasis_generalized
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.normalBasis_mass_orthogonal
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.normalBasis_force_orthogonal
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.kinetic_energy_decoupled
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.potential_energy_decoupled
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.harmonic_hamiltonian_decoupled
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions.force_orthogonal_rigid
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions.inverse_mass_force_mem_vibrationalSubspace
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions.force_mem_vibrationalSubspace_of_equal_mass
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions.mode_mem_vibrationalSubspace
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.diatomic_modelAssumptions_witness
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.modelAssumptions_nonempty
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.elementaryRotations_mem_SO3
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.gradient_translate_invariant
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.gradient_rotate_eq_zero_at_equilibrium
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.hessian_mulVec_rigid_eq_zero
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.force_orthogonal_rigid_of_euclideanInvariant
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.mode_mem_vibrationalSubspace_of_euclideanInvariant
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.isEuclideanInvariantEquilibrium_witness
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsEuclideanInvariantEquilibrium.toLocal
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.hessian_mulVec_rigid_eq_zero_of_local
```

### `SA-M4-W9-ActivityCoefficients-v6` (Chemlib/Thermodynamics/ActivityCoefficients.lean)

```yaml
record_id: SA-M4-W9-ActivityCoefficients-v6
audit_kind: catalog_entry
entry_id: M4-W9-ActivityCoefficients
module: Chemlib/Thermodynamics/ActivityCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (17 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 17
audited_declarations:
- Chemlib.Thermodynamics.ActivityCoefficients.chemicalPotential_activity
- Chemlib.Thermodynamics.ActivityCoefficients.activity_factorization
- Chemlib.Thermodynamics.ActivityCoefficients.excessChemicalPotential_log
- Chemlib.Thermodynamics.ActivityCoefficients.idealChemicalPotential_limit
- Chemlib.Thermodynamics.ActivityCoefficients.henry_standardState_conversion
- Chemlib.Thermodynamics.ActivityCoefficients.excessGibbs_euler
- Chemlib.Thermodynamics.ActivityCoefficients.logCoefficient_partial
- Chemlib.Thermodynamics.ActivityCoefficients.molarExcessGibbs
- Chemlib.Thermodynamics.ActivityCoefficients.idealExcessGibbs_limit
- Chemlib.Thermodynamics.ActivityCoefficients.gibbsDuhem
- Chemlib.Thermodynamics.ActivityCoefficients.binary_excess_derivative
- Chemlib.Thermodynamics.ActivityCoefficients.binary_area_test
- Chemlib.Thermodynamics.ActivityCoefficients.margules_logCoefficients
- Chemlib.Thermodynamics.ActivityCoefficients.margules_gibbsDuhem
- Chemlib.Thermodynamics.ActivityCoefficients.margules_infiniteDilution
- Chemlib.Thermodynamics.ActivityCoefficients.modelAssumptions_nonempty
- Chemlib.Thermodynamics.ActivityCoefficients.fitsExcess_nonideal_witness
```

### `SA-M4-W11-SolventExtractionDistribution-v3` (Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean)

```yaml
record_id: SA-M4-W11-SolventExtractionDistribution-v3
audit_kind: catalog_entry
entry_id: M4-W11-SolventExtractionDistribution
module: Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_transitive_closure_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_256k: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 16
audited_declarations:
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.aqueous_concentration
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.distribution_ratio_independent_of_loading
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.single_extracted_fraction
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.single_remaining_fraction
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.fractions_sum_to_one
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.extracted_fraction_bounds
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.successive_extractions
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.successive_extractions_strict
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.acid_distribution_from_equilibrium
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.acid_distribution_pH_formula
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.strictAnti_acid_distribution
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_binomial_formula
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_tube_probability
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_mass_conserved
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_gaussian_limit
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.modelAssumptions_nonempty
```

### `SA-M4-W11-ProteinLigandBindingAdair-v6` (Chemlib/Biochemistry/ProteinLigandBindingAdair.lean)

```yaml
record_id: SA-M4-W11-ProteinLigandBindingAdair-v6
audit_kind: catalog_entry
entry_id: M4-W11-ProteinLigandBindingAdair
module: Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 21
audited_declarations:
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_expansion
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_eq_logDerivative
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_mem_Ioo
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_deriv_eq_variance
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_deriv_pos
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_strictMonoOn
- Chemlib.Biochemistry.ProteinLigandBindingAdair.hillCoefficient_eq_variance
- Chemlib.Biochemistry.ProteinLigandBindingAdair.halfSaturation_hillCoefficient
- Chemlib.Biochemistry.ProteinLigandBindingAdair.hillCoefficient_le_sites
- Chemlib.Biochemistry.ProteinLigandBindingAdair.independent_bindingPolynomial
- Chemlib.Biochemistry.ProteinLigandBindingAdair.independent_fractionalOccupancy
- Chemlib.Biochemistry.ProteinLigandBindingAdair.independent_hillCoefficient
- Chemlib.Biochemistry.ProteinLigandBindingAdair.twoSite_positiveCooperativity_iff
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fourSite_cooperativity_counterexample
- Chemlib.Biochemistry.ProteinLigandBindingAdair.increasingIntrinsicConstants_hillCoefficient_gt_one
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_eq_grandPartition
- Chemlib.Biochemistry.ProteinLigandBindingAdair.meanOccupancy_eq_grandMean
- Chemlib.Biochemistry.ProteinLigandBindingAdair.occupancyVariance_eq_grandVariance
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_scale
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_scale
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_hasDerivAt_firstMoment
```

### `SA-M4-W12-ImplicitSolvationContinuum-v4` (Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean)

```yaml
record_id: SA-M4-W12-ImplicitSolvationContinuum-v4
audit_kind: catalog_entry
entry_id: M4-W12-ImplicitSolvationContinuum
module: Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.radialField_flux_iff
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.radialPotential_eq_coulomb
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.spherical_reaction_potential
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.born_charging_work
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.effectiveDistance_self
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_charging_work_pair_sum
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_single_sphere_exact
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.shell_average_coulomb
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.disjoint_shell_charging_work
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_disjoint_shell_exact_iff
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_disjoint_shell_transfer_error
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.ionicCharge_zero
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.ionicCharge_hasDerivAt_zero
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.poissonBoltzmann_linearization
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.debye_length_iff
```

### `SA-M4-W12-NudgedElasticBand-v4` (Chemlib/ComputationalChemistry/NudgedElasticBand.lean)

```yaml
record_id: SA-M4-W12-NudgedElasticBand-v4
audit_kind: catalog_entry
entry_id: M4-W12-NudgedElasticBand
module: Chemlib/ComputationalChemistry/NudgedElasticBand.lean
watched_files:
- Chemlib/ComputationalChemistry/NudgedElasticBand.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.ComputationalChemistry.NudgedElasticBand.harmonic_spring_work
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_force_iff_projection
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_force_components
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_equilibrium_iff
- Chemlib.ComputationalChemistry.NudgedElasticBand.equilibrium_segment_spacing
- Chemlib.ComputationalChemistry.NudgedElasticBand.normal_energy_derivative
- Chemlib.ComputationalChemistry.NudgedElasticBand.climbing_force_iff_reflection
- Chemlib.ComputationalChemistry.NudgedElasticBand.climbing_equilibrium_iff_stationary
- Chemlib.ComputationalChemistry.NudgedElasticBand.climbing_image_first_order_saddle
- Chemlib.ComputationalChemistry.NudgedElasticBand.sampled_activation_barrier
- Chemlib.ComputationalChemistry.NudgedElasticBand.minimax_activation_barrier
- Chemlib.ComputationalChemistry.NudgedElasticBand.smooth_single_barrier_degenerate
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_limit_equilibrium
- Chemlib.ComputationalChemistry.NudgedElasticBand.discrete_equilibrium_misses_continuous_path
- Chemlib.ComputationalChemistry.NudgedElasticBand.unequal_springs_change_discrete_polygon
```

### `SA-M4-W12-QMMMEnergyPartitioning-v4` (Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean)

```yaml
record_id: SA-M4-W12-QMMMEnergyPartitioning-v4
audit_kind: catalog_entry
entry_id: M4-W12-QMMMEnergyPartitioning
module: Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
watched_files:
- Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- electrostatic_embedding_energy interprets Complex.normSq (psi x) as a Born density without imposing
  a normalization condition on psi; the identity holds algebraically for arbitrary amplitudes, while the
  physical density reading requires a normalized state.
- whole_system_counterexample and link_atom_residual are abstract algebraic witnesses over finite index
  types and energy tables rather than concrete molecular Hamiltonians.
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.additive_partition
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.coupling_vanishes
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.additive_energy_of_noninteracting
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.mechanical_embedding_energy
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.mechanical_energy_state_difference
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.external_potential_operator
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.embedded_hamiltonian_action
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.embedded_hamiltonian_hermitian
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.electrostatic_embedding_energy
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.subtractive_replaces_quantum_region
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.scheme_difference
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.schemes_equal_iff
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.schemes_equal_of_matched_terms
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.whole_system_counterexample
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.link_atom_residual
```

### `SA-M4-W12-NagumoTangency-v3` (Chemlib/Dynamics/NagumoTangency.lean)

```yaml
record_id: SA-M4-W12-NagumoTangency-v3
audit_kind: catalog_entry
entry_id: M4-W12-NagumoTangency
module: Chemlib/Dynamics/NagumoTangency.lean
watched_files:
- Chemlib/Dynamics/NagumoTangency.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Dynamics.NagumoTangency.exists_forward_solution
- Chemlib.Dynamics.NagumoTangency.solution_velocity_mem_tangent
- Chemlib.Dynamics.NagumoTangency.tangent_of_invariant
- Chemlib.Dynamics.NagumoTangency.nearest_inner_nonpos
- Chemlib.Dynamics.NagumoTangency.invariant_of_nearest_inner
- Chemlib.Dynamics.NagumoTangency.invariant_iff_boundary_tangent
- Chemlib.Dynamics.NagumoTangency.support_nonpos_of_tangent
- Chemlib.Dynamics.NagumoTangency.nearest_supports_convex
- Chemlib.Dynamics.NagumoTangency.invariant_iff_support
- Chemlib.Dynamics.NagumoTangency.linear_invariant_iff_active_support
- Chemlib.Dynamics.NagumoTangency.active_derivative_nonpos
- Chemlib.Dynamics.NagumoTangency.feasible_ray_of_strict
- Chemlib.Dynamics.NagumoTangency.tangent_iff_active_derivatives
- Chemlib.Dynamics.NagumoTangency.invariant_iff_active_derivatives
- Chemlib.Dynamics.NagumoTangency.singular_constraint_counterexample
```

### `SA-M4-W12-BatteryThermodynamics-v9` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v9
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (14 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 14
audited_declarations:
- Chemlib.Electrochemistry.BatteryThermodynamics.voltage_of_work_balance
- Chemlib.Electrochemistry.BatteryThermodynamics.gibbs_temperature_derivative
- Chemlib.Electrochemistry.BatteryThermodynamics.voltage_temperature_derivative
- Chemlib.Electrochemistry.BatteryThermodynamics.reversible_molar_heat
- Chemlib.Electrochemistry.BatteryThermodynamics.reversible_heat_rate
- Chemlib.Electrochemistry.BatteryThermodynamics.heat_rate_at_open_circuit
- Chemlib.Electrochemistry.BatteryThermodynamics.entropy_zero_iff_stationary
- Chemlib.Electrochemistry.BatteryThermodynamics.heat_zero_iff_stationary
- Chemlib.Electrochemistry.BatteryThermodynamics.heat_at_voltage_extremum
- Chemlib.Electrochemistry.BatteryThermodynamics.insertion_voltage_per_mole
- Chemlib.Electrochemistry.BatteryThermodynamics.insertion_voltage_per_charge
- Chemlib.Electrochemistry.BatteryThermodynamics.maximum_of_entropy_sign_change
- Chemlib.Electrochemistry.BatteryThermodynamics.minimum_of_entropy_sign_change
- Chemlib.Electrochemistry.BatteryThermodynamics.plateau_counterexample
```

### `SA-M4-W14-StarkEffect-v5` (Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean)

```yaml
record_id: SA-M4-W14-StarkEffect-v5
audit_kind: catalog_entry
entry_id: M4-W14-StarkEffect
module: Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Formal first- and second-order perturbation equations in an isolated rigid-rotor symmetry sector using
  closed-form direction-cosine matrix elements; perturbation series convergence, degenerate crossings,
  and numerical weak-field cutoffs are outside scope.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.inducedWork_quadratic
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.energyJet_exists
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.firstOrder_diagonal
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.symmetricTop_linear
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.linearRotor_firstOrder
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.firstOrder_noDipole
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.mixingAmplitude
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.secondOrder_spectralSum
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.nonpolar_quadratic
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.nonpolar_response_nonzero_iff
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.rotor_signedGaps
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.linearRotor_secondOrder
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.rotor_cancellation
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.groundRotor_quadratic
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.shrinkingGaps_unbounded
```

### `SA-M4-W15-TemkinIsotherm-v6` (Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean)

```yaml
record_id: SA-M4-W15-TemkinIsotherm-v6
audit_kind: catalog_entry
entry_id: M4-W15-TemkinIsotherm
module: Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (14 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- temkinCoverage divides by a, and temkin_logPressure_affine is stated for arbitrary a; at a = 0 both
  sides rely on Lean's totalized division by zero, whereas the physical error, admissibility, and exactness
  theorems require 0 < a.
- The logarithmic Temkin expression is formalized as an approximation to the uniform-heat-rank integral
  rather than an exact isotherm of an exponential site-energy distribution, with the exactness condition
  and an interior counterexample proved explicitly.
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 14
audited_declarations:
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_eq_logRatio
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_langmuir_bounds
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.lowPressure_error
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.highPressure_error
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_tendsto_zero
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_tendsto_one
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.homogeneous_limit
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.intermediate_error_identity
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.intermediate_error_bound
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_exact_iff
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_admissible_iff
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_interior_counterexample
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_logPressure_affine
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_logPressure_shape
```

### `SA-M4-W15-MarsVanKrevelen-v3` (Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean)

```yaml
record_id: SA-M4-W15-MarsVanKrevelen-v3
audit_kind: catalog_entry
entry_id: M4-W15-MarsVanKrevelen
module: Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_transitive_closure_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_256k: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.modelAssumptions_nonempty
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.equilibrium_unique
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.trajectory_isGlobalForwardSolution
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.forward_exponential_relaxation
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.physicalSites_forward_invariant
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.physicalSites_globally_converges
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.steady_flux_law
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.rate_resistance_and_bounds
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.pressureRate_strictMono
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.apparentOrders_eq
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.apparentOrders_range_sum
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.reduction_limited
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.oxidation_limited
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.low_oxygen_limit
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.zero_feed_counterexamples
```

### `SA-M4-W15-MetalDispersion-v5` (Chemlib/SurfaceAndCatalysis/MetalDispersion.lean)

```yaml
record_id: SA-M4-W15-MetalDispersion-v5
audit_kind: catalog_entry
entry_id: M4-W15-MetalDispersion
module: Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (14
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Continuum spherical dispersion applies at or above the critical diameter where exposed sites do not
  exceed total atoms; exposed atoms per catalyst mass include an explicit Avogadro factor.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 14
audited_declarations:
- Chemlib.SurfaceAndCatalysis.MetalDispersion.sphereArea_div_volume
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_eq
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_strictAntiOn
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_le_one_iff
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_tendsto_one_iff
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_tendsto_zero
- Chemlib.SurfaceAndCatalysis.MetalDispersion.singleAtomVolume_counterexample
- Chemlib.SurfaceAndCatalysis.MetalDispersion.specificSurfaceArea_eq
- Chemlib.SurfaceAndCatalysis.MetalDispersion.exposedPerMass_eq
- Chemlib.SurfaceAndCatalysis.MetalDispersion.avogadro_division_iff
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_from_chemisorption
- Chemlib.SurfaceAndCatalysis.MetalDispersion.structureInsensitive_rate
- Chemlib.SurfaceAndCatalysis.MetalDispersion.structureSensitive_rate_scaling
- Chemlib.SurfaceAndCatalysis.MetalDispersion.structureSensitive_powerLaw
```

### `SA-M4-W15-WymanLinkage-v5` (Chemlib/Biochemistry/WymanLinkage.lean)

```yaml
record_id: SA-M4-W15-WymanLinkage-v5
audit_kind: catalog_entry
entry_id: M4-W15-WymanLinkage
module: Chemlib/Biochemistry/WymanLinkage.lean
watched_files:
- Chemlib/Biochemistry/WymanLinkage.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 15
audited_declarations:
- Chemlib.Biochemistry.WymanLinkage.modelAssumptions_nonempty
- Chemlib.Biochemistry.WymanLinkage.logPartition_hasDerivAt_X
- Chemlib.Biochemistry.WymanLinkage.logPartition_hasDerivAt_Y
- Chemlib.Biochemistry.WymanLinkage.meanX_hasDerivAt_Y
- Chemlib.Biochemistry.WymanLinkage.meanY_hasDerivAt_X
- Chemlib.Biochemistry.WymanLinkage.mixedPartials_eq_covariance
- Chemlib.Biochemistry.WymanLinkage.selfResponses_eq_variances
- Chemlib.Biochemistry.WymanLinkage.responseMatrix_posSemidefinite
- Chemlib.Biochemistry.WymanLinkage.logAssociation_hasDerivAt
- Chemlib.Biochemistry.WymanLinkage.positiveLinkage_iff
- Chemlib.Biochemistry.WymanLinkage.positiveLinkage_stepwise_counterexample
- Chemlib.Biochemistry.WymanLinkage.linkageFreeEnergy_integral
- Chemlib.Biochemistry.WymanLinkage.bohrSlope
- Chemlib.Biochemistry.WymanLinkage.medianActivity_linkageIntegral
- Chemlib.Biochemistry.WymanLinkage.medianActivity_equalAreas
```

### `SA-M4-W15-MotzkinTransposition-v4` (Chemlib/Foundations/MotzkinTransposition.lean)

```yaml
record_id: SA-M4-W15-MotzkinTransposition-v4
audit_kind: catalog_entry
entry_id: M4-W15-MotzkinTransposition
module: Chemlib/Foundations/MotzkinTransposition.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/MotzkinTransposition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (15 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 15
audited_declarations:
- Chemlib.Foundations.MotzkinTransposition.free_farkas
- Chemlib.Foundations.MotzkinTransposition.normalize_strict
- Chemlib.Foundations.MotzkinTransposition.motzkin_transposition
- Chemlib.Foundations.MotzkinTransposition.gordan
- Chemlib.Foundations.MotzkinTransposition.coordinate_alternative
- Chemlib.Foundations.MotzkinTransposition.tucker
- Chemlib.Foundations.MotzkinTransposition.stiemke
- Chemlib.Foundations.MotzkinTransposition.positive_flux_iff
- Chemlib.Foundations.MotzkinTransposition.positive_conservation_iff
- Chemlib.Foundations.MotzkinTransposition.reversible_coexistence
- Chemlib.Foundations.MotzkinTransposition.closed_cone_separation
- Chemlib.Foundations.MotzkinTransposition.cone_separation
- Chemlib.Foundations.MotzkinTransposition.relative_interior_iff
- Chemlib.Foundations.MotzkinTransposition.strict_farkas_relative_interior
- Chemlib.Foundations.MotzkinTransposition.exists_strict_negative_iff_cycleFree
```

### `SA-M4-W16-FowlerGuggenheim-v6` (Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean)

```yaml
record_id: SA-M4-W16-FowlerGuggenheim-v6
audit_kind: catalog_entry
entry_id: M4-W16-FowlerGuggenheim
module: Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (14 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 14
audited_declarations:
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.freeEnergy_hasDerivAt
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.stationary_iff_isotherm
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.frumkin_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.boltzmann_site_odds
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.zero_interaction_iff_langmuir
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.logActivity_hasDerivAt
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.critical_point_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.subcritical_branches
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.strictMonoOn_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.repulsive_strictMonoOn
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.loop_temperature_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.factor_two_counterexample
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.critical_interaction_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.subcritical_three_coverages
```

### `SA-M4-W16-EyringTST-v6` (Chemlib/SurfaceAndCatalysis/EyringTST.lean)

```yaml
record_id: SA-M4-W16-EyringTST-v6
audit_kind: catalog_entry
entry_id: M4-W16-EyringTST
module: Chemlib/SurfaceAndCatalysis/EyringTST.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (14
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- The bare-barrier relation Ea = E0 + kB*T holds exactly only when the temperature derivative of the transverse
  partition-function ratio vanishes; the classical Eyring-Polanyi prefactor is recovered in the zero-frequency
  limit, whereas finite crossing frequencies give strictly larger flux.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 14
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EyringTST.quasiEquilibrium_partitionRatio
- Chemlib.SurfaceAndCatalysis.EyringTST.softMode_flux_limit
- Chemlib.SurfaceAndCatalysis.EyringTST.finiteFrequency_flux_gt
- Chemlib.SurfaceAndCatalysis.EyringTST.highFrequency_flux_asymptote
- Chemlib.SurfaceAndCatalysis.EyringTST.eyringPolanyi_limit
- Chemlib.SurfaceAndCatalysis.EyringTST.eyring_gibbs
- Chemlib.SurfaceAndCatalysis.EyringTST.eyring_plot
- Chemlib.SurfaceAndCatalysis.EyringTST.apparentEnergy_partition
- Chemlib.SurfaceAndCatalysis.EyringTST.apparentEnergy_eq_bare_iff
- Chemlib.SurfaceAndCatalysis.EyringTST.twoLevel_apparentEnergy_gt
- Chemlib.SurfaceAndCatalysis.EyringTST.apparentEnergy_enthalpy
- Chemlib.SurfaceAndCatalysis.EyringTST.isotope_rate_ratio
- Chemlib.SurfaceAndCatalysis.EyringTST.detailed_balance
- Chemlib.SurfaceAndCatalysis.EyringTST.variational_rate_bound
```

### `SA-M4-W16-TransitionStateTheory-v5` (Chemlib/Kinetics/TransitionStateTheory.lean)

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v5
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: Chemlib/Kinetics/TransitionStateTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- One separable classical reaction coordinate with quasi-equilibrium between dividing-surface and reactant
  populations and a scalar transmission coefficient kappa in [0, 1]; quantum tunneling is excluded, and
  kappa and activation entropy are not separately identifiable from the Eyring intercept alone.
- Affine Eyring-plot recovery and Ea = DeltaH + R*T assume temperature-independent transmission, activation
  enthalpy, and activation entropy.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Kinetics.TransitionStateTheory.normalFlux_eq
- Chemlib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition
- Chemlib.Kinetics.TransitionStateTheory.partitionRate_unit_condition
- Chemlib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring
- Chemlib.Kinetics.TransitionStateTheory.activationGibbs_decomposition
- Chemlib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff
- Chemlib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt
- Chemlib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept
- Chemlib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample
- Chemlib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine
- Chemlib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq
- Chemlib.Kinetics.TransitionStateTheory.collisionRate_eq_iff
- Chemlib.Kinetics.TransitionStateTheory.microscopicReversibility
- Chemlib.Kinetics.TransitionStateTheory.detailedBalance_iff
- Chemlib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

### `SA-M4-W16-KineticIsotopeEffect-v3` (Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean)

```yaml
record_id: SA-M4-W16-KineticIsotopeEffect-v3
audit_kind: catalog_entry
entry_id: M4-W16-KineticIsotopeEffect
module: Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (14
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Harmonic transition-state theory in reduced units with shared electronic surfaces and force constants,
  excluding tunneling; a normal effect requires a softened retained mode, whereas stiffening produces
  an inverse effect.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 14
audited_declarations:
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.harmonic_forceLaw
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.harmonic_partition_sum
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.bigeleisenMayer_rateRatio
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.retained_normal_iff
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.stiffening_inverse
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.kie_zpe_factorization
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.removed_exceeds_zpe
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.lowTemperature_zpe_limit
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.highFrequency_zpe_limit
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.zpe_temperature_law
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.removed_classical_limit
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.retained_classical_limit
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.westheimer_symmetric_max
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.symmetry_alone_counterexample
```

### `SA-M5-W19-PerturbationSeries-v5` (Chemlib/QuantumChemistry/PerturbationSeries.lean)

```yaml
record_id: SA-M5-W19-PerturbationSeries-v5
audit_kind: catalog_entry
entry_id: M5-W19-PerturbationSeries
module: Chemlib/QuantumChemistry/PerturbationSeries.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (26
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 26
audited_declarations:
- Chemlib.QuantumChemistry.PerturbationSeries.model_nonempty
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row_zero
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows_zero
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbed
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.gap_ne_zero
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation_hermitian
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbed_hermitian
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.matrix_eigenpair_iff
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.eigenpair_iff
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.analytic_eigenpair
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.convergent_series
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.energy_row
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.first_order
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.first_order_expectation
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.complementary_amplitude
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.quadratic_remainder
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.second_order
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.ground_quadratic_nonpositive
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.ground_second_order
- Chemlib.QuantumChemistry.PerturbationSeries.projection_complement
- Chemlib.QuantumChemistry.PerturbationSeries.modelAssumptions_nonempty
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.amplitude_iteration_converges
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.convergent_series_on_ball
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.empty_complement_eigenpair
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.series_radius_lower_bound
- Chemlib.QuantumChemistry.PerturbationSeries.nontrivial_secondOrder_witness
```

### `SA-M5-W19-BrillouinTheorem-v5` (Chemlib/QuantumChemistry/BrillouinTheorem.lean)

```yaml
record_id: SA-M5-W19-BrillouinTheorem-v5
audit_kind: catalog_entry
entry_id: M5-W19-BrillouinTheorem
module: Chemlib/QuantumChemistry/BrillouinTheorem.lean
watched_files:
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (21
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Real orthonormal spin orbitals with a symmetric bilinear many-electron Hamiltonian and the single-substitution
  Slater-Condon relation; second-order singles suppression requires nonzero occupied-virtual orbital energy
  gaps.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 21
audited_declarations:
- Chemlib.QuantumChemistry.BrillouinTheorem.reference_normalized
- Chemlib.QuantumChemistry.BrillouinTheorem.rotation_expansion
- Chemlib.QuantumChemistry.BrillouinTheorem.rotation_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.energy_expansion
- Chemlib.QuantumChemistry.BrillouinTheorem.energy_derivative
- Chemlib.QuantumChemistry.BrillouinTheorem.stationary_iff_coupling_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.brillouin
- Chemlib.QuantumChemistry.BrillouinTheorem.fock_entry_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.couplings_iff_zero_block
- Chemlib.QuantumChemistry.BrillouinTheorem.reverse_fock_entry_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.fock_block_diagonal
- Chemlib.QuantumChemistry.BrillouinTheorem.canonical_block_basis
- Chemlib.QuantumChemistry.BrillouinTheorem.stationary_energy_change
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_linear_contribution
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_second_order
- Chemlib.QuantumChemistry.BrillouinTheorem.model_nonempty
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_second_order_nondegenerate
- Chemlib.QuantumChemistry.BrillouinTheorem.nontrivial_hf_modelAssumptions_witness
- Chemlib.QuantumChemistry.BrillouinTheorem.modelAssumptions_nonempty
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_second_order_orbital_gaps
- Chemlib.QuantumChemistry.BrillouinTheorem.twoOrbital_fock_witness
```

### `SA-M5-W19-BubbleDewPoint-v6` (Chemlib/ChemicalEngineering/BubbleDewPoint.lean)

```yaml
record_id: SA-M5-W19-BubbleDewPoint-v6
audit_kind: catalog_entry
entry_id: M5-W19-BubbleDewPoint
module: Chemlib/ChemicalEngineering/BubbleDewPoint.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 19
audited_declarations:
- Chemlib.ChemicalEngineering.BubbleDewPoint.modelAssumptions_nonempty
- Chemlib.ChemicalEngineering.BubbleDewPoint.component_balance
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_equation
- Chemlib.ChemicalEngineering.BubbleDewPoint.liquid_fraction
- Chemlib.ChemicalEngineering.BubbleDewPoint.dew_equation
- Chemlib.ChemicalEngineering.BubbleDewPoint.distribution_ratio
- Chemlib.ChemicalEngineering.BubbleDewPoint.relative_volatility
- Chemlib.ChemicalEngineering.BubbleDewPoint.binary_bubble_pressure
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_pressure_strictMono
- Chemlib.ChemicalEngineering.BubbleDewPoint.light_enrichment
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_pressure_temperature_strictMono
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_unique
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_strictAntiOn
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_heavy_strictMonoOn
- Chemlib.ChemicalEngineering.BubbleDewPoint.dew_pressure_le_bubble_pressure
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_le_dew_temperature
- Chemlib.ChemicalEngineering.BubbleDewPoint.modelAssumptions_of_chemicalPotential
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_dew_of_chemicalPotential
- Chemlib.ChemicalEngineering.BubbleDewPoint.isIdealVLEFromChemicalPotential_witness
```

### `SA-M5-W19-DetailedBalance-v4` (Chemlib/Dynamics/DetailedBalance.lean)

```yaml
record_id: SA-M5-W19-DetailedBalance-v4
audit_kind: catalog_entry
entry_id: M5-W19-DetailedBalance
module: Chemlib/Dynamics/DetailedBalance.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (19
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite-state continuous-time Markov chains with pairwise detailed-balance rates; convergence and positive
  spectral-gap results require irreducibility and a positive normalized stationary distribution, excluding
  disconnected closed classes and infinite state spaces.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 19
audited_declarations:
- Chemlib.Dynamics.DetailedBalance.density_action
- Chemlib.Dynamics.DetailedBalance.detailedBalance_stationary
- Chemlib.Dynamics.DetailedBalance.selfAdjoint
- Chemlib.Dynamics.DetailedBalance.dirichlet_identity
- Chemlib.Dynamics.DetailedBalance.negative_semidefinite
- Chemlib.Dynamics.DetailedBalance.kernel_iff_constant
- Chemlib.Dynamics.DetailedBalance.stationary_unique
- Chemlib.Dynamics.DetailedBalance.path_balance
- Chemlib.Dynamics.DetailedBalance.detailedBalance_cycleCriterion
- Chemlib.Dynamics.DetailedBalance.path_ratio_independent
- Chemlib.Dynamics.DetailedBalance.cycleCriterion_iff_exists
- Chemlib.Dynamics.DetailedBalance.stationary_detailedBalance_of_cycleCriterion
- Chemlib.Dynamics.DetailedBalance.selfAdjoint_iff
- Chemlib.Dynamics.DetailedBalance.transition_rowStochastic
- Chemlib.Dynamics.DetailedBalance.spectral_decomposition
- Chemlib.Dynamics.DetailedBalance.spectrum_real_nonpositive
- Chemlib.Dynamics.DetailedBalance.positive_spectral_gap
- Chemlib.Dynamics.DetailedBalance.transition_tendsto
- Chemlib.Dynamics.DetailedBalance.modelAssumptions_nonempty
```

### `SA-M5-W19-IsingChain-v3` (Chemlib/StatisticalMechanics/IsingChain.lean)

```yaml
record_id: SA-M5-W19-IsingChain-v3
audit_kind: catalog_entry
entry_id: M5-W19-IsingChain
module: Chemlib/StatisticalMechanics/IsingChain.lean
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 18
audited_declarations:
- Chemlib.StatisticalMechanics.IsingChain.model_nonempty
- Chemlib.StatisticalMechanics.IsingChain.configuration_count
- Chemlib.StatisticalMechanics.IsingChain.partition_energy_shells
- Chemlib.StatisticalMechanics.IsingChain.pinned_sum
- Chemlib.StatisticalMechanics.IsingChain.partition_trace
- Chemlib.StatisticalMechanics.IsingChain.spectral_gap
- Chemlib.StatisticalMechanics.IsingChain.trace_powers
- Chemlib.StatisticalMechanics.IsingChain.partition_eigenvalues
- Chemlib.StatisticalMechanics.IsingChain.characteristic_roots
- Chemlib.StatisticalMechanics.IsingChain.free_energy_limit
- Chemlib.StatisticalMechanics.IsingChain.correlation_configuration_sum
- Chemlib.StatisticalMechanics.IsingChain.finite_correlation
- Chemlib.StatisticalMechanics.IsingChain.bulk_correlation
- Chemlib.StatisticalMechanics.IsingChain.correlation_decay
- Chemlib.StatisticalMechanics.IsingChain.correlation_length
- Chemlib.StatisticalMechanics.IsingChain.free_energy_analytic
- Chemlib.StatisticalMechanics.IsingChain.zero_field_temperature_analytic
- Chemlib.StatisticalMechanics.IsingChain.spontaneous_magnetization
```

### `SA-M5-W19-AdjacencySpectrum-v3` (Chemlib/Structure/AdjacencySpectrum.lean)

```yaml
record_id: SA-M5-W19-AdjacencySpectrum-v3
audit_kind: catalog_entry
entry_id: M5-W19-AdjacencySpectrum
module: Chemlib/Structure/AdjacencySpectrum.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_transitive_closure_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_256k: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite simple undirected graph with unit edge weights; connectivity and bipartiteness are explicit hypotheses
  where used, while multiple bond orders and heteroatom weights lie outside the model.
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 21
audited_declarations:
- Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian
- Chemlib.Structure.AdjacencySpectrum.rayleigh_one
- Chemlib.Structure.AdjacencySpectrum.adjacency_irreducible
- Chemlib.Structure.AdjacencySpectrum.radius_mem_spectrum
- Chemlib.Structure.AdjacencySpectrum.norm_eigenvalue_le_radius
- Chemlib.Structure.AdjacencySpectrum.radius_le_maxDegree
- Chemlib.Structure.AdjacencySpectrum.norm_eigenvalue_le_maxDegree
- Chemlib.Structure.AdjacencySpectrum.radius_eq_maxDegree_iff
- Chemlib.Structure.AdjacencySpectrum.maxDegree_mem_spectrum_iff
- Chemlib.Structure.AdjacencySpectrum.rayleigh_le_radius
- Chemlib.Structure.AdjacencySpectrum.rayleigh_eq_radius_iff
- Chemlib.Structure.AdjacencySpectrum.averageDegree_le_radius
- Chemlib.Structure.AdjacencySpectrum.averageDegree_lt_radius_of_nonregular
- Chemlib.Structure.AdjacencySpectrum.bipartite_of_neg_radius_mem_spectrum
- Chemlib.Structure.AdjacencySpectrum.exists_sign_conjugation
- Chemlib.Structure.AdjacencySpectrum.roots_symmetric_of_bipartite
- Chemlib.Structure.AdjacencySpectrum.bipartite_iff_symmetric_spectrum
- Chemlib.Structure.AdjacencySpectrum.even_closed_walk_of_neg_radius_mem_spectrum
- Chemlib.Structure.AdjacencySpectrum.sum_eigenvalues_eq_zero
- Chemlib.Structure.AdjacencySpectrum.sum_sq_eigenvalues_eq_trace_sq
- Chemlib.Structure.AdjacencySpectrum.trace_sq_eq_twice_card_edges
```

### `SA-M5-W19-SymmetricMonoidalNetworks-v5` (Chemlib/Composition/SymmetricMonoidalNetworks.lean)

```yaml
record_id: SA-M5-W19-SymmetricMonoidalNetworks-v5
audit_kind: catalog_entry
entry_id: M5-W19-SymmetricMonoidalNetworks
module: Chemlib/Composition/SymmetricMonoidalNetworks.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (27 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 27
audited_declarations:
- Chemlib.Composition.SymmetricMonoidalNetworks.ofNetwork_iso
- Chemlib.Composition.SymmetricMonoidalNetworks.multiplication_assoc
- Chemlib.Composition.SymmetricMonoidalNetworks.multiplication_left_unit
- Chemlib.Composition.SymmetricMonoidalNetworks.multiplication_right_unit
- Chemlib.Composition.SymmetricMonoidalNetworks.multiplication_comm
- Chemlib.Composition.SymmetricMonoidalNetworks.comultiplication_assoc
- Chemlib.Composition.SymmetricMonoidalNetworks.comultiplication_left_counit
- Chemlib.Composition.SymmetricMonoidalNetworks.comultiplication_right_counit
- Chemlib.Composition.SymmetricMonoidalNetworks.comultiplication_comm
- Chemlib.Composition.SymmetricMonoidalNetworks.special
- Chemlib.Composition.SymmetricMonoidalNetworks.frobenius_left
- Chemlib.Composition.SymmetricMonoidalNetworks.frobenius_right
- Chemlib.Composition.SymmetricMonoidalNetworks.arrow_eq_iff
- Chemlib.Composition.SymmetricMonoidalNetworks.ofNetwork_comp
- Chemlib.Composition.SymmetricMonoidalNetworks.ofNetwork_identity
- Chemlib.Composition.SymmetricMonoidalNetworks.ofNetwork_tensor
- Chemlib.Composition.SymmetricMonoidalNetworks.pentagon
- Chemlib.Composition.SymmetricMonoidalNetworks.triangle
- Chemlib.Composition.SymmetricMonoidalNetworks.hexagon_forward
- Chemlib.Composition.SymmetricMonoidalNetworks.hexagon_reverse
- Chemlib.Composition.SymmetricMonoidalNetworks.symmetry
- Chemlib.Composition.SymmetricMonoidalNetworks.multiplication_tensor
- Chemlib.Composition.SymmetricMonoidalNetworks.comultiplication_tensor
- Chemlib.Composition.SymmetricMonoidalNetworks.unit_tensor
- Chemlib.Composition.SymmetricMonoidalNetworks.counit_tensor
- Chemlib.Composition.SymmetricMonoidalNetworks.unit_empty
- Chemlib.Composition.SymmetricMonoidalNetworks.counit_empty
```

### `SA-M5-W19-PlaceInvariants-v5` (Chemlib/Composition/PlaceInvariants.lean)

```yaml
record_id: SA-M5-W19-PlaceInvariants-v5
audit_kind: catalog_entry
entry_id: M5-W19-PlaceInvariants
module: Chemlib/Composition/PlaceInvariants.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/PlaceInvariants.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (12 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 12
audited_declarations:
- Chemlib.Composition.PlaceInvariants.isLeftKernel_intCast_iff
- Chemlib.Composition.PlaceInvariants.weightedMass_fire_change
- Chemlib.Composition.PlaceInvariants.weightedMass_fire
- Chemlib.Composition.PlaceInvariants.weightedMass_fires
- Chemlib.Composition.PlaceInvariants.weightedMass_reachable
- Chemlib.Composition.PlaceInvariants.IsPSemiflow.conserved
- Chemlib.Composition.PlaceInvariants.isLeftKernel_iff_conserved
- Chemlib.Composition.PlaceInvariants.conservationSpace_eq_ker
- Chemlib.Composition.PlaceInvariants.finrank_conservationSpace_add_rank
- Chemlib.Composition.PlaceInvariants.conservative_iff_positive_leftKernel
- Chemlib.Composition.PlaceInvariants.reachable_place_le
- Chemlib.Composition.PlaceInvariants.IsConservative.structurallyBounded
```

### `SA-M5-W19-ReversibleFirstOrder-v4` (Chemlib/Kinetics/ReversibleFirstOrder.lean)

```yaml
record_id: SA-M5-W19-ReversibleFirstOrder-v4
audit_kind: catalog_entry
entry_id: M5-W19-ReversibleFirstOrder
module: Chemlib/Kinetics/ReversibleFirstOrder.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (13
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ideal two-species interconversion in a closed, isothermal, constant-volume system with concentration-based
  equilibrium ratio; nonnegativity is guaranteed for nonnegative initial concentrations and nonnegative
  time.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 13
audited_declarations:
- Chemlib.Kinetics.ReversibleFirstOrder.total_conserved
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_iff_derivatives_zero
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_iff
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_existsUnique
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_ratio
- Chemlib.Kinetics.ReversibleFirstOrder.integrating_factor_hasDerivAt
- Chemlib.Kinetics.ReversibleFirstOrder.deviation_decay
- Chemlib.Kinetics.ReversibleFirstOrder.solution_existsUnique
- Chemlib.Kinetics.ReversibleFirstOrder.concentrations_nonneg
- Chemlib.Kinetics.ReversibleFirstOrder.concentrations_tendsto_equilibrium
- Chemlib.Kinetics.ReversibleFirstOrder.relaxation_rate_bound
- Chemlib.Kinetics.ReversibleFirstOrder.relaxation_time_bound
- Chemlib.Kinetics.ReversibleFirstOrder.modelAssumptions_nonempty
```

### `SA-M5-W20-GibbsHelmholtz-v2` (Chemlib/Thermodynamics/GibbsHelmholtz.lean)

```yaml
record_id: SA-M5-W20-GibbsHelmholtz-v2
audit_kind: catalog_entry
entry_id: M5-W20-GibbsHelmholtz
module: Chemlib/Thermodynamics/GibbsHelmholtz.lean
watched_files:
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 12
audited_declarations:
- Chemlib.Thermodynamics.GibbsHelmholtz.legendre_identities
- Chemlib.Thermodynamics.GibbsHelmholtz.enthalpyTP_eq_enthalpy
- Chemlib.Thermodynamics.GibbsHelmholtz.gibbs_coordinate_derivatives
- Chemlib.Thermodynamics.GibbsHelmholtz.helmholtz_temperature_derivative
- Chemlib.Thermodynamics.GibbsHelmholtz.gibbs_div_temperature
- Chemlib.Thermodynamics.GibbsHelmholtz.helmholtz_div_temperature
- Chemlib.Thermodynamics.GibbsHelmholtz.gibbs_inverse_temperature
- Chemlib.Thermodynamics.GibbsHelmholtz.helmholtz_inverse_temperature
- Chemlib.Thermodynamics.GibbsHelmholtz.reaction_gibbs_div_temperature
- Chemlib.Thermodynamics.GibbsHelmholtz.van_t_hoff
- Chemlib.Thermodynamics.GibbsHelmholtz.gibbs_integrated
- Chemlib.Thermodynamics.GibbsHelmholtz.quadratic_energy_example
```

### `SA-M5-W20-TInvariants-v4` (Chemlib/Composition/TInvariants.lean)

```yaml
record_id: SA-M5-W20-TInvariants-v4
audit_kind: catalog_entry
entry_id: M5-W20-TInvariants
module: Chemlib/Composition/TInvariants.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/TInvariants.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (11 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 11
audited_declarations:
- Chemlib.Composition.TInvariants.mem_integerKernel_iff
- Chemlib.Composition.TInvariants.stateEquation
- Chemlib.Composition.TInvariants.reachable_stateEquation
- Chemlib.Composition.TInvariants.cycle_isTInvariant
- Chemlib.Composition.TInvariants.parikh_firingWord
- Chemlib.Composition.TInvariants.fires_from_input
- Chemlib.Composition.TInvariants.fires_firingWord_of_invariant
- Chemlib.Composition.TInvariants.cyclicallyRealizable_iff
- Chemlib.Composition.TInvariants.isTSemiflow_iff_nonempty_cycle
- Chemlib.Composition.TInvariants.consistent_iff_positive_integer_kernel
- Chemlib.Composition.TInvariants.consistent_iff_positive_rational_kernel
```

### `SA-M5-W20-GaussianIntegrals-v5` (Chemlib/QuantumChemistry/GaussianIntegrals.lean)

```yaml
record_id: SA-M5-W20-GaussianIntegrals-v5
audit_kind: catalog_entry
entry_id: M5-W20-GaussianIntegrals
module: Chemlib/QuantumChemistry/GaussianIntegrals.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (30
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 30
audited_declarations:
- Chemlib.QuantumChemistry.GaussianIntegrals.distanceSq_eq_norm_sq
- Chemlib.QuantumChemistry.GaussianIntegrals.gaussian_product_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.gaussian_product_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_cartesian
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_zero
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_odd
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_recurrence
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_even
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_recurrence
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_pos
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_le
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_one_center
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_eq_closed
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_closed_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_closed_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_ss_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_sp_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_ps_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_pp_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_ss_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_sp_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_pp_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.g3D_memLp
- Chemlib.QuantumChemistry.GaussianIntegrals.slater_amplitude_closed
- Chemlib.QuantumChemistry.GaussianIntegrals.modelAssumptions_nonempty
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero_order_gaussian
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero_order_bounds
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_hasSum
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero_order_asymptotic
```

### `SA-M5-W21-TermSymbols-v3` (Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean)

```yaml
record_id: SA-M5-W21-TermSymbols-v3
audit_kind: catalog_entry
entry_id: M5-W21-TermSymbols
module: Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 20
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.mem_allowedTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.card_allowedTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.sum_magneticSublevels
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_lt_iff
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_strictTotalOrder
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_lessThanHalf
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_moreThanHalf
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_lowestTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_highestTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pTwo_ground
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pThree_ground
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.dTwo_ground
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pTwo_microstates
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pThree_microstates
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.dTwo_microstates
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.totalCasimir_expansion
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.spinOrbitEnergy_eigenstate
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.lande_interval
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.spinOrbit_barycenter
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.ionizationThreshold_centroid
```

### `SA-M5-W21-FluorescenceAnisotropy-v7` (Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean)

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v7
audit_kind: catalog_entry
entry_id: M5-W21-FluorescenceAnisotropy
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 478690f883468403f84294a74f7c709c355fa816
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (23 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 478690f883468403f84294a74f7c709c355fa816
  generating_model_family: google
audited_declarations_count: 23
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.anisotropy_eq_zero_iff
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.anisotropy_bounds
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.azimuth_cos_sq_mean
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.azimuth_projection_mean
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.parallel_polar_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.perpendicular_polar_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.collinear_anisotropy
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.parallelEmission_eq
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.soleillet_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.limitingAnisotropy_zero_angle
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.limitingAnisotropy_right_angle
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.limitingAnisotropy_magic_angle
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.intensity_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.weighted_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.perrin_equation
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
```

### `SA-M5-W25-ThermalDesorption-v6` (Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean)

```yaml
record_id: SA-M5-W25-ThermalDesorption-v6
audit_kind: catalog_entry
entry_id: M5-W25-ThermalDesorption
module: Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (38 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- formalization.yaml notes for M5-W25-ThermalDesorption still state that second-order recombinative desorption
  is excluded, whereas the module and registered declaration set include six proved second-order recombinative
  desorption theorems.
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 38
audited_declarations:
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.arrhenius_continuousOn_Ioi
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionIntegral_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_eq_redhead_form
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_pos
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_linear_in_initial
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_initial
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.tpd_ode
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.tpdTraj_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.tpd_isGlobalForwardSolution
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_proportional
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_slope_zero
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_condition
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_condition_independent_of_initialCoverage
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_continuousOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_exists
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_exists_unique
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_peakFn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictMonoOn_energy
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_heatingRate
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_energy
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictAnti_preExp
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_bellShaped
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_isStrictMax
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.firstOrder_inflection_iff
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.kissinger_line
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.redhead_error_bound
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondCoverage_initial
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_tpd_ode
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_condition
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictAnti_initialCoverage
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictMax
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_exists_unique
```

### `SA-M5-W26-ChemicalEquilibrium-v4` (Chemlib/Thermodynamics/ChemicalEquilibrium.lean)

```yaml
record_id: SA-M5-W26-ChemicalEquilibrium-v4
audit_kind: catalog_entry
entry_id: M5-W26-ChemicalEquilibrium
module: Chemlib/Thermodynamics/ChemicalEquilibrium.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 36
audited_declarations:
- Chemlib.Thermodynamics.ChemicalEquilibrium.reactionQuotient_pos
- Chemlib.Thermodynamics.ChemicalEquilibrium.log_reactionQuotient
- Chemlib.Thermodynamics.ChemicalEquilibrium.reactionGibbs_eq
- Chemlib.Thermodynamics.ChemicalEquilibrium.equilibriumConstant_pos
- Chemlib.Thermodynamics.ChemicalEquilibrium.log_equilibriumConstant
- Chemlib.Thermodynamics.ChemicalEquilibrium.standardReactionGibbs_eq_neg_RT_mul_log_K
- Chemlib.Thermodynamics.ChemicalEquilibrium.reactionGibbs_eq_RT_mul_log_ratio
- Chemlib.Thermodynamics.ChemicalEquilibrium.reactionGibbs_eq_zero_iff
- Chemlib.Thermodynamics.ChemicalEquilibrium.reactionGibbs_neg_iff
- Chemlib.Thermodynamics.ChemicalEquilibrium.reactionGibbs_pos_iff
- Chemlib.Thermodynamics.ChemicalEquilibrium.vanTHoff
- Chemlib.Thermodynamics.ChemicalEquilibrium.vanTHoff_pos
- Chemlib.Thermodynamics.ChemicalEquilibrium.hasDerivAt_moles
- Chemlib.Thermodynamics.ChemicalEquilibrium.hasDerivAt_totalMoles
- Chemlib.Thermodynamics.ChemicalEquilibrium.hasDerivAt_gibbsTerm
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_first_deriv
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_duhem
- Chemlib.Thermodynamics.ChemicalEquilibrium.deriv_eq_reactionGibbs
- Chemlib.Thermodynamics.ChemicalEquilibrium.extent_mass_action
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_second_deriv
- Chemlib.Thermodynamics.ChemicalEquilibrium.deriv_deriv_gibbsExtent
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_second_deriv_nonneg
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_second_deriv_pos
- Chemlib.Thermodynamics.ChemicalEquilibrium.extent_deriv_strictMonoOn
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_strictConvexOn
- Chemlib.Thermodynamics.ChemicalEquilibrium.strict_min_of_deriv_strictMonoOn
- Chemlib.Thermodynamics.ChemicalEquilibrium.gibbs_strict_global_min
- Chemlib.Thermodynamics.ChemicalEquilibrium.feasible_extent_interval
- Chemlib.Thermodynamics.ChemicalEquilibrium.extent_boundary_limits
- Chemlib.Thermodynamics.ChemicalEquilibrium.equilibrium_exists_unique
- Chemlib.Thermodynamics.ChemicalEquilibrium.isomerization_equilibrium
- Chemlib.Thermodynamics.ChemicalEquilibrium.isomerization_minimum
- Chemlib.Thermodynamics.ChemicalEquilibrium.networkGibbs_fderiv
- Chemlib.Thermodynamics.ChemicalEquilibrium.network_stationary_iff_mass_action
- Chemlib.Thermodynamics.ChemicalEquilibrium.nonideal_gibbs_strictConvexOn
- Chemlib.Thermodynamics.ChemicalEquilibrium.nonideal_equilibrium_exists_unique
```

### `SA-M5-W26-SachsTheorem-v3` (Chemlib/Structure/SachsTheorem.lean)

```yaml
record_id: SA-M5-W26-SachsTheorem-v3
audit_kind: catalog_entry
entry_id: M5-W26-SachsTheorem
module: Chemlib/Structure/SachsTheorem.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_transitive_closure_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_256k: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 41
audited_declarations:
- Chemlib.Structure.SachsTheorem.charPoly_monic
- Chemlib.Structure.SachsTheorem.charPoly_natDegree
- Chemlib.Structure.SachsTheorem.sachs_coeff_eq_sum_principalMinor
- Chemlib.Structure.SachsTheorem.principalMinor_eq_leibniz
- Chemlib.Structure.SachsTheorem.leibniz_fixedPoint_term_zero
- Chemlib.Structure.SachsTheorem.sign_eq_of_fixedPointFree
- Chemlib.Structure.SachsTheorem.components_card
- Chemlib.Structure.SachsTheorem.mem_sachsFigures_iff
- Chemlib.Structure.SachsTheorem.directions_card_of_cycle
- Chemlib.Structure.SachsTheorem.orientation_count
- Chemlib.Structure.SachsTheorem.orientation_fiber_card
- Chemlib.Structure.SachsTheorem.signed_det_eq_oriented
- Chemlib.Structure.SachsTheorem.signed_det_eq_figures
- Chemlib.Structure.SachsTheorem.sachs_coeff
- Chemlib.Structure.SachsTheorem.sachsPolynomial_eq_charPoly
- Chemlib.Structure.SachsTheorem.cycleCount_zero_iff_square
- Chemlib.Structure.SachsTheorem.perfect_matching_count
- Chemlib.Structure.SachsTheorem.acyclic_figure
- Chemlib.Structure.SachsTheorem.forest_coeff_even
- Chemlib.Structure.SachsTheorem.forest_coeff_odd
- Chemlib.Structure.SachsTheorem.constant_coeff_eq_det_neg
- Chemlib.Structure.SachsTheorem.det_neg_eq_perfect_matchings_add_cycles
- Chemlib.Structure.SachsTheorem.forest_det_neg_eq_perfect_matchings
- Chemlib.Structure.SachsTheorem.coeff_leading_eq_one
- Chemlib.Structure.SachsTheorem.coeff_sub_one_eq_zero
- Chemlib.Structure.SachsTheorem.coeff_sub_two_eq_neg_card_edges
- Chemlib.Structure.SachsTheorem.coeff_sub_three_eq_neg_twice_triangles
- Chemlib.Structure.SachsTheorem.charpoly_neg_eq
- Chemlib.Structure.SachsTheorem.bipartite_coeff_odd_eq_zero
- Chemlib.Structure.SachsTheorem.bipartite_roots_symmetric
- Chemlib.Structure.SachsTheorem.triangle_charPoly
- Chemlib.Structure.SachsTheorem.butadiene_charPoly
- Chemlib.Structure.SachsTheorem.cyclobutadiene_charPoly
- Chemlib.Structure.SachsTheorem.benzene_charPoly
- Chemlib.Structure.SachsTheorem.benzene_perfect_matchings
- Chemlib.Structure.SachsTheorem.integral_sq_div_sq_add_sq
- Chemlib.Structure.SachsTheorem.integrable_sq_div_sq_add_sq
- Chemlib.Structure.SachsTheorem.coulson_integral_identity
- Chemlib.Structure.SachsTheorem.coulson_summand_re
- Chemlib.Structure.SachsTheorem.coulson_logDeriv_re
- Chemlib.Structure.SachsTheorem.coulson_integral_sachsPolynomial
```

### `SA-M5-W27-EquilibriumFromKinetics-v7` (Chemlib/Kinetics/EquilibriumFromKinetics.lean)

```yaml
record_id: SA-M5-W27-EquilibriumFromKinetics-v7
audit_kind: catalog_entry
entry_id: M5-W27-EquilibriumFromKinetics
module: Chemlib/Kinetics/EquilibriumFromKinetics.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (11
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Elementary mass-action steps at fixed temperature with positive forward and reverse rate constants and
  concentration-based ideal activities; non-ideal activity corrections and unconstrained composite mechanisms
  are excluded.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 11
audited_declarations:
- Chemlib.Kinetics.EquilibriumFromKinetics.detailed_balance_iff_quotient
- Chemlib.Kinetics.EquilibriumFromKinetics.gibbs_at_detailed_balance
- Chemlib.Kinetics.EquilibriumFromKinetics.zero_gibbs_iff_detailed_balance
- Chemlib.Kinetics.EquilibriumFromKinetics.gibbs_sign_trichotomy
- Chemlib.Kinetics.EquilibriumFromKinetics.reversal
- Chemlib.Kinetics.EquilibriumFromKinetics.composite_quotient
- Chemlib.Kinetics.EquilibriumFromKinetics.composite_equilibrium
- Chemlib.Kinetics.EquilibriumFromKinetics.wegscheider_lewis
- Chemlib.Kinetics.EquilibriumFromKinetics.triangle_detailed_balance_iff
- Chemlib.Kinetics.EquilibriumFromKinetics.first_order_balance_decay
- Chemlib.Kinetics.EquilibriumFromKinetics.first_order_ratio_tendsto
```

### `SA-M5-W27-FlashCalculation-v6` (Chemlib/ChemicalEngineering/FlashCalculation.lean)

```yaml
record_id: SA-M5-W27-FlashCalculation-v6
audit_kind: catalog_entry
entry_id: M5-W27-FlashCalculation
module: Chemlib/ChemicalEngineering/FlashCalculation.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/FlashCalculation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 22
audited_declarations:
- Chemlib.ChemicalEngineering.FlashCalculation.mem_poleFreeInterval_iff
- Chemlib.ChemicalEngineering.FlashCalculation.poleFreeInterval_isOpen
- Chemlib.ChemicalEngineering.FlashCalculation.poleFreeInterval_convex
- Chemlib.ChemicalEngineering.FlashCalculation.unitInterval_subset_poleFreeInterval
- Chemlib.ChemicalEngineering.FlashCalculation.component_balance_iff
- Chemlib.ChemicalEngineering.FlashCalculation.phase_normalization_iff
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_hasDerivAt
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_deriv_neg
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_strictAntiOn
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_zero
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_one
- Chemlib.ChemicalEngineering.FlashCalculation.bubble_dew_endpoint_roots
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_eq_zero_of_unit_ratios
- Chemlib.ChemicalEngineering.FlashCalculation.unique_closed_root_iff
- Chemlib.ChemicalEngineering.FlashCalculation.unique_interior_root_iff
- Chemlib.ChemicalEngineering.FlashCalculation.binary_root_iff
- Chemlib.ChemicalEngineering.FlashCalculation.binaryVaporFraction_strictMono
- Chemlib.ChemicalEngineering.FlashCalculation.transferFeed_model
- Chemlib.ChemicalEngineering.FlashCalculation.transfer_residual_change
- Chemlib.ChemicalEngineering.FlashCalculation.transfer_residual_pos_at_root
- Chemlib.ChemicalEngineering.FlashCalculation.transfer_increases_vapor_fraction
- Chemlib.ChemicalEngineering.FlashCalculation.modelAssumptions_nonempty
```

### `SA-M5-W28-RelaxationStability-v5` (Chemlib/Kinetics/RelaxationStability.lean)

```yaml
record_id: SA-M5-W28-RelaxationStability-v5
audit_kind: catalog_entry
entry_id: M5-W28-RelaxationStability
module: Chemlib/Kinetics/RelaxationStability.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (23
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Spectral stability conclusions concern the linearized system about a steady state and do not establish
  global nonlinear stability; conservation laws produce zero modes so exponential relaxation acts on the
  stoichiometric compatibility tangent space.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 23
audited_declarations:
- Chemlib.Kinetics.RelaxationStability.steadyState_linearization
- Chemlib.Kinetics.RelaxationStability.linearized_stability_iff
- Chemlib.Kinetics.RelaxationStability.hurwitz_exponential_decay
- Chemlib.Kinetics.RelaxationStability.positiveEigenvalue_growth
- Chemlib.Kinetics.RelaxationStability.spectrum_iff_quadratic
- Chemlib.Kinetics.RelaxationStability.routhHurwitz_iff
- Chemlib.Kinetics.RelaxationStability.planar_attraction_iff
- Chemlib.Kinetics.RelaxationStability.frequency_pos
- Chemlib.Kinetics.RelaxationStability.oscillatory_eigenvalues
- Chemlib.Kinetics.RelaxationStability.dampedSolution_initial
- Chemlib.Kinetics.RelaxationStability.dampedSolution_hasDerivAt
- Chemlib.Kinetics.RelaxationStability.dampedSolution_eq_exponential
- Chemlib.Kinetics.RelaxationStability.dampedSolution_envelope
- Chemlib.Kinetics.RelaxationStability.oscillation_period
- Chemlib.Kinetics.RelaxationStability.dampedSolution_halfPeriods
- Chemlib.Kinetics.RelaxationStability.dampedSolution_lateZeros
- Chemlib.Kinetics.RelaxationStability.pair_production
- Chemlib.Kinetics.RelaxationStability.pair_production_hasFDerivAt
- Chemlib.Kinetics.RelaxationStability.pair_detailedBalance
- Chemlib.Kinetics.RelaxationStability.pair_stoichiometric_relaxation
- Chemlib.Kinetics.RelaxationStability.pair_fixedTotal_trajectory
- Chemlib.Kinetics.RelaxationStability.detailedBalance_dissipation
- Chemlib.Kinetics.RelaxationStability.pair_spectrum_real_nonpositive
```

### `SA-M5-W33-DetailedBalance-v7` (Chemlib/Kinetics/DetailedBalance.lean)

```yaml
record_id: SA-M5-W33-DetailedBalance-v7
audit_kind: catalog_entry
entry_id: M5-W33-DetailedBalance
module: Chemlib/Kinetics/DetailedBalance.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (22
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Detailed balance is imposed on positive concentrations for each labelled reversible channel separately,
  which for parallel channels is stronger than balance of aggregated net flux.
- The steady-state equivalence assumes an existing balanced reference state, and uniqueness holds within
  a common positive stoichiometric compatibility class.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 22
audited_declarations:
- Chemlib.Kinetics.DetailedBalance.balanced_iff_directedChannels
- Chemlib.Kinetics.DetailedBalance.velocity_eq_massActionVF
- Chemlib.Kinetics.DetailedBalance.balanced_iff_log
- Chemlib.Kinetics.DetailedBalance.logCycle_iff_potential
- Chemlib.Kinetics.DetailedBalance.logCycle_iff_productCycle
- Chemlib.Kinetics.DetailedBalance.exists_balanced_iff_productCycle
- Chemlib.Kinetics.DetailedBalance.productCycle_iff_chemicalPotential
- Chemlib.Kinetics.DetailedBalance.freeEnergy_nonneg
- Chemlib.Kinetics.DetailedBalance.dissipation_nonneg
- Chemlib.Kinetics.DetailedBalance.dissipation_eq_zero_iff
- Chemlib.Kinetics.DetailedBalance.freeEnergy_hasDerivAt
- Chemlib.Kinetics.DetailedBalance.freeEnergy_deriv_neg
- Chemlib.Kinetics.DetailedBalance.steady_iff_balanced
- Chemlib.Kinetics.DetailedBalance.balanced_unique
- Chemlib.Kinetics.DetailedBalance.steady_unique
- Chemlib.Kinetics.DetailedBalance.triangle_product_iff
- Chemlib.Kinetics.DetailedBalance.triangle_closed_walks
- Chemlib.Kinetics.DetailedBalance.triangle_consistent
- Chemlib.Kinetics.DetailedBalance.triangle_inconsistent
- Chemlib.Kinetics.DetailedBalance.logCycle_iff_potential_matrix
- Chemlib.Kinetics.DetailedBalance.channelDetailedBalance_logRatio_sum
- Chemlib.Kinetics.DetailedBalance.channelDetailedBalance_cycle_product
```

### `SA-M5-W34-VanTHoffEquation-v3` (Chemlib/Thermodynamics/VanTHoffEquation.lean)

```yaml
record_id: SA-M5-W34-VanTHoffEquation-v3
audit_kind: catalog_entry
entry_id: M5-W34-VanTHoffEquation
module: Chemlib/Thermodynamics/VanTHoffEquation.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 13
audited_declarations:
- Chemlib.Thermodynamics.VanTHoffEquation.logK_derivatives
- Chemlib.Thermodynamics.VanTHoffEquation.logK_derivatives_const
- Chemlib.Thermodynamics.VanTHoffEquation.endothermic_strictMono
- Chemlib.Thermodynamics.VanTHoffEquation.exothermic_strictAnti
- Chemlib.Thermodynamics.VanTHoffEquation.kirchhoff_integrated
- Chemlib.Thermodynamics.VanTHoffEquation.constant_enthalpy_integrated
- Chemlib.Thermodynamics.VanTHoffEquation.thermoneutral_constant
- Chemlib.Thermodynamics.VanTHoffEquation.constant_enthalpy_plot
- Chemlib.Thermodynamics.VanTHoffEquation.extent_quotient_strictMono
- Chemlib.Thermodynamics.VanTHoffEquation.thermal_equilibrium_extent
- Chemlib.Thermodynamics.VanTHoffEquation.endothermic_isomerization
- Chemlib.Thermodynamics.VanTHoffEquation.exothermic_isomerization
- Chemlib.Thermodynamics.VanTHoffEquation.modelAssumptions_nonempty
```

### `SA-M5-W34-ClapeyronEquation-v4` (Chemlib/Thermodynamics/ClapeyronEquation.lean)

```yaml
record_id: SA-M5-W34-ClapeyronEquation-v4
audit_kind: catalog_entry
entry_id: M5-W34-ClapeyronEquation
module: Chemlib/Thermodynamics/ClapeyronEquation.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 15
audited_declarations:
- Chemlib.Thermodynamics.ClapeyronEquation.gibbs_molar_properties
- Chemlib.Thermodynamics.ClapeyronEquation.clapeyron
- Chemlib.Thermodynamics.ClapeyronEquation.slope_sign_of_entropy_gain
- Chemlib.Thermodynamics.ClapeyronEquation.clausiusClapeyron
- Chemlib.Thermodynamics.ClapeyronEquation.finite_volume_correction
- Chemlib.Thermodynamics.ClapeyronEquation.exact_pressure_strictMonoOn
- Chemlib.Thermodynamics.ClapeyronEquation.vapour_pressure_strictMonoOn
- Chemlib.Thermodynamics.ClapeyronEquation.boiling_temperature_order
- Chemlib.Thermodynamics.ClapeyronEquation.integrated_log_pressure
- Chemlib.Thermodynamics.ClapeyronEquation.exponential_vapour_pressure
- Chemlib.Thermodynamics.ClapeyronEquation.inverse_temperature_line
- Chemlib.Thermodynamics.ClapeyronEquation.boiling_entropy_plot
- Chemlib.Thermodynamics.ClapeyronEquation.liquid_vapour_example
- Chemlib.Thermodynamics.ClapeyronEquation.ice_like_melting_example
- Chemlib.Thermodynamics.ClapeyronEquation.constant_latent_heat_example
```

### `SA-INFRA-Premises-v3` (Chemlib/Foundations/Premises.lean)

```yaml
record_id: SA-INFRA-Premises-v3
audit_kind: infrastructure_module
entry_id: null
module: Chemlib/Foundations/Premises.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 12
audited_declarations:
- Chemlib.Foundations.Premises.PositiveTemperature
- Chemlib.Foundations.Premises.GasConstant
- Chemlib.Foundations.Premises.BoltzmannConstant
- Chemlib.Foundations.Premises.FaradayConstant
- Chemlib.Foundations.Premises.PlanckConstant
- Chemlib.Foundations.Premises.ThermalState
- Chemlib.Foundations.Premises.positiveTemperature_nonempty
- Chemlib.Foundations.Premises.gasConstant_nonempty
- Chemlib.Foundations.Premises.boltzmannConstant_nonempty
- Chemlib.Foundations.Premises.faradayConstant_nonempty
- Chemlib.Foundations.Premises.planckConstant_nonempty
- Chemlib.Foundations.Premises.thermalState_nonempty
```

### `SA-CORE-FOUND-02-v11` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v11
audit_kind: catalog_entry
entry_id: CORE-FOUND-02
module: Chemlib/Foundations/DimensionalLaws.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (24 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 24
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.idealGas_scale_amount
- Chemlib.Foundations.DimensionalLaws.henryPressure_value
- Chemlib.Foundations.DimensionalLaws.henryPressure_strictMono_of_pos_H
- Chemlib.Foundations.DimensionalLaws.henryPressure_strictMono_of_pos_x
- Chemlib.Foundations.DimensionalLaws.molarThermalEnergy_eq_avogadro_mul_thermalEnergy
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_eq_mul_exp
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_pos
- Chemlib.Foundations.DimensionalLaws.nernstPotential_value
- Chemlib.Foundations.DimensionalLaws.nernstPotential_at_one
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particleEnergy
- Chemlib.Foundations.DimensionalLaws.molarThermalEnergy_pos
- Chemlib.Foundations.DimensionalLaws.langmuirCoverage_value
- Chemlib.Foundations.DimensionalLaws.langmuirCoverage_pos
- Chemlib.Foundations.DimensionalLaws.langmuirAdsorbed_value
- Chemlib.Foundations.DimensionalLaws.henryConstantQ_value
- Chemlib.Foundations.DimensionalLaws.henryConstantQ_pos
```

### `SA-M6-W1-ChemicalPotential-v3` (Chemlib/Thermodynamics/ChemicalPotential.lean)

```yaml
record_id: SA-M6-W1-ChemicalPotential-v3
audit_kind: catalog_entry
entry_id: M6-W1-ChemicalPotential
module: Chemlib/Thermodynamics/ChemicalPotential.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 20
audited_declarations:
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_pos
- Chemlib.Thermodynamics.ChemicalPotential.log_partitionConstant
- Chemlib.Thermodynamics.ChemicalPotential.log_activity_ratio_of_phaseEquilibrium
- Chemlib.Thermodynamics.ChemicalPotential.activity_ratio_of_phaseEquilibrium
- Chemlib.Thermodynamics.ChemicalPotential.idealGasLiquid_law
- Chemlib.Thermodynamics.ChemicalPotential.raoult_of_phaseEquilibrium
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientInt_eq_real
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio_eq_int
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio_eq_real
- Chemlib.Thermodynamics.ChemicalPotential.log_reactionQuotientInt
- Chemlib.Thermodynamics.ChemicalPotential.log_reactionQuotientNatRatio
- Chemlib.Thermodynamics.ChemicalPotential.phaseEquilibrium_witness
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotient_equivalence_witness
- Chemlib.Thermodynamics.ChemicalPotential.chemicalPotential_one
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_self
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientInt_zero
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio_same
- Chemlib.Thermodynamics.ChemicalPotential.chemicalPotential_mono_activity
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_mono_muB0
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_anti_muA0
```

### `SA-M6-W1-InterfaceKinetics-v7` (Chemlib/Electrochemistry/InterfaceKinetics.lean)

```yaml
record_id: SA-M6-W1-InterfaceKinetics-v7
audit_kind: catalog_entry
entry_id: M6-W1-InterfaceKinetics
module: Chemlib/Electrochemistry/InterfaceKinetics.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (23
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single charge-transfer step with a shared prefactor and equilibrium barrier, excluding mass-transport
  resistance, double-layer corrections, and multistep pathways.
- Linear barrier partitioning assumes a constant transfer coefficient in (0, 1); the exact Marcus reduction
  covers symmetric alpha = 1/2 self-exchange and loses global branch monotonicity in the inverted region.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 23
audited_declarations:
- Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage_pos
- Chemlib.Electrochemistry.InterfaceKinetics.nernstSlope_mul_inverseThermalVoltage
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_zero
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_strictMono
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_eq_zero_iff
- Chemlib.Electrochemistry.InterfaceKinetics.reverse_to_forward_ratio
- Chemlib.Electrochemistry.InterfaceKinetics.bv_isInterfaceKinetics
- Chemlib.Electrochemistry.InterfaceKinetics.isInterfaceKinetics_witness
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_forward_eq_bvForward
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_reverse_eq_bvReverse
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_net_eq_bvCurrent
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_electrochemical_barrier_diff
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_electrochemical_ratio
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_barrier_linearization_remainder
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_rate_eq_symmetric_bv_mul_gaussian
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_zero_apply
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_self
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_zero_barrier
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_zero_prefactor
- Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage_zero_n
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_mono_prefactor
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_anti_barrier
- Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage_mono_n
```

### `SA-M6-W1-Occupancy-v6` (Chemlib/SurfaceAndCatalysis/Occupancy.lean)

```yaml
record_id: SA-M6-W1-Occupancy-v6
audit_kind: catalog_entry
entry_id: M6-W1-Occupancy
module: Chemlib/SurfaceAndCatalysis/Occupancy.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (10 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 10
audited_declarations:
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveDenom_pos
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_pos
- Chemlib.SurfaceAndCatalysis.Occupancy.vacancy_competitiveCoverage
- Chemlib.SurfaceAndCatalysis.Occupancy.vacancy_eq_inv_denom
- Chemlib.SurfaceAndCatalysis.Occupancy.coverage_eq_competitive
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_isSiteEquilibrium
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_unit_eq_langmuir
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_bool_true_eq
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_bool_false_eq
- Chemlib.SurfaceAndCatalysis.Occupancy.isSiteEquilibrium_witness
```

### `SA-M6-W2-StoichCore-v4` (Chemlib/Kinetics/StoichCore.lean)

```yaml
record_id: SA-M6-W2-StoichCore-v4
audit_kind: catalog_entry
entry_id: M6-W2-StoichCore
module: Chemlib/Kinetics/StoichCore.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 transitive upstream dependency closure re-audit (no own-file changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed isothermal reaction network with no reservoir or electron exchange and ideal mass-action kinetics
  on the positive orthant with dimensionless activities and thermal-energy chemical potential units.
- Channel detailed balance and compatible potentials are explicit hypotheses, and parallel-channel aggregation
  can mask individual channel imbalances.
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 10
audited_declarations:
- Chemlib.Kinetics.StoichCore.rxnVec_eq_intStoich
- Chemlib.Kinetics.StoichCore.isDetailedBalanced_of_channelDetailedBalanced
- Chemlib.Kinetics.StoichCore.isComplexBalanced_of_detailedBalanced
- Chemlib.Kinetics.StoichCore.isPosEquilibrium_of_channelDetailedBalanced
- Chemlib.Kinetics.StoichCore.reversibleMassAction_vectorField_apply
- Chemlib.Kinetics.StoichCore.reversibleMassAction_flux_ratio
- Chemlib.Kinetics.StoichCore.reversibleMassAction_entropyProduction_nonneg
- Chemlib.Kinetics.StoichCore.reversibleMassAction_entropyProduction_eq_zero_iff
- Chemlib.Kinetics.StoichCore.reversibleMassAction_wegscheider_zpow
- Chemlib.Kinetics.StoichCore.stoichCore_witness
```

### `SA-M6-W3-HarmonicOscillatorEnsemble-v3` (Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean)

```yaml
record_id: SA-M6-W3-HarmonicOscillatorEnsemble-v3
audit_kind: catalog_entry
entry_id: M6-W3-HarmonicOscillatorEnsemble
module: Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 17
audited_declarations:
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitation_hasSum
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition_pos
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpe_hasSum
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpePartition_eq_exp_mul_excitation
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpePartition_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.finitePartition_tendsto_zpe
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.meanOccupation_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.log_excitationPartition_hasDerivAt
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.log_zpePartition_hasDerivAt
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpeMeanEnergy_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.meanOccupation_hasDerivAt_fluctuation
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_eq_sinh
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition_anti
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.meanExcitation_anti
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_tendsto_one
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_tendsto_zero
```

### `SA-M6-W3-PhaseCoexistence-v1` (Chemlib/Thermodynamics/PhaseCoexistence.lean)

```yaml
record_id: SA-M6-W3-PhaseCoexistence-v1
audit_kind: catalog_entry
entry_id: M6-W3-PhaseCoexistence
module: Chemlib/Thermodynamics/PhaseCoexistence.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- lake-manifest.json
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 11
audited_declarations:
- Chemlib.Thermodynamics.PhaseCoexistence.twoPhase_degreesOfFreedom
- Chemlib.Thermodynamics.PhaseCoexistence.chemicalPotential_hasDerivAt
- Chemlib.Thermodynamics.PhaseCoexistence.coexistence_tangent
- Chemlib.Thermodynamics.PhaseCoexistence.coexistence_enthalpy_jump
- Chemlib.Thermodynamics.PhaseCoexistence.zero_volume_jump_forces_zero_entropy_jump
- Chemlib.Thermodynamics.PhaseCoexistence.clapeyron_entropy_slope
- Chemlib.Thermodynamics.PhaseCoexistence.clapeyron_enthalpy_slope
- Chemlib.Thermodynamics.PhaseCoexistence.idealVapour_volume_jump
- Chemlib.Thermodynamics.PhaseCoexistence.clausiusClapeyron_pressure_hasDerivAt
- Chemlib.Thermodynamics.PhaseCoexistence.clausiusClapeyron_log_hasDerivAt
- Chemlib.Thermodynamics.PhaseCoexistence.coexistenceAt_witness
```

### `SA-M6-W3-GrandCanonical-v3` (Chemlib/StatisticalMechanics/GrandCanonical.lean)

```yaml
record_id: SA-M6-W3-GrandCanonical-v3
audit_kind: catalog_entry
entry_id: M6-W3-GrandCanonical
module: Chemlib/StatisticalMechanics/GrandCanonical.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
scope: v0.10.0 caveat elimination and generalization dual-blind re-audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4e6c6f4bbe86c459a0bca7c880b5a71cd97a9c90
audited_declarations_count: 13
audited_declarations:
- Chemlib.StatisticalMechanics.GrandCanonical.weight_nonneg
- Chemlib.StatisticalMechanics.GrandCanonical.partition_pos
- Chemlib.StatisticalMechanics.GrandCanonical.moment_hasDerivAt_curve
- Chemlib.StatisticalMechanics.GrandCanonical.moment_hasDerivAt_coord
- Chemlib.StatisticalMechanics.GrandCanonical.logPartition_hasDerivAt_coord
- Chemlib.StatisticalMechanics.GrandCanonical.covariance_eq_mean_mul_sub
- Chemlib.StatisticalMechanics.GrandCanonical.covariance_symm
- Chemlib.StatisticalMechanics.GrandCanonical.variance_nonneg
- Chemlib.StatisticalMechanics.GrandCanonical.mean_hasDerivAt_coord
- Chemlib.StatisticalMechanics.GrandCanonical.maxwell_linkage
- Chemlib.StatisticalMechanics.GrandCanonical.mean_monotone_coord
- Chemlib.StatisticalMechanics.GrandCanonical.boltzmann_specialization
- Chemlib.StatisticalMechanics.GrandCanonical.isGrandEnsemble_witness
```

### `SA-CORE-META-02-v2` (Chemlib/Meta/Attributes.lean)

```yaml
record_id: SA-CORE-META-02-v2
audit_kind: catalog_entry
entry_id: CORE-META-02
module: Chemlib/Meta/Attributes.lean
watched_files:
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab6afa1de7e95267e538dc1a90d29db25c8f94a3
scope: v0.18.0 full-module dual-blind re-audit after Attributes split into SimpSets, DimEq, and compatible
  facade (4 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab6afa1de7e95267e538dc1a90d29db25c8f94a3
  generating_model_family: openai
audited_declarations_count: 4
audited_declarations:
- Chemlib.Meta.Attributes.dim_add_sub_cancel
- Chemlib.Meta.Attributes.dim_smul_sub_self
- Chemlib.Meta.Attributes.dim_sub_self
- Chemlib.Meta.Attributes.dim_sub_add_cancel
```

### `SA-CORE-META-03-v8` (Chemlib/Meta/Positivity.lean)

```yaml
record_id: SA-CORE-META-03-v8
audit_kind: catalog_entry
entry_id: CORE-META-03
module: Chemlib/Meta/Positivity.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (20 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 20
audited_declarations:
- Chemlib.Meta.Positivity.siConstants_pos_by_positivity
- Chemlib.Meta.Positivity.quantity_exp_pos_by_positivity
- Chemlib.Meta.Positivity.quantity_abs_nonneg_by_positivity
- Chemlib.Meta.Positivity.partitionConstant_pos_by_positivity
- Chemlib.Meta.Positivity.arrhenius_pos_by_positivity
- Chemlib.Meta.Positivity.arrhenius_nonneg_by_positivity
- Chemlib.Meta.Positivity.langmuir_coverage_pos_by_positivity
- Chemlib.Meta.Positivity.langmuir_coverage_nonneg_by_positivity
- Chemlib.Meta.Positivity.langmuirK_pos_by_positivity
- Chemlib.Meta.Positivity.boltzmann_Z_and_boltz_pos_by_positivity
- Chemlib.Meta.Positivity.henryConstant_pos_by_positivity
- Chemlib.Meta.Positivity.butlerVolmer_branches_pos_by_positivity
- Chemlib.Meta.Positivity.nernstSlope_and_equilibriumConstant_pos_by_positivity
- Chemlib.Meta.Positivity.composite_chemistry_pos_by_positivity
- Chemlib.Meta.Positivity.dimScale_pos_by_positivity
- Chemlib.Meta.Positivity.partitionZ_pos_by_positivity
- Chemlib.Meta.Positivity.prob_pos_by_positivity
- Chemlib.Meta.Positivity.excitationPartition_pos_by_positivity
- Chemlib.Meta.Positivity.inverseThermalVoltage_pos_by_positivity
- Chemlib.Meta.Positivity.activatedRate_pos_by_positivity
```

### `SA-CORE-FOUND-03-v2` (Chemlib/Foundations/UnitSystems.lean)

```yaml
record_id: SA-CORE-FOUND-03-v2
audit_kind: catalog_entry
entry_id: CORE-FOUND-03
module: Chemlib/Foundations/UnitSystems.lean
watched_files:
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
scope: v09_normalization_dual_blind_refresh
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 1dca7ddc740a7833068008dd2b3d34bbebf07c96
audited_declarations_count: 27
audited_declarations:
- Chemlib.Foundations.UnitSystems.dimScale_pos
- Chemlib.Foundations.UnitSystems.dimScale_zero
- Chemlib.Foundations.UnitSystems.dimScale_base
- Chemlib.Foundations.UnitSystems.dimScale_si
- Chemlib.Foundations.UnitSystems.dimScale_add
- Chemlib.Foundations.UnitSystems.dimScale_neg
- Chemlib.Foundations.UnitSystems.dimScale_sub
- Chemlib.Foundations.UnitSystems.dimScale_smul
- Chemlib.Foundations.UnitSystems.dimScale_mul_scale
- Chemlib.Foundations.UnitSystems.dimScale_inv_scale
- Chemlib.Foundations.UnitSystems.toUnits_ofUnits
- Chemlib.Foundations.UnitSystems.ofUnits_toUnits
- Chemlib.Foundations.UnitSystems.toUnits_si
- Chemlib.Foundations.UnitSystems.toUnits_cast
- Chemlib.Foundations.UnitSystems.toUnits_add
- Chemlib.Foundations.UnitSystems.toUnits_smul
- Chemlib.Foundations.UnitSystems.toUnits_mul
- Chemlib.Foundations.UnitSystems.toUnits_div
- Chemlib.Foundations.UnitSystems.toUnits_strictMono
- Chemlib.Foundations.UnitSystems.hasDerivAt_toUnits
- Chemlib.Foundations.UnitSystems.intervalIntegral_toUnits
- Chemlib.Foundations.UnitSystems.eV_mul_avogadro_eq_faraday
- Chemlib.Foundations.UnitSystems.atomicUnitScale_energy
- Chemlib.Foundations.UnitSystems.atomicUnitScale_charge
- Chemlib.Foundations.UnitSystems.atomicUnitScale_boltzmann
- Chemlib.Foundations.UnitSystems.unitScale_nonempty
- Chemlib.Foundations.UnitSystems.toUnits_le_toUnits
```

### `SA-CORE-META-04-v7` (Chemlib/Meta/Automation.lean)

```yaml
record_id: SA-CORE-META-04-v7
audit_kind: catalog_entry
entry_id: CORE-META-04
module: Chemlib/Meta/Automation.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Automation.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/Tactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (6 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 6
audited_declarations:
- Chemlib.Meta.Automation.scaledHenryConstant_pos
- Chemlib.Meta.Automation.adsorptionLoading_dimension
- Chemlib.Meta.Automation.activatedArrhenius_mono
- Chemlib.Meta.Automation.henryPressure_si
- Chemlib.Meta.Automation.weightedActivatedRate_pos
- Chemlib.Meta.Automation.activatedArrhenius_zero_barriers
```

### `SA-CORE-STATMECH-01-v3` (Chemlib/StatisticalMechanics/EnsembleCore.lean)

```yaml
record_id: SA-CORE-STATMECH-01-v3
audit_kind: catalog_entry
entry_id: CORE-STATMECH-01
module: Chemlib/StatisticalMechanics/EnsembleCore.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
scope: v0.11.0 heatCapacity docstring clarification and explicit per-particle/molar heat capacity scaling
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
audited_declarations_count: 32
audited_declarations:
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ_pos
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob_pos
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.tsum_prob_eq_one
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.energyVariance_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacity_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob_ratio_eq_exp
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.energyVariance_eq_secondMoment_sub_sq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.freeEnergy_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.energyVariance_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacity_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ_prod
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.freeEnergy_prod
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.meanEnergy_prod
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_partitionZ_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_prob_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_meanEnergy_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_varE_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_freeEnergy_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_heatCapacity_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofHarmonicOscillator_partitionZ_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofHarmonicOscillator_meanEnergy_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionConstant_of_freeEnergy_diff
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.phaseEquilibrium_activity_ratio_eq_partitionZ_ratio
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.summableEnsemble_nonempty
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.freeEnergy_physical
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityPerParticle_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityMolar_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityMolar_eq_mul_perParticle
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityPerParticle_eq_div_sq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityMolar_eq_div_sq
```

### `SA-CORE-STRUCT-01-v5` (Chemlib/Structure/ChemicalGraph.lean)

```yaml
record_id: SA-CORE-STRUCT-01-v5
audit_kind: catalog_entry
entry_id: CORE-STRUCT-01
module: Chemlib/Structure/ChemicalGraph.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (14 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 14
audited_declarations:
- Chemlib.Structure.ChemicalGraph.sum_composition_eq_card
- Chemlib.Structure.ChemicalGraph.totalBondOrder_ge_degree
- Chemlib.Structure.ChemicalGraph.bondOrder_handshaking
- Chemlib.Structure.ChemicalGraph.sum_totalBondOrder_even
- Chemlib.Structure.ChemicalGraph.totalBondSum_eq_card_add_excess
- Chemlib.Structure.ChemicalGraph.nitrogen_rule_labeled
- Chemlib.Structure.ChemicalGraph.twice_dbe_labeled
- Chemlib.Structure.ChemicalGraph.stoichSubspace_eq_castReal_intStoich
- Chemlib.Structure.ChemicalGraph.elementBalanced_of_species_iff
- Chemlib.Structure.ChemicalGraph.element_conservation_on_stoichCore
- Chemlib.Structure.ChemicalGraph.charge_conservation_on_compatClass
- Chemlib.Structure.ChemicalGraph.waterGraph_composition
- Chemlib.Structure.ChemicalGraph.waterGraph_valence_exact
- Chemlib.Structure.ChemicalGraph.labeledMolecularGraph_nonempty
```

### `SA-CORE-STRUCT-02-v1` (Chemlib/Structure/TetrahedralChirality.lean)

```yaml
record_id: SA-CORE-STRUCT-02-v1
audit_kind: catalog_entry
entry_id: CORE-STRUCT-02
module: Chemlib/Structure/TetrahedralChirality.lean
watched_files:
- Chemlib/Structure/TetrahedralChirality.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- achiral_of_duplicate_ligand_label proves existence of a label-preserving odd permutation flipping determinant
  orientation, characterizing combinatorial achirality on an ideal tetrahedral site rather than constructing
  an ambient spatial reflection for arbitrary distorted geometries.
- chiralSign records signed oriented tetrahedral volume (positive, negative, or zero) and does not assign
  IUPAC CIP R/S priorities.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 12
audited_declarations:
- Chemlib.Structure.TetrahedralChirality.orient_perm
- Chemlib.Structure.TetrahedralChirality.orient_eq_diffDet
- Chemlib.Structure.TetrahedralChirality.orient_reflection
- Chemlib.Structure.TetrahedralChirality.orient_perm_iff_even
- Chemlib.Structure.TetrahedralChirality.chiralSign_wellDefined
- Chemlib.Structure.TetrahedralChirality.chiralSign_swap
- Chemlib.Structure.TetrahedralChirality.achiral_even_is_planar
- Chemlib.Structure.TetrahedralChirality.orient_eq_zero_of_affine_dependent
- Chemlib.Structure.TetrahedralChirality.orbit_stabilizer_general
- Chemlib.Structure.TetrahedralChirality.orbit_stabilizer_label_preserving
- Chemlib.Structure.TetrahedralChirality.achiral_of_duplicate_ligand_label
- Chemlib.Structure.TetrahedralChirality.regularTetrahedron_orient_ne_zero
```

### `SA-M5-W19-GaussianChainSpring-v2` (Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean)

```yaml
record_id: SA-M5-W19-GaussianChainSpring-v2
audit_kind: catalog_entry
entry_id: M5-W19-GaussianChainSpring
module: Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
scope: v0.11.0 explicit positive reference volume V0 entropy/free-energy and invariance theorems
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Ideal isotropic continuum Gaussian chain with the endpoint density applied for all segment counts and
  extensions; quantitative validity requires segments >> 1 and |r|/(segments * length) << 1, with no finite-extensibility
  cutoff.
- Legacy entropy and freeEnergy take the logarithm of the dimensionful Cartesian endpoint density with
  implicit numeric reference volume V0 = 1; entropyWithRefVolume and freeEnergyWithRefVolume make V0 >
  0 explicit and prove stretching work, force, and stiffness are independent of V0.
- Internal energy is extension independent, so elasticity is purely entropic and excluded-volume interactions
  are omitted.
provenance:
  independent_of_author: true
  review_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
audited_declarations_count: 25
audited_declarations:
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.modelAssumptions_nonempty
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density_pos
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.spherical_density
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density_normalized
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.gaussian_mean_square
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.gaussian_matches_chain
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.multiplicity_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.entropy_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stretching_work
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stretching_work_pos
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.freeEnergy_hasDerivAt
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_linear
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_decreases
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_temperature_hasDerivAt
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_temperature_deriv_pos
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_temperature_strictMono
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.entropyWithRefVolume_eq_add
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.entropyWithRefVolume_one
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.freeEnergyWithRefVolume_eq_sub
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stretching_work_withRefVolume
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.freeEnergyWithRefVolume_hasDerivAt
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.deriv_freeEnergyWithRefVolume
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_withRefVolume
```

### `SA-M2-KineticsBridge-v1` (Chemlib/Kinetics/StoichiometryBridge.lean)

```yaml
record_id: SA-M2-KineticsBridge-v1
audit_kind: catalog_entry
entry_id: M2-KineticsBridge
module: Chemlib/Kinetics/StoichiometryBridge.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
scope: v0.11.0 upstream promotion from FormalChem/Kinetics/StoichiometryBridge.lean (1:1 declaration set)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
audited_declarations_count: 7
audited_declarations:
- Chemlib.Kinetics.StoichiometryBridge.castReal_netStoichMatrix_col_eq_rxnVec
- Chemlib.Kinetics.StoichiometryBridge.stoichSubspace_netStoichMatrix_eq
- Chemlib.Kinetics.StoichiometryBridge.conservation_on_compatClass
- Chemlib.Kinetics.StoichiometryBridge.conservation_on_posCompatClass
- Chemlib.Kinetics.StoichiometryBridge.elementBalanced_conservation_on_compatClass
- Chemlib.Kinetics.StoichiometryBridge.rank_netStoichMatrix_eq_finrank_stoichSubspace
- Chemlib.Kinetics.StoichiometryBridge.finrank_conservationSubspace_add_stoichRank
```

### `SA-M2-ThermoBridge-v1` (Chemlib/Thermodynamics/StoichiometryBridge.lean)

```yaml
record_id: SA-M2-ThermoBridge-v1
audit_kind: catalog_entry
entry_id: M2-ThermoBridge
module: Chemlib/Thermodynamics/StoichiometryBridge.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
scope: v0.11.0 upstream promotion from FormalChem/Thermodynamics/StoichiometryBridge.lean (1:1 declaration
  set)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
audited_declarations_count: 7
audited_declarations:
- Chemlib.Thermodynamics.StoichiometryBridge.internal_mulVec_eq_blockFlux
- Chemlib.Thermodynamics.StoichiometryBridge.fullMatrix_internal_flux_eq_blockFlux
- Chemlib.Thermodynamics.StoichiometryBridge.fullMatrix_reservoir_flux_eq_blockFlux
- Chemlib.Thermodynamics.StoichiometryBridge.openSystem_full_element_conservation
- Chemlib.Thermodynamics.StoichiometryBridge.openSystem_full_element_conservation_on_compatClass
- Chemlib.Thermodynamics.StoichiometryBridge.internal_conservation_of_closed_reservoir_and_electron
- Chemlib.Thermodynamics.StoichiometryBridge.openStoichiometry_conservation_witness
```

### `SA-M5-W38-UnitsBridge-v2` (Chemlib/Foundations/UnitsBridge.lean)

```yaml
record_id: SA-M5-W38-UnitsBridge-v2
audit_kind: catalog_entry
entry_id: M5-W38-UnitsBridge
module: Chemlib/Foundations/UnitsBridge.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: fefd4cbe684888580357179465c178600d1d288a
scope: docBlame docstring completion refresh (zero type, definition, or proof changes)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: fefd4cbe684888580357179465c178600d1d288a
audited_declarations_count: 11
audited_declarations:
- Chemlib.Foundations.UnitsBridge.gasConstantOfUnits_R
- Chemlib.Foundations.UnitsBridge.boltzmannConstantOfUnits_kB
- Chemlib.Foundations.UnitsBridge.faradayConstantOfUnits_F
- Chemlib.Foundations.UnitsBridge.planckConstantOfUnits_h
- Chemlib.Foundations.UnitsBridge.thermalStateOf_T
- Chemlib.Foundations.UnitsBridge.thermalStateOf_R
- Chemlib.Foundations.UnitsBridge.thermalStateOfQuantity_value
- Chemlib.Foundations.UnitsBridge.gasConstantOfUnits_eq_avogadro_mul_boltzmann
- Chemlib.Foundations.UnitsBridge.faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge
- Chemlib.Foundations.UnitsBridge.molarEnergy_eq_avogadro_mul_molecularEnergy
- Chemlib.Foundations.UnitsBridge.gasConstant_dimension_sub_boltzmann
```

### `SA-M6-W4-OpenStoichiometryBridge-v2` (Chemlib/Kinetics/OpenStoichiometryBridge.lean)

```yaml
record_id: SA-M6-W4-OpenStoichiometryBridge-v2
audit_kind: catalog_entry
entry_id: M6-W4-OpenStoichiometryBridge
module: Chemlib/Kinetics/OpenStoichiometryBridge.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/OpenStoichiometryBridge.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (12 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 12
audited_declarations:
- Chemlib.Kinetics.OpenStoichiometryBridge.netStoichMatrix_eq_intStoich
- Chemlib.Kinetics.OpenStoichiometryBridge.netStoichMatrix_apply
- Chemlib.Kinetics.OpenStoichiometryBridge.castReal_intStoich_col_eq_rxnVec
- Chemlib.Kinetics.OpenStoichiometryBridge.toOpenStoichWithReservoir_empty
- Chemlib.Kinetics.OpenStoichiometryBridge.vectorField_eq_internal_mulVec
- Chemlib.Kinetics.OpenStoichiometryBridge.reversibleMassAction_vectorField_apply
- Chemlib.Kinetics.OpenStoichiometryBridge.full_element_conservation
- Chemlib.Kinetics.OpenStoichiometryBridge.internal_conservation_of_closed
- Chemlib.Kinetics.OpenStoichiometryBridge.toNetReaction_apply
- Chemlib.Kinetics.OpenStoichiometryBridge.petri_incidence_eq_netStoichMatrix
- Chemlib.Kinetics.OpenStoichiometryBridge.petri_netChange_eq_toNetReaction
- Chemlib.Kinetics.OpenStoichiometryBridge.openNetwork_bridge_witness
```

### `SA-M6-W4-UnitsAdapters-v2` (Chemlib/Foundations/UnitsAdapters.lean)

```yaml
record_id: SA-M6-W4-UnitsAdapters-v2
audit_kind: catalog_entry
entry_id: M6-W4-UnitsAdapters
module: Chemlib/Foundations/UnitsAdapters.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsAdapters.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: fefd4cbe684888580357179465c178600d1d288a
scope: docBlame transitive refresh after UnitsBridge docstring completion (zero source changes in UnitsAdapters)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: fefd4cbe684888580357179465c178600d1d288a
audited_declarations_count: 26
audited_declarations:
- Chemlib.Foundations.UnitsAdapters.temperatureQuantity_pos
- Chemlib.Foundations.UnitsAdapters.gasConstantQuantity_pos
- Chemlib.Foundations.UnitsAdapters.boltzmannQuantity_pos
- Chemlib.Foundations.UnitsAdapters.faradayQuantity_pos
- Chemlib.Foundations.UnitsAdapters.planckQuantity_pos
- Chemlib.Foundations.UnitsAdapters.molarThermalEnergyQuantity_pos
- Chemlib.Foundations.UnitsAdapters.molecularThermalEnergyQuantity_pos
- Chemlib.Foundations.UnitsAdapters.temperatureOf_temperatureQuantity
- Chemlib.Foundations.UnitsAdapters.temperatureQuantity_thermalStateOfQuantity
- Chemlib.Foundations.UnitsAdapters.gasConstantQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.boltzmannQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.faradayQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.planckQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.toUnits_pos
- Chemlib.Foundations.UnitsAdapters.ofUnits_pos
- Chemlib.Foundations.UnitsAdapters.thermalStateOfUnits_reading
- Chemlib.Foundations.UnitsAdapters.thermalStateOfUnits_toUnits
- Chemlib.Foundations.UnitsAdapters.toUnits_molarThermalEnergy
- Chemlib.Foundations.UnitsAdapters.toUnits_molecularThermalEnergy
- Chemlib.Foundations.UnitsAdapters.dimensionless_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.molar_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.molecular_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.potential_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.thermalEnergy_avogadro
- Chemlib.Foundations.UnitsAdapters.thermochemScale_kilocaloriePerMole
- Chemlib.Foundations.UnitsAdapters.thermal_ratio_298_15
```

### `SA-CORE-META-05-v2` (Chemlib/Meta/Tactics.lean)

```yaml
record_id: SA-CORE-META-05-v2
audit_kind: catalog_entry
entry_id: CORE-META-05
module: Chemlib/Meta/Tactics.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/Tactics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab6afa1de7e95267e538dc1a90d29db25c8f94a3
scope: v0.18.0 full-module dual-blind re-audit after Meta/Attributes dependency split (2 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab6afa1de7e95267e538dc1a90d29db25c8f94a3
  generating_model_family: openai
audited_declarations_count: 2
audited_declarations:
- Chemlib.Meta.Tactics.pressure_mul_volume_dimension
- Chemlib.Meta.Tactics.scaled_add_value
```

### `SA-M6-W4-EnsembleBridge-v1` (Chemlib/StatisticalMechanics/EnsembleBridge.lean)

```yaml
record_id: SA-M6-W4-EnsembleBridge-v1
audit_kind: catalog_entry
entry_id: M6-W4-EnsembleBridge
module: Chemlib/StatisticalMechanics/EnsembleBridge.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleBridge.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
scope: v0.11.0 new unified statistical-mechanics ensemble, temperature-derivative, and chemical-equilibrium
  bridge
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Finite discrete spectra with temperature-independent energy levels; canonical, shell, and ideal-gas
  identities are finite-sum algebraic relations without a thermodynamic limit, and the gas model restricts
  particle counts to 0..n.
- The chemical-equilibrium bridge assumes the standard-state convention mu0_i = (S i).freeEnergy with
  dimensionless positive activities; standard-state partition functions and activity coefficients are
  not constructed.
- Microcanonical shell results require a finite nonempty exact energy shell and positive entropy unit
  k; broadened or continuous densities of states are not covered.
provenance:
  independent_of_author: true
  review_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
audited_declarations_count: 14
audited_declarations:
- Chemlib.StatisticalMechanics.EnsembleBridge.meanE_hasDerivAt_perParticle
- Chemlib.StatisticalMechanics.EnsembleBridge.meanE_hasDerivAt_molar
- Chemlib.StatisticalMechanics.EnsembleBridge.ofFintype_eq_boltzmann
- Chemlib.StatisticalMechanics.EnsembleBridge.ofFintype_eq_grandCanonical
- Chemlib.StatisticalMechanics.EnsembleBridge.grandZ_eq_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.grandMeanN_eq_mean
- Chemlib.StatisticalMechanics.EnsembleBridge.grandVarN_eq_variance
- Chemlib.StatisticalMechanics.EnsembleBridge.shellWeight_eq_exp_entropy
- Chemlib.StatisticalMechanics.EnsembleBridge.shellProbability_eq_exp_div_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.chemicalPotential_eq_log_activity_div_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.standardReactionGibbs_eq_log_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.equilibriumConstant_eq_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.equilibriumConstant_eq_partition_ratio
- Chemlib.StatisticalMechanics.EnsembleBridge.reactionGibbs_eq_zero_iff_partition
```

### `SA-M6-W4-MolecularCore-v3` (Chemlib/Structure/MolecularCore.lean)

```yaml
record_id: SA-M6-W4-MolecularCore-v3
audit_kind: catalog_entry
entry_id: M6-W4-MolecularCore
module: Chemlib/Structure/MolecularCore.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularCore.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (9 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 9
audited_declarations:
- Chemlib.Structure.MolecularCore.unsaturation
- Chemlib.Structure.MolecularCore.organicBalance
- Chemlib.Structure.MolecularCore.carbonHydrogens
- Chemlib.Structure.MolecularCore.chargeConservation
- Chemlib.Structure.MolecularCore.duplicateLigands
- Chemlib.Structure.MolecularCore.oddRelabel
- Chemlib.Structure.MolecularCore.evenRelabel
- Chemlib.Structure.MolecularCore.methane
- Chemlib.Structure.MolecularCore.bromochlorofluoromethane
```

### `SA-M6-W4-ElectronicStructureCore-v3` (Chemlib/QuantumChemistry/ElectronicStructureCore.lean)

```yaml
record_id: SA-M6-W4-ElectronicStructureCore-v3
audit_kind: catalog_entry
entry_id: M6-W4-ElectronicStructureCore
module: Chemlib/QuantumChemistry/ElectronicStructureCore.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/ElectronicStructureCore.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (7
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite real spin-orbital basis with an occupied/virtual partition; single-substitution Fock relations
  and Hermiticity are premise fields of FiniteBasisSystem, and canonical second-order corrections require
  a diagonal Fock matrix with nonzero occupied-virtual gaps.
- Gaussian overlap theorems cover one-dimensional s-type primitives with a common positive exponent, and
  perturbative corrections treat a compressed single-occupied-orbital versus virtual-block sector.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 7
audited_declarations:
- Chemlib.QuantumChemistry.ElectronicStructureCore.stationary_iff_zero_block
- Chemlib.QuantumChemistry.ElectronicStructureCore.rotation_response
- Chemlib.QuantumChemistry.ElectronicStructureCore.reference_coordinates
- Chemlib.QuantumChemistry.ElectronicStructureCore.occupied_rotation
- Chemlib.QuantumChemistry.ElectronicStructureCore.gaussian_entries
- Chemlib.QuantumChemistry.ElectronicStructureCore.canonical_corrections
- Chemlib.QuantumChemistry.ElectronicStructureCore.twoOrbital
```

### `SA-M6-W4-DipoleSelection-v3` (Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean)

```yaml
record_id: SA-M6-W4-DipoleSelection-v3
audit_kind: catalog_entry
entry_id: M6-W4-DipoleSelection
module: Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (10
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The dipole operator is a reduced symmetric nearest-neighbour ladder with one representative state per
  J multiplet rather than the full M-resolved direction-cosine matrix; line strength weights the second
  index by its Boltzmann population proxy.
- Stark convergence results apply within the finite isolated Sector model with separated gaps and convergence
  radius delta/(8B).
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 10
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.dipole_symmetric
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.casimir_identity
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.allowed_iff
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.forbidden
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.branch_ratio
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.nondegenerate
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.jet_coefficients
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.field_convergence
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.ground_gap
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.linear_gap
```

### `SA-M6-W4-NernstGuards-v1` (Chemlib/Electrochemistry/NernstGuards.lean)

```yaml
record_id: SA-M6-W4-NernstGuards-v1
audit_kind: catalog_entry
entry_id: M6-W4-NernstGuards
module: Chemlib/Electrochemistry/NernstGuards.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstGuards.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
scope: v0.11.0 new positive-parameter guarded Nernst algebraic and thermodynamic derivative laws
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- All laws concern the ideal, reversible, zero-current Nernst model inherited from NernstEquation.ModelAssumptions
  (positive R, T, n, F, Q and ideal activities; kinetic overpotentials, junction potentials, ohmic drop,
  and non-ideal activity coefficients are excluded).
- standardCell is an illustrative numerical witness using rounded SI constants (R = 8.314, F = 96485)
  and E0 = 1.10 V rather than a measured cell specification.
provenance:
  independent_of_author: true
  review_commit: 497cdd1b3a42ef63e5647f84aa31ff6ba73ea1d5
audited_declarations_count: 5
audited_declarations:
- Chemlib.Electrochemistry.NernstGuards.physicalLaws
- Chemlib.Electrochemistry.NernstGuards.modelLaws
- Chemlib.Electrochemistry.NernstGuards.PhysicalLaws.gibbsDerivatives
- Chemlib.Electrochemistry.NernstGuards.PhysicalLaws.enthalpy
- Chemlib.Electrochemistry.NernstGuards.standardCell
```

### `SA-M6-W5-FinsetEnsemble-v1` (Chemlib/StatisticalMechanics/FinsetEnsemble.lean)

```yaml
record_id: SA-M6-W5-FinsetEnsemble-v1
audit_kind: catalog_entry
entry_id: M6-W5-FinsetEnsemble
module: Chemlib/StatisticalMechanics/FinsetEnsemble.lean
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e2cbd704c18dd2a0280c50cb2a0678a78f1dcf13
scope: v0.12.0 new finite-set canonical Boltzmann ensemble, Zwanzig/Gibbs-Bogoliubov bounds, and kT conformer
  averaging
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- zwanzig omits 0 < β; at β = 0 both sides vanish via Lean's totalized 1 / 0 = 0, so thermodynamic free-energy
  content requires β > 0.
- 'Unconditional kT-form declarations (boltzmannWeight_pos, boltzmannWeight_ratio, fintypePartition_pos,
  fintypePartition_ge_lowest, fintypeWeights_sum_one, fintypeAverage_const, fintypeAverage_bounds) rely
  on totalized division in -(E i) / kT: at kT = 0 every weight evaluates to 1 rather than the physical
  zero-temperature limit, and physical interpretation requires kT > 0.'
provenance:
  independent_of_author: true
  review_commit: e2cbd704c18dd2a0280c50cb2a0678a78f1dcf13
audited_declarations_count: 28
audited_declarations:
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_sum
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_on_shell
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_const
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_scale
- Chemlib.StatisticalMechanics.FinsetEnsemble.reweight
- Chemlib.StatisticalMechanics.FinsetEnsemble.zwanzig
- Chemlib.StatisticalMechanics.FinsetEnsemble.gibbs_upper
- Chemlib.StatisticalMechanics.FinsetEnsemble.gibbs_bogoliubov
- Chemlib.StatisticalMechanics.FinsetEnsemble.variance_nonneg
- Chemlib.StatisticalMechanics.FinsetEnsemble.variance_eq_centered
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_hasDerivAt
- Chemlib.StatisticalMechanics.FinsetEnsemble.freeEnergy_path_hasDerivAt
- Chemlib.StatisticalMechanics.FinsetEnsemble.moment_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.log_partition_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_energy_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_ratio
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_le_of_energy_le
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_lt_one_of_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypePartition_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypePartition_ge_lowest
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeFreeEnergy_le_energy
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeWeights_sum_one
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeAverage_const
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeAverage_bounds
```

### `SA-M5-W20-LaSalle-v2` (Chemlib/Dynamics/LaSalle.lean)

```yaml
record_id: SA-M5-W20-LaSalle-v2
audit_kind: catalog_entry
entry_id: M5-W20-LaSalle
module: Chemlib/Dynamics/LaSalle.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (18
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 18
audited_declarations:
- Chemlib.Dynamics.LaSalle.invariantCore_greatest
- Chemlib.Dynamics.LaSalle.energy_antitone
- Chemlib.Dynamics.LaSalle.sublevel_forwardInvariant
- Chemlib.Dynamics.LaSalle.omega_connected
- Chemlib.Dynamics.LaSalle.omega_energy_constant
- Chemlib.Dynamics.LaSalle.laSalle_invariance
- Chemlib.Dynamics.LaSalle.bounded_orbit_approaches_invariantCore
- Chemlib.Dynamics.LaSalle.lyapunov_asymptotic_stability
- Chemlib.Dynamics.LaSalle.orbit_globalForward
- Chemlib.Dynamics.LaSalle.sublevel_asymptoticallyStable
- Chemlib.Dynamics.LaSalle.quadratic_positiveDefinite
- Chemlib.Dynamics.LaSalle.quadratic_orbitalDerivative
- Chemlib.Dynamics.LaSalle.quadratic_orbitalDerivative_neg
- Chemlib.Dynamics.LaSalle.quadratic_bounds
- Chemlib.Dynamics.LaSalle.quadratic_compact_sublevel
- Chemlib.Dynamics.LaSalle.quadratic_confinement
- Chemlib.Dynamics.LaSalle.quadratic_exponential_decay
- Chemlib.Dynamics.LaSalle.modelAssumptions_nonempty
```

### `SA-M5-W19-HeatCapacityRelations-v1` (Chemlib/Thermodynamics/HeatCapacityRelations.lean)

```yaml
record_id: SA-M5-W19-HeatCapacityRelations-v1
audit_kind: catalog_entry
entry_id: M5-W19-HeatCapacityRelations
module: Chemlib/Thermodynamics/HeatCapacityRelations.lean
watched_files:
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e2cbd704c18dd2a0280c50cb2a0678a78f1dcf13
scope: v0.12.0 upstream 1:1 promotion from FormalChem/Thermodynamics/HeatCapacityRelations.lean (17 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- isothermalCompressibility_eq_inverse_slope and cp_mul_adiabaticCompressibility omit V ≠ 0 (or V > 0);
  at V = 0 both sides collapse to 0 via totalized division, so physical compressibility requires V > 0.
- thermal_stability_iff and cv_eq_neg_temperature_mul_curvature omit smoothness hypotheses on F; for non-smooth
  F they rely on totalized fderiv = 0, so the thermodynamic reading assumes the C^2 single-phase regime
  used in the rest of the module.
- Fixed-composition single-phase local volume branch (ChartAt) excludes points on or beyond a spinodal.
provenance:
  independent_of_author: true
  review_commit: e2cbd704c18dd2a0280c50cb2a0678a78f1dcf13
audited_declarations_count: 17
audited_declarations:
- Chemlib.Thermodynamics.HeatCapacityRelations.entropy_volume_eq_pressure_temperature
- Chemlib.Thermodynamics.HeatCapacityRelations.entropy_isobar_chainRule
- Chemlib.Thermodynamics.HeatCapacityRelations.pressure_implicit_partials
- Chemlib.Thermodynamics.HeatCapacityRelations.isothermalCompressibility_eq_inverse_slope
- Chemlib.Thermodynamics.HeatCapacityRelations.pressure_temperature_eq_expansion_div_compressibility
- Chemlib.Thermodynamics.HeatCapacityRelations.mayer_identity
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_internalEnergy_partial
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_neg_temperature_mul_curvature
- Chemlib.Thermodynamics.HeatCapacityRelations.thermal_stability_iff
- Chemlib.Thermodynamics.HeatCapacityRelations.mechanical_stability_iff
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_le_cp
- Chemlib.Thermodynamics.HeatCapacityRelations.one_le_heatCapacityRatio
- Chemlib.Thermodynamics.HeatCapacityRelations.one_lt_heatCapacityRatio
- Chemlib.Thermodynamics.HeatCapacityRelations.cp_mul_adiabaticCompressibility
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_pressure
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_volumeBranch
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_cp_sub_cv
```

### `SA-M4-W9-VanDerWaals-v1` (Chemlib/Thermodynamics/VanDerWaals.lean)

```yaml
record_id: SA-M4-W9-VanDerWaals-v1
audit_kind: catalog_entry
entry_id: M4-W9-VanDerWaals
module: Chemlib/Thermodynamics/VanDerWaals.lean
watched_files:
- Chemlib/Thermodynamics/VanDerWaals.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e2cbd704c18dd2a0280c50cb2a0678a78f1dcf13
scope: v0.12.0 upstream 1:1 promotion from FormalChem/Thermodynamics/VanDerWaals.lean (22 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- helmholtzFreeEnergy_hasDerivAt_temp and helmholtz_legendre_internalEnergy omit b < V (relying on Real.log
  vanishing on nonpositive arguments), and vdwInternalEnergy_hasDerivAt_volume assumes only V ≠ 0; physical
  interpretation requires the homogeneous single-phase branch b < V.
- The Helmholtz free energy is a configurational mean-field ansatz defined up to an arbitrary temperature-only
  ideal-gas term; subcritical_spinodal_interval establishes existence of a positive-slope open interval
  around 3b rather than maximal spinodal endpoints.
provenance:
  independent_of_author: true
  review_commit: e2cbd704c18dd2a0280c50cb2a0678a78f1dcf13
audited_declarations_count: 22
audited_declarations:
- Chemlib.Thermodynamics.VanDerWaals.pressure_hasDerivAt
- Chemlib.Thermodynamics.VanDerWaals.pressure_deriv_hasDerivAt
- Chemlib.Thermodynamics.VanDerWaals.isCritical_iff
- Chemlib.Thermodynamics.VanDerWaals.existsUnique_criticalPoint
- Chemlib.Thermodynamics.VanDerWaals.critical_pressure
- Chemlib.Thermodynamics.VanDerWaals.critical_constants_iff
- Chemlib.Thermodynamics.VanDerWaals.critical_compressibility
- Chemlib.Thermodynamics.VanDerWaals.supercritical_deriv_neg
- Chemlib.Thermodynamics.VanDerWaals.supercritical_strictAntiOn
- Chemlib.Thermodynamics.VanDerWaals.subcritical_deriv_pos
- Chemlib.Thermodynamics.VanDerWaals.subcritical_spinodal_interval
- Chemlib.Thermodynamics.VanDerWaals.reducedVolume_gt_third
- Chemlib.Thermodynamics.VanDerWaals.corresponding_states_equation
- Chemlib.Thermodynamics.VanDerWaals.reducedPressure_eq
- Chemlib.Thermodynamics.VanDerWaals.corresponding_states
- Chemlib.Thermodynamics.VanDerWaals.modelAssumptions_nonempty
- Chemlib.Thermodynamics.VanDerWaals.helmholtzFreeEnergy_hasDerivAt_volume
- Chemlib.Thermodynamics.VanDerWaals.pressure_eq_neg_deriv_helmholtz
- Chemlib.Thermodynamics.VanDerWaals.helmholtzFreeEnergy_hasDerivAt_temp
- Chemlib.Thermodynamics.VanDerWaals.helmholtz_legendre_internalEnergy
- Chemlib.Thermodynamics.VanDerWaals.vdwInternalEnergy_hasDerivAt_volume
- Chemlib.Thermodynamics.VanDerWaals.thermodynamic_internal_pressure
```

### `SA-M5-W19-BrownianLangevin-v2` (Chemlib/StatisticalMechanics/BrownianLangevin.lean)

```yaml
record_id: SA-M5-W19-BrownianLangevin-v2
audit_kind: catalog_entry
entry_id: M5-W19-BrownianLangevin
module: Chemlib/StatisticalMechanics/BrownianLangevin.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/BrownianLangevin.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (17
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Stationary one-dimensional Ornstein-Uhlenbeck velocity process with linear memoryless damping and exponential
  velocity covariance, excluding hydrodynamic memory kernels, external potentials, and non-equilibrium
  transients; stokes_einstein additionally assumes unconfined spherical Stokes drag.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 17
audited_declarations:
- Chemlib.StatisticalMechanics.BrownianLangevin.model_nonempty
- Chemlib.StatisticalMechanics.BrownianLangevin.fluctuation_dissipation
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_even
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_zero
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_of_nonneg
- Chemlib.StatisticalMechanics.BrownianLangevin.green_kubo
- Chemlib.StatisticalMechanics.BrownianLangevin.einstein_relation
- Chemlib.StatisticalMechanics.BrownianLangevin.stokes_einstein
- Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity_pos
- Chemlib.StatisticalMechanics.BrownianLangevin.integrated_covariance
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_slice
- Chemlib.StatisticalMechanics.BrownianLangevin.msd_exact
- Chemlib.StatisticalMechanics.BrownianLangevin.ballistic_limit
- Chemlib.StatisticalMechanics.BrownianLangevin.diffusive_limit
- Chemlib.StatisticalMechanics.BrownianLangevin.msd_derivative
- Chemlib.StatisticalMechanics.BrownianLangevin.asymptotic_slope
- Chemlib.StatisticalMechanics.BrownianLangevin.random_walk_diffusivity
```

### `SA-M5-W19-NernstPlanck-v1` (Chemlib/Electrochemistry/NernstPlanck.lean)

```yaml
record_id: SA-M5-W19-NernstPlanck-v1
audit_kind: catalog_entry
entry_id: M5-W19-NernstPlanck
module: Chemlib/Electrochemistry/NernstPlanck.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 668c64d5632824b923359f92cad1d80412934ae9
scope: v0.13.0 upstream 1:1 promotion from FormalChem/Electrochemistry/NernstPlanck.lean (27 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes an ideal dilute isothermal one-dimensional solution with constant mobility and Nernst-Einstein
  diffusivity, treating concentration as activity relative to an implicit standard state.
- ghk_flux assumes steady stagnant constant-field transport with nonzero reduced field k * p != 0; transport-number
  full-current and binary-salt reductions require uniform electroneutrality or zero-current conditions,
  and limiting_current uses the zero-field Fick slab with right-face depletion b = 0.
provenance:
  independent_of_author: true
  review_commit: 668c64d5632824b923359f92cad1d80412934ae9
audited_declarations_count: 27
audited_declarations:
- Chemlib.Electrochemistry.NernstPlanck.model_nonempty
- Chemlib.Electrochemistry.NernstPlanck.idealPotential_gradient
- Chemlib.Electrochemistry.NernstPlanck.flux_from_potential
- Chemlib.Electrochemistry.NernstPlanck.stagnant_flux
- Chemlib.Electrochemistry.NernstPlanck.equilibrium_slope
- Chemlib.Electrochemistry.NernstPlanck.equilibrium_boltzmann
- Chemlib.Electrochemistry.NernstPlanck.equilibrium_nernst
- Chemlib.Electrochemistry.NernstPlanck.ghk_flux
- Chemlib.Electrochemistry.NernstPlanck.transportNumbers_sum
- Chemlib.Electrochemistry.NernstPlanck.transportNumber_nonneg
- Chemlib.Electrochemistry.NernstPlanck.migrationCurrent_eq
- Chemlib.Electrochemistry.NernstPlanck.totalMigrationCurrent_eq
- Chemlib.Electrochemistry.NernstPlanck.partialConductivity_eq_transportNumber_mul
- Chemlib.Electrochemistry.NernstPlanck.migrationCurrent_eq_transportNumber_mul
- Chemlib.Electrochemistry.NernstPlanck.totalMigrationCurrent_ne_zero_iff
- Chemlib.Electrochemistry.NernstPlanck.migrationCurrent_fraction
- Chemlib.Electrochemistry.NernstPlanck.electroneutral_current
- Chemlib.Electrochemistry.NernstPlanck.uniform_current
- Chemlib.Electrochemistry.NernstPlanck.uniform_current_fraction
- Chemlib.Electrochemistry.NernstPlanck.binary_conductivity
- Chemlib.Electrochemistry.NernstPlanck.binary_salt_flux
- Chemlib.Electrochemistry.NernstPlanck.binary_salt_flux_of_zero_current
- Chemlib.Electrochemistry.NernstPlanck.zero_field_slab
- Chemlib.Electrochemistry.NernstPlanck.limiting_current
- Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions.gas_pos
- Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions.temperature_pos
- Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions.faraday_pos
```

### `SA-M4-W5-ClausiusInequality-v1` (Chemlib/Thermodynamics/ClausiusInequality.lean)

```yaml
record_id: SA-M4-W5-ClausiusInequality-v1
audit_kind: catalog_entry
entry_id: M4-W5-ClausiusInequality
module: Chemlib/Thermodynamics/ClausiusInequality.lean
watched_files:
- Chemlib/Thermodynamics/ClausiusInequality.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 668c64d5632824b923359f92cad1d80412934ae9
scope: v0.13.0 upstream 1:1 promotion from FormalChem/Thermodynamics/ClausiusInequality.lean (16 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Formulated in an abstract heat-ledger framework over a single reversibly connected equilibrium component
  with Kelvin-Planck and ideal Carnot auxiliary premises; mechanical work and reservoir states are not
  separate state coordinates.
- Continuous integral-path Clausius and isolated-system statements require the continuous heat history
  to be attainable as a weak limit of endpoint-preserving finite-contact sequences for every continuous
  temperature weight.
provenance:
  independent_of_author: true
  review_commit: 668c64d5632824b923359f92cad1d80412934ae9
audited_declarations_count: 16
audited_declarations:
- Chemlib.Thermodynamics.ClausiusInequality.carnot_reference_heat
- Chemlib.Thermodynamics.ClausiusInequality.reference_compensation
- Chemlib.Thermodynamics.ClausiusInequality.finite_cycle_clausius
- Chemlib.Thermodynamics.ClausiusInequality.finite_reversible_cycle_eq_zero
- Chemlib.Thermodynamics.ClausiusInequality.entropy_difference_reference
- Chemlib.Thermodynamics.ClausiusInequality.finite_path_clausius
- Chemlib.Thermodynamics.ClausiusInequality.finite_reversible_iff_entropy_eq
- Chemlib.Thermodynamics.ClausiusInequality.finite_isolated_entropy_nondecreasing
- Chemlib.Thermodynamics.ClausiusInequality.finite_isolated_entropy_eq_iff_reversible
- Chemlib.Thermodynamics.ClausiusInequality.isothermal_path_of_single_exchange
- Chemlib.Thermodynamics.ClausiusInequality.integral_path_clausius
- Chemlib.Thermodynamics.ClausiusInequality.integral_cycle_clausius
- Chemlib.Thermodynamics.ClausiusInequality.integral_reversible_cycle_eq_zero
- Chemlib.Thermodynamics.ClausiusInequality.isolated_entropy_nondecreasing
- Chemlib.Thermodynamics.ClausiusInequality.isolated_entropy_eq_iff_reversible
- Chemlib.Thermodynamics.ClausiusInequality.modelAssumptions_nonempty
```

### `SA-M5-W20-BendixsonDulac-v2` (Chemlib/Dynamics/BendixsonDulac.lean)

```yaml
record_id: SA-M5-W20-BendixsonDulac-v2
audit_kind: catalog_entry
entry_id: M5-W20-BendixsonDulac
module: Chemlib/Dynamics/BendixsonDulac.lean
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (16 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- bendixson_no_periodicOrbit and dulac_no_periodicOrbit are conditional on an explicit PlanarRegionGreenModel
  M supplying simple connectedness, a Jordan interior, and Green's formula for every C^1 test field; the
  general Jordan-domain/Green input is assumed rather than proved in this module.
- The omega-limit conclusions omegaSet_equilibrium_or_connections and omegaSet_singleton_of_no_connections
  take the full Poincare-Bendixson trichotomy as an explicit hypothesis, so they are conditional implications
  rather than unconditional proofs.
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 16
audited_declarations:
- Chemlib.Dynamics.BendixsonDulac.divergence_rescale
- Chemlib.Dynamics.BendixsonDulac.rescaled_fluxDensity_zero
- Chemlib.Dynamics.BendixsonDulac.fluxDensity_zero
- Chemlib.Dynamics.BendixsonDulac.rescaled_boundaryFlux_zero
- Chemlib.Dynamics.BendixsonDulac.boundaryFlux_zero
- Chemlib.Dynamics.BendixsonDulac.divergence_continuousOn
- Chemlib.Dynamics.BendixsonDulac.green_rectangle
- Chemlib.Dynamics.BendixsonDulac.greenInterior_flux_ne_zero
- Chemlib.Dynamics.BendixsonDulac.bendixson_flux_obstruction
- Chemlib.Dynamics.BendixsonDulac.bendixson_no_periodicOrbit
- Chemlib.Dynamics.BendixsonDulac.dulac_no_periodicOrbit
- Chemlib.Dynamics.BendixsonDulac.massAction_rescaled_divergence
- Chemlib.Dynamics.BendixsonDulac.massAction_no_periodicOrbit
- Chemlib.Dynamics.BendixsonDulac.massAction_no_periodicOrbit_of_descent
- Chemlib.Dynamics.BendixsonDulac.omegaSet_equilibrium_or_connections
- Chemlib.Dynamics.BendixsonDulac.omegaSet_singleton_of_no_connections
```

### `SA-M5-W19-LindemannFalloff-v2` (Chemlib/Kinetics/LindemannFalloff.lean)

```yaml
record_id: SA-M5-W19-LindemannFalloff-v2
audit_kind: catalog_entry
entry_id: M5-W19-LindemannFalloff
module: Chemlib/Kinetics/LindemannFalloff.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (25
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Constant-bath strong-collision single-intermediate Lindemann mechanism; QSSA product-rate identities
  hold on the stationary-intermediate nullcline rather than bounding transient error, and exact two-mode
  spectral ordering requires positive bath concentration.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 25
audited_declarations:
- Chemlib.Kinetics.LindemannFalloff.mass_conservation
- Chemlib.Kinetics.LindemannFalloff.qssa_iff
- Chemlib.Kinetics.LindemannFalloff.qssa_existsUnique
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_eq
- Chemlib.Kinetics.LindemannFalloff.qssa_product_flux
- Chemlib.Kinetics.LindemannFalloff.qssa_product_rate
- Chemlib.Kinetics.LindemannFalloff.generator_mulVec
- Chemlib.Kinetics.LindemannFalloff.generator_spectrum
- Chemlib.Kinetics.LindemannFalloff.eigenvalue_order
- Chemlib.Kinetics.LindemannFalloff.slow_relative_bounds
- Chemlib.Kinetics.LindemannFalloff.slow_rate_bounds
- Chemlib.Kinetics.LindemannFalloff.slow_rate_asymptotic
- Chemlib.Kinetics.LindemannFalloff.high_pressure_limit
- Chemlib.Kinetics.LindemannFalloff.high_pressure_limit_normalized
- Chemlib.Kinetics.LindemannFalloff.high_pressure_tst
- Chemlib.Kinetics.LindemannFalloff.low_pressure_limit
- Chemlib.Kinetics.LindemannFalloff.low_pressure_product_flux
- Chemlib.Kinetics.LindemannFalloff.inverse_plot
- Chemlib.Kinetics.LindemannFalloff.secant_slope
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_strictMono
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_strictConcave
- Chemlib.Kinetics.LindemannFalloff.half_pressure_iff
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_hasDerivAt
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_second_hasDerivAt
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_derivative_signs
```

### `SA-M3-Equivariance-v1` (Chemlib/ComputationalChemistry/Equivariance.lean)

```yaml
record_id: SA-M3-Equivariance-v1
audit_kind: catalog_entry
entry_id: M3-Equivariance
module: Chemlib/ComputationalChemistry/Equivariance.lean
watched_files:
- Chemlib/ComputationalChemistry/Equivariance.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
scope: v0.14.0 upstream 1:1 promotion from FormalChem/ComputationalChemistry/Equivariance.lean (7 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Invariance assumptions are formulated as predicates (IsTranslationInvariant, IsSO3Invariant, IsO3Invariant)
  with per-theorem differentiability hypotheses at the evaluation configuration rather than a packaged
  premise structure.
- Forces are negative Cartesian gradients of a differentiable finite-particle potential, excluding singular
  or non-differentiable potentials; net torque balance is stated about the coordinate origin and witnessed
  for a two-particle harmonic pair potential.
provenance:
  independent_of_author: true
  review_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
audited_declarations_count: 7
audited_declarations:
- Chemlib.ComputationalChemistry.Equivariance.fderiv_eq_sum_dotProduct
- Chemlib.ComputationalChemistry.Equivariance.force_translate
- Chemlib.ComputationalChemistry.Equivariance.force_orthogonal_equivariant
- Chemlib.ComputationalChemistry.Equivariance.sum_force_eq_zero
- Chemlib.ComputationalChemistry.Equivariance.sum_torque_eq_zero_of_SO3
- Chemlib.ComputationalChemistry.Equivariance.sum_torque_eq_zero_of_O3
- Chemlib.ComputationalChemistry.Equivariance.harmonicPairPotential_witness
```

### `SA-M4-W3-HagenPoiseuille-v2` (Chemlib/ChemicalEngineering/HagenPoiseuille.lean)

```yaml
record_id: SA-M4-W3-HagenPoiseuille-v2
audit_kind: catalog_entry
entry_id: M4-W3-HagenPoiseuille
module: Chemlib/ChemicalEngineering/HagenPoiseuille.lean
watched_files:
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Steady, fully developed, isothermal laminar flow of a Newtonian fluid with constant viscosity and no
  slip in a rigid circular tube; entrance effects, turbulence, compressibility, and non-Newtonian rheology
  are excluded.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_zero_at_wall
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_centreline
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_strictAntiOn
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_pos
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_satisfies_radialODE
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_eq_of_radialODE
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_eq_hagenPoiseuille
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_quartic
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_linear_in_pressure
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_strictMono_radius
- Chemlib.ChemicalEngineering.HagenPoiseuille.meanVelocity_eq_closedForm
- Chemlib.ChemicalEngineering.HagenPoiseuille.meanVelocity_eq_half_centreline
- Chemlib.ChemicalEngineering.HagenPoiseuille.wallShear_eq
- Chemlib.ChemicalEngineering.HagenPoiseuille.wallShear_pos
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_le_centreline
```

### `SA-M4-W9-PolyaEnumeration-v2` (Chemlib/Structure/PolyaEnumeration.lean)

```yaml
record_id: SA-M4-W9-PolyaEnumeration-v2
audit_kind: catalog_entry
entry_id: M4-W9-PolyaEnumeration
module: Chemlib/Structure/PolyaEnumeration.lean
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Structure.PolyaEnumeration.weighted_burnside
- Chemlib.Structure.PolyaEnumeration.cycleLength_pos
- Chemlib.Structure.PolyaEnumeration.sum_cycleLengths
- Chemlib.Structure.PolyaEnumeration.colouringWeight_smul
- Chemlib.Structure.PolyaEnumeration.fixedColouring_iff
- Chemlib.Structure.PolyaEnumeration.cycleColouring_weight
- Chemlib.Structure.PolyaEnumeration.fixedColouring_sum
- Chemlib.Structure.PolyaEnumeration.polya_enumeration
- Chemlib.Structure.PolyaEnumeration.cycleMonomial_of_partition
- Chemlib.Structure.PolyaEnumeration.cycleMonomial_disjointUnion
- Chemlib.Structure.PolyaEnumeration.cycleIndex_disjointUnion
- Chemlib.Structure.PolyaEnumeration.cycleIndex_uniform
- Chemlib.Structure.PolyaEnumeration.cycleIndex_one
- Chemlib.Structure.PolyaEnumeration.benzene_fixed_pairs
- Chemlib.Structure.PolyaEnumeration.benzene_disubstitution_orbits
```

### `SA-M5-W26-LimitingCurrent-v1` (Chemlib/Electrochemistry/LimitingCurrent.lean)

```yaml
record_id: SA-M5-W26-LimitingCurrent-v1
audit_kind: catalog_entry
entry_id: M5-W26-LimitingCurrent
module: Chemlib/Electrochemistry/LimitingCurrent.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
scope: v0.14.0 upstream 1:1 promotion from FormalChem/Electrochemistry/LimitingCurrent.lean (25 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models a stagnant planar Nernst diffusion layer with zero migration and convection, constant diffusivity,
  and free surface concentration without electrode kinetics.
- concentrationOverpotential_nonpos requires 0 <= i < i_lim (negative currents give a positive value),
  and concentrationOverpotential_eq_surface holds at cs <= 0 only via Lean's totalized Real.log (assigning
  0 at surface depletion cs = 0, whereas the physical singularity is captured by the left-hand limit to
  -infinity).
provenance:
  independent_of_author: true
  review_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
audited_declarations_count: 25
audited_declarations:
- Chemlib.Electrochemistry.LimitingCurrent.migration_vanishes
- Chemlib.Electrochemistry.LimitingCurrent.toFick
- Chemlib.Electrochemistry.LimitingCurrent.concentration_profile
- Chemlib.Electrochemistry.LimitingCurrent.flux_eq
- Chemlib.Electrochemistry.LimitingCurrent.faraday_current
- Chemlib.Electrochemistry.LimitingCurrent.current_eq_massTransfer
- Chemlib.Electrochemistry.LimitingCurrent.current_eq
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq_massTransfer
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq_current_zero
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_pos
- Chemlib.Electrochemistry.LimitingCurrent.le_limiting_iff_surface_nonneg
- Chemlib.Electrochemistry.LimitingCurrent.eq_limiting_iff_surface_zero
- Chemlib.Electrochemistry.LimitingCurrent.surface_relation
- Chemlib.Electrochemistry.LimitingCurrent.isLUB_limitingCurrent
- Chemlib.Electrochemistry.LimitingCurrent.isGreatest_limitingCurrent
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_scale_bulk
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictMono_bulk
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictMono_diffusivity
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictAntiOn_thickness
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_hasDerivAt_thickness
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_eq_surface
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_nonpos
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_strictAntiOn
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_tendsto_atBot
```

### `SA-M5-W19-GouyChapman-v2` (Chemlib/Electrochemistry/GouyChapman.lean)

```yaml
record_id: SA-M5-W19-GouyChapman-v2
audit_kind: catalog_entry
entry_id: M5-W19-GouyChapman
module: Chemlib/Electrochemistry/GouyChapman.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Electrochemistry/GouyChapman.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (23 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 23
audited_declarations:
- Chemlib.Electrochemistry.GouyChapman.kappa_eq
- Chemlib.Electrochemistry.GouyChapman.kappa_pos
- Chemlib.Electrochemistry.GouyChapman.potential_closed_form
- Chemlib.Electrochemistry.GouyChapman.potential_one_one
- Chemlib.Electrochemistry.GouyChapman.potential_at_wall
- Chemlib.Electrochemistry.GouyChapman.half_prefactor_at_wall
- Chemlib.Electrochemistry.GouyChapman.potential_hasDerivAt
- Chemlib.Electrochemistry.GouyChapman.potential_second_hasDerivAt
- Chemlib.Electrochemistry.GouyChapman.potential_tendsto
- Chemlib.Electrochemistry.GouyChapman.potential_deriv_tendsto
- Chemlib.Electrochemistry.GouyChapman.potential_decay_rate
- Chemlib.Electrochemistry.GouyChapman.potential_solves_poissonBoltzmann
- Chemlib.Electrochemistry.GouyChapman.grahame
- Chemlib.Electrochemistry.GouyChapman.grahame_one_one
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_neg
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_zero
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_eq_zero_iff
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_hasDerivAt
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_eq
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_neg
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_zero
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_min
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_eq_min_iff
```

### `SA-M5-W22-EntropyProduction-v1` (Chemlib/Thermodynamics/EntropyProduction.lean)

```yaml
record_id: SA-M5-W22-EntropyProduction-v1
audit_kind: catalog_entry
entry_id: M5-W22-EntropyProduction
module: Chemlib/Thermodynamics/EntropyProduction.lean
watched_files:
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
scope: v0.14.0 upstream 1:1 promotion from FormalChem/Thermodynamics/EntropyProduction.lean (31 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Models linear irreversible thermodynamics with a constant symmetric positive-definite Onsager conductance
  matrix; nonlinear or antisymmetric transport is outside scope.
- clausius_reversible_iff takes the entropy balance (entropy excess equals the integrated production)
  as an explicit hypothesis rather than deriving it from ClausiusInequality.ModelAssumptions.
- The one-dimensional field functional assumes a constant positive transport coefficient and fixed Dirichlet
  endpoints, measuring profile uniqueness on [0, ell] with one-sided endpoint derivatives.
provenance:
  independent_of_author: true
  review_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
audited_declarations_count: 31
audited_declarations:
- Chemlib.Thermodynamics.EntropyProduction.sigma_flux_force
- Chemlib.Thermodynamics.EntropyProduction.sigma_quadratic
- Chemlib.Thermodynamics.EntropyProduction.sigma_nonneg
- Chemlib.Thermodynamics.EntropyProduction.sigma_pos
- Chemlib.Thermodynamics.EntropyProduction.sigma_zero_iff
- Chemlib.Thermodynamics.EntropyProduction.flux_zero_iff
- Chemlib.Thermodynamics.EntropyProduction.clausius_reversible_iff
- Chemlib.Thermodynamics.EntropyProduction.form_apply
- Chemlib.Thermodynamics.EntropyProduction.form_symmetric
- Chemlib.Thermodynamics.EntropyProduction.sigma_add
- Chemlib.Thermodynamics.EntropyProduction.sigma_strictConvex
- Chemlib.Thermodynamics.EntropyProduction.sigma_hasFDerivAt
- Chemlib.Thermodynamics.EntropyProduction.sigma_fderiv_apply
- Chemlib.Thermodynamics.EntropyProduction.flux_hasDerivAt
- Chemlib.Thermodynamics.EntropyProduction.force_flux_variation
- Chemlib.Thermodynamics.EntropyProduction.freeBlock_posDef
- Chemlib.Thermodynamics.EntropyProduction.stationary_iff_block
- Chemlib.Thermodynamics.EntropyProduction.stationary_excess
- Chemlib.Thermodynamics.EntropyProduction.stationary_strict_minimum
- Chemlib.Thermodynamics.EntropyProduction.existsUnique_stationary
- Chemlib.Thermodynamics.EntropyProduction.minimum_iff_stationary
- Chemlib.Thermodynamics.EntropyProduction.existsUnique_minimum
- Chemlib.Thermodynamics.EntropyProduction.relaxation_decay
- Chemlib.Thermodynamics.EntropyProduction.freeFlux_zero_iff_stationary_state
- Chemlib.Thermodynamics.EntropyProduction.steadyField_boundary
- Chemlib.Thermodynamics.EntropyProduction.steadyField_stationary
- Chemlib.Thermodynamics.EntropyProduction.stationary_field_unique
- Chemlib.Thermodynamics.EntropyProduction.field_variation
- Chemlib.Thermodynamics.EntropyProduction.field_cross_term_zero
- Chemlib.Thermodynamics.EntropyProduction.field_strict_minimum
- Chemlib.Thermodynamics.EntropyProduction.field_minimum
```

### `SA-M5-W20-SignalFlowGraphs-v3` (Chemlib/Composition/SignalFlowGraphs.lean)

```yaml
record_id: SA-M5-W20-SignalFlowGraphs-v3
audit_kind: catalog_entry
entry_id: M5-W20-SignalFlowGraphs
module: Chemlib/Composition/SignalFlowGraphs.lean
watched_files:
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/WiringDiagrams.lean
- lake-manifest.json
- lean-toolchain
audited_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (37 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: ab006f8019a5d7f3e404b9449d5152d8e22575de
  generating_model_family: openai
audited_declarations_count: 37
audited_declarations:
- Chemlib.Composition.SignalFlowGraphs.mem_ofMatrix
- Chemlib.Composition.SignalFlowGraphs.mem_identity
- Chemlib.Composition.SignalFlowGraphs.mem_comp
- Chemlib.Composition.SignalFlowGraphs.mem_tensor
- Chemlib.Composition.SignalFlowGraphs.mem_braiding
- Chemlib.Composition.SignalFlowGraphs.comp_assoc
- Chemlib.Composition.SignalFlowGraphs.identity_comp
- Chemlib.Composition.SignalFlowGraphs.comp_identity
- Chemlib.Composition.SignalFlowGraphs.ofMatrix_mul
- Chemlib.Composition.SignalFlowGraphs.ofMatrix_injective
- Chemlib.Composition.SignalFlowGraphs.ofMatrix_one
- Chemlib.Composition.SignalFlowGraphs.tensor_comp
- Chemlib.Composition.SignalFlowGraphs.tensor_identity
- Chemlib.Composition.SignalFlowGraphs.braiding_involution
- Chemlib.Composition.SignalFlowGraphs.braiding_naturality
- Chemlib.Composition.SignalFlowGraphs.mem_feedback
- Chemlib.Composition.SignalFlowGraphs.feedback_yanking
- Chemlib.Composition.SignalFlowGraphs.feedback_tightening
- Chemlib.Composition.SignalFlowGraphs.mem_castRel
- Chemlib.Composition.SignalFlowGraphs.feedback_vanishing_zero
- Chemlib.Composition.SignalFlowGraphs.feedback_vanishing
- Chemlib.Composition.SignalFlowGraphs.feedback_superposing
- Chemlib.Composition.SignalFlowGraphs.feedback_sliding
- Chemlib.Composition.SignalFlowGraphs.mem_cap
- Chemlib.Composition.SignalFlowGraphs.mem_cup
- Chemlib.Composition.SignalFlowGraphs.feedback_cup_cap
- Chemlib.Composition.SignalFlowGraphs.feedback_as_comp
- Chemlib.Composition.SignalFlowGraphs.blockMatrix_mulVec
- Chemlib.Composition.SignalFlowGraphs.feedback_ofMatrix
- Chemlib.Composition.SignalFlowGraphs.eval_wires_substitute
- Chemlib.Composition.SignalFlowGraphs.Realization.projection
- Chemlib.Composition.SignalFlowGraphs.Realization.asFeedback
- Chemlib.Composition.SignalFlowGraphs.eval_elimination
- Chemlib.Composition.SignalFlowGraphs.eval_transfer
- Chemlib.Composition.SignalFlowGraphs.arity_strict
- Chemlib.Composition.SignalFlowGraphs.SFG.rewrite_sound
- Chemlib.Composition.SignalFlowGraphs.SFG.semanticsFunctor_eval
```

### `SA-M5-W26-MeanFieldMagnetization-v1` (Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean)

```yaml
record_id: SA-M5-W26-MeanFieldMagnetization-v1
audit_kind: catalog_entry
entry_id: M5-W26-MeanFieldMagnetization
module: Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
scope: v0.15.0 upstream 1:1 promotion from FormalChem/StatisticalMechanics/MeanFieldMagnetization.lean
  (31 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- The mean-field closure replaces each site's neighbors by a uniform magnetization, omitting spatial fluctuations
  and correlations; the derived critical exponents are therefore not exact for the three-dimensional Ising
  model.
- Results cover uniform zero-field ordered and disordered branches, a positive-field critical isotherm,
  and linear zero-field susceptibility; finite-size effects, domains, short-range order, and dynamics
  are outside the model.
provenance:
  independent_of_author: true
  review_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
audited_declarations_count: 31
audited_declarations:
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.hasDerivAt_tanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.continuous_tanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.tanh_pos
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.tanh_lt_self
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.self_lt_tanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.hasDerivAt_artanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.mfFreeEnergy_hasDerivAt
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.mfFreeEnergy_deriv_eq_zero_iff
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.bwFreeEnergy_hasDerivAt
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.bwFreeEnergy_deriv_eq_zero_iff
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.selfConsistent_zero_coupling
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.mfFreeEnergy_zero_coupling
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.selfConsistent_iff_spin_average
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.beta_mul_coupling
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.subcritical_unique
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.subcritical_minimizer
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.spontaneous_mem
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.ordered_solutions
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.ordered_monotonicity
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.ordered_extrema
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.spontaneous_critical_limit
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.magnetization_temperature_limit
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_above
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_below
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_amplitude_below
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_amplitude_ratio
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.critical_isotherm_solution
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.critical_isotherm_limit
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.lattice_phase_diagram
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.lattice_critical_isotherm
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.modelAssumptions_nonempty
```

### `SA-M5-W26-RouseDynamics-v1` (Chemlib/PolymerAndSoftMatter/RouseDynamics.lean)

```yaml
record_id: SA-M5-W26-RouseDynamics-v1
audit_kind: catalog_entry
entry_id: M5-W26-RouseDynamics
module: Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
scope: v0.15.0 upstream 1:1 promotion from FormalChem/PolymerAndSoftMatter/RouseDynamics.lean (31 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- The dynamics are free-draining and Gaussian for an unentangled ideal bead-spring chain with uniform
  friction and free ends; hydrodynamic interactions, excluded volume, chain stiffness, and topological
  entanglement are omitted.
- The continuum mode integrals and their 1/2-power dynamic moduli describe the intermediate asymptotic
  window between the longest and microscopic relaxation rates, with a free mode-weight scale; finite discrete
  chains have terminal storage and loss exponents 2 and 1.
- The physical restrictions are documented in prose rather than packaged in a dedicated typed premise
  structure with a standalone non-vacuity witness; theorem-level positivity and regularity hypotheses
  are supplied individually.
provenance:
  independent_of_author: true
  review_commit: 017589e3b95fe253d558ebf92725c9ad550de8f1
audited_declarations_count: 31
audited_declarations:
- Chemlib.PolymerAndSoftMatter.RouseDynamics.connectivity_apply
- Chemlib.PolymerAndSoftMatter.RouseDynamics.cosine_eigenvector
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_zero
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_zero
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_strictMono
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_lt_four
- Chemlib.PolymerAndSoftMatter.RouseDynamics.cosine_orthogonal
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_ne_zero
- Chemlib.PolymerAndSoftMatter.RouseDynamics.cosine_modes_span
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_pos
- Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq
- Chemlib.PolymerAndSoftMatter.RouseDynamics.modal_drift
- Chemlib.PolymerAndSoftMatter.RouseDynamics.longest_relaxation
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_trajectory
- Chemlib.PolymerAndSoftMatter.RouseDynamics.relaxation_rate
- Chemlib.PolymerAndSoftMatter.RouseDynamics.relaxation_spectrum_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.longest_relaxation_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.center_of_mass_diffusion
- Chemlib.PolymerAndSoftMatter.RouseDynamics.center_of_mass_variance
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_time_correlation
- Chemlib.PolymerAndSoftMatter.RouseDynamics.shear_autocorrelation
- Chemlib.PolymerAndSoftMatter.RouseDynamics.stress_relaxation_sum
- Chemlib.PolymerAndSoftMatter.RouseDynamics.viscosity_integral
- Chemlib.PolymerAndSoftMatter.RouseDynamics.inverse_spectrum_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.viscosity_per_bead_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.maxwell_transform
- Chemlib.PolymerAndSoftMatter.RouseDynamics.storage_terminal
- Chemlib.PolymerAndSoftMatter.RouseDynamics.loss_terminal
- Chemlib.PolymerAndSoftMatter.RouseDynamics.discrete_terminal_moduli
- Chemlib.PolymerAndSoftMatter.RouseDynamics.quartic_integrals
- Chemlib.PolymerAndSoftMatter.RouseDynamics.continuum_dynamic_moduli
```

### `SA-M4-W5-DarcyFlow-v2` (Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean)

```yaml
record_id: SA-M4-W5-DarcyFlow-v2
audit_kind: catalog_entry
entry_id: M4-W5-DarcyFlow
module: Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
watched_files:
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (17
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Steady, saturated, one-dimensional flow through a homogeneous isotropic porous medium with constant
  hydraulic conductivity; seepage velocity is the pore velocity q/theta, and the capillary-bundle relation
  assumes straight parallel circular pores. Unsaturated, transient, turbulent, and reactive flow are excluded.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 17
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_pos_of_deriv_neg
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_neg_of_deriv_pos
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_eq_zero_of_deriv_eq_zero
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.head_affine_of_steady_flow
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.headProfile_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_headProfile
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.columnDischarge_shift_invariant
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.columnDischarge_pos_iff
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seepageVelocity_eq_discharge_mul_inv_porosity
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seepageVelocity_gt_discharge
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seriesDischarge_eq
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.lt_seriesConductivity_of_ne
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.parallelDischarge_eq
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.parallelConductivity_lt_max_of_ne
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.parallelConductivity_gt_seriesConductivity
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.darcy_of_hagenPoiseuille
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seepageVelocity_eq_hagenPoiseuille_meanVelocity
```

### `SA-M5-W20-ContaminantTransport-v3` (Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean)

```yaml
record_id: SA-M5-W20-ContaminantTransport-v3
audit_kind: catalog_entry
entry_id: M5-W20-ContaminantTransport
module: Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
scope: v0.19.0 full-module dual-blind re-audit after complete retirement of unconsumed boilerplate ModelAssumptions
  shells (21 declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- stepSolution_at_arrival and stepSolution_midpoint omit positivity guards on dispersion D (and on retardation
  R in the midpoint theorem); at D = 0 equality holds via Lean's totalized division by zero rather than
  the vanishing-dispersion limit, while the physical regime requires D > 0 and R > 0.
- Model idealizations and non-claims for this entry are documented in the Lean module header rather than
  in a formalization.yaml notes field.
provenance:
  independent_of_author: true
  review_commit: 179303bb85cbbb7eaca6a333c2bea42c2805370e
  generating_model_family: openai
audited_declarations_count: 21
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.one_le_retardation
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.neg_flux_deriv
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.retardedADE_of_massBalance
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.frontVelocity_bounds
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_eq
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictMono_distribution
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictMono_density
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictAntiOn_porosity
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_fixed_discharge
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_zero
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_tendsto_atTop
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_tendsto_atBot
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_at_zero
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_of_pos
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_retardedADE
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_initial_trace
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_midpoint
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_at_arrival
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.midpoint_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_sharp_front
```

### `SA-M4-W4-AutomorphismActions-v2` (Chemlib/Structure/AutomorphismActions.lean)

```yaml
record_id: SA-M4-W4-AutomorphismActions-v2
audit_kind: catalog_entry
entry_id: M4-W4-AutomorphismActions
module: Chemlib/Structure/AutomorphismActions.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (15
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Graph automorphisms act on the hydrogen-suppressed simple molecular graph and preserve vertex labels
  only; they do not require or construct three-dimensional spatial symmetries.
- refinedLabel captures a single one-step neighbourhood refinement rather than iterated colour refinement,
  proving orbit invariance without its converse.
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 15
audited_declarations:
- Chemlib.Structure.AutomorphismActions.graphAut_mul
- Chemlib.Structure.AutomorphismActions.mem_edgeSet_map_iff
- Chemlib.Structure.AutomorphismActions.orbit_card_dvd_group
- Chemlib.Structure.AutomorphismActions.orbit_eq_of_mem
- Chemlib.Structure.AutomorphismActions.finRotate_isAut_C6_and_vertexTransitive
- Chemlib.Structure.AutomorphismActions.refinedLabel_eq_of_mem_orbit
- Chemlib.Structure.AutomorphismActions.stabilizerChain_index_product
- Chemlib.Structure.AutomorphismActions.vertexOrbitCount_eq_one_iff_vertexTransitive
- Chemlib.Structure.AutomorphismActions.edgeOrbitCount_pos
- Chemlib.Structure.AutomorphismActions.orbitCount_mul_stabilizerChain_index_product
- Chemlib.Structure.AutomorphismActions.C6_automorphism_card_ge_six
- Chemlib.Structure.AutomorphismActions.C6_vertexStabilizer_card_mul
- Chemlib.Structure.AutomorphismActions.C6_automorphism_card_eq_twelve
- Chemlib.Structure.AutomorphismActions.C6_edgeOrbit_card_eq_six
- Chemlib.Structure.AutomorphismActions.edgeOrbit_card_dvd_group_and_le
```

### `SA-M5-W19-PointGroupOperations-v2` (Chemlib/Structure/PointGroupOperations.lean)

```yaml
record_id: SA-M5-W19-PointGroupOperations-v2
audit_kind: catalog_entry
entry_id: M5-W19-PointGroupOperations
module: Chemlib/Structure/PointGroupOperations.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
scope: v0.17.0 full-module dual-blind re-audit after boilerplate ModelAssumptions shell retirement (26
  declarations)
derived_status: fresh
supersedes: null
baseline_commit: 52b808304b6b91afc595dc761e84673a64ac48ac
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 85b0d7d988f32a66a3fce85cea50a9644a0b73cd
audited_declarations_count: 26
audited_declarations:
- Chemlib.Structure.PointGroupOperations.rotation_mul
- Chemlib.Structure.PointGroupOperations.rotation_orthogonal
- Chemlib.Structure.PointGroupOperations.det_eq_one_or_neg_one
- Chemlib.Structure.PointGroupOperations.det_rotation
- Chemlib.Structure.PointGroupOperations.reflection_orthogonal
- Chemlib.Structure.PointGroupOperations.det_reflection
- Chemlib.Structure.PointGroupOperations.inversion_orthogonal
- Chemlib.Structure.PointGroupOperations.det_inversion
- Chemlib.Structure.PointGroupOperations.improperRotation_orthogonal
- Chemlib.Structure.PointGroupOperations.det_improperRotation
- Chemlib.Structure.PointGroupOperations.orthogonal_preserves_dot
- Chemlib.Structure.PointGroupOperations.orthogonal_preserves_norm
- Chemlib.Structure.PointGroupOperations.orthogonal_preserves_distance
- Chemlib.Structure.PointGroupOperations.inverse_eq_transpose
- Chemlib.Structure.PointGroupOperations.mem_properRotations
- Chemlib.Structure.PointGroupOperations.properRotations_normal
- Chemlib.Structure.PointGroupOperations.properRotations_index
- Chemlib.Structure.PointGroupOperations.trace_identity
- Chemlib.Structure.PointGroupOperations.trace_inversion
- Chemlib.Structure.PointGroupOperations.trace_reflection
- Chemlib.Structure.PointGroupOperations.trace_rotation
- Chemlib.Structure.PointGroupOperations.trace_improperRotation
- Chemlib.Structure.PointGroupOperations.trace_similarity
- Chemlib.Structure.PointGroupOperations.trace_conjugate
- Chemlib.Structure.PointGroupOperations.rotation_pow
- Chemlib.Structure.PointGroupOperations.cyclic_rotation_pow
```

### `SA-CORE-SURF-01-v1`

```yaml
record_id: SA-CORE-SURF-01-v1
entry_id: CORE-SURF-01
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/IsothermClass.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_faithful
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_nonneg
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_le_one
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_antiOn
- Chemlib.SurfaceAndCatalysis.IsothermClass.coverage_add_vacancy
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_zero
- Chemlib.SurfaceAndCatalysis.IsothermClass.coverage_mem_Icc
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_mem_Icc
- Chemlib.SurfaceAndCatalysis.IsothermClass.coverage_le_of_le
- Chemlib.SurfaceAndCatalysis.IsothermClass.langmuir_site_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.temkin_surface_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.mean_coverage_zero
- Chemlib.SurfaceAndCatalysis.IsothermClass.mean_coverage_monoOn
- Chemlib.SurfaceAndCatalysis.IsothermClass.competitive_slice_nonempty
audited_declarations_count: 13
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-KIN-01-v1`

```yaml
record_id: SA-CORE-KIN-01-v1
entry_id: CORE-KIN-01
audit_kind: catalog_entry
module: Chemlib/Kinetics/ActivatedRateClass.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_faithful
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Kinetics.ActivatedRateClass.rate_pos
- Chemlib.Kinetics.ActivatedRateClass.log_rate_eq
- Chemlib.Kinetics.ActivatedRateClass.log_rate_sub_log_prefactor
- Chemlib.Kinetics.ActivatedRateClass.rate_eq_prefactor_of_barrier_zero
- Chemlib.Kinetics.ActivatedRateClass.rate_le_prefactor_of_barrier_nonneg
- Chemlib.Kinetics.ActivatedRateClass.rate_strictMonoOn_of_barrier_pos
- Chemlib.Kinetics.ActivatedRateClass.rate_strictAntiOn_of_barrier_neg
- Chemlib.Kinetics.ActivatedRateClass.rate_ratio_eq_exp
- Chemlib.Kinetics.ActivatedRateClass.arrhenius_process_nonempty
- Chemlib.Kinetics.ActivatedRateClass.rate_eq_arrhenius
- Chemlib.Kinetics.ActivatedRateClass.interfacial_process_nonempty
- Chemlib.Kinetics.ActivatedRateClass.butler_volmer_anodic_nonempty
audited_declarations_count: 12
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-FOUND-04-v1`

```yaml
record_id: SA-CORE-FOUND-04-v1
entry_id: CORE-FOUND-04
audit_kind: catalog_entry
module: Chemlib/Foundations/DimensionalLawsExt.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
caveats:
- Algebraic *_value lemmas are definitional rfl restatements of total functions and remain true by Lean's total division outside the physical domain (e.g., V = b or nonpositive temperature); physical interpretation relies on the companion positivity and regularity theorems.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Foundations.DimensionalLawsExt.vdwPressureQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalTempQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalVolumeQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalPressureQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCritical_pos
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalCompressibility_eq_three_eighths
- Chemlib.Foundations.DimensionalLawsExt.bvForwardQ_value
- Chemlib.Foundations.DimensionalLawsExt.bvReverseQ_value
- Chemlib.Foundations.DimensionalLawsExt.bvCurrentQ_value
- Chemlib.Foundations.DimensionalLawsExt.bvForwardQ_pos
- Chemlib.Foundations.DimensionalLawsExt.bvReverseQ_pos
- Chemlib.Foundations.DimensionalLawsExt.bvCurrentQ_eq_sub
- Chemlib.Foundations.DimensionalLawsExt.bvCurrentQ_zero_at_eq
- Chemlib.Foundations.DimensionalLawsExt.slabFluxQ_value
- Chemlib.Foundations.DimensionalLawsExt.slabFluxQ_pos_of_drop
- Chemlib.Foundations.DimensionalLawsExt.slabFluxQ_zero_of_eq
- Chemlib.Foundations.DimensionalLawsExt.limitingCurrentQ_value
- Chemlib.Foundations.DimensionalLawsExt.limitingCurrentQ_pos
- Chemlib.Foundations.DimensionalLawsExt.eyringGibbsRateQ_value
- Chemlib.Foundations.DimensionalLawsExt.eyringGibbsRateQ_pos
- Chemlib.Foundations.DimensionalLawsExt.vantHoffSlopeQ_value
- Chemlib.Foundations.DimensionalLawsExt.vantHoffSlopeQ_hasDerivAt
audited_declarations_count: 22
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/DimensionalLawsExt.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-06-v1`

```yaml
record_id: SA-CORE-META-06-v1
entry_id: CORE-META-06
audit_kind: catalog_entry
module: Chemlib/Meta/FunProp.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_faithful
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Meta.FunProp.continuous_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.continuous_at_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.continuous_on_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.continuous_arrhenius
- Chemlib.Meta.FunProp.continuous_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_at_arrhenius
- Chemlib.Meta.FunProp.continuous_at_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_on_arrhenius
- Chemlib.Meta.FunProp.continuous_on_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_coverage
- Chemlib.Meta.FunProp.continuous_coverage_of_nonneg
- Chemlib.Meta.FunProp.continuous_at_coverage
- Chemlib.Meta.FunProp.continuous_at_coverage_of_nonneg
- Chemlib.Meta.FunProp.continuous_on_coverage
- Chemlib.Meta.FunProp.continuous_on_coverage_of_nonneg
- Chemlib.Meta.FunProp.continuous_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_at_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_on_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_partition_constant
- Chemlib.Meta.FunProp.continuous_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_at_partition_constant
- Chemlib.Meta.FunProp.continuous_at_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_on_partition_constant
- Chemlib.Meta.FunProp.continuous_on_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.continuous_at_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.continuous_on_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.continuous_chemical_potential
- Chemlib.Meta.FunProp.continuous_chemical_potential_of_pos
- Chemlib.Meta.FunProp.continuous_at_chemical_potential
- Chemlib.Meta.FunProp.continuous_at_chemical_potential_of_pos
- Chemlib.Meta.FunProp.continuous_on_chemical_potential
- Chemlib.Meta.FunProp.continuous_on_chemical_potential_of_pos
- Chemlib.Meta.FunProp.continuous_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_at_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_on_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_henry_constant
- Chemlib.Meta.FunProp.continuous_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_at_henry_constant
- Chemlib.Meta.FunProp.continuous_at_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_on_henry_constant
- Chemlib.Meta.FunProp.continuous_on_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_boltz
- Chemlib.Meta.FunProp.continuous_at_boltz
- Chemlib.Meta.FunProp.continuous_on_boltz
- Chemlib.Meta.FunProp.continuous_boltzmann_weight
- Chemlib.Meta.FunProp.continuous_at_boltzmann_weight
- Chemlib.Meta.FunProp.continuous_on_boltzmann_weight
- Chemlib.Meta.FunProp.continuous_bv_forward
- Chemlib.Meta.FunProp.continuous_at_bv_forward
- Chemlib.Meta.FunProp.continuous_on_bv_forward
- Chemlib.Meta.FunProp.continuous_bv_reverse
- Chemlib.Meta.FunProp.continuous_at_bv_reverse
- Chemlib.Meta.FunProp.continuous_on_bv_reverse
- Chemlib.Meta.FunProp.continuous_bv_current
- Chemlib.Meta.FunProp.continuous_at_bv_current
- Chemlib.Meta.FunProp.continuous_on_bv_current
- Chemlib.Meta.FunProp.continuous_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.continuous_at_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.continuous_on_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.continuous_activated_rate
- Chemlib.Meta.FunProp.continuous_at_activated_rate
- Chemlib.Meta.FunProp.continuous_on_activated_rate
- Chemlib.Meta.FunProp.continuous_pressure_fixed_volume
- Chemlib.Meta.FunProp.continuous_at_pressure_fixed_volume
- Chemlib.Meta.FunProp.continuous_on_pressure_fixed_volume
- Chemlib.Meta.FunProp.continuous_pressure
- Chemlib.Meta.FunProp.continuous_pressure_of_lt
- Chemlib.Meta.FunProp.continuous_at_pressure
- Chemlib.Meta.FunProp.continuous_at_pressure_of_lt
- Chemlib.Meta.FunProp.continuous_on_pressure
- Chemlib.Meta.FunProp.continuous_on_pressure_of_lt
- Chemlib.Meta.FunProp.continuous_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.continuous_at_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.continuous_on_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.continuous_limiting_current
- Chemlib.Meta.FunProp.continuous_at_limiting_current
- Chemlib.Meta.FunProp.continuous_on_limiting_current
- Chemlib.Meta.FunProp.differentiable_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_at_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_arrhenius
- Chemlib.Meta.FunProp.differentiable_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_at_arrhenius
- Chemlib.Meta.FunProp.differentiable_at_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_coverage
- Chemlib.Meta.FunProp.differentiable_coverage_of_nonneg
- Chemlib.Meta.FunProp.differentiable_at_coverage
- Chemlib.Meta.FunProp.differentiable_at_coverage_of_nonneg
- Chemlib.Meta.FunProp.differentiable_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_at_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_partition_constant
- Chemlib.Meta.FunProp.differentiable_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_at_partition_constant
- Chemlib.Meta.FunProp.differentiable_at_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.differentiable_at_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.differentiable_chemical_potential
- Chemlib.Meta.FunProp.differentiable_chemical_potential_of_pos
- Chemlib.Meta.FunProp.differentiable_at_chemical_potential
- Chemlib.Meta.FunProp.differentiable_at_chemical_potential_of_pos
- Chemlib.Meta.FunProp.differentiable_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_at_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_henry_constant
- Chemlib.Meta.FunProp.differentiable_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_at_henry_constant
- Chemlib.Meta.FunProp.differentiable_at_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_boltz
- Chemlib.Meta.FunProp.differentiable_at_boltz
- Chemlib.Meta.FunProp.differentiable_boltzmann_weight
- Chemlib.Meta.FunProp.differentiable_at_boltzmann_weight
- Chemlib.Meta.FunProp.differentiable_bv_forward
- Chemlib.Meta.FunProp.differentiable_at_bv_forward
- Chemlib.Meta.FunProp.differentiable_bv_reverse
- Chemlib.Meta.FunProp.differentiable_at_bv_reverse
- Chemlib.Meta.FunProp.differentiable_bv_current
- Chemlib.Meta.FunProp.differentiable_at_bv_current
- Chemlib.Meta.FunProp.differentiable_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.differentiable_at_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.differentiable_activated_rate
- Chemlib.Meta.FunProp.differentiable_at_activated_rate
- Chemlib.Meta.FunProp.differentiable_pressure_fixed_volume
- Chemlib.Meta.FunProp.differentiable_at_pressure_fixed_volume
- Chemlib.Meta.FunProp.differentiable_pressure
- Chemlib.Meta.FunProp.differentiable_pressure_of_lt
- Chemlib.Meta.FunProp.differentiable_at_pressure
- Chemlib.Meta.FunProp.differentiable_at_pressure_of_lt
- Chemlib.Meta.FunProp.differentiable_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.differentiable_at_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.differentiable_limiting_current
- Chemlib.Meta.FunProp.differentiable_at_limiting_current
- Chemlib.Meta.FunProp.continuous_at_arrhenius_current
- Chemlib.Meta.FunProp.continuous_on_coverage_path
- Chemlib.Meta.FunProp.differentiable_at_activated_current
audited_declarations_count: 133
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/FunProp.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-07-v1`

```yaml
record_id: SA-CORE-META-07-v1
entry_id: CORE-META-07
audit_kind: catalog_entry
module: Chemlib/Meta/PositivityExt.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
caveats:
- Positivity smoke theorems such as adsorption_and_rate_pos and ensemble_rate_product_pos rely on Real.exp positivity for all real arguments and do not enforce T > 0 or beta > 0 explicitly in their signatures.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Meta.PositivityExt.thermal_scales_pos
- Chemlib.Meta.PositivityExt.adsorption_and_rate_pos
- Chemlib.Meta.PositivityExt.partial_currents_pos
- Chemlib.Meta.PositivityExt.transport_factors_pos
- Chemlib.Meta.PositivityExt.ensemble_rate_product_pos
audited_declarations_count: 5
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/DimensionalLawsExt.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/PositivityExt.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-04-v8`

```yaml
record_id: SA-CORE-META-04-v8
entry_id: CORE-META-04
audit_kind: catalog_entry
module: Chemlib/Meta/Automation.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_faithful
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-CORE-META-04-v7
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Meta.Automation.scaledHenryConstant_pos
- Chemlib.Meta.Automation.adsorptionLoading_dimension
- Chemlib.Meta.Automation.activatedArrhenius_mono
- Chemlib.Meta.Automation.henryPressure_si
- Chemlib.Meta.Automation.weightedActivatedRate_pos
- Chemlib.Meta.Automation.activatedArrhenius_zero_barriers
- Chemlib.Meta.Automation.thermal_energy_pos
- Chemlib.Meta.Automation.continuous_barrier_rate
audited_declarations_count: 8
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/DimensionalLawsExt.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Automation.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/FunProp.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/PositivityExt.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/Tactics.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W5-FinsetEnsemble-v2`

```yaml
record_id: SA-M6-W5-FinsetEnsemble-v2
entry_id: M6-W5-FinsetEnsemble
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/FinsetEnsemble.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-M6-W5-FinsetEnsemble-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
caveats:
- Finite classical state space with counting measure and one Boltzmann factor per state, excluding quantum statistics, continuum density of states, and thermodynamic-limit corrections.
- 'Added physical-domain guards (_hβ : 0 < β on zwanzig and _hkT : 0 < kT on kT-form theorems) restrict theorem usage to positive thermal scales, while the underlying freeEnergy definition remains Lean-totalized at β = 0.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_sum
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_on_shell
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_const
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_scale
- Chemlib.StatisticalMechanics.FinsetEnsemble.reweight
- Chemlib.StatisticalMechanics.FinsetEnsemble.zwanzig
- Chemlib.StatisticalMechanics.FinsetEnsemble.gibbs_upper
- Chemlib.StatisticalMechanics.FinsetEnsemble.gibbs_bogoliubov
- Chemlib.StatisticalMechanics.FinsetEnsemble.variance_nonneg
- Chemlib.StatisticalMechanics.FinsetEnsemble.variance_eq_centered
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_hasDerivAt
- Chemlib.StatisticalMechanics.FinsetEnsemble.freeEnergy_path_hasDerivAt
- Chemlib.StatisticalMechanics.FinsetEnsemble.moment_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.log_partition_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_energy_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_ratio
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_le_of_energy_le
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_lt_one_of_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypePartition_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypePartition_ge_lowest
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeFreeEnergy_le_energy
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeWeights_sum_one
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeAverage_const
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeAverage_bounds
audited_declarations_count: 28
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-HeatCapacityRelations-v2`

```yaml
record_id: SA-M5-W19-HeatCapacityRelations-v2
entry_id: M5-W19-HeatCapacityRelations
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/HeatCapacityRelations.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-M5-W19-HeatCapacityRelations-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- Local single-phase volume-branch hypothesis (VolumeBranch/ChartAt) requires a C² invertible pressure-volume branch and excludes spinodal, critical, and phase-coexistence regimes.
- Stability and heat-capacity-ratio inequalities take positive compressibility, positive heat capacity, and nonzero expansion as explicit local hypotheses; added _hV and _hF guards restrict theorem usage to the positive-volume C² regime.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Thermodynamics.HeatCapacityRelations.entropy_volume_eq_pressure_temperature
- Chemlib.Thermodynamics.HeatCapacityRelations.entropy_isobar_chainRule
- Chemlib.Thermodynamics.HeatCapacityRelations.pressure_implicit_partials
- Chemlib.Thermodynamics.HeatCapacityRelations.isothermalCompressibility_eq_inverse_slope
- Chemlib.Thermodynamics.HeatCapacityRelations.pressure_temperature_eq_expansion_div_compressibility
- Chemlib.Thermodynamics.HeatCapacityRelations.mayer_identity
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_internalEnergy_partial
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_neg_temperature_mul_curvature
- Chemlib.Thermodynamics.HeatCapacityRelations.thermal_stability_iff
- Chemlib.Thermodynamics.HeatCapacityRelations.mechanical_stability_iff
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_le_cp
- Chemlib.Thermodynamics.HeatCapacityRelations.one_le_heatCapacityRatio
- Chemlib.Thermodynamics.HeatCapacityRelations.one_lt_heatCapacityRatio
- Chemlib.Thermodynamics.HeatCapacityRelations.cp_mul_adiabaticCompressibility
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_pressure
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_volumeBranch
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_cp_sub_cv
audited_declarations_count: 17
watched_files:
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-THERMO-01-v1`

```yaml
record_id: SA-CORE-THERMO-01-v1
entry_id: CORE-THERMO-01
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/EquationOfStateClass.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  gpt_6_3_astra: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- The generic EquationOfState carrier admits arbitrary single-phase pressure laws without imposing global thermodynamic stability or a caloric equation of state; internalPressure_eq_zero_of_linear_in_temp checks pointwise temperature linearity at (T, V).
- compressibilityFactor, isothermalSlope, isochoricSlope, and internalPressure are Lean-totalized at T = 0 or non-differentiable points, while the registered physical theorems guard T > 0, V > minVolume, and HasDerivAt.
provenance:
  generating_model_family: claude
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Thermodynamics.EquationOfStateClass.compressibilityFactor_eq_one_iff
- Chemlib.Thermodynamics.EquationOfStateClass.pressure_eq_ideal_of_compressibility_eq_one
- Chemlib.Thermodynamics.EquationOfStateClass.compressibilityFactor_pos_of_pressure_pos
- Chemlib.Thermodynamics.EquationOfStateClass.internalPressure_eq_of_hasDerivAt
- Chemlib.Thermodynamics.EquationOfStateClass.internalPressure_eq_zero_of_linear_in_temp
- Chemlib.Thermodynamics.EquationOfStateClass.isothermalSlope_eq_of_hasDerivAt
- Chemlib.Thermodynamics.EquationOfStateClass.idealGas_compressibility_eq_one
- Chemlib.Thermodynamics.EquationOfStateClass.idealGas_internalPressure_eq_zero
- Chemlib.Thermodynamics.EquationOfStateClass.vdw_internalPressure_eq
- Chemlib.Thermodynamics.EquationOfStateClass.vdw_critical_compressibility
audited_declarations_count: 10
watched_files:
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-STATMECH-02-v1`

```yaml
record_id: SA-CORE-STATMECH-02-v1
entry_id: CORE-STATMECH-02
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/CanonicalSystem.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: null
auditors:
  gpt_6_3_astra: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- 'Fixed-volume classical canonical carrier: the fluctuation-dissipation relation heatCapacity = invTemp^2 * energyVariance and freeEnergy_eq are carrier axioms rather than derived from a microscopic Hamiltonian, and energy-unit normalization for per-particle vs molar heat capacities is supplied by the caller.'
- CanonicalEnsemble permits invTemp = 0 where freeEnergy_eq is Lean-totalized to 0; the physical free-energy and partition theorems explicitly guard 0 < invTemp or invTemp ≠ 0.
provenance:
  generating_model_family: claude
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacity_nonneg
- Chemlib.StatisticalMechanics.CanonicalSystem.freeEnergy_physical
- Chemlib.StatisticalMechanics.CanonicalSystem.log_partitionZ_eq
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityPerParticle_nonneg
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityMolar_nonneg
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityMolar_eq_mul_perParticle
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityPerParticle_eq_div_sq
audited_declarations_count: 7
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W15-TemkinIsotherm-v7`

```yaml
record_id: SA-M4-W15-TemkinIsotherm-v7
entry_id: M4-W15-TemkinIsotherm
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-M4-W15-TemkinIsotherm-v6
auditors:
  gpt_6_3_astra: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- The logarithmic Temkin expression is an intermediate-pressure approximation to the uniform-heat-rank Langmuir integral (exact only when Kmax * Kmin * p^2 = 1) assuming independent local Langmuir sites without lateral interactions; the added 0 < a guard closes prior a = 0 totalization on temkin_logPressure_affine.
provenance:
  generating_model_family: claude
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_eq_logRatio
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_langmuir_bounds
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.lowPressure_error
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.highPressure_error
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_tendsto_zero
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_tendsto_one
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.homogeneous_limit
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.intermediate_error_identity
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.intermediate_error_bound
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_exact_iff
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_admissible_iff
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_interior_counterexample
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_logPressure_affine
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_logPressure_shape
audited_declarations_count: 14
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-VanDerWaals-v2`

```yaml
record_id: SA-M4-W9-VanDerWaals-v2
entry_id: M4-W9-VanDerWaals
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/VanDerWaals.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-M4-W9-VanDerWaals-v1
auditors:
  gpt_6_3_astra: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- 'Homogeneous single-component mean-field equation of state with constant a and b: excludes critical fluctuations (fixing Zc = 3/8) and Maxwell equal-area phase coexistence, and treats Helmholtz free energy, entropy, and internal energy as configurational contributions up to a temperature-only ideal-gas term.'
- Added b < V and 0 < V guards close prior non-fluid-branch totalization on Helmholtz and internal-energy derivative theorems; reduced-coordinate and subcritical_deriv_pos identities remain stated for general real T while physical interpretation uses 0 < T.
provenance:
  generating_model_family: claude
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Thermodynamics.VanDerWaals.pressure_hasDerivAt
- Chemlib.Thermodynamics.VanDerWaals.pressure_deriv_hasDerivAt
- Chemlib.Thermodynamics.VanDerWaals.isCritical_iff
- Chemlib.Thermodynamics.VanDerWaals.existsUnique_criticalPoint
- Chemlib.Thermodynamics.VanDerWaals.critical_pressure
- Chemlib.Thermodynamics.VanDerWaals.critical_constants_iff
- Chemlib.Thermodynamics.VanDerWaals.critical_compressibility
- Chemlib.Thermodynamics.VanDerWaals.supercritical_deriv_neg
- Chemlib.Thermodynamics.VanDerWaals.supercritical_strictAntiOn
- Chemlib.Thermodynamics.VanDerWaals.subcritical_deriv_pos
- Chemlib.Thermodynamics.VanDerWaals.subcritical_spinodal_interval
- Chemlib.Thermodynamics.VanDerWaals.reducedVolume_gt_third
- Chemlib.Thermodynamics.VanDerWaals.corresponding_states_equation
- Chemlib.Thermodynamics.VanDerWaals.reducedPressure_eq
- Chemlib.Thermodynamics.VanDerWaals.corresponding_states
- Chemlib.Thermodynamics.VanDerWaals.modelAssumptions_nonempty
- Chemlib.Thermodynamics.VanDerWaals.helmholtzFreeEnergy_hasDerivAt_volume
- Chemlib.Thermodynamics.VanDerWaals.pressure_eq_neg_deriv_helmholtz
- Chemlib.Thermodynamics.VanDerWaals.helmholtzFreeEnergy_hasDerivAt_temp
- Chemlib.Thermodynamics.VanDerWaals.helmholtz_legendre_internalEnergy
- Chemlib.Thermodynamics.VanDerWaals.vdwInternalEnergy_hasDerivAt_volume
- Chemlib.Thermodynamics.VanDerWaals.thermodynamic_internal_pressure
audited_declarations_count: 22
watched_files:
- Chemlib/Thermodynamics/VanDerWaals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W26-LimitingCurrent-v2`

```yaml
record_id: SA-M5-W26-LimitingCurrent-v2
entry_id: M5-W26-LimitingCurrent
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/LimitingCurrent.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-M5-W26-LimitingCurrent-v1
auditors:
  gpt_6_3_astra: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- Steady stagnant planar Nernst diffusion layer with constant diffusivity, supporting electrolyte (zero migration and convection), and no interfacial kinetics.
- Added 0 < cs guard closes prior totalized log(0) in concentrationOverpotential_eq_surface; algebraic mass-transfer identities remain unguarded total expressions and limitingCurrent_hasDerivAt_thickness assumes only δ ≠ 0.
provenance:
  generating_model_family: claude
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.Electrochemistry.LimitingCurrent.migration_vanishes
- Chemlib.Electrochemistry.LimitingCurrent.toFick
- Chemlib.Electrochemistry.LimitingCurrent.concentration_profile
- Chemlib.Electrochemistry.LimitingCurrent.flux_eq
- Chemlib.Electrochemistry.LimitingCurrent.faraday_current
- Chemlib.Electrochemistry.LimitingCurrent.current_eq_massTransfer
- Chemlib.Electrochemistry.LimitingCurrent.current_eq
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq_massTransfer
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq_current_zero
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_pos
- Chemlib.Electrochemistry.LimitingCurrent.le_limiting_iff_surface_nonneg
- Chemlib.Electrochemistry.LimitingCurrent.eq_limiting_iff_surface_zero
- Chemlib.Electrochemistry.LimitingCurrent.surface_relation
- Chemlib.Electrochemistry.LimitingCurrent.isLUB_limitingCurrent
- Chemlib.Electrochemistry.LimitingCurrent.isGreatest_limitingCurrent
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_scale_bulk
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictMono_bulk
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictMono_diffusivity
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictAntiOn_thickness
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_hasDerivAt_thickness
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_eq_surface
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_nonpos
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_strictAntiOn
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_tendsto_atBot
audited_declarations_count: 25
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W20-ContaminantTransport-v4`

```yaml
record_id: SA-M5-W20-ContaminantTransport-v4
entry_id: M5-W20-ContaminantTransport
audit_kind: catalog_entry
module: Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
audited_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
verdict: verified_with_caveats
scope: independent dual-blind semantic audit for v0.20.0
derived_status: fresh
supersedes: SA-M5-W20-ContaminantTransport-v3
auditors:
  gpt_6_3_astra: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
caveats:
- Instantaneous linear equilibrium sorption in a saturated homogeneous 1D constant-coefficient medium with whole-line initial step jump, aqueous-only flux, and no decay or rate-limited sorption.
- Added 0 < D and 0 < R guards close prior trivial totalization on stepSolution_midpoint and stepSolution_at_arrival; auxiliary algebraic identities (arrivalTime_eq, arrivalTime_fixed_discharge, stepSolution_of_pos, midpoint_hasDerivAt) remain unguarded total formulas outside positive transport parameters.
provenance:
  generating_model_family: claude
  independent_of_author: true
  review_commit: 7e4a7b52051506aaf751d7db354e9862f0ce2d7e
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.one_le_retardation
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.neg_flux_deriv
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.retardedADE_of_massBalance
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.frontVelocity_bounds
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_eq
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictMono_distribution
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictMono_density
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictAntiOn_porosity
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_fixed_discharge
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_zero
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_tendsto_atTop
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_tendsto_atBot
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_at_zero
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_of_pos
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_retardedADE
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_initial_trace
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_midpoint
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_at_arrival
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.midpoint_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_sharp_front
audited_declarations_count: 21
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-FOUND-01-v5`

```yaml
record_id: SA-CORE-FOUND-01-v5
entry_id: CORE-FOUND-01
audit_kind: catalog_entry
module: Chemlib/Foundations/Units.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-FOUND-01-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.Units.concentration_add_volume
- Chemlib.Foundations.Units.reactionRate_add_time
- Chemlib.Foundations.Units.electricPotential_add_charge
- Chemlib.Foundations.Units.avogadroConstant_pos
- Chemlib.Foundations.Units.boltzmannConstant_pos
- Chemlib.Foundations.Units.elementaryCharge_pos
- Chemlib.Foundations.Units.planckConstant_pos
- Chemlib.Foundations.Units.gasConstant_pos
- Chemlib.Foundations.Units.faradayConstant_pos
- Chemlib.Foundations.Units.gasConstant_value_eq
- Chemlib.Foundations.Units.faradayConstant_value_eq
- Chemlib.Foundations.Units.Quantity.add_value
- Chemlib.Foundations.Units.Quantity.sub_value
- Chemlib.Foundations.Units.Quantity.mul_value
- Chemlib.Foundations.Units.Quantity.div_value
- Chemlib.Foundations.Units.Quantity.add_sub_cancel
- Chemlib.Foundations.Units.pressure_add_volume
- Chemlib.Foundations.Units.amount_add_molarVolume
- Chemlib.Foundations.Units.amount_add_molarEntropy_add_temperature
- Chemlib.Foundations.Units.dimensionless_sub_frequency
- Chemlib.Foundations.Units.entropy_add_temperature
- Chemlib.Foundations.Units.molarEntropy_add_temperature
- Chemlib.Foundations.Units.molarEnergy_sub_molarEnergy
- Chemlib.Foundations.Units.molarEnergy_sub_molarCharge
- Chemlib.Foundations.Units.reciprocalAmount_add_energy
- Chemlib.Foundations.Units.Quantity.value_injective
- Chemlib.Foundations.Units.Quantity.valueAddEquiv_apply
- Chemlib.Foundations.Units.Quantity.valueLinearEquiv_apply
- Chemlib.Foundations.Units.Quantity.valueOrderIso_apply
- Chemlib.Foundations.Units.Quantity.le_iff
- Chemlib.Foundations.Units.Quantity.lt_iff
- Chemlib.Foundations.Units.Quantity.pos_iff
- Chemlib.Foundations.Units.Quantity.nonneg_iff
- Chemlib.Foundations.Units.Quantity.zero_value
- Chemlib.Foundations.Units.Quantity.neg_value
- Chemlib.Foundations.Units.Quantity.smul_value
- Chemlib.Foundations.Units.Quantity.nsmul_value
- Chemlib.Foundations.Units.Quantity.zsmul_value
- Chemlib.Foundations.Units.Quantity.cast_rfl
- Chemlib.Foundations.Units.Quantity.cast_cast
- Chemlib.Foundations.Units.Quantity.cast_zero
- Chemlib.Foundations.Units.Quantity.cast_add
- Chemlib.Foundations.Units.Quantity.cast_sub
- Chemlib.Foundations.Units.Quantity.cast_neg
- Chemlib.Foundations.Units.Quantity.cast_smul
- Chemlib.Foundations.Units.Quantity.one_value
- Chemlib.Foundations.Units.Quantity.inv_value
- Chemlib.Foundations.Units.Quantity.pow_value
- Chemlib.Foundations.Units.Quantity.zpow_value
- Chemlib.Foundations.Units.Quantity.abs_value
- Chemlib.Foundations.Units.Quantity.exp_value
- Chemlib.Foundations.Units.Quantity.log_value
- Chemlib.Foundations.Units.Quantity.exp_pos
- Chemlib.Foundations.Units.Quantity.abs_nonneg
- Chemlib.Foundations.Units.Quantity.mul_pos_value
- Chemlib.Foundations.Units.Quantity.div_pos_value
- Chemlib.Foundations.Units.Quantity.inv_pos_value
- Chemlib.Foundations.Units.force_sub_area
- Chemlib.Foundations.Units.energy_sub_time
- Chemlib.Foundations.Units.molarMass_add_concentration
audited_declarations_count: 60
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-FOUND-02-v12`

```yaml
record_id: SA-CORE-FOUND-02-v12
entry_id: CORE-FOUND-02
audit_kind: catalog_entry
module: Chemlib/Foundations/DimensionalLaws.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-FOUND-02-v11
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.idealGas_scale_amount
- Chemlib.Foundations.DimensionalLaws.henryPressure_value
- Chemlib.Foundations.DimensionalLaws.henryPressure_strictMono_of_pos_H
- Chemlib.Foundations.DimensionalLaws.henryPressure_strictMono_of_pos_x
- Chemlib.Foundations.DimensionalLaws.molarThermalEnergy_eq_avogadro_mul_thermalEnergy
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_eq_mul_exp
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_pos
- Chemlib.Foundations.DimensionalLaws.nernstPotential_value
- Chemlib.Foundations.DimensionalLaws.nernstPotential_at_one
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particleEnergy
- Chemlib.Foundations.DimensionalLaws.molarThermalEnergy_pos
- Chemlib.Foundations.DimensionalLaws.langmuirCoverage_value
- Chemlib.Foundations.DimensionalLaws.langmuirCoverage_pos
- Chemlib.Foundations.DimensionalLaws.langmuirAdsorbed_value
- Chemlib.Foundations.DimensionalLaws.henryConstantQ_value
- Chemlib.Foundations.DimensionalLaws.henryConstantQ_pos
audited_declarations_count: 24
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-FOUND-03-v3`

```yaml
record_id: SA-CORE-FOUND-03-v3
entry_id: CORE-FOUND-03
audit_kind: catalog_entry
module: Chemlib/Foundations/UnitSystems.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-FOUND-03-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.UnitSystems.dimScale_pos
- Chemlib.Foundations.UnitSystems.dimScale_zero
- Chemlib.Foundations.UnitSystems.dimScale_base
- Chemlib.Foundations.UnitSystems.dimScale_si
- Chemlib.Foundations.UnitSystems.dimScale_add
- Chemlib.Foundations.UnitSystems.dimScale_neg
- Chemlib.Foundations.UnitSystems.dimScale_sub
- Chemlib.Foundations.UnitSystems.dimScale_smul
- Chemlib.Foundations.UnitSystems.dimScale_mul_scale
- Chemlib.Foundations.UnitSystems.dimScale_inv_scale
- Chemlib.Foundations.UnitSystems.toUnits_ofUnits
- Chemlib.Foundations.UnitSystems.ofUnits_toUnits
- Chemlib.Foundations.UnitSystems.toUnits_si
- Chemlib.Foundations.UnitSystems.toUnits_cast
- Chemlib.Foundations.UnitSystems.toUnits_add
- Chemlib.Foundations.UnitSystems.toUnits_smul
- Chemlib.Foundations.UnitSystems.toUnits_mul
- Chemlib.Foundations.UnitSystems.toUnits_div
- Chemlib.Foundations.UnitSystems.toUnits_strictMono
- Chemlib.Foundations.UnitSystems.hasDerivAt_toUnits
- Chemlib.Foundations.UnitSystems.intervalIntegral_toUnits
- Chemlib.Foundations.UnitSystems.eV_mul_avogadro_eq_faraday
- Chemlib.Foundations.UnitSystems.atomicUnitScale_energy
- Chemlib.Foundations.UnitSystems.atomicUnitScale_charge
- Chemlib.Foundations.UnitSystems.atomicUnitScale_boltzmann
- Chemlib.Foundations.UnitSystems.unitScale_nonempty
- Chemlib.Foundations.UnitSystems.toUnits_le_toUnits
audited_declarations_count: 27
watched_files:
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-FOUND-04-v2`

```yaml
record_id: SA-CORE-FOUND-04-v2
entry_id: CORE-FOUND-04
audit_kind: catalog_entry
module: Chemlib/Foundations/DimensionalLawsExt.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-FOUND-04-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Algebraic *_value lemmas are definitional rfl restatements of total functions and remain true by Lean's total division outside the physical domain (e.g., V = b or nonpositive temperature); physical interpretation relies on the companion positivity and regularity theorems.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.DimensionalLawsExt.vdwPressureQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalTempQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalVolumeQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalPressureQ_value
- Chemlib.Foundations.DimensionalLawsExt.vdwCritical_pos
- Chemlib.Foundations.DimensionalLawsExt.vdwCriticalCompressibility_eq_three_eighths
- Chemlib.Foundations.DimensionalLawsExt.bvForwardQ_value
- Chemlib.Foundations.DimensionalLawsExt.bvReverseQ_value
- Chemlib.Foundations.DimensionalLawsExt.bvCurrentQ_value
- Chemlib.Foundations.DimensionalLawsExt.bvForwardQ_pos
- Chemlib.Foundations.DimensionalLawsExt.bvReverseQ_pos
- Chemlib.Foundations.DimensionalLawsExt.bvCurrentQ_eq_sub
- Chemlib.Foundations.DimensionalLawsExt.bvCurrentQ_zero_at_eq
- Chemlib.Foundations.DimensionalLawsExt.slabFluxQ_value
- Chemlib.Foundations.DimensionalLawsExt.slabFluxQ_pos_of_drop
- Chemlib.Foundations.DimensionalLawsExt.slabFluxQ_zero_of_eq
- Chemlib.Foundations.DimensionalLawsExt.limitingCurrentQ_value
- Chemlib.Foundations.DimensionalLawsExt.limitingCurrentQ_pos
- Chemlib.Foundations.DimensionalLawsExt.eyringGibbsRateQ_value
- Chemlib.Foundations.DimensionalLawsExt.eyringGibbsRateQ_pos
- Chemlib.Foundations.DimensionalLawsExt.vantHoffSlopeQ_value
- Chemlib.Foundations.DimensionalLawsExt.vantHoffSlopeQ_hasDerivAt
audited_declarations_count: 22
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/DimensionalLawsExt.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-KIN-01-v2`

```yaml
record_id: SA-CORE-KIN-01-v2
entry_id: CORE-KIN-01
audit_kind: catalog_entry
module: Chemlib/Kinetics/ActivatedRateClass.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic re-audit after Track 1 typeclass expansion (ButlerVolmerCathodic, MarcusElectronTransfer, positive-rt detailed-balance ratio, molarRate Premises bridge)
derived_status: fresh
supersedes: SA-CORE-KIN-01-v1
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.ActivatedRateClass.rate_pos
- Chemlib.Kinetics.ActivatedRateClass.log_rate_eq
- Chemlib.Kinetics.ActivatedRateClass.log_rate_sub_log_prefactor
- Chemlib.Kinetics.ActivatedRateClass.rate_eq_prefactor_of_barrier_zero
- Chemlib.Kinetics.ActivatedRateClass.rate_le_prefactor_of_barrier_nonneg
- Chemlib.Kinetics.ActivatedRateClass.rate_strictMonoOn_of_barrier_pos
- Chemlib.Kinetics.ActivatedRateClass.rate_strictAntiOn_of_barrier_neg
- Chemlib.Kinetics.ActivatedRateClass.rate_ratio_eq_exp
- Chemlib.Kinetics.ActivatedRateClass.arrhenius_process_nonempty
- Chemlib.Kinetics.ActivatedRateClass.rate_eq_arrhenius
- Chemlib.Kinetics.ActivatedRateClass.interfacial_process_nonempty
- Chemlib.Kinetics.ActivatedRateClass.butler_volmer_anodic_nonempty
- Chemlib.Kinetics.ActivatedRateClass.molarRate_pos
- Chemlib.Kinetics.ActivatedRateClass.butler_volmer_cathodic_nonempty
- Chemlib.Kinetics.ActivatedRateClass.butlerVolmer_rate_ratio
- Chemlib.Kinetics.ActivatedRateClass.marcusElectronTransfer_nonempty
- Chemlib.Kinetics.ActivatedRateClass.MarcusElectronTransfer.rate_eq_prefactor_iff
audited_declarations_count: 17
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-02-v3`

```yaml
record_id: SA-CORE-META-02-v3
entry_id: CORE-META-02
audit_kind: catalog_entry
module: Chemlib/Meta/Attributes.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-META-02-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Meta.Attributes.dim_add_sub_cancel
- Chemlib.Meta.Attributes.dim_smul_sub_self
- Chemlib.Meta.Attributes.dim_sub_self
- Chemlib.Meta.Attributes.dim_sub_add_cancel
audited_declarations_count: 4
watched_files:
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-03-v9`

```yaml
record_id: SA-CORE-META-03-v9
entry_id: CORE-META-03
audit_kind: catalog_entry
module: Chemlib/Meta/Positivity.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-META-03-v8
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Meta.Positivity.siConstants_pos_by_positivity
- Chemlib.Meta.Positivity.quantity_exp_pos_by_positivity
- Chemlib.Meta.Positivity.quantity_abs_nonneg_by_positivity
- Chemlib.Meta.Positivity.partitionConstant_pos_by_positivity
- Chemlib.Meta.Positivity.arrhenius_pos_by_positivity
- Chemlib.Meta.Positivity.arrhenius_nonneg_by_positivity
- Chemlib.Meta.Positivity.langmuir_coverage_pos_by_positivity
- Chemlib.Meta.Positivity.langmuir_coverage_nonneg_by_positivity
- Chemlib.Meta.Positivity.langmuirK_pos_by_positivity
- Chemlib.Meta.Positivity.boltzmann_Z_and_boltz_pos_by_positivity
- Chemlib.Meta.Positivity.henryConstant_pos_by_positivity
- Chemlib.Meta.Positivity.butlerVolmer_branches_pos_by_positivity
- Chemlib.Meta.Positivity.nernstSlope_and_equilibriumConstant_pos_by_positivity
- Chemlib.Meta.Positivity.composite_chemistry_pos_by_positivity
- Chemlib.Meta.Positivity.dimScale_pos_by_positivity
- Chemlib.Meta.Positivity.partitionZ_pos_by_positivity
- Chemlib.Meta.Positivity.prob_pos_by_positivity
- Chemlib.Meta.Positivity.excitationPartition_pos_by_positivity
- Chemlib.Meta.Positivity.inverseThermalVoltage_pos_by_positivity
- Chemlib.Meta.Positivity.activatedRate_pos_by_positivity
audited_declarations_count: 20
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-04-v9`

```yaml
record_id: SA-CORE-META-04-v9
entry_id: CORE-META-04
audit_kind: catalog_entry
module: Chemlib/Meta/Automation.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-META-04-v8
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Meta.Automation.scaledHenryConstant_pos
- Chemlib.Meta.Automation.adsorptionLoading_dimension
- Chemlib.Meta.Automation.activatedArrhenius_mono
- Chemlib.Meta.Automation.henryPressure_si
- Chemlib.Meta.Automation.weightedActivatedRate_pos
- Chemlib.Meta.Automation.activatedArrhenius_zero_barriers
- Chemlib.Meta.Automation.thermal_energy_pos
- Chemlib.Meta.Automation.continuous_barrier_rate
audited_declarations_count: 8
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/DimensionalLawsExt.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Automation.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/FunProp.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/PositivityExt.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/Tactics.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-05-v3`

```yaml
record_id: SA-CORE-META-05-v3
entry_id: CORE-META-05
audit_kind: catalog_entry
module: Chemlib/Meta/Tactics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-META-05-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Meta.Tactics.pressure_mul_volume_dimension
- Chemlib.Meta.Tactics.scaled_add_value
audited_declarations_count: 2
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/Tactics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-06-v2`

```yaml
record_id: SA-CORE-META-06-v2
entry_id: CORE-META-06
audit_kind: catalog_entry
module: Chemlib/Meta/FunProp.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-META-06-v1
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Meta.FunProp.continuous_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.continuous_at_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.continuous_on_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.continuous_arrhenius
- Chemlib.Meta.FunProp.continuous_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_at_arrhenius
- Chemlib.Meta.FunProp.continuous_at_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_on_arrhenius
- Chemlib.Meta.FunProp.continuous_on_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_coverage
- Chemlib.Meta.FunProp.continuous_coverage_of_nonneg
- Chemlib.Meta.FunProp.continuous_at_coverage
- Chemlib.Meta.FunProp.continuous_at_coverage_of_nonneg
- Chemlib.Meta.FunProp.continuous_on_coverage
- Chemlib.Meta.FunProp.continuous_on_coverage_of_nonneg
- Chemlib.Meta.FunProp.continuous_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_at_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_on_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_partition_constant
- Chemlib.Meta.FunProp.continuous_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_at_partition_constant
- Chemlib.Meta.FunProp.continuous_at_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_on_partition_constant
- Chemlib.Meta.FunProp.continuous_on_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.continuous_at_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.continuous_on_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.continuous_chemical_potential
- Chemlib.Meta.FunProp.continuous_chemical_potential_of_pos
- Chemlib.Meta.FunProp.continuous_at_chemical_potential
- Chemlib.Meta.FunProp.continuous_at_chemical_potential_of_pos
- Chemlib.Meta.FunProp.continuous_on_chemical_potential
- Chemlib.Meta.FunProp.continuous_on_chemical_potential_of_pos
- Chemlib.Meta.FunProp.continuous_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_at_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_on_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.continuous_henry_constant
- Chemlib.Meta.FunProp.continuous_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_at_henry_constant
- Chemlib.Meta.FunProp.continuous_at_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_on_henry_constant
- Chemlib.Meta.FunProp.continuous_on_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.continuous_boltz
- Chemlib.Meta.FunProp.continuous_at_boltz
- Chemlib.Meta.FunProp.continuous_on_boltz
- Chemlib.Meta.FunProp.continuous_boltzmann_weight
- Chemlib.Meta.FunProp.continuous_at_boltzmann_weight
- Chemlib.Meta.FunProp.continuous_on_boltzmann_weight
- Chemlib.Meta.FunProp.continuous_bv_forward
- Chemlib.Meta.FunProp.continuous_at_bv_forward
- Chemlib.Meta.FunProp.continuous_on_bv_forward
- Chemlib.Meta.FunProp.continuous_bv_reverse
- Chemlib.Meta.FunProp.continuous_at_bv_reverse
- Chemlib.Meta.FunProp.continuous_on_bv_reverse
- Chemlib.Meta.FunProp.continuous_bv_current
- Chemlib.Meta.FunProp.continuous_at_bv_current
- Chemlib.Meta.FunProp.continuous_on_bv_current
- Chemlib.Meta.FunProp.continuous_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.continuous_at_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.continuous_on_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.continuous_activated_rate
- Chemlib.Meta.FunProp.continuous_at_activated_rate
- Chemlib.Meta.FunProp.continuous_on_activated_rate
- Chemlib.Meta.FunProp.continuous_pressure_fixed_volume
- Chemlib.Meta.FunProp.continuous_at_pressure_fixed_volume
- Chemlib.Meta.FunProp.continuous_on_pressure_fixed_volume
- Chemlib.Meta.FunProp.continuous_pressure
- Chemlib.Meta.FunProp.continuous_pressure_of_lt
- Chemlib.Meta.FunProp.continuous_at_pressure
- Chemlib.Meta.FunProp.continuous_at_pressure_of_lt
- Chemlib.Meta.FunProp.continuous_on_pressure
- Chemlib.Meta.FunProp.continuous_on_pressure_of_lt
- Chemlib.Meta.FunProp.continuous_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.continuous_at_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.continuous_on_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.continuous_limiting_current
- Chemlib.Meta.FunProp.continuous_at_limiting_current
- Chemlib.Meta.FunProp.continuous_on_limiting_current
- Chemlib.Meta.FunProp.differentiable_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_at_arrhenius_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_arrhenius
- Chemlib.Meta.FunProp.differentiable_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_at_arrhenius
- Chemlib.Meta.FunProp.differentiable_at_arrhenius_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_coverage
- Chemlib.Meta.FunProp.differentiable_coverage_of_nonneg
- Chemlib.Meta.FunProp.differentiable_at_coverage
- Chemlib.Meta.FunProp.differentiable_at_coverage_of_nonneg
- Chemlib.Meta.FunProp.differentiable_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_at_partition_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_partition_constant
- Chemlib.Meta.FunProp.differentiable_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_at_partition_constant
- Chemlib.Meta.FunProp.differentiable_at_partition_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.differentiable_at_chemical_potential_fixed_activity
- Chemlib.Meta.FunProp.differentiable_chemical_potential
- Chemlib.Meta.FunProp.differentiable_chemical_potential_of_pos
- Chemlib.Meta.FunProp.differentiable_at_chemical_potential
- Chemlib.Meta.FunProp.differentiable_at_chemical_potential_of_pos
- Chemlib.Meta.FunProp.differentiable_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_at_henry_constant_fixed_temperature
- Chemlib.Meta.FunProp.differentiable_henry_constant
- Chemlib.Meta.FunProp.differentiable_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_at_henry_constant
- Chemlib.Meta.FunProp.differentiable_at_henry_constant_of_temperature_ne_zero
- Chemlib.Meta.FunProp.differentiable_boltz
- Chemlib.Meta.FunProp.differentiable_at_boltz
- Chemlib.Meta.FunProp.differentiable_boltzmann_weight
- Chemlib.Meta.FunProp.differentiable_at_boltzmann_weight
- Chemlib.Meta.FunProp.differentiable_bv_forward
- Chemlib.Meta.FunProp.differentiable_at_bv_forward
- Chemlib.Meta.FunProp.differentiable_bv_reverse
- Chemlib.Meta.FunProp.differentiable_at_bv_reverse
- Chemlib.Meta.FunProp.differentiable_bv_current
- Chemlib.Meta.FunProp.differentiable_at_bv_current
- Chemlib.Meta.FunProp.differentiable_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.differentiable_at_activated_rate_fixed_rt
- Chemlib.Meta.FunProp.differentiable_activated_rate
- Chemlib.Meta.FunProp.differentiable_at_activated_rate
- Chemlib.Meta.FunProp.differentiable_pressure_fixed_volume
- Chemlib.Meta.FunProp.differentiable_at_pressure_fixed_volume
- Chemlib.Meta.FunProp.differentiable_pressure
- Chemlib.Meta.FunProp.differentiable_pressure_of_lt
- Chemlib.Meta.FunProp.differentiable_at_pressure
- Chemlib.Meta.FunProp.differentiable_at_pressure_of_lt
- Chemlib.Meta.FunProp.differentiable_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.differentiable_at_limiting_current_fixed_thickness
- Chemlib.Meta.FunProp.differentiable_limiting_current
- Chemlib.Meta.FunProp.differentiable_at_limiting_current
- Chemlib.Meta.FunProp.continuous_at_arrhenius_current
- Chemlib.Meta.FunProp.continuous_on_coverage_path
- Chemlib.Meta.FunProp.differentiable_at_activated_current
audited_declarations_count: 133
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/FunProp.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-META-07-v2`

```yaml
record_id: SA-CORE-META-07-v2
entry_id: CORE-META-07
audit_kind: catalog_entry
module: Chemlib/Meta/PositivityExt.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-META-07-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Positivity smoke theorems such as adsorption_and_rate_pos and ensemble_rate_product_pos rely on Real.exp positivity for all real arguments and do not enforce T > 0 or beta > 0 explicitly in their signatures.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Meta.PositivityExt.thermal_scales_pos
- Chemlib.Meta.PositivityExt.adsorption_and_rate_pos
- Chemlib.Meta.PositivityExt.partial_currents_pos
- Chemlib.Meta.PositivityExt.transport_factors_pos
- Chemlib.Meta.PositivityExt.ensemble_rate_product_pos
audited_declarations_count: 5
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/DimensionalLawsExt.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/PositivityExt.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-STATMECH-01-v4`

```yaml
record_id: SA-CORE-STATMECH-01-v4
entry_id: CORE-STATMECH-01
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/EnsembleCore.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-STATMECH-01-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ_pos
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob_pos
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.tsum_prob_eq_one
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.energyVariance_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacity_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob_ratio_eq_exp
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.energyVariance_eq_secondMoment_sub_sq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.prob_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.freeEnergy_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.energyVariance_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacity_shift
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionZ_prod
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.freeEnergy_prod
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.meanEnergy_prod
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_partitionZ_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_prob_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_meanEnergy_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_varE_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_freeEnergy_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofFintype_heatCapacity_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofHarmonicOscillator_partitionZ_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.ofHarmonicOscillator_meanEnergy_eq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.partitionConstant_of_freeEnergy_diff
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.phaseEquilibrium_activity_ratio_eq_partitionZ_ratio
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.summableEnsemble_nonempty
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.freeEnergy_physical
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityPerParticle_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityMolar_nonneg
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityMolar_eq_mul_perParticle
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityPerParticle_eq_div_sq
- Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble.heatCapacityMolar_eq_div_sq
audited_declarations_count: 32
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-STATMECH-02-v2`

```yaml
record_id: SA-CORE-STATMECH-02-v2
entry_id: CORE-STATMECH-02
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/CanonicalSystem.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic re-audit after Track 1 typeclass expansion (HarmonicCanonical quantum oscillator carrier and BoltzmannConstant temperature bridge)
derived_status: fresh
supersedes: SA-CORE-STATMECH-02-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- 'Fixed-volume generic canonical carrier: the fluctuation-dissipation relation heatCapacity = invTemp^2 * energyVariance and freeEnergy_eq are carrier axioms rather than derived from a microscopic Hamiltonian, and energy-unit normalization for per-particle vs molar heat capacities is supplied by the caller.'
- CanonicalEnsemble permits invTemp = 0 where freeEnergy_eq is Lean-totalized to 0, while the physical free-energy and partition theorems explicitly guard 0 < invTemp or invTemp != 0.
- HarmonicCanonical models a single equally spaced quantum harmonic oscillator with positive spacing e > 0 and positive inverse temperature beta > 0; HarmonicCanonical.ofTemperature assumes per-particle energy units consistent with BoltzmannConstant.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacity_nonneg
- Chemlib.StatisticalMechanics.CanonicalSystem.freeEnergy_physical
- Chemlib.StatisticalMechanics.CanonicalSystem.log_partitionZ_eq
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityPerParticle_nonneg
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityMolar_nonneg
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityMolar_eq_mul_perParticle
- Chemlib.StatisticalMechanics.CanonicalSystem.heatCapacityPerParticle_eq_div_sq
- Chemlib.StatisticalMechanics.CanonicalSystem.harmonicCanonical_nonempty
- Chemlib.StatisticalMechanics.CanonicalSystem.HarmonicCanonical.meanEnergy_eq
- Chemlib.StatisticalMechanics.CanonicalSystem.HarmonicCanonical.groundProbability_eq
audited_declarations_count: 10
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-STRUCT-01-v6`

```yaml
record_id: SA-CORE-STRUCT-01-v6
entry_id: CORE-STRUCT-01
audit_kind: catalog_entry
module: Chemlib/Structure/ChemicalGraph.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-CORE-STRUCT-01-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.ChemicalGraph.sum_composition_eq_card
- Chemlib.Structure.ChemicalGraph.totalBondOrder_ge_degree
- Chemlib.Structure.ChemicalGraph.bondOrder_handshaking
- Chemlib.Structure.ChemicalGraph.sum_totalBondOrder_even
- Chemlib.Structure.ChemicalGraph.totalBondSum_eq_card_add_excess
- Chemlib.Structure.ChemicalGraph.nitrogen_rule_labeled
- Chemlib.Structure.ChemicalGraph.twice_dbe_labeled
- Chemlib.Structure.ChemicalGraph.stoichSubspace_eq_castReal_intStoich
- Chemlib.Structure.ChemicalGraph.elementBalanced_of_species_iff
- Chemlib.Structure.ChemicalGraph.element_conservation_on_stoichCore
- Chemlib.Structure.ChemicalGraph.charge_conservation_on_compatClass
- Chemlib.Structure.ChemicalGraph.waterGraph_composition
- Chemlib.Structure.ChemicalGraph.waterGraph_valence_exact
- Chemlib.Structure.ChemicalGraph.labeledMolecularGraph_nonempty
audited_declarations_count: 14
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-SURF-01-v2`

```yaml
record_id: SA-CORE-SURF-01-v2
entry_id: CORE-SURF-01
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/IsothermClass.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic re-audit after Track 1 typeclass expansion (DissociativeLangmuir, CompetitiveSpeciesTwo)
derived_status: fresh
supersedes: SA-CORE-SURF-01-v1
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_nonneg
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_le_one
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_antiOn
- Chemlib.SurfaceAndCatalysis.IsothermClass.coverage_add_vacancy
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_zero
- Chemlib.SurfaceAndCatalysis.IsothermClass.coverage_mem_Icc
- Chemlib.SurfaceAndCatalysis.IsothermClass.vacancy_mem_Icc
- Chemlib.SurfaceAndCatalysis.IsothermClass.coverage_le_of_le
- Chemlib.SurfaceAndCatalysis.IsothermClass.langmuir_site_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.temkin_surface_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.mean_coverage_zero
- Chemlib.SurfaceAndCatalysis.IsothermClass.mean_coverage_monoOn
- Chemlib.SurfaceAndCatalysis.IsothermClass.competitive_slice_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.dissociativeLangmuir_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.DissociativeLangmuir.equilibrium
- Chemlib.SurfaceAndCatalysis.IsothermClass.competitiveSpeciesTwo_nonempty
- Chemlib.SurfaceAndCatalysis.IsothermClass.CompetitiveSpeciesTwo.background_lt_vacancy
audited_declarations_count: 17
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-CORE-THERMO-01-v2`

```yaml
record_id: SA-CORE-THERMO-01-v2
entry_id: CORE-THERMO-01
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/EquationOfStateClass.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic re-audit after Track 1 typeclass expansion (NobleAbelEOS, SecondVirialEOS, VanDerWaals second-virial remainder, Premises bridge)
derived_status: fresh
supersedes: SA-CORE-THERMO-01-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The generic EquationOfState carrier admits arbitrary single-phase pressure laws without imposing global thermodynamic stability or a caloric equation of state; internalPressure_eq_zero_of_linear_in_temp checks pointwise temperature linearity at (T, V).
- compressibilityFactor, isothermalSlope, isochoricSlope, and internalPressure are Lean-totalized at T = 0 or non-differentiable points, while the registered physical theorems guard T > 0, V > minVolume, and HasDerivAt; NobleAbelEOS.pressure_eq_vdw is an algebraic identity interpreted physically for b < V.
- 'SecondVirialEOS is a truncated dilute-gas approximation admitting an arbitrary B : ℝ → ℝ without global stability or positive-pressure guarantees (V > 0 alone does not ensure p > 0); VanDerWaalsEOS.secondVirial divides by R * T and is interpreted physically for T > 0 with remainder identity requiring b < V.'
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Thermodynamics.EquationOfStateClass.compressibilityFactor_eq_one_iff
- Chemlib.Thermodynamics.EquationOfStateClass.pressure_eq_ideal_of_compressibility_eq_one
- Chemlib.Thermodynamics.EquationOfStateClass.compressibilityFactor_pos_of_pressure_pos
- Chemlib.Thermodynamics.EquationOfStateClass.internalPressure_eq_of_hasDerivAt
- Chemlib.Thermodynamics.EquationOfStateClass.internalPressure_eq_zero_of_linear_in_temp
- Chemlib.Thermodynamics.EquationOfStateClass.isothermalSlope_eq_of_hasDerivAt
- Chemlib.Thermodynamics.EquationOfStateClass.idealGas_compressibility_eq_one
- Chemlib.Thermodynamics.EquationOfStateClass.idealGas_internalPressure_eq_zero
- Chemlib.Thermodynamics.EquationOfStateClass.vdw_internalPressure_eq
- Chemlib.Thermodynamics.EquationOfStateClass.vdw_critical_compressibility
- Chemlib.Thermodynamics.EquationOfStateClass.nobleAbelEOS_nonempty
- Chemlib.Thermodynamics.EquationOfStateClass.NobleAbelEOS.pressure_eq_vdw
- Chemlib.Thermodynamics.EquationOfStateClass.NobleAbelEOS.ideal_lt_pressure
- Chemlib.Thermodynamics.EquationOfStateClass.secondVirialEOS_nonempty
- Chemlib.Thermodynamics.EquationOfStateClass.SecondVirialEOS.compressibility_eq
- Chemlib.Thermodynamics.EquationOfStateClass.VanDerWaalsEOS.pressure_sub_secondVirial
audited_declarations_count: 16
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-Electrochemistry-TafelIdentifiability-v10`

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v10
entry_id: Electrochemistry-TafelIdentifiability
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/TafelIdentifiability
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-Electrochemistry-TafelIdentifiability-v9
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite-point collision theorems (CollisionWithin, approx_*_collision, cardinal_tafel_non_identifiable, localTafelSlope_not_unique_within_eps) allow the two mechanism witnesses to be evaluated at different overpotentials; equality of current curves at a common (c, eta) is established only for the reversible Volmer-Heyrovsky duality pair.
- A few registered theorem signatures carry unused hypotheses (such as _hη2/_hr in consistent_window_*, _hc in frumkinVT_nonneg_g_alpha_bounds, and _hε in tafel_120_from_volmer_assumptions); these do not create vacuous premises.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.decadeVoltage_pos
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_eq_of_hasDerivAt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.hasDerivAt_log_of_hasDerivAt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.hasDerivAt_log10Current_eq_inv_localTafelSlope
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.localTafelSlope_eq_decadeVoltage_div_alpha
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.localTafelSlope_pos
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_120
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_60
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_40
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.cardinal_tafel_30
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.log_ten_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_decadeVoltage_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_tafel_120_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_tafel_40_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.room_temp_tafel_30_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_const_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_pow
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_div
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_bvForward
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_bvReverse
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_eq_of_eq_fun
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_eq_of_hasDerivAt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_const_mul
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_pow
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_div
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_eq_of_eq_fun
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder_overpotential_shift
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_reverse_correction
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reverse_correction_pos
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reverse_correction_le_of_exp_le
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich_eq_ratio
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich_lt
- Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_kouteckyLevich_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK1p_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK1m_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK2p_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhK2m_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK1p
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK1m
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK2p
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhK2m
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_rate_balance
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyTheta_unique
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_eq_closed_form
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_factor_backReaction
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_eq_zero_at_eq
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhSteadyCurrent_pos_of_eta_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhIrrev2Current_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhIrrev2Current_eta
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.hasDerivAt_vhIrrev2Current_c
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.reactionOrder_vhIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhSteadyCurrent_of_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhIrrev2Current_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.vhIrrev2Current_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.VHModel.apparentAlpha_vhSteadyCurrent_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecK1p_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecK1m_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_rate_balance
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyTheta_unique
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_eq_closed_form
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_eq_zero_at_eq
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_factor_backReaction
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecSteadyCurrent_pos_of_eta_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Current_eq_kc_mul_theta
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Current_pos
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.hasDerivAt_ecIrrev2Current_eta
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.hasDerivAt_ecIrrev2Current_c
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.reactionOrder_ecIrrev2Current_eq_ratio
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.reactionOrder_ecIrrev2Current
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecIrrev2Current_strictAnti
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Current_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecIrrev2Current_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.apparentAlpha_ecSteadyCurrent_of_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.hasDerivAt_ecIrrev2Theta
- Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ecIrrev2Theta_deriv_peak_lt_quarter
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_solves_balance
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_unique
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyCurrent_pos
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.hasDerivAt_vtSteadyTheta
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.apparentAlpha_vtSteadyCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtQETheta_eq_of_site_balance
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.apparentAlpha_vtQECurrent
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.reactionOrder_vtQECurrent
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtQETheta_eq_half_at
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtQETheta_eq_quarter_at
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_lt_qe
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_qe_error_bound
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_tendsto_one_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyCurrent_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.apparentAlpha_vtSteadyCurrent_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyTheta_qe_tendsto
- Chemlib.Electrochemistry.TafelIdentifiability.VTModel.vtSteadyAlpha_qe_tendsto
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinPhi
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_deriv_eq
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_deriv_ge
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_lower_lipschitz
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_strictMonoOn
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_tendsto_atBot_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_tendsto_atTop_one
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhi_existsUnique
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhiInv_spec
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinPhiInv_lipschitz
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.continuous_frumkinPhiInv
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinPhiInv
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_spec
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_existsUnique
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_lipschitz_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.continuous_frumkinTheta_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.continuousOn_frumkinTheta_c
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinTheta_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.hasDerivAt_frumkinTheta_c
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_tendsto_one_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_eq_half_iff
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_eq_half_at
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinTheta_eq_langmuir_of_g_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_equilibrium_deriv_peak
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_equilibrium_deriv_peak_eq_iff_eta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinActivity_eq_of_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinVTCurrent_eq
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinECCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.reactionOrder_frumkinECCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVTCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.reactionOrder_frumkinVTCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVHCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.reactionOrder_frumkinVHCurrent
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_alpha_half_coverage
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_alpha_half_coverage_symmetric
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_matched_coverage_anchor
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_temkin_window
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinECCurrent_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinVTCurrent_tendsto_plateau
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinVHCurrent_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinECCurrent_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVTCurrent_tendsto_zero
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.apparentAlpha_frumkinVHCurrent_tendsto_beta
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_coupled_ec_existsUnique
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkinCoupledECTheta_spec
- Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.frumkin_coupled_ec_tendsto_qe
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_eq_of_site_balance
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_mem_Ioo
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_openSimplex
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStateMultistepCurrent_pos
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.hasDerivAt_twoStatePreTheta_eta
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.hasDerivAt_twoStatePreTheta_c
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_twoStateMultistep
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.reactionOrder_twoStateMultistep
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_twoStateMultistep_lt_stoich
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.twoStatePreTheta_tendsto_one_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_twoStateMultistep_tendsto_atTop
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeStateTheta2_eq
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeStateTheta2_eq_of_site_balance
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.apparentAlpha_threeStateMultistep
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_vs_twoState_alpha_diff
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_vs_twoState_alpha_le
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_zero_slope_error_with_large_theta1
- Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.threeState_zero_slope_error_example
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_120_from_volmer_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_120_from_heyrovsky_sat_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_120_from_highCoverage_vh
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_60_from_ec_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_60_from_temkin_vt_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_60_from_temkin_vh_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_40_from_vh_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_30_from_vt_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.tafel_30_from_vt_coupled_assumptions
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.consistent_window_ec_60
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.consistent_window_vh_40
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_symmetricBarrier_shifts_singleStep_and_vh_limit
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_lowCoverage_bends_vt_qe
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_quasiEquilibrium_vh_gap
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_idealLangmuir_matched_coverage_vt
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_irreversibleRDS_inflates_alpha
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.drop_noMassTransport_deflates_alpha
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.idealLangmuir_reduces_frumkin_to_langmuir
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.nonideal_repulsive_vt_matches_ideal_iff
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.backReaction_error_le_of_negligible
- Chemlib.Electrochemistry.TafelIdentifiability.AssumptionLedger.kouteckyLevich_relative_drop_of_smallMassTransport
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDualityVolmer_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDualityHeyrovskySat_consistent
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_current_eq
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_apparentAlpha_eq
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_reactionOrder_eq
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_theta_sum_one
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_theta_strict_separation
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.vhDuality_highEta_limits
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_120_three_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_60_three_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_40_three_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.exact_collision_coverages
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_30_two_way_collision
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_60_ec_vs_temkinVT
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_40_vh_vs_vt
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.approx_120_vh_duality
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.cardinal_tafel_non_identifiable
- Chemlib.Electrochemistry.TafelIdentifiability.NonUniqueness.localTafelSlope_not_unique_within_eps
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.singleStepBVForward_alpha_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_singleStepBVForward_of_alpha_ge_one
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_singleStepBVForward_of_slope_le_decadeVoltage
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.ecIrrev2_alpha_strict_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_ecIrrev2_of_alpha_ge_one
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.vhIrrev2_alpha_strict_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vhIrrev2_of_alpha_ge_two
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vhIrrev2_of_prior_beta_bound
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.vtSteady_alpha_strict_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vtSteady_of_alpha_ge_two
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_vtQE_of_alpha_ge_two
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.frumkinVT_nonneg_g_alpha_bounds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.twoStateMultistep_stoich_lower_bound
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.reversible_falsification_with_backReaction_budget
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.falsify_reversible_of_alpha_ge_adjusted_bound
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.ecSteady_alpha_lt_backReaction_budget
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.vhSteady_alpha_lt_backReaction_budget
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.equal_2d_currents_indistinguishable_by_alpha_and_order
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.reactionOrder_separates_temkinVH_from_ec_and_temkinVT
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.reactionOrder_separates_temkinEC_from_vh_irrev2
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.highEta_separates_chemical_from_electrochemical_rds
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.highEta_eventually_separates_kinetic_currents
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.coverage_separates_complementary_regimes
- Chemlib.Electrochemistry.TafelIdentifiability.EvidenceBounds.equilibrium_peak_separates_langmuir_from_repulsive_frumkin
- Chemlib.Electrochemistry.TafelIdentifiability.vh_duality_breaks_only_with_coverage
- Chemlib.Electrochemistry.TafelIdentifiability.sixty_mV_degeneracy_resolution
- Chemlib.Electrochemistry.TafelIdentifiability.forty_mV_degeneracy_resolution
- Chemlib.Electrochemistry.TafelIdentifiability.one_twenty_mV_degeneracy_resolution
- Chemlib.Electrochemistry.TafelIdentifiability.tafel_evidence_summary
- Chemlib.Electrochemistry.TafelIdentifiability.modelAssumptions_bridge
- Chemlib.Electrochemistry.TafelIdentifiability.benchmarkObservables_grounded
- Chemlib.Electrochemistry.TafelIdentifiability.benchmark_five_observable_separation
- Chemlib.Electrochemistry.TafelIdentifiability.benchmark_minimal_separating_observable
- Chemlib.Electrochemistry.TafelIdentifiability.modelAssumptions_nonempty
audited_declarations_count: 240
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/TafelIdentifiability/AssumptionLedger.lean
- Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/EvidenceBounds.lean
- Chemlib/Electrochemistry/TafelIdentifiability/Foundations.lean
- Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/Main.lean
- Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/NonUniqueness.lean
- Chemlib/Electrochemistry/TafelIdentifiability/README.md
- Chemlib/Electrochemistry/TafelIdentifiability/README.zh-CN.md
- Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean
- Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M1-ButlerVolmer-v6`

```yaml
record_id: SA-M1-ButlerVolmer-v6
entry_id: M1-ButlerVolmer
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/ButlerVolmer.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M1-ButlerVolmer-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single-step outer-sphere charge transfer with a common equilibrium barrier and Eyring prefactor, fixed activities, and no mass-transport resistance, double-layer corrections, or multistep pathways.
- The linear shift of the transition-state barrier with overpotential uses a constant transfer coefficient (0 < alpha < 1 for the physical anodic/cathodic ordering); large-overpotential logarithmic slopes use natural logarithms of current magnitude.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.bvForward_pos
- Chemlib.Electrochemistry.bvReverse_pos
- Chemlib.Electrochemistry.bv_ratio
- Chemlib.Electrochemistry.bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_strictMono
- Chemlib.Electrochemistry.hasDerivAt_bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_anodic_rel_error
- Chemlib.Electrochemistry.bv_barriers_eq_iff
- Chemlib.Electrochemistry.bv_eyring_shift
- Chemlib.Electrochemistry.bv_eyring_rates_eq_iff
- Chemlib.Electrochemistry.bvEyringCurrent_eq
- Chemlib.Electrochemistry.bvEyringCurrent_symmetric
- Chemlib.Electrochemistry.bvEyringCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_resistance
- Chemlib.Electrochemistry.bvCurrent_anodic_logSlope
- Chemlib.Electrochemistry.bvCurrent_cathodic_logSlope
- Chemlib.Electrochemistry.bvForward_zero_eta
- Chemlib.Electrochemistry.bvReverse_zero_eta
- Chemlib.Electrochemistry.bvForward_zero_k0
- Chemlib.Electrochemistry.bvReverse_zero_k0
- Chemlib.Electrochemistry.bvForward_le_bvForward_of_eta
- Chemlib.Electrochemistry.bvReverse_le_bvReverse_of_eta
- Chemlib.Electrochemistry.bvCurrent_zero_i0
- Chemlib.Electrochemistry.bvCurrent_le_bvCurrent_of_eta
- Chemlib.Electrochemistry.bvCurrent_lt_bvCurrent_of_eta
audited_declarations_count: 26
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M1-Flow-v4`

```yaml
record_id: SA-M1-Flow-v4
entry_id: M1-Flow
audit_kind: catalog_entry
module: Chemlib/Dynamics/Flow.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M1-Flow-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.isGlobalForwardSolution_iff_ici
- Chemlib.Dynamics.hornJacksonEnergy_nonneg
- Chemlib.Dynamics.IsForwardSolutionIci.apply_zero
- Chemlib.Dynamics.IsGlobalForwardSolution.apply_zero
- Chemlib.Dynamics.hornJacksonEnergy_self
audited_declarations_count: 5
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M1-MassAction-v4`

```yaml
record_id: SA-M1-MassAction-v4
entry_id: M1-MassAction
audit_kind: catalog_entry
module: Chemlib/Kinetics/MassAction.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M1-MassAction-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.ReactionNetwork.sum_laplacian
- Chemlib.Kinetics.ReactionNetwork.massActionVF_eq_sum
- Chemlib.Kinetics.ReactionNetwork.massActionVF_apply
- Chemlib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
- Chemlib.Kinetics.monomial_zero
- Chemlib.Kinetics.monomial_one
- Chemlib.Kinetics.monomial_single
- Chemlib.Kinetics.ReactionNetwork.sourceFluxMap_apply
audited_declarations_count: 8
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M3-AcidBase-v4`

```yaml
record_id: SA-M3-AcidBase-v4
entry_id: M3-AcidBase
audit_kind: catalog_entry
module: Chemlib/AnalyticalChemistry/AcidBase.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M3-AcidBase-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.AnalyticalChemistry.AcidBase.hOfPH_pos
- Chemlib.AnalyticalChemistry.AcidBase.pH_hOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hOfPH_pH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_hOfPH
- Chemlib.AnalyticalChemistry.AcidBase.cbExactOfH_iff_chargeBalance
- Chemlib.AnalyticalChemistry.AcidBase.henderson_hasselbalch
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_cbAcidPairOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_cbExactOfPH
- Chemlib.AnalyticalChemistry.AcidBase.vanSlykeFull_pos
- Chemlib.AnalyticalChemistry.AcidBase.strictMono_cbExactOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_vanSlykeFull_at_Ka
- Chemlib.AnalyticalChemistry.AcidBase.deriv_vanSlykeFull_at_Ka_ne_zero
- Chemlib.AnalyticalChemistry.AcidBase.tendsto_vanSlykeFull_atTop
- Chemlib.AnalyticalChemistry.AcidBase.tendsto_vanSlykeFull_nhdsGT_zero
- Chemlib.AnalyticalChemistry.AcidBase.vanSlykeAcidPair_le_max
- Chemlib.AnalyticalChemistry.AcidBase.vanSlykeAcidPair_eq_max_iff
- Chemlib.AnalyticalChemistry.AcidBase.pH_eq_pKa_iff
- Chemlib.AnalyticalChemistry.AcidBase.acidWaterNetwork_detailedBalance_iff
- Chemlib.AnalyticalChemistry.AcidBase.alpha_of_massAction_balance
- Chemlib.AnalyticalChemistry.AcidBase.cbExactOfH_of_electroneutrality
- Chemlib.AnalyticalChemistry.AcidBase.hendersonHasselbalch_of_species_equilibrium
- Chemlib.AnalyticalChemistry.AcidBase.ka_of_chemicalPotential_equilibrium
- Chemlib.AnalyticalChemistry.AcidBase.existsUnique_equilibrium_H_of_cb
- Chemlib.AnalyticalChemistry.AcidBase.firstPrinciples_acidBase_witness
- Chemlib.AnalyticalChemistry.AcidBase.modelAssumptions_nonempty
audited_declarations_count: 25
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M3-BoltzmannGibbs-v5`

```yaml
record_id: SA-M3-BoltzmannGibbs-v5
entry_id: M3-BoltzmannGibbs
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M3-BoltzmannGibbs-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite nonempty microstate space with natural thermal units k_B = 1, beta = 1/T, and fixed volume; all identities are finite-sum canonical-ensemble algebra rather than continuum phase-space or thermodynamic-limit results.
- heatCapacity is the constant-volume fluctuation quantity beta^2 * Var(E), and entropy_le_boltz proves maximum entropy only among distributions on the same finite type sharing the exact mean energy.
- freeEnergy uses totalized division at beta = 0 and carries thermodynamic meaning only for beta > 0 (or beta != 0 as explicitly required by the theorems).
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.BoltzmannGibbs.Z_pos
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_pos
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio_strictAnti
- Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
- Chemlib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff
- Chemlib.StatisticalMechanics.BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ
- Chemlib.StatisticalMechanics.BoltzmannGibbs.entropy_le_boltz
- Chemlib.StatisticalMechanics.BoltzmannGibbs.meanE_hasDerivAt
- Chemlib.StatisticalMechanics.BoltzmannGibbs.varE_nonneg
- Chemlib.StatisticalMechanics.BoltzmannGibbs.varE_eq_zero_iff
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_nonneg
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_zero_iff
- Chemlib.StatisticalMechanics.BoltzmannGibbs.logZ_hasDerivAt
- Chemlib.StatisticalMechanics.BoltzmannGibbs.logZ_second_deriv
- Chemlib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_eq_energy_sub_entropy
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_derivT
- Chemlib.StatisticalMechanics.BoltzmannGibbs.Z_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.meanE_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.varE_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_const
- Chemlib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_const
audited_declarations_count: 24
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M3-DecayChains-v5`

```yaml
record_id: SA-M3-DecayChains-v5
entry_id: M3-DecayChains
audit_kind: catalog_entry
module: Chemlib/NuclearAndRadiochemistry/DecayChains.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M3-DecayChains-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.DecayChains.serialChain_total_conserved
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN1
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN2
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_total_conserved
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN3
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_resonantN2
- Chemlib.NuclearAndRadiochemistry.DecayChains.batemanN3Res_zero
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_batemanN3Res
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonant_total_conserved
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_initial
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonantN2_zero
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_nonneg
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonant_nonneg
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeakTime_pos
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeak_time_iff
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeak_mono
- Chemlib.NuclearAndRadiochemistry.DecayChains.daughterPeak_antitone
- Chemlib.NuclearAndRadiochemistry.DecayChains.resonantPeakTime
- Chemlib.NuclearAndRadiochemistry.DecayChains.tendsto_transient_equilibrium
- Chemlib.NuclearAndRadiochemistry.DecayChains.tendsto_activity_ratio
- Chemlib.NuclearAndRadiochemistry.DecayChains.activityRatio_eq_of_rates
- Chemlib.NuclearAndRadiochemistry.DecayChains.activityRatio_tendsto_one
- Chemlib.NuclearAndRadiochemistry.DecayChains.activityRatio_diverges_of_gt
- Chemlib.NuclearAndRadiochemistry.DecayChains.bateman_initial_population
- Chemlib.NuclearAndRadiochemistry.DecayChains.chainRate_unique
- Chemlib.NuclearAndRadiochemistry.DecayChains.serialChain_unique
- Chemlib.NuclearAndRadiochemistry.DecayChains.hasDerivAt_bateman
audited_declarations_count: 27
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M3-Equivariance-v2`

```yaml
record_id: SA-M3-Equivariance-v2
entry_id: M3-Equivariance
audit_kind: catalog_entry
module: Chemlib/ComputationalChemistry/Equivariance.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M3-Equivariance-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Invariance assumptions are formulated as predicates (IsTranslationInvariant, IsSO3Invariant, IsO3Invariant) with per-theorem differentiability hypotheses at the evaluation configuration rather than a packaged premise structure.
- Forces are negative Cartesian gradients of a differentiable finite-particle potential, excluding singular or non-differentiable potentials; net torque balance is stated about the coordinate origin and witnessed for a two-particle harmonic pair potential.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ComputationalChemistry.Equivariance.fderiv_eq_sum_dotProduct
- Chemlib.ComputationalChemistry.Equivariance.force_translate
- Chemlib.ComputationalChemistry.Equivariance.force_orthogonal_equivariant
- Chemlib.ComputationalChemistry.Equivariance.sum_force_eq_zero
- Chemlib.ComputationalChemistry.Equivariance.sum_torque_eq_zero_of_SO3
- Chemlib.ComputationalChemistry.Equivariance.sum_torque_eq_zero_of_O3
- Chemlib.ComputationalChemistry.Equivariance.harmonicPairPotential_witness
audited_declarations_count: 7
watched_files:
- Chemlib/ComputationalChemistry/Equivariance.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M3-FloryHuggins-v4`

```yaml
record_id: SA-M3-FloryHuggins-v4
entry_id: M3-FloryHuggins
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M3-FloryHuggins-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy
- Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv1
- Chemlib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv2
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_nonneg_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_pos_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_neg_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.phiCrit_mem_Ioo
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_sub_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiCrit_le_chiSpinodal
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_eq_chiCrit_iff
- Chemlib.PolymerAndSoftMatter.FloryHuggins.fhDeriv3_phiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.phiCrit_one
- Chemlib.PolymerAndSoftMatter.FloryHuggins.chiCrit_one
- Chemlib.PolymerAndSoftMatter.FloryHuggins.convexOn_fhFreeEnergy_of_le_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.strictConvexOn_fhFreeEnergy_of_lt_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.exists_spinodal_interval_of_chiCrit_lt
- Chemlib.PolymerAndSoftMatter.FloryHuggins.lattice_contact_enthalpy_per_site
- Chemlib.PolymerAndSoftMatter.FloryHuggins.floryMeanField_ratio_eq
- Chemlib.PolymerAndSoftMatter.FloryHuggins.stirling_log_choose_per_site_tendsto
- Chemlib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_combinatorial_entropy_tendsto
- Chemlib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_freeEnergy_thermodynamic_limit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.singlePhase_unique_min_of_lt_chiCrit
- Chemlib.PolymerAndSoftMatter.FloryHuggins.commonTangent_requires_supercritical_chi
- Chemlib.PolymerAndSoftMatter.FloryHuggins.firstPrinciples_floryHuggins_witness
audited_declarations_count: 24
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M3-MolecularGraph-v4`

```yaml
record_id: SA-M3-MolecularGraph-v4
entry_id: M3-MolecularGraph
audit_kind: catalog_entry
module: Chemlib/Structure/MolecularGraph.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M3-MolecularGraph-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.MolecularGraph.cycleRank_nonneg
- Chemlib.Structure.MolecularGraph.cycleRank_eq_zero_of_isAcyclic
- Chemlib.Structure.MolecularGraph.alkane_hydrogenCount
- Chemlib.Structure.MolecularGraph.tree_leaves_bound
- Chemlib.Structure.MolecularGraph.nat_truncation_single_vertex
- Chemlib.Structure.MolecularGraph.isTree_of_connected_and_card
- Chemlib.Structure.MolecularGraph.isTree_of_connected_and_hydrogenCount
- Chemlib.Structure.MolecularGraph.walk_parity
- Chemlib.Structure.MolecularGraph.even_closed_walk
- Chemlib.Structure.MolecularGraph.C5_not_twoColorable
- Chemlib.Structure.MolecularGraph.C6_twoColorable
- Chemlib.Structure.MolecularGraph.hydrogenCount_eq
- Chemlib.Structure.MolecularGraph.totalIHD_eq_of_isAcyclic
audited_declarations_count: 13
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-ArrheniusLaw-v6`

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v6
entry_id: M4-W1-ArrheniusLaw
audit_kind: catalog_entry
module: Chemlib/Kinetics/ArrheniusLaw.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-ArrheniusLaw-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single elementary step with temperature-independent prefactor and activation energy; curved Arrhenius plots from temperature-dependent prefactors, tunneling, or multi-step mechanisms are excluded.
- The Kramers derivation models one-dimensional overdamped drift-diffusion with a harmonic reactant well and inverted-parabola barrier, excluding underdamped turnover and memory friction.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_pos
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_eq_preExp_mul_exp
- Chemlib.Kinetics.ArrheniusLaw.log_arrhenius
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_deriv_hasDerivAt
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictAntiOn_of_neg
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_lt_preExp
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_two_temperatures
- Chemlib.Kinetics.ArrheniusLaw.activationEnergy_recovered
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictConvexOn_below_inflection
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictConcaveOn_above_inflection
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero
- Chemlib.Kinetics.ArrheniusLaw.boltzmannEnergyDensity_normalized
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_of_boltzmann_threshold_integral
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_unique_of_differential_law
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_of_differential_law_of_tendsto
- Chemlib.Kinetics.ArrheniusLaw.kramers_steady_flux_integral
- Chemlib.Kinetics.ArrheniusLaw.kramers_harmonic_escape_eq_arrhenius
- Chemlib.Kinetics.ArrheniusLaw.kramers_barrier_activation_energy
- Chemlib.Kinetics.ArrheniusLaw.firstPrinciples_arrhenius_witness
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_zero_barrier
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_zero_prefactor
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_mono_prefactor
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_anti_barrier
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_mono_temp
audited_declarations_count: 28
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-Equipartition-v4`

```yaml
record_id: SA-M4-W1-Equipartition-v4
entry_id: M4-W1-Equipartition
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/Equipartition.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-Equipartition-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.Equipartition.gaussZ_eq
- Chemlib.StatisticalMechanics.Equipartition.gaussMoment2_eq
- Chemlib.StatisticalMechanics.Equipartition.gaussZ_pos
- Chemlib.StatisticalMechanics.Equipartition.gaussMoment2_pos
- Chemlib.StatisticalMechanics.Equipartition.equipartition_per_degree
- Chemlib.StatisticalMechanics.Equipartition.equipartition_dofSum
- Chemlib.StatisticalMechanics.Equipartition.equipartition_ratio_independent_of_T
- Chemlib.StatisticalMechanics.Equipartition.equipartition_strictMono_in_T
- Chemlib.StatisticalMechanics.Equipartition.idealGasMeanEnergy_eq
- Chemlib.StatisticalMechanics.Equipartition.idealGasHeatCapacity
- Chemlib.StatisticalMechanics.Equipartition.harmonic_kinetic_eq_potential
- Chemlib.StatisticalMechanics.Equipartition.harmonicMeanEnergy_eq
- Chemlib.StatisticalMechanics.Equipartition.harmonicHeatCapacity
- Chemlib.StatisticalMechanics.Equipartition.dulongPetit
- Chemlib.StatisticalMechanics.Equipartition.dofSumEnergy_nonneg
audited_declarations_count: 15
watched_files:
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-HeatExchangerLMTD-v4`

```yaml
record_id: SA-M4-W1-HeatExchangerLMTD-v4
entry_id: M4-W1-HeatExchangerLMTD
audit_kind: catalog_entry
module: Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-HeatExchangerLMTD-v3
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Steady heat exchange with constant heat capacities and constant overall heat-transfer coefficient; phase change, variable thermophysical properties, and temperature-crossing profiles are excluded, with the logarithmic mean evaluated at positive terminal temperature differences.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_mul_log_sub
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_continuous_extension
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_continuousOn
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_pos
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_symm
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.geom_le_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_le_arith
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_strict_between
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.geom_eq_logMean_iff
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_eq_arith_iff
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_strictMono_in_y
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.logMean_hasDerivAt
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.requiredArea_factors
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.requiredArea_strictAntiOn_U
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.requiredArea_strictAntiOn_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_overall_energy_balance
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_deltaT_profile
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_duty_eq_UA_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_area_eq_requiredArea
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.cocurrent_duty_eq_UA_logMean
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.cocurrent_area_eq_requiredArea
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.countercurrent_solution_exists
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.firstPrinciples_lmtd_witness
audited_declarations_count: 23
watched_files:
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-IdealSolutionMixing-v7`

```yaml
record_id: SA-M4-W1-IdealSolutionMixing-v7
entry_id: M4-W1-IdealSolutionMixing
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/IdealSolutionMixing.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-IdealSolutionMixing-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Thermodynamics.IdealSolutionMixing.moleFraction_pos
- Chemlib.Thermodynamics.IdealSolutionMixing.sum_moleFraction_eq_one
- Chemlib.Thermodynamics.IdealSolutionMixing.moleFraction_le_one
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_eq_RT_mul_sum_log
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_nonpos
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_neg_of_two_components
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_eq_zero_iff
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_eq_neg_gibbs_div_T
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_pos
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.raoultPressure_pos
- Chemlib.Thermodynamics.IdealSolutionMixing.raoultPressure_lt_pure
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_eq_sum_mul_div
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_between_extremes
- Chemlib.Thermodynamics.IdealSolutionMixing.moleFraction_strictMono_in_component
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbs_eq_sum_chemicalPotentials_of_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_of_extensive_chemicalPotentials
- Chemlib.Thermodynamics.IdealSolutionMixing.idealGibbs_unique_of_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.exists_extensive_idealGibbs
- Chemlib.Thermodynamics.IdealSolutionMixing.idealSolution_gibbsDuhem_isothermal_isobaric
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_eq_neg_deriv_gibbsMixing_T
- Chemlib.Thermodynamics.IdealSolutionMixing.enthalpyMixing_eq_zero_of_gibbsHelmholtz
- Chemlib.Thermodynamics.IdealSolutionMixing.volumeMixing_eq_zero_of_extensive
- Chemlib.Thermodynamics.IdealSolutionMixing.raoultPressure_of_phaseEquilibrium
- Chemlib.Thermodynamics.IdealSolutionMixing.firstPrinciples_idealSolution_witness
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_single
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_single
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_anti_temp
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_mono_pStar
audited_declarations_count: 29
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-LangmuirIsotherm-v6`

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v6
entry_id: M4-W1-LangmuirIsotherm
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-LangmuirIsotherm-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_eq_of_site_balance
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_half_saturation_unique
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictMonoOn
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_zero
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictConcaveOn
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.inv_coverage_eq
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_over_vacancy
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_lineweaverBurk
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.lineweaverBurk_identifies_capacity
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.competitive_coverage_eq_of_site_balance
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_sum_lt_one
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.tendsto_inv_adsorbedAmount_eq_intercept
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionField_eq_zero_iff
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_solution_formula
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_existsUnique
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_tendsto_coverage
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_asymptoticallyStable
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.singleSite_boltzmann_eq_coverage
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.grandPotential_hasDerivAt_coverage
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_eq_boltzmann_site
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.firstPrinciples_langmuir_witness
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.modelAssumptions_nonempty
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_zero_pressure
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_zero_K
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_zero_pressure
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_mono_pressure
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_mono_K
- Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_mono_pressure
audited_declarations_count: 31
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-NernstEquation-v9`

```yaml
record_id: SA-M4-W1-NernstEquation-v9
entry_id: M4-W1-NernstEquation
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/NernstEquation.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-NernstEquation-v8
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Isothermal reversible electrochemical cell at zero net current with ideal-solution activities referenced to unit activity, excluding kinetic overpotentials, liquid-junction potentials, ohmic drop, and non-ideal activity coefficients.
- Several algebraic and derivative identities rely on Lean totalized division outside the positive-parameter hypotheses.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.NernstEquation.nernst_eq_standard_add_log_inv
- Chemlib.Electrochemistry.NernstEquation.nernst_at_unit_quotient
- Chemlib.Electrochemistry.NernstEquation.nernst_strictAntiOn
- Chemlib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log
- Chemlib.Electrochemistry.NernstEquation.nernst_slope_pos
- Chemlib.Electrochemistry.NernstEquation.equilibrium_constant_from_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_eq_zero_iff
- Chemlib.Electrochemistry.NernstEquation.nernst_conc_cell
- Chemlib.Electrochemistry.NernstEquation.nernst_temperature_slope
- Chemlib.Electrochemistry.NernstEquation.nernst_eq_gibbs
- Chemlib.Electrochemistry.NernstEquation.nernst_temperatureCoefficient_of_gibbs
- Chemlib.Electrochemistry.NernstEquation.nernst_pressureCoefficient_of_gibbs
- Chemlib.Electrochemistry.NernstEquation.nernst_strictMono_in_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_additive_in_log
- Chemlib.Electrochemistry.NernstEquation.nernst_le_standard_of_quotient_ge_one
- Chemlib.Electrochemistry.NernstEquation.cellEMF_of_electrochem_balance
- Chemlib.Electrochemistry.NernstEquation.nernst_of_ideal_electrochem_balance
- Chemlib.Electrochemistry.NernstEquation.nernst_gauge_invariant
- Chemlib.Electrochemistry.NernstEquation.nernst_of_openThermodynamics_zeroCurrent
- Chemlib.Electrochemistry.NernstEquation.equilibriumConstant_of_zeroPotential
- Chemlib.Electrochemistry.NernstEquation.gibbsHelmholtz_enthalpy_of_cellPotential
- Chemlib.Electrochemistry.NernstEquation.firstPrinciples_nernst_witness
- Chemlib.Electrochemistry.NernstEquation.modelAssumptions_nonempty
- Chemlib.Electrochemistry.NernstEquation.nernst_le_nernst_of_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_lt_nernst_of_E0
- Chemlib.Electrochemistry.NernstEquation.nernst_le_nernst_of_Q
- Chemlib.Electrochemistry.NernstEquation.nernst_lt_nernst_of_Q
- Chemlib.Electrochemistry.NernstEquation.equilibriumConstantFromE0_zero
- Chemlib.Electrochemistry.NernstEquation.cellPotentialOfGibbs_zero
- Chemlib.Electrochemistry.NernstEquation.equilibriumConstantFromE0_le_of_E0
audited_declarations_count: 30
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-SpinHalf-v4`

```yaml
record_id: SA-M4-W1-SpinHalf-v4
entry_id: M4-W1-SpinHalf
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/SpinHalf.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-SpinHalf-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.SpinHalf.pauli_isHermitian
- Chemlib.QuantumChemistry.SpinHalf.pauli_trace_zero
- Chemlib.QuantumChemistry.SpinHalf.pauli_sq
- Chemlib.QuantumChemistry.SpinHalf.pauli_anticommute
- Chemlib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator
- Chemlib.QuantumChemistry.SpinHalf.spin_state_dimension
- Chemlib.QuantumChemistry.SpinHalf.sigma1_eigen_pair
- Chemlib.QuantumChemistry.SpinHalf.sigma2_eigen_pair
- Chemlib.QuantumChemistry.SpinHalf.sigma3_eigen_pair
- Chemlib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq
- Chemlib.QuantumChemistry.SpinHalf.spin_half_spectrum
- Chemlib.QuantumChemistry.SpinHalf.blochVector_dot_self
- Chemlib.QuantumChemistry.SpinHalf.bloch_sphere_surjective
- Chemlib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference
- Chemlib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal
audited_declarations_count: 15
watched_files:
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W1-StokesEinstein-v4`

```yaml
record_id: SA-M4-W1-StokesEinstein-v4
entry_id: M4-W1-StokesEinstein
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W1-StokesEinstein-v3
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single sphere in a Newtonian fluid under linear Stokes drag and harmonic confinement; diffusivity is inferred from the stationary-variance to relaxation-time ratio with positive trap stiffness.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.StokesEinstein.stokesDrag_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.terminalVelocity_eq_mobility_mul_force
- Chemlib.PolymerAndSoftMatter.StokesEinstein.mobility_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionCoefficient_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einstein_relation
- Chemlib.PolymerAndSoftMatter.StokesEinstein.stokesEinstein
- Chemlib.PolymerAndSoftMatter.StokesEinstein.meanSquareDisplacement_eq_six_mul_D_mul
- Chemlib.PolymerAndSoftMatter.StokesEinstein.meanSquareDisplacement_strictMono_t
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusion_strictMono_T
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusion_strictAnti_radius
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusion_strictAnti_viscosity
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionTime_pos
- Chemlib.PolymerAndSoftMatter.StokesEinstein.diffusionTime_strictAnti_D
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einsteinRadius_identifies_radius
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einsteinRadius_strictAnti_D
- Chemlib.PolymerAndSoftMatter.StokesEinstein.trapVariance_of_equipartition
- Chemlib.PolymerAndSoftMatter.StokesEinstein.overdampedTrap_solution_formula
- Chemlib.PolymerAndSoftMatter.StokesEinstein.overdampedTrap_relaxationTime_iff
- Chemlib.PolymerAndSoftMatter.StokesEinstein.einstein_relation_of_driftDiffusion_zeroFlux
- Chemlib.PolymerAndSoftMatter.StokesEinstein.stokesEinstein_of_zeroFlux_and_stokesDrag
- Chemlib.PolymerAndSoftMatter.StokesEinstein.perAxisMSD_of_heatKernel_variance
- Chemlib.PolymerAndSoftMatter.StokesEinstein.firstPrinciples_stokesEinstein_witness
- Chemlib.PolymerAndSoftMatter.StokesEinstein.modelAssumptions_nonempty
audited_declarations_count: 23
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-AvramiKinetics-v4`

```yaml
record_id: SA-M4-W10-AvramiKinetics-v4
entry_id: M4-W10-AvramiKinetics
audit_kind: catalog_entry
module: Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-AvramiKinetics-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.MaterialsAndSolidState.AvramiKinetics.extendedVolume_eq
- Chemlib.MaterialsAndSolidState.AvramiKinetics.poissonOverlap_solution
- Chemlib.MaterialsAndSolidState.AvramiKinetics.continuousNucleation_law
- Chemlib.MaterialsAndSolidState.AvramiKinetics.sphericalGrowth_law
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_zero
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_strictMonoOn
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_tendsto_one
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_bounds
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_hasDerivAt
- Chemlib.MaterialsAndSolidState.AvramiKinetics.rate_hasDerivAt
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_inflection
- Chemlib.MaterialsAndSolidState.AvramiKinetics.rate_unique_maximum
- Chemlib.MaterialsAndSolidState.AvramiKinetics.fraction_eq_half_iff
- Chemlib.MaterialsAndSolidState.AvramiKinetics.avramiPlot_affine
- Chemlib.MaterialsAndSolidState.AvramiKinetics.avramiPlot_slope
- Chemlib.MaterialsAndSolidState.AvramiKinetics.modelAssumptions_nonempty
- Chemlib.MaterialsAndSolidState.AvramiKinetics.spherical_growth_modelAssumptions_witness
audited_declarations_count: 17
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-CatalyticCycle-v5`

```yaml
record_id: SA-M4-W10-CatalyticCycle-v5
entry_id: M4-W10-CatalyticCycle
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-CatalyticCycle-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.loading_conserved
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_flux_and_loading
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_coverages_iff
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_rate_formula
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.existsUnique_steady_rate
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.turnover_direction
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.zero_iff_detailed_balance
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.equilibrium_constant_product
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.operating_product_ratio
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.cycle_flux_direction
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.campbell_sum_of_homogeneous
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.steady_rate_unique
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.cycle_campbell_sum
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.twoStep_scaling
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.twoStep_campbell_sum
audited_declarations_count: 15
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-DiffusionControlled-v7`

```yaml
record_id: SA-M4-W10-DiffusionControlled-v7
entry_id: M4-W10-DiffusionControlled
audit_kind: catalog_entry
module: Chemlib/Kinetics/DiffusionControlled.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-DiffusionControlled-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.DiffusionControlled.radialCurrent_constant
- Chemlib.Kinetics.DiffusionControlled.exterior_concentration
- Chemlib.Kinetics.DiffusionControlled.exterior_solution_exists
- Chemlib.Kinetics.DiffusionControlled.absorbing_concentration
- Chemlib.Kinetics.DiffusionControlled.absorbing_flux
- Chemlib.Kinetics.DiffusionControlled.smoluchowski_rate
- Chemlib.Kinetics.DiffusionControlled.relativeDiffusivity_add
- Chemlib.Kinetics.DiffusionControlled.stokesEinstein_relativeDiffusivity
- Chemlib.Kinetics.DiffusionControlled.equivalentSphere_encounterRate
- Chemlib.Kinetics.DiffusionControlled.radiation_surfaceConcentration
- Chemlib.Kinetics.DiffusionControlled.collinsKimball_rate
- Chemlib.Kinetics.DiffusionControlled.encounter_captureProbability
- Chemlib.Kinetics.DiffusionControlled.observedRate_eq_encounterRate_mul_probability
- Chemlib.Kinetics.DiffusionControlled.reactionControlled_limit
- Chemlib.Kinetics.DiffusionControlled.diffusionControlled_limit
audited_declarations_count: 15
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-EleyRideal-v9`

```yaml
record_id: SA-M4-W10-EleyRideal-v9
entry_id: M4-W10-EleyRideal
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/EleyRideal.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-EleyRideal-v8
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_eq
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_of_siteEquilibrium
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_linear_pB
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_strictMono_pB
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_tendsto_atTop_pB
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pB_eq_one
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_strictMonoOn_pA
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_lt_saturation
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_tendsto_saturation
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_hasDerivAt_pA
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pA_eq
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pA_tendsto_one
- Chemlib.SurfaceAndCatalysis.EleyRideal.apparentOrder_pA_tendsto_zero
- Chemlib.SurfaceAndCatalysis.EleyRideal.langmuirHinshelwoodRate_tendsto_zero
- Chemlib.SurfaceAndCatalysis.EleyRideal.eventually_langmuirHinshelwoodRate_lt_rate
- Chemlib.SurfaceAndCatalysis.EleyRideal.eleyRideal_witness
audited_declarations_count: 16
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-OsmoticVirial-v6`

```yaml
record_id: SA-M4-W10-OsmoticVirial-v6
entry_id: M4-W10-OsmoticVirial
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-OsmoticVirial-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_eq_freeEnergy_sub
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_hasDerivAt_totalFreeEnergy
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_eq_iff_equilibrium
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_zero
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.logTail_abs_le
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial_factored
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_remainder_bound
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_pos_iff
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_zero_iff
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_neg_iff
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_hasDerivAt_zero
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.reducedPressure_tendsto_inv_molarMass
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_div_ideal_tendsto_one
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_nonempty
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_physical
- Chemlib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_bridge
audited_declarations_count: 18
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-RadiativeForcing-v5`

```yaml
record_id: SA-M4-W10-RadiativeForcing-v5
entry_id: M4-W10-RadiativeForcing
audit_kind: catalog_entry
module: Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-RadiativeForcing-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Global-mean, annual-mean, clear-sky single saturated band model with a sharp unit-optical-depth edge in an exponential absorption wing and constant spectral flux contrast; clouds, stratospheric adjustment, and spectral overlap are omitted.
- The logarithmic forcing law holds only while the unit-optical-depth edge remains in the exponential wing and breaks down in optically thin or wing-departure regimes.
- The 5.35 W/m^2 CO2 coefficient enters as an empirical calibration hypothesis (after Myhre et al. 1998) rather than being derived from atmospheric radiative transfer.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.opticalDepth_of_boltzmann_ratio
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.existsUnique_unitDepth
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.edge_shift
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_eq_contrast_mul_shift
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_log_ratio
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.co2_forcing
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_add
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_strictMono
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.marginal_forcing_strictAnti
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.fixed_increment_strictAnti
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.forcing_mul_concentration
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.doubling_forcing
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.doubling_baseline_independent
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.co2_doubling_bounds
- Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.modelAssumptions_nonempty
audited_declarations_count: 16
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W10-WettingCapillarity-v6`

```yaml
record_id: SA-M4-W10-WettingCapillarity-v6
entry_id: M4-W10-WettingCapillarity
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W10-WettingCapillarity-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.contactEnergy_firstVariation
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngEquation_of_localMin
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.contactAngle_of_localMin
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.filmEnergyChange_eq
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.completeWetting_iff
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.completeWetting_iff_angle_zero
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.partialWetting_iff
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngEquation_of_partialWetting
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.parallelArea_firstVariation
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.sweptVolume_hasDerivAt
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.normalEnergy_firstVariation
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngLaplace_iff_stationary
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngLaplace_principalRadii
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.youngLaplace_sphere
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.jurin_height
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.sphericalMeniscus_geometry
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.sphericalMeniscus_jurin
audited_declarations_count: 17
watched_files:
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W11-ProteinLigandBindingAdair-v7`

```yaml
record_id: SA-M4-W11-ProteinLigandBindingAdair-v7
entry_id: M4-W11-ProteinLigandBindingAdair
audit_kind: catalog_entry
module: Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W11-ProteinLigandBindingAdair-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_expansion
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_eq_logDerivative
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_mem_Ioo
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_deriv_eq_variance
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_deriv_pos
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_strictMonoOn
- Chemlib.Biochemistry.ProteinLigandBindingAdair.hillCoefficient_eq_variance
- Chemlib.Biochemistry.ProteinLigandBindingAdair.halfSaturation_hillCoefficient
- Chemlib.Biochemistry.ProteinLigandBindingAdair.hillCoefficient_le_sites
- Chemlib.Biochemistry.ProteinLigandBindingAdair.independent_bindingPolynomial
- Chemlib.Biochemistry.ProteinLigandBindingAdair.independent_fractionalOccupancy
- Chemlib.Biochemistry.ProteinLigandBindingAdair.independent_hillCoefficient
- Chemlib.Biochemistry.ProteinLigandBindingAdair.twoSite_positiveCooperativity_iff
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fourSite_cooperativity_counterexample
- Chemlib.Biochemistry.ProteinLigandBindingAdair.increasingIntrinsicConstants_hillCoefficient_gt_one
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_eq_grandPartition
- Chemlib.Biochemistry.ProteinLigandBindingAdair.meanOccupancy_eq_grandMean
- Chemlib.Biochemistry.ProteinLigandBindingAdair.occupancyVariance_eq_grandVariance
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_scale
- Chemlib.Biochemistry.ProteinLigandBindingAdair.fractionalOccupancy_scale
- Chemlib.Biochemistry.ProteinLigandBindingAdair.bindingPolynomial_hasDerivAt_firstMoment
audited_declarations_count: 21
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W11-SolventExtractionDistribution-v4`

```yaml
record_id: SA-M4-W11-SolventExtractionDistribution-v4
entry_id: M4-W11-SolventExtractionDistribution
audit_kind: catalog_entry
module: Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W11-SolventExtractionDistribution-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.aqueous_concentration
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.distribution_ratio_independent_of_loading
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.single_extracted_fraction
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.single_remaining_fraction
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.fractions_sum_to_one
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.extracted_fraction_bounds
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.successive_extractions
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.successive_extractions_strict
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.acid_distribution_from_equilibrium
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.acid_distribution_pH_formula
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.strictAnti_acid_distribution
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_binomial_formula
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_tube_probability
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_mass_conserved
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.craig_gaussian_limit
- Chemlib.AnalyticalChemistry.SolventExtractionDistribution.modelAssumptions_nonempty
audited_declarations_count: 16
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W12-BatteryThermodynamics-v10`

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v10
entry_id: M4-W12-BatteryThermodynamics
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W12-BatteryThermodynamics-v9
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.BatteryThermodynamics.voltage_of_work_balance
- Chemlib.Electrochemistry.BatteryThermodynamics.gibbs_temperature_derivative
- Chemlib.Electrochemistry.BatteryThermodynamics.voltage_temperature_derivative
- Chemlib.Electrochemistry.BatteryThermodynamics.reversible_molar_heat
- Chemlib.Electrochemistry.BatteryThermodynamics.reversible_heat_rate
- Chemlib.Electrochemistry.BatteryThermodynamics.heat_rate_at_open_circuit
- Chemlib.Electrochemistry.BatteryThermodynamics.entropy_zero_iff_stationary
- Chemlib.Electrochemistry.BatteryThermodynamics.heat_zero_iff_stationary
- Chemlib.Electrochemistry.BatteryThermodynamics.heat_at_voltage_extremum
- Chemlib.Electrochemistry.BatteryThermodynamics.insertion_voltage_per_mole
- Chemlib.Electrochemistry.BatteryThermodynamics.insertion_voltage_per_charge
- Chemlib.Electrochemistry.BatteryThermodynamics.maximum_of_entropy_sign_change
- Chemlib.Electrochemistry.BatteryThermodynamics.minimum_of_entropy_sign_change
- Chemlib.Electrochemistry.BatteryThermodynamics.plateau_counterexample
audited_declarations_count: 14
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W12-ImplicitSolvationContinuum-v5`

```yaml
record_id: SA-M4-W12-ImplicitSolvationContinuum-v5
entry_id: M4-W12-ImplicitSolvationContinuum
audit_kind: catalog_entry
module: Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W12-ImplicitSolvationContinuum-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.radialField_flux_iff
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.radialPotential_eq_coulomb
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.spherical_reaction_potential
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.born_charging_work
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.effectiveDistance_self
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_charging_work_pair_sum
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_single_sphere_exact
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.shell_average_coulomb
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.disjoint_shell_charging_work
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_disjoint_shell_exact_iff
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.gb_disjoint_shell_transfer_error
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.ionicCharge_zero
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.ionicCharge_hasDerivAt_zero
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.poissonBoltzmann_linearization
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.debye_length_iff
audited_declarations_count: 15
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W12-NagumoTangency-v4`

```yaml
record_id: SA-M4-W12-NagumoTangency-v4
entry_id: M4-W12-NagumoTangency
audit_kind: catalog_entry
module: Chemlib/Dynamics/NagumoTangency.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W12-NagumoTangency-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.NagumoTangency.exists_forward_solution
- Chemlib.Dynamics.NagumoTangency.solution_velocity_mem_tangent
- Chemlib.Dynamics.NagumoTangency.tangent_of_invariant
- Chemlib.Dynamics.NagumoTangency.nearest_inner_nonpos
- Chemlib.Dynamics.NagumoTangency.invariant_of_nearest_inner
- Chemlib.Dynamics.NagumoTangency.invariant_iff_boundary_tangent
- Chemlib.Dynamics.NagumoTangency.support_nonpos_of_tangent
- Chemlib.Dynamics.NagumoTangency.nearest_supports_convex
- Chemlib.Dynamics.NagumoTangency.invariant_iff_support
- Chemlib.Dynamics.NagumoTangency.linear_invariant_iff_active_support
- Chemlib.Dynamics.NagumoTangency.active_derivative_nonpos
- Chemlib.Dynamics.NagumoTangency.feasible_ray_of_strict
- Chemlib.Dynamics.NagumoTangency.tangent_iff_active_derivatives
- Chemlib.Dynamics.NagumoTangency.invariant_iff_active_derivatives
- Chemlib.Dynamics.NagumoTangency.singular_constraint_counterexample
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/NagumoTangency.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W12-NudgedElasticBand-v5`

```yaml
record_id: SA-M4-W12-NudgedElasticBand-v5
entry_id: M4-W12-NudgedElasticBand
audit_kind: catalog_entry
module: Chemlib/ComputationalChemistry/NudgedElasticBand.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W12-NudgedElasticBand-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ComputationalChemistry.NudgedElasticBand.harmonic_spring_work
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_force_iff_projection
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_force_components
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_equilibrium_iff
- Chemlib.ComputationalChemistry.NudgedElasticBand.equilibrium_segment_spacing
- Chemlib.ComputationalChemistry.NudgedElasticBand.normal_energy_derivative
- Chemlib.ComputationalChemistry.NudgedElasticBand.climbing_force_iff_reflection
- Chemlib.ComputationalChemistry.NudgedElasticBand.climbing_equilibrium_iff_stationary
- Chemlib.ComputationalChemistry.NudgedElasticBand.climbing_image_first_order_saddle
- Chemlib.ComputationalChemistry.NudgedElasticBand.sampled_activation_barrier
- Chemlib.ComputationalChemistry.NudgedElasticBand.minimax_activation_barrier
- Chemlib.ComputationalChemistry.NudgedElasticBand.smooth_single_barrier_degenerate
- Chemlib.ComputationalChemistry.NudgedElasticBand.band_limit_equilibrium
- Chemlib.ComputationalChemistry.NudgedElasticBand.discrete_equilibrium_misses_continuous_path
- Chemlib.ComputationalChemistry.NudgedElasticBand.unequal_springs_change_discrete_polygon
audited_declarations_count: 15
watched_files:
- Chemlib/ComputationalChemistry/NudgedElasticBand.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W12-QMMMEnergyPartitioning-v5`

```yaml
record_id: SA-M4-W12-QMMMEnergyPartitioning-v5
entry_id: M4-W12-QMMMEnergyPartitioning
audit_kind: catalog_entry
module: Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W12-QMMMEnergyPartitioning-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- electrostatic_embedding_energy interprets Complex.normSq (psi x) as a Born density without imposing a normalization condition on psi; the identity holds algebraically for arbitrary amplitudes, while the physical density reading requires a normalized state.
- whole_system_counterexample and link_atom_residual are abstract algebraic witnesses over finite index types and energy tables rather than concrete molecular Hamiltonians.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.additive_partition
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.coupling_vanishes
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.additive_energy_of_noninteracting
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.mechanical_embedding_energy
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.mechanical_energy_state_difference
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.external_potential_operator
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.embedded_hamiltonian_action
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.embedded_hamiltonian_hermitian
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.electrostatic_embedding_energy
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.subtractive_replaces_quantum_region
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.scheme_difference
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.schemes_equal_iff
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.schemes_equal_of_matched_terms
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.whole_system_counterexample
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.link_atom_residual
audited_declarations_count: 15
watched_files:
- Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W14-StarkEffect-v6`

```yaml
record_id: SA-M4-W14-StarkEffect-v6
entry_id: M4-W14-StarkEffect
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W14-StarkEffect-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Formal first- and second-order perturbation equations in an isolated rigid-rotor symmetry sector using closed-form direction-cosine matrix elements; perturbation series convergence, degenerate crossings, and numerical weak-field cutoffs are outside scope.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.inducedWork_quadratic
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.energyJet_exists
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.firstOrder_diagonal
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.symmetricTop_linear
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.linearRotor_firstOrder
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.firstOrder_noDipole
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.mixingAmplitude
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.secondOrder_spectralSum
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.nonpolar_quadratic
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.nonpolar_response_nonzero_iff
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.rotor_signedGaps
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.linearRotor_secondOrder
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.rotor_cancellation
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.groundRotor_quadratic
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.shrinkingGaps_unbounded
audited_declarations_count: 15
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W15-MarsVanKrevelen-v4`

```yaml
record_id: SA-M4-W15-MarsVanKrevelen-v4
entry_id: M4-W15-MarsVanKrevelen
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W15-MarsVanKrevelen-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.modelAssumptions_nonempty
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.equilibrium_unique
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.trajectory_isGlobalForwardSolution
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.forward_exponential_relaxation
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.physicalSites_forward_invariant
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.physicalSites_globally_converges
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.steady_flux_law
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.rate_resistance_and_bounds
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.pressureRate_strictMono
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.apparentOrders_eq
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.apparentOrders_range_sum
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.reduction_limited
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.oxidation_limited
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.low_oxygen_limit
- Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.zero_feed_counterexamples
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W15-MetalDispersion-v6`

```yaml
record_id: SA-M4-W15-MetalDispersion-v6
entry_id: M4-W15-MetalDispersion
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W15-MetalDispersion-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Continuum spherical dispersion applies at or above the critical diameter where exposed sites do not exceed total atoms; exposed atoms per catalyst mass include an explicit Avogadro factor.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.MetalDispersion.sphereArea_div_volume
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_eq
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_strictAntiOn
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_le_one_iff
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_tendsto_one_iff
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_tendsto_zero
- Chemlib.SurfaceAndCatalysis.MetalDispersion.singleAtomVolume_counterexample
- Chemlib.SurfaceAndCatalysis.MetalDispersion.specificSurfaceArea_eq
- Chemlib.SurfaceAndCatalysis.MetalDispersion.exposedPerMass_eq
- Chemlib.SurfaceAndCatalysis.MetalDispersion.avogadro_division_iff
- Chemlib.SurfaceAndCatalysis.MetalDispersion.dispersion_from_chemisorption
- Chemlib.SurfaceAndCatalysis.MetalDispersion.structureInsensitive_rate
- Chemlib.SurfaceAndCatalysis.MetalDispersion.structureSensitive_rate_scaling
- Chemlib.SurfaceAndCatalysis.MetalDispersion.structureSensitive_powerLaw
audited_declarations_count: 14
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W15-TemkinIsotherm-v8`

```yaml
record_id: SA-M4-W15-TemkinIsotherm-v8
entry_id: M4-W15-TemkinIsotherm
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W15-TemkinIsotherm-v7
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The logarithmic Temkin expression is an intermediate-pressure approximation to the uniform-heat-rank Langmuir integral (exact only when Kmax * Kmin * p^2 = 1) assuming independent local Langmuir sites without lateral interactions; the added 0 < a guard closes prior a = 0 totalization on temkin_logPressure_affine.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_eq_logRatio
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_langmuir_bounds
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.lowPressure_error
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.highPressure_error
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_tendsto_zero
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.meanCoverage_tendsto_one
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.homogeneous_limit
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.intermediate_error_identity
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.intermediate_error_bound
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_exact_iff
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_admissible_iff
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_interior_counterexample
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_logPressure_affine
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.temkin_logPressure_shape
audited_declarations_count: 14
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W15-WymanLinkage-v6`

```yaml
record_id: SA-M4-W15-WymanLinkage-v6
entry_id: M4-W15-WymanLinkage
audit_kind: catalog_entry
module: Chemlib/Biochemistry/WymanLinkage.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W15-WymanLinkage-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Biochemistry.WymanLinkage.modelAssumptions_nonempty
- Chemlib.Biochemistry.WymanLinkage.logPartition_hasDerivAt_X
- Chemlib.Biochemistry.WymanLinkage.logPartition_hasDerivAt_Y
- Chemlib.Biochemistry.WymanLinkage.meanX_hasDerivAt_Y
- Chemlib.Biochemistry.WymanLinkage.meanY_hasDerivAt_X
- Chemlib.Biochemistry.WymanLinkage.mixedPartials_eq_covariance
- Chemlib.Biochemistry.WymanLinkage.selfResponses_eq_variances
- Chemlib.Biochemistry.WymanLinkage.responseMatrix_posSemidefinite
- Chemlib.Biochemistry.WymanLinkage.logAssociation_hasDerivAt
- Chemlib.Biochemistry.WymanLinkage.positiveLinkage_iff
- Chemlib.Biochemistry.WymanLinkage.positiveLinkage_stepwise_counterexample
- Chemlib.Biochemistry.WymanLinkage.linkageFreeEnergy_integral
- Chemlib.Biochemistry.WymanLinkage.bohrSlope
- Chemlib.Biochemistry.WymanLinkage.medianActivity_linkageIntegral
- Chemlib.Biochemistry.WymanLinkage.medianActivity_equalAreas
audited_declarations_count: 15
watched_files:
- Chemlib/Biochemistry/WymanLinkage.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W16-EyringTST-v7`

```yaml
record_id: SA-M4-W16-EyringTST-v7
entry_id: M4-W16-EyringTST
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/EyringTST.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W16-EyringTST-v6
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The bare-barrier relation Ea = E0 + kB*T holds exactly only when the temperature derivative of the transverse partition-function ratio vanishes; the classical Eyring-Polanyi prefactor is recovered in the zero-frequency limit, whereas finite crossing frequencies give strictly larger flux.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EyringTST.quasiEquilibrium_partitionRatio
- Chemlib.SurfaceAndCatalysis.EyringTST.softMode_flux_limit
- Chemlib.SurfaceAndCatalysis.EyringTST.finiteFrequency_flux_gt
- Chemlib.SurfaceAndCatalysis.EyringTST.highFrequency_flux_asymptote
- Chemlib.SurfaceAndCatalysis.EyringTST.eyringPolanyi_limit
- Chemlib.SurfaceAndCatalysis.EyringTST.eyring_gibbs
- Chemlib.SurfaceAndCatalysis.EyringTST.eyring_plot
- Chemlib.SurfaceAndCatalysis.EyringTST.apparentEnergy_partition
- Chemlib.SurfaceAndCatalysis.EyringTST.apparentEnergy_eq_bare_iff
- Chemlib.SurfaceAndCatalysis.EyringTST.twoLevel_apparentEnergy_gt
- Chemlib.SurfaceAndCatalysis.EyringTST.apparentEnergy_enthalpy
- Chemlib.SurfaceAndCatalysis.EyringTST.isotope_rate_ratio
- Chemlib.SurfaceAndCatalysis.EyringTST.detailed_balance
- Chemlib.SurfaceAndCatalysis.EyringTST.variational_rate_bound
audited_declarations_count: 14
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W16-FowlerGuggenheim-v7`

```yaml
record_id: SA-M4-W16-FowlerGuggenheim-v7
entry_id: M4-W16-FowlerGuggenheim
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W16-FowlerGuggenheim-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.freeEnergy_hasDerivAt
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.stationary_iff_isotherm
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.frumkin_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.boltzmann_site_odds
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.zero_interaction_iff_langmuir
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.logActivity_hasDerivAt
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.critical_point_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.subcritical_branches
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.strictMonoOn_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.repulsive_strictMonoOn
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.loop_temperature_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.factor_two_counterexample
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.critical_interaction_iff
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.subcritical_three_coverages
audited_declarations_count: 14
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W16-TransitionStateTheory-v6`

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v6
entry_id: M4-W16-TransitionStateTheory
audit_kind: catalog_entry
module: Chemlib/Kinetics/TransitionStateTheory.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W16-TransitionStateTheory-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- One separable classical reaction coordinate with quasi-equilibrium between dividing-surface and reactant populations and a scalar transmission coefficient kappa in [0, 1]; quantum tunneling is excluded, and kappa and activation entropy are not separately identifiable from the Eyring intercept alone.
- Affine Eyring-plot recovery and Ea = DeltaH + R*T assume temperature-independent transmission, activation enthalpy, and activation entropy.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.TransitionStateTheory.normalFlux_eq
- Chemlib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition
- Chemlib.Kinetics.TransitionStateTheory.partitionRate_unit_condition
- Chemlib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring
- Chemlib.Kinetics.TransitionStateTheory.activationGibbs_decomposition
- Chemlib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff
- Chemlib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt
- Chemlib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept
- Chemlib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample
- Chemlib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine
- Chemlib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq
- Chemlib.Kinetics.TransitionStateTheory.collisionRate_eq_iff
- Chemlib.Kinetics.TransitionStateTheory.microscopicReversibility
- Chemlib.Kinetics.TransitionStateTheory.detailedBalance_iff
- Chemlib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
audited_declarations_count: 15
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W2-BurnsideOrbits-v4`

```yaml
record_id: SA-M4-W2-BurnsideOrbits-v4
entry_id: M4-W2-BurnsideOrbits
audit_kind: catalog_entry
module: Chemlib/Structure/BurnsideOrbits.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W2-BurnsideOrbits-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.BurnsideOrbits.fixedPointCount_one
- Chemlib.Structure.BurnsideOrbits.fixedPointCount_le_card
- Chemlib.Structure.BurnsideOrbits.orbit_card_eq_card_div_stabilizer
- Chemlib.Structure.BurnsideOrbits.stabilizer_card_dvd
- Chemlib.Structure.BurnsideOrbits.burnside_average
- Chemlib.Structure.BurnsideOrbits.orbitCount_pos
- Chemlib.Structure.BurnsideOrbits.fixedBy_prod
- Chemlib.Structure.BurnsideOrbits.orbit_prod
- Chemlib.Structure.BurnsideOrbits.card_orbit_prod
- Chemlib.Structure.BurnsideOrbits.mem_stabilizer_prod
- Chemlib.Structure.BurnsideOrbits.fixedPointSum_prod
- Chemlib.Structure.BurnsideOrbits.orbitCount_prod
- Chemlib.Structure.BurnsideOrbits.twoSitePatterns_card
- Chemlib.Structure.BurnsideOrbits.twoSitePatterns_cover
- Chemlib.Structure.BurnsideOrbits.twoSitePatterns_antichain
audited_declarations_count: 15
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W2-HammettEquation-v6`

```yaml
record_id: SA-M4-W2-HammettEquation-v6
entry_id: M4-W2-HammettEquation
audit_kind: catalog_entry
module: Chemlib/OrganicAndInorganic/HammettEquation.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W2-HammettEquation-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.OrganicAndInorganic.HammettEquation.log10_exp
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_pos
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_zero
- Chemlib.OrganicAndInorganic.HammettEquation.hammett_relation
- Chemlib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates
- Chemlib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy
- Chemlib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap
- Chemlib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti
- Chemlib.OrganicAndInorganic.HammettEquation.rateRatio_add
audited_declarations_count: 15
watched_files:
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W2-JensenConvexity-v4`

```yaml
record_id: SA-M4-W2-JensenConvexity-v4
entry_id: M4-W2-JensenConvexity
audit_kind: catalog_entry
module: Chemlib/Foundations/JensenConvexity.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W2-JensenConvexity-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.JensenConvexity.jensen
- Chemlib.Foundations.JensenConvexity.secant_bound
- Chemlib.Foundations.JensenConvexity.convex_of_deriv2_nonneg
- Chemlib.Foundations.JensenConvexity.deriv2_nonneg_of_convex
- Chemlib.Foundations.JensenConvexity.convex_iff_deriv2_nonneg
- Chemlib.Foundations.JensenConvexity.local_min_is_global
- Chemlib.Foundations.JensenConvexity.strict_unique_min
- Chemlib.Foundations.JensenConvexity.jensen_uniform
- Chemlib.Foundations.JensenConvexity.convex_zero
- Chemlib.Foundations.JensenConvexity.convex_smul_sq
- Chemlib.Foundations.JensenConvexity.strict_convex_sq
- Chemlib.Foundations.JensenConvexity.convex_add_linear
- Chemlib.Foundations.JensenConvexity.convex_sum
- Chemlib.Foundations.JensenConvexity.convex_max
- Chemlib.Foundations.JensenConvexity.convex_sq
audited_declarations_count: 15
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W2-LogisticGrowth-v6`

```yaml
record_id: SA-M4-W2-LogisticGrowth-v6
entry_id: M4-W2-LogisticGrowth
audit_kind: catalog_entry
module: Chemlib/Dynamics/LogisticGrowth.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W2-LogisticGrowth-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Deterministic continuous-time logistic growth with constant positive rate and carrying capacity on the forward time half-line; delayed, stochastic, and spatially extended variants are excluded, and solutions with negative initial data can blow up at finite time.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.LogisticGrowth.logisticDenominator_pos
- Chemlib.Dynamics.LogisticGrowth.logisticDenominator_ge
- Chemlib.Dynamics.LogisticGrowth.logistic_zero
- Chemlib.Dynamics.LogisticGrowth.logistic_eq_zero_of_x0_eq_zero
- Chemlib.Dynamics.LogisticGrowth.logistic_eq_capacity
- Chemlib.Dynamics.LogisticGrowth.logistic_pos
- Chemlib.Dynamics.LogisticGrowth.logistic_lt_capacity
- Chemlib.Dynamics.LogisticGrowth.logistic_gt_capacity
- Chemlib.Dynamics.LogisticGrowth.logistic_hasDerivAt
- Chemlib.Dynamics.LogisticGrowth.logistic_strictMono
- Chemlib.Dynamics.LogisticGrowth.logistic_strictAnti
- Chemlib.Dynamics.LogisticGrowth.logistic_tendsto
- Chemlib.Dynamics.LogisticGrowth.equilibrium_zero
- Chemlib.Dynamics.LogisticGrowth.equilibrium_capacity
- Chemlib.Dynamics.LogisticGrowth.solution_unique
- Chemlib.Dynamics.LogisticGrowth.carryingCapacity_lyapunov_stable
- Chemlib.Dynamics.LogisticGrowth.zero_equilibrium_unstable
- Chemlib.Dynamics.LogisticGrowth.logisticODE_unique
- Chemlib.Dynamics.LogisticGrowth.logisticODE_pos_of_init_pos
audited_declarations_count: 19
watched_files:
- Chemlib/Dynamics/LogisticGrowth.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W2-RadiocarbonDating-v4`

```yaml
record_id: SA-M4-W2-RadiocarbonDating-v4
entry_id: M4-W2-RadiocarbonDating
audit_kind: catalog_entry
module: Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W2-RadiocarbonDating-v3
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single closed reservoir decaying exponentially; reservoir variation, contamination, and multi-reservoir exchange are excluded, and the calibration curve is a stylized piecewise construction exhibiting plateau non-injectivity rather than an empirical dataset.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_pos
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_zero
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_strictAntiOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_activity
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_eq_meanLife_mul_log
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_half_life
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_zero
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_pos
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_strictAntiOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_plateau
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_left_strictMonoOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_right_strictMonoOn
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.calibration_not_injective
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_hasDerivAt
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_linear_uncertainty
audited_declarations_count: 15
watched_files:
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W2-RotationalSpectrum-v6`

```yaml
record_id: SA-M4-W2-RotationalSpectrum-v6
entry_id: M4-W2-RotationalSpectrum
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W2-RotationalSpectrum-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single-constant rigid linear rotor Hamiltonian H = B L^2 in hbar = 1 units, excluding centrifugal distortion, rovibrational coupling, asymmetric tops, and internal rotation; the Delta J = +/- 1 selection rule is supplied externally and lineIntensity is a degeneracy-weighted Boltzmann population proxy.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.energy_zero
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.energy_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.linePosition_eq
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_nat_max_of_local_peak
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lines_equally_spaced
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineSpacing_pos
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_pos
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_hasDerivAt
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.peakQuantum_stationary
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_deriv_pos_of_lt_peak
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_deriv_neg_of_peak_lt
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_strictMonoOn_physical
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_strictAntiOn_physical
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_ratio
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.lineIntensity_ratio_ge_one_iff
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_hamiltonian_eigenvalue
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_degeneracy
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_transition_energy
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.isRigidRotorMultiplet_witness
audited_declarations_count: 19
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W3-CollisionTheory-v6`

```yaml
record_id: SA-M4-W3-CollisionTheory-v6
entry_id: M4-W3-CollisionTheory
audit_kind: catalog_entry
module: Chemlib/Kinetics/CollisionTheory.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W3-CollisionTheory-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Dilute classical two-species Maxwell-Boltzmann hard-sphere gas with speed-independent cross section; orientational dynamics, long-range forces, and multi-body collisions are excluded.
- The reaction-probability interpretation requires a nonnegative energy threshold and pairs the hard-sphere collision flux with a one-dimensional exponential energy tail.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.CollisionTheory.reducedMass_pos
- Chemlib.Kinetics.CollisionTheory.reducedMass_symm
- Chemlib.Kinetics.CollisionTheory.reducedMass_lt_left
- Chemlib.Kinetics.CollisionTheory.meanRelativeSpeed_eq_closedForm
- Chemlib.Kinetics.CollisionTheory.meanRelativeSpeed_pos
- Chemlib.Kinetics.CollisionTheory.meanRelativeSpeed_scaling
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_eq_velocityIntegral
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_eq_density_mul_flux
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_symm
- Chemlib.Kinetics.CollisionTheory.collisionFrequency_linear_in_density
- Chemlib.Kinetics.CollisionTheory.rateCoefficient_strictMono_temperature
- Chemlib.Kinetics.CollisionTheory.reactionProbability_eq
- Chemlib.Kinetics.CollisionTheory.thresholdRateCoefficient_eq
- Chemlib.Kinetics.CollisionTheory.stericFactor_le_one_of_crossSection_le
- Chemlib.Kinetics.CollisionTheory.stericFactor_of_arrhenius
audited_declarations_count: 15
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W3-CompetitiveLangmuir-v7`

```yaml
record_id: SA-M4-W3-CompetitiveLangmuir-v7
entry_id: M4-W3-CompetitiveLangmuir
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W3-CompetitiveLangmuir-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_competitiveCoverage
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_eq_competitiveCoverage
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_of_siteBalance
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_eq_of_siteBalance
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_pos
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_pos
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage_sum_lt_one
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_div_coverage2_eq_coverageRatio
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.henryConstant_eq
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.normalizedSelectivity_eq_henryRatio
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_strictMono_pressure
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_strictAnti_competitor
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_strictMono_pressure
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage2_strictAnti_competitor
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.coverage1_eq_langmuir_of_zero_competitor
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W3-HagenPoiseuille-v3`

```yaml
record_id: SA-M4-W3-HagenPoiseuille-v3
entry_id: M4-W3-HagenPoiseuille
audit_kind: catalog_entry
module: Chemlib/ChemicalEngineering/HagenPoiseuille.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W3-HagenPoiseuille-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Steady, fully developed, isothermal laminar flow of a Newtonian fluid with constant viscosity and no slip in a rigid circular tube; entrance effects, turbulence, compressibility, and non-Newtonian rheology are excluded.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_zero_at_wall
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_centreline
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_strictAntiOn
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_pos
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_satisfies_radialODE
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_eq_of_radialODE
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_eq_hagenPoiseuille
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_quartic
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_linear_in_pressure
- Chemlib.ChemicalEngineering.HagenPoiseuille.flowRate_strictMono_radius
- Chemlib.ChemicalEngineering.HagenPoiseuille.meanVelocity_eq_closedForm
- Chemlib.ChemicalEngineering.HagenPoiseuille.meanVelocity_eq_half_centreline
- Chemlib.ChemicalEngineering.HagenPoiseuille.wallShear_eq
- Chemlib.ChemicalEngineering.HagenPoiseuille.wallShear_pos
- Chemlib.ChemicalEngineering.HagenPoiseuille.velocityProfile_le_centreline
audited_declarations_count: 15
watched_files:
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W3-TafelKinetics-v10`

```yaml
record_id: SA-M4-W3-TafelKinetics-v10
entry_id: M4-W3-TafelKinetics
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/TafelKinetics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W3-TafelKinetics-v9
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single-step one-electron Butler-Volmer kinetics with constant transfer coefficient in (0, 1) and positive exchange current; the affine Tafel law is asymptotic at large anodic overpotential.
- Mass-transport limitations, multistep rate-determining-step shifts, porous-electrode dispersion, and surface-coverage effects are excluded.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.TafelKinetics.bvCurrent_eq_forward_scaled
- Chemlib.Electrochemistry.TafelKinetics.bvCurrent_pos
- Chemlib.Electrochemistry.TafelKinetics.bvCurrent_ratio_tendsto_one
- Chemlib.Electrochemistry.TafelKinetics.reverse_branch_negligible
- Chemlib.Electrochemistry.TafelKinetics.reverse_branch_strictAnti_overpotential
- Chemlib.Electrochemistry.TafelKinetics.branches_intersect_at_zero
- Chemlib.Electrochemistry.TafelKinetics.tafelLog_eq_affine
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_eq
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_pos
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_strictAnti_transfer
- Chemlib.Electrochemistry.TafelKinetics.tafelSlope_strictMono_temperature
- Chemlib.Electrochemistry.TafelKinetics.tafelLine_decade_shift
- Chemlib.Electrochemistry.TafelKinetics.tafelLine_decade_shift_iff
- Chemlib.Electrochemistry.TafelKinetics.exchangeCurrentFromIntercept_eq
- Chemlib.Electrochemistry.TafelKinetics.tafelRelativeError_le
audited_declarations_count: 15
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W4-AutomorphismActions-v3`

```yaml
record_id: SA-M4-W4-AutomorphismActions-v3
entry_id: M4-W4-AutomorphismActions
audit_kind: catalog_entry
module: Chemlib/Structure/AutomorphismActions.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W4-AutomorphismActions-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Graph automorphisms act on the hydrogen-suppressed simple molecular graph and preserve vertex labels only; they do not require or construct three-dimensional spatial symmetries.
- refinedLabel captures a single one-step neighbourhood refinement rather than iterated colour refinement, proving orbit invariance without its converse.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.AutomorphismActions.graphAut_mul
- Chemlib.Structure.AutomorphismActions.mem_edgeSet_map_iff
- Chemlib.Structure.AutomorphismActions.orbit_card_dvd_group
- Chemlib.Structure.AutomorphismActions.orbit_eq_of_mem
- Chemlib.Structure.AutomorphismActions.finRotate_isAut_C6_and_vertexTransitive
- Chemlib.Structure.AutomorphismActions.refinedLabel_eq_of_mem_orbit
- Chemlib.Structure.AutomorphismActions.stabilizerChain_index_product
- Chemlib.Structure.AutomorphismActions.vertexOrbitCount_eq_one_iff_vertexTransitive
- Chemlib.Structure.AutomorphismActions.edgeOrbitCount_pos
- Chemlib.Structure.AutomorphismActions.orbitCount_mul_stabilizerChain_index_product
- Chemlib.Structure.AutomorphismActions.C6_automorphism_card_ge_six
- Chemlib.Structure.AutomorphismActions.C6_vertexStabilizer_card_mul
- Chemlib.Structure.AutomorphismActions.C6_automorphism_card_eq_twelve
- Chemlib.Structure.AutomorphismActions.C6_edgeOrbit_card_eq_six
- Chemlib.Structure.AutomorphismActions.edgeOrbit_card_dvd_group_and_le
audited_declarations_count: 15
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-AngularMomentum-v6`

```yaml
record_id: SA-M4-W5-AngularMomentum-v6
entry_id: M4-W5-AngularMomentum
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/AngularMomentum.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-AngularMomentum-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Exact algebraic su(2) representation theory in natural units (hbar = 1) on finite-dimensional irreducible complex spaces, without inner-product or orthonormality assumptions.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.AngularMomentum.spinHalf_cartesian
- Chemlib.QuantumChemistry.AngularMomentum.projection_raising
- Chemlib.QuantumChemistry.AngularMomentum.projection_lowering
- Chemlib.QuantumChemistry.AngularMomentum.ladder_commutator
- Chemlib.QuantumChemistry.AngularMomentum.casimir_factorization
- Chemlib.QuantumChemistry.AngularMomentum.casimir_raising
- Chemlib.QuantumChemistry.AngularMomentum.casimir_lowering
- Chemlib.QuantumChemistry.AngularMomentum.exists_highest_weight
- Chemlib.QuantumChemistry.AngularMomentum.descendant_weight
- Chemlib.QuantumChemistry.AngularMomentum.raising_descendant
- Chemlib.QuantumChemistry.AngularMomentum.quantized_ladder
- Chemlib.QuantumChemistry.AngularMomentum.casimir_descendant
- Chemlib.QuantumChemistry.AngularMomentum.irreducible_ladder_basis
- Chemlib.QuantumChemistry.AngularMomentum.projection_spectrum
- Chemlib.QuantumChemistry.AngularMomentum.casimir_scalar
- Chemlib.QuantumChemistry.AngularMomentum.spinHalf_ladderBasis_witness
audited_declarations_count: 16
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-ArrheniusLaw-v7`

```yaml
record_id: SA-M4-W5-ArrheniusLaw-v7
entry_id: M4-W5-ArrheniusLaw
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-ArrheniusLaw-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logRate_affine_inverseTemperature
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logRate_strictAnti_inverseTemperature
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.energy_from_two_measurements
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.energy_unique_of_two_measurements
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.recoveredEnergy_pos
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.tenDegreeRatio_eq
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.tenDegreeRatio_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logElementaryRate_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.coverage_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logCoverage_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logProduct_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logSurfaceRate_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.apparentEnergy_eq
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.apparentEnergy_lowCoverage
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.apparentEnergy_saturation
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-DarcyFlow-v3`

```yaml
record_id: SA-M4-W5-DarcyFlow-v3
entry_id: M4-W5-DarcyFlow
audit_kind: catalog_entry
module: Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-DarcyFlow-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Steady, saturated, one-dimensional flow through a homogeneous isotropic porous medium with constant hydraulic conductivity; seepage velocity is the pore velocity q/theta, and the capillary-bundle relation assumes straight parallel circular pores. Unsaturated, transient, turbulent, and reactive flow are excluded.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_pos_of_deriv_neg
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_neg_of_deriv_pos
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_eq_zero_of_deriv_eq_zero
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.head_affine_of_steady_flow
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.headProfile_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.specificDischarge_headProfile
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.columnDischarge_shift_invariant
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.columnDischarge_pos_iff
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seepageVelocity_eq_discharge_mul_inv_porosity
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seepageVelocity_gt_discharge
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seriesDischarge_eq
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.lt_seriesConductivity_of_ne
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.parallelDischarge_eq
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.parallelConductivity_lt_max_of_ne
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.parallelConductivity_gt_seriesConductivity
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.darcy_of_hagenPoiseuille
- Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.seepageVelocity_eq_hagenPoiseuille_meanVelocity
audited_declarations_count: 17
watched_files:
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-DegreeSequences-v5`

```yaml
record_id: SA-M4-W5-DegreeSequences-v5
entry_id: M4-W5-DegreeSequences
audit_kind: catalog_entry
module: Chemlib/Structure/DegreeSequences.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-DegreeSequences-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.DegreeSequences.degreeSum_eq_twice_edges
- Chemlib.Structure.DegreeSequences.even_oddDegree_count
- Chemlib.Structure.DegreeSequences.graphical_even_sum
- Chemlib.Structure.DegreeSequences.not_graphical_of_odd_sum
- Chemlib.Structure.DegreeSequences.subset_degree_bound
- Chemlib.Structure.DegreeSequences.graphical_prefix_bounds
- Chemlib.Structure.DegreeSequences.graphical_of_prefix_bounds
- Chemlib.Structure.DegreeSequences.erdos_gallai
- Chemlib.Structure.DegreeSequences.havel_hakimi
- Chemlib.Structure.DegreeSequences.havel_hakimi_normal_form
- Chemlib.Structure.DegreeSequences.graphical_degree_lt_card
- Chemlib.Structure.DegreeSequences.graphical_relabel
- Chemlib.Structure.DegreeSequences.molecularGraphical_iff
- Chemlib.Structure.DegreeSequences.molecular_erdos_gallai
- Chemlib.Structure.DegreeSequences.hydrogenCount_of_realization
audited_declarations_count: 15
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-DulongPetit-v8`

```yaml
record_id: SA-M4-W5-DulongPetit-v8
entry_id: M4-W5-DulongPetit
audit_kind: catalog_entry
module: Chemlib/MaterialsAndSolidState/DulongPetit.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-DulongPetit-v7
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant
- Chemlib.MaterialsAndSolidState.DulongPetit.dulongPetit_molar_heat_capacity
- Chemlib.MaterialsAndSolidState.DulongPetit.modePartition_eq_tsum
- Chemlib.MaterialsAndSolidState.DulongPetit.modeMeanEnergy_eq_neg_deriv_log_partition
- Chemlib.MaterialsAndSolidState.DulongPetit.hasDerivAt_modeMeanEnergy
- Chemlib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one
- Chemlib.MaterialsAndSolidState.DulongPetit.molarEinstein_lt_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_zero
- Chemlib.MaterialsAndSolidState.DulongPetit.molarPhonon_lt_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_zero
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_lt_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_dulongPetit
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_zero
- Chemlib.MaterialsAndSolidState.DulongPetit.integral_debyeKernel
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_rescale
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_cubic_integral
- Chemlib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_cubic
audited_declarations_count: 19
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-ElectrochemicalPotential-v7`

```yaml
record_id: SA-M4-W5-ElectrochemicalPotential-v7
entry_id: M4-W5-ElectrochemicalPotential
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/ElectrochemicalPotential.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-ElectrochemicalPotential-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_shift_phi
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_difference_shift_invariant
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_antisymm
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_add
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_unique
- Chemlib.Electrochemistry.ElectrochemicalPotential.equilibrium_galvani
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_eq_iff_galvani
- Chemlib.Electrochemistry.ElectrochemicalPotential.uniform_of_zero_gradient
- Chemlib.Electrochemistry.ElectrochemicalPotential.uniform_iff_chemical_compensation
- Chemlib.Electrochemistry.ElectrochemicalPotential.uniform_at_constant_phi
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochemFun_hasDerivAt
- Chemlib.Electrochemistry.ElectrochemicalPotential.equilibrium_gradient_balance
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnan_log_ratio
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnan_equilibrium_composition
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnanRatio_shift_invariant
- Chemlib.Electrochemistry.ElectrochemicalPotential.idealElectrochem_balance_iff
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnan_of_idealElectrochemEquilibrium
- Chemlib.Electrochemistry.ElectrochemicalPotential.isIdealElectrochemEquilibrium_witness
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_zero_potential
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_zero_charge
- Chemlib.Electrochemistry.ElectrochemicalPotential.galvaniDrop_self
- Chemlib.Electrochemistry.ElectrochemicalPotential.donnanRatio_self
- Chemlib.Electrochemistry.ElectrochemicalPotential.electrochem_le_electrochem_of_mu_le
audited_declarations_count: 23
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-FickDiffusion-v7`

```yaml
record_id: SA-M4-W5-FickDiffusion-v7
entry_id: M4-W5-FickDiffusion
audit_kind: catalog_entry
module: Chemlib/ChemicalEngineering/FickDiffusion.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-FickDiffusion-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ChemicalEngineering.FickDiffusion.steadyFlux_constant
- Chemlib.ChemicalEngineering.FickDiffusion.steadyFlux_eq
- Chemlib.ChemicalEngineering.FickDiffusion.concentration_eq_affine
- Chemlib.ChemicalEngineering.FickDiffusion.affineSolution
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_scale_diffusivity
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_scale_drop
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictAntiOn_thickness
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictMono_diffusivity
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_strictMono_drop
- Chemlib.ChemicalEngineering.FickDiffusion.filmLaw_of_slab
- Chemlib.ChemicalEngineering.FickDiffusion.series_drop
- Chemlib.ChemicalEngineering.FickDiffusion.series_flux_eq
- Chemlib.ChemicalEngineering.FickDiffusion.series_reciprocal
- Chemlib.ChemicalEngineering.FickDiffusion.series_coefficient_le_film
- Chemlib.ChemicalEngineering.FickDiffusion.slowerFilm_larger_drop
- Chemlib.ChemicalEngineering.FickDiffusion.modelAssumptions_nonempty
- Chemlib.ChemicalEngineering.FickDiffusion.fick_of_chemicalPotential_gradient
- Chemlib.ChemicalEngineering.FickDiffusion.modelAssumptions_of_diluteMobilityTransport
- Chemlib.ChemicalEngineering.FickDiffusion.isDiluteMobilityTransport_witness
- Chemlib.ChemicalEngineering.FickDiffusion.affineConcentration_zero
- Chemlib.ChemicalEngineering.FickDiffusion.affineConcentration_length
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_eval
- Chemlib.ChemicalEngineering.FickDiffusion.slabFlux_le_slabFlux_of_drop_le
audited_declarations_count: 23
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-FirstIntegrals-v4`

```yaml
record_id: SA-M4-W5-FirstIntegrals-v4
entry_id: M4-W5-FirstIntegrals
audit_kind: catalog_entry
module: Chemlib/Dynamics/FirstIntegrals.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-FirstIntegrals-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.FirstIntegrals.hasDerivAt_along_trajectory
- Chemlib.Dynamics.FirstIntegrals.firstIntegral_constant
- Chemlib.Dynamics.FirstIntegrals.trajectory_mapsTo_level
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_lieDerivative_zero
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_energy_conserved
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_energy_at_limit
- Chemlib.Dynamics.FirstIntegrals.hamiltonian_strict_extremum_no_attraction_or_repulsion
- Chemlib.Dynamics.FirstIntegrals.oscillator_energy_conserved
- Chemlib.Dynamics.FirstIntegrals.oscillatorCircle_isTrajectory
- Chemlib.Dynamics.FirstIntegrals.oscillator_trajectory_unique
- Chemlib.Dynamics.FirstIntegrals.oscillator_orbit_eq_level
- Chemlib.Dynamics.FirstIntegrals.massSpring_orbit_eq_level_and_periodic
- Chemlib.Dynamics.FirstIntegrals.lyapunov_antitone
- Chemlib.Dynamics.FirstIntegrals.lyapunov_periodic_stationary
- Chemlib.Dynamics.FirstIntegrals.lyapunov_no_nonconstant_periodic
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/FirstIntegrals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-FirstOrderRateLaws-v5`

```yaml
record_id: SA-M4-W5-FirstOrderRateLaws-v5
entry_id: M4-W5-FirstOrderRateLaws
audit_kind: catalog_entry
module: Chemlib/Kinetics/FirstOrderRateLaws.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-FirstOrderRateLaws-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The integrated solution is stated over real time for arbitrary real rate and initial value; physical exponential decay and unique half-life statements require positive rate and positive initial concentration.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.FirstOrderRateLaws.integrating_factor_constant
- Chemlib.Kinetics.FirstOrderRateLaws.integrated_rate_law
- Chemlib.Kinetics.FirstOrderRateLaws.solution_existsUnique
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_after_interval
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_pos
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_strictAnti
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_tendsto_zero
- Chemlib.Kinetics.FirstOrderRateLaws.log_concentration_affine
- Chemlib.Kinetics.FirstOrderRateLaws.log_concentration_hasDerivAt
- Chemlib.Kinetics.FirstOrderRateLaws.rate_eq_neg_log_secant
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_after_half_life
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_iff
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_independent_of_initial
- Chemlib.Kinetics.FirstOrderRateLaws.concentration_after_n_half_lives
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_iff_arrhenius
- Chemlib.Kinetics.FirstOrderRateLaws.half_life_iff_arrhenius_of_pos_temp
audited_declarations_count: 16
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-HenryLaw-v7`

```yaml
record_id: SA-M4-W5-HenryLaw-v7
entry_id: M4-W5-HenryLaw
audit_kind: catalog_entry
module: Chemlib/ChemicalEngineering/HenryLaw.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-HenryLaw-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_pos
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant
- Chemlib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap
- Chemlib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
- Chemlib.ChemicalEngineering.HenryLaw.dilute_pressure
- Chemlib.ChemicalEngineering.HenryLaw.henry_ratio_independent
- Chemlib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing
- Chemlib.ChemicalEngineering.HenryLaw.infinite_dilution_limit
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy
- Chemlib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio
- Chemlib.ChemicalEngineering.HenryLaw.distribution_independent
- Chemlib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer
- Chemlib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released
- Chemlib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_zero_pRef
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_self_potential
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_le_henryConstant_of_pRef
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_lt_henryConstant_of_pRef
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_le_henryConstant_of_liq
- Chemlib.ChemicalEngineering.HenryLaw.henryConstant_le_henryConstant_of_gas
- Chemlib.ChemicalEngineering.HenryLaw.nonIdeal_bridge
- Chemlib.ChemicalEngineering.HenryLaw.nonIdeal_infinite_dilution_limit
- Chemlib.ChemicalEngineering.HenryLaw.nonIdeal_witness
audited_declarations_count: 25
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-KoopmansIonization-v5`

```yaml
record_id: SA-M4-W5-KoopmansIonization-v5
entry_id: M4-W5-KoopmansIonization
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-KoopmansIonization-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.orbitalEnergy_eq_core_add_coulombSubExchange
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.orbitalEnergy_excluding_self
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.sum_orbitalEnergy_eq_core_add_two_mul_repulsion
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.sum_orbitalEnergy_eq_determinantEnergy_add_repulsion
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_eq_sum_orbitalEnergy_sub_repulsion
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_eq_neg_orbitalEnergy
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.attachmentEnergy_eq_neg_orbitalEnergy
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.repulsionEnergy_insert
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_anti
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_strictAnti
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_homo_le_occupied
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ionizationEnergy_relaxed_le_koopmans
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_empty
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_singleton
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.determinantEnergy_pair
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.modelAssumptions_nonempty
- Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.interacting_modelAssumptions_witness
audited_declarations_count: 17
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-LinearSystems-v5`

```yaml
record_id: SA-M4-W5-LinearSystems-v5
entry_id: M4-W5-LinearSystems
audit_kind: catalog_entry
module: Chemlib/Dynamics/LinearSystems.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-LinearSystems-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.LinearSystems.fundamental_zero
- Chemlib.Dynamics.LinearSystems.fundamental_add
- Chemlib.Dynamics.LinearSystems.exponential_isUnit
- Chemlib.Dynamics.LinearSystems.exponential_inverse
- Chemlib.Dynamics.LinearSystems.trajectory_hasDerivAt
- Chemlib.Dynamics.LinearSystems.trajectory_globalForward
- Chemlib.Dynamics.LinearSystems.solution_eq_exponential
- Chemlib.Dynamics.LinearSystems.complexify_exponential
- Chemlib.Dynamics.LinearSystems.generalizedEigenvector_trajectory
- Chemlib.Dynamics.LinearSystems.eigenvector_trajectory
- Chemlib.Dynamics.LinearSystems.segment_eq_exponential
- Chemlib.Dynamics.LinearSystems.lyapunovStable_iff_bounded
- Chemlib.Dynamics.LinearSystems.lyapunovStable_iff_spectrum
- Chemlib.Dynamics.LinearSystems.unstable_iff_spectrum
- Chemlib.Dynamics.LinearSystems.asymptoticallyStable_iff_spectrum
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-MicrocanonicalEnsemble-v5`

```yaml
record_id: SA-M4-W5-MicrocanonicalEnsemble-v5
entry_id: M4-W5-MicrocanonicalEnsemble
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-MicrocanonicalEnsemble-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.probability_outside_shell
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.equal_a_priori
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.shell_probability_normalized
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.boltzmann_entropy
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.independent_probability_mul
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.independent_entropy_add
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.entropyProfile_hasDerivAt
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_eq_inv_entropy_deriv
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_pos_of_count_growth
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_spectrum_unbounded
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_shell_card
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_entropy_interpolation
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_temperature
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_nonempty
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.inverseTemperature_unique
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.inverseTemperature_eq_inv_kT
- Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_bridge
audited_declarations_count: 19
watched_files:
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-ScalarFlows-v5`

```yaml
record_id: SA-M4-W5-ScalarFlows-v5
entry_id: M4-W5-ScalarFlows
audit_kind: catalog_entry
module: Chemlib/Dynamics/ScalarFlows.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-ScalarFlows-v4
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.ScalarFlows.forwardSegment_iff
- Chemlib.Dynamics.ScalarFlows.trajectories_eqOn_of_meet
- Chemlib.Dynamics.ScalarFlows.trajectories_preserve_order
- Chemlib.Dynamics.ScalarFlows.stationary_of_reaches_zero
- Chemlib.Dynamics.ScalarFlows.orbit_trichotomy
- Chemlib.Dynamics.ScalarFlows.orbit_monotone_or_antitone
- Chemlib.Dynamics.ScalarFlows.stationary_of_return
- Chemlib.Dynamics.ScalarFlows.periodic_trajectory_constant
- Chemlib.Dynamics.ScalarFlows.simple_zero_isolated
- Chemlib.Dynamics.ScalarFlows.local_exponential_estimate
- Chemlib.Dynamics.ScalarFlows.lyapunovStable_of_deriv_neg
- Chemlib.Dynamics.ScalarFlows.nearby_forward_existence
- Chemlib.Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg
- Chemlib.Dynamics.ScalarFlows.unstable_of_deriv_pos
- Chemlib.Dynamics.ScalarFlows.asymptoticallyStable_iff_deriv_neg
audited_declarations_count: 15
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W5-SlaterDeterminant-v4`

```yaml
record_id: SA-M4-W5-SlaterDeterminant-v4
entry_id: M4-W5-SlaterDeterminant
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/SlaterDeterminant.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W5-SlaterDeterminant-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.SlaterDeterminant.occupation_coefficient_eq_det
- Chemlib.QuantumChemistry.SlaterDeterminant.electron_permutation
- Chemlib.QuantumChemistry.SlaterDeterminant.electron_exchange
- Chemlib.QuantumChemistry.SlaterDeterminant.repeated_orbitals
- Chemlib.QuantumChemistry.SlaterDeterminant.overlap_eq_det
- Chemlib.QuantumChemistry.SlaterDeterminant.self_overlap_eq_gram_det
- Chemlib.QuantumChemistry.SlaterDeterminant.orthonormal_normalized
- Chemlib.QuantumChemistry.SlaterDeterminant.zero_iff_dependent
- Chemlib.QuantumChemistry.SlaterDeterminant.pauli_iff_repeated
- Chemlib.QuantumChemistry.SlaterDeterminant.orbital_transform
- Chemlib.QuantumChemistry.SlaterDeterminant.unitary_phase
- Chemlib.QuantumChemistry.SlaterDeterminant.orthogonal_sign
- Chemlib.QuantumChemistry.SlaterDeterminant.two_electron_exchange_decomposition
- Chemlib.QuantumChemistry.SlaterDeterminant.antisymmetric_sector_span
- Chemlib.QuantumChemistry.SlaterDeterminant.spin_shell_overfilled
audited_declarations_count: 15
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W6-RandomWalkDiffusion-v4`

```yaml
record_id: SA-M4-W6-RandomWalkDiffusion-v4
entry_id: M4-W6-RandomWalkDiffusion
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W6-RandomWalkDiffusion-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.rightCount_hasLaw
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_eq_count
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_probability
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.step_mean
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.step_variance
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_mean
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.displacement_variance
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.meanSquareDisplacement
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusivity_eq
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.meanSquareDisplacement_time
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusionLimit
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_eq_gaussianPDF
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_integral
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_spaceDerivative
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.heatKernel_diffusionEquation
audited_declarations_count: 15
watched_files:
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W7-LatticeClosureIteration-v4`

```yaml
record_id: SA-M4-W7-LatticeClosureIteration-v4
entry_id: M4-W7-LatticeClosureIteration
audit_kind: catalog_entry
module: Chemlib/Foundations/LatticeClosureIteration.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W7-LatticeClosureIteration-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.LatticeClosureIteration.strict_orbit_length_le
- Chemlib.Foundations.LatticeClosureIteration.iterate_fixed_of_height
- Chemlib.Foundations.LatticeClosureIteration.iterate_bot_eq_lfp
- Chemlib.Foundations.LatticeClosureIteration.iterate_top_eq_gfp
- Chemlib.Foundations.LatticeClosureIteration.powerset_height_bound
- Chemlib.Foundations.LatticeClosureIteration.reachStep_fixed_iff
- Chemlib.Foundations.LatticeClosureIteration.reach_iterate_isLeast
- Chemlib.Foundations.LatticeClosureIteration.siphon_sUnion
- Chemlib.Foundations.LatticeClosureIteration.siphonStep_fixed_iff
- Chemlib.Foundations.LatticeClosureIteration.siphon_gfp_isGreatest
- Chemlib.Foundations.LatticeClosureIteration.existsUnique_maximal_siphon
- Chemlib.Foundations.LatticeClosureIteration.siphon_iterate_eq_gfp
- Chemlib.Foundations.LatticeClosureIteration.species_closure_laws
- Chemlib.Foundations.LatticeClosureIteration.reaction_closure_laws
- Chemlib.Foundations.LatticeClosureIteration.closed_sets_dual_iso
audited_declarations_count: 15
watched_files:
- Chemlib/Foundations/LatticeClosureIteration.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W7-RadiationAttenuation-v6`

```yaml
record_id: SA-M4-W7-RadiationAttenuation-v6
entry_id: M4-W7-RadiationAttenuation
audit_kind: catalog_entry
module: Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W7-RadiationAttenuation-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Narrow-beam geometry in a homogeneous absorber with constant linear attenuation coefficient and no scattering buildup; physical attenuation holds at nonnegative depth with positive incident intensity and attenuation.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.exponential_solves_balance
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.intensity_eq_exponential
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.intensity_strictAntiOn
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.reduction_depth_iff
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.half_value_layer_iff
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.tenth_value_layer_iff
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.interaction_probability
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.interaction_probability_eq_loss
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.loss_hasDerivAt_density
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.free_path_density_first_moment
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.mean_free_path
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.mixture_coefficient_mass_weighted
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.homogeneous_layers
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.two_layer_intensity
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.multilayer_optical_depth
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.intensity_eq_exponential_of_within
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.normalized_intensity_eq_exp_of_within
audited_declarations_count: 17
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-ActivityCoefficients-v7`

```yaml
record_id: SA-M4-W9-ActivityCoefficients-v7
entry_id: M4-W9-ActivityCoefficients
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/ActivityCoefficients.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W9-ActivityCoefficients-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Thermodynamics.ActivityCoefficients.chemicalPotential_activity
- Chemlib.Thermodynamics.ActivityCoefficients.activity_factorization
- Chemlib.Thermodynamics.ActivityCoefficients.excessChemicalPotential_log
- Chemlib.Thermodynamics.ActivityCoefficients.idealChemicalPotential_limit
- Chemlib.Thermodynamics.ActivityCoefficients.henry_standardState_conversion
- Chemlib.Thermodynamics.ActivityCoefficients.excessGibbs_euler
- Chemlib.Thermodynamics.ActivityCoefficients.logCoefficient_partial
- Chemlib.Thermodynamics.ActivityCoefficients.molarExcessGibbs
- Chemlib.Thermodynamics.ActivityCoefficients.idealExcessGibbs_limit
- Chemlib.Thermodynamics.ActivityCoefficients.gibbsDuhem
- Chemlib.Thermodynamics.ActivityCoefficients.binary_excess_derivative
- Chemlib.Thermodynamics.ActivityCoefficients.binary_area_test
- Chemlib.Thermodynamics.ActivityCoefficients.margules_logCoefficients
- Chemlib.Thermodynamics.ActivityCoefficients.margules_gibbsDuhem
- Chemlib.Thermodynamics.ActivityCoefficients.margules_infiniteDilution
- Chemlib.Thermodynamics.ActivityCoefficients.modelAssumptions_nonempty
- Chemlib.Thermodynamics.ActivityCoefficients.fitsExcess_nonideal_witness
audited_declarations_count: 17
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-DebyeHuckelActivity-v7`

```yaml
record_id: SA-M4-W9-DebyeHuckelActivity-v7
entry_id: M4-W9-DebyeHuckelActivity
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/DebyeHuckelActivity.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W9-DebyeHuckelActivity-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_nonneg
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_linear
- Chemlib.Electrochemistry.DebyeHuckelActivity.neutralComponents_add
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_one_one
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_one_two
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_two_two
- Chemlib.Electrochemistry.DebyeHuckelActivity.atmospherePotential_tendsto
- Chemlib.Electrochemistry.DebyeHuckelActivity.chargingEnergy_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.log_singleIonActivity
- Chemlib.Electrochemistry.DebyeHuckelActivity.log_meanActivity
- Chemlib.Electrochemistry.DebyeHuckelActivity.log10_meanActivity
- Chemlib.Electrochemistry.DebyeHuckelActivity.meanActivityAt_eq_exp
- Chemlib.Electrochemistry.DebyeHuckelActivity.meanActivityAt_tendsto_one
- Chemlib.Electrochemistry.DebyeHuckelActivity.meanActivityAt_strictAntiOn
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_mul_charge_sq_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_sq_eq_pb_screening
- Chemlib.Electrochemistry.DebyeHuckelActivity.screenedPotential_isLinearizedSphericalPB
- Chemlib.Electrochemistry.DebyeHuckelActivity.linearizedSphericalPB_unique
- Chemlib.Electrochemistry.DebyeHuckelActivity.isLinearizedSphericalPB_witness
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_eq_of_nonneg
audited_declarations_count: 21
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-EinsteinCoefficients-v7`

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v7
entry_id: M4-W9-EinsteinCoefficients
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W9-EinsteinCoefficients-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.modelAssumptions_nonempty
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor_pos
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponential_gt_one
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponential_injective
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity_pos
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.reduced_balance
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.equilibrium_density
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planck_match_constraint
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.coefficients_of_two_planck_matches
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.density_eq_planck_of_coefficients
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_density
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_match_iff
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.calibrated_wien_lt_planck
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_cannot_match_two_temperatures
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.noStim_cannot_match_all_temperatures
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.twoLevel_boltzmann_ratio
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity_eq_modeDensity_mul_meanOccupation
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.equilibrium_of_boltzmann_and_harmonicMode
audited_declarations_count: 18
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-EinsteinHeatCapacity-v6`

```yaml
record_id: SA-M4-W9-EinsteinHeatCapacity-v6
entry_id: M4-W9-EinsteinHeatCapacity
audit_kind: catalog_entry
module: Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W9-EinsteinHeatCapacity-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.oscillator_hasSum
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.partition_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.finitePartition_tendsto
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.logPartition_hasDerivAt
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.oscillatorEnergy_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.internalEnergy_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.internalEnergy_hasDerivAt
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_eq
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_pos
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_strictMonoOn
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_lt_classical
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_tendsto_classical
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_eq_decay
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_decay_ratio
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_tendsto_zero
- Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.modelAssumptions_nonempty
audited_declarations_count: 16
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-FreelyJointedChain-v3`

```yaml
record_id: SA-M4-W9-FreelyJointedChain-v3
entry_id: M4-W9-FreelyJointedChain
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W9-FreelyJointedChain-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.bond_squaredLength
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.independent_product
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.cross_moment_zero
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.endpoint_mean_zero
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.component_second_moment
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.endpoint_mean_square
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.rms_eq
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.endpoint_characteristic
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.joint_gaussian_limit
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.component_gaussian_limit
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.component_characteristic
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialDensity_hasDerivAt
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialMode_stationary
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialMode_unique_max
- Chemlib.PolymerAndSoftMatter.FreelyJointedChain.radialMode_lt_rms
audited_declarations_count: 15
watched_files:
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M4-W9-PolyaEnumeration-v3`

```yaml
record_id: SA-M4-W9-PolyaEnumeration-v3
entry_id: M4-W9-PolyaEnumeration
audit_kind: catalog_entry
module: Chemlib/Structure/PolyaEnumeration.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M4-W9-PolyaEnumeration-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.PolyaEnumeration.weighted_burnside
- Chemlib.Structure.PolyaEnumeration.cycleLength_pos
- Chemlib.Structure.PolyaEnumeration.sum_cycleLengths
- Chemlib.Structure.PolyaEnumeration.colouringWeight_smul
- Chemlib.Structure.PolyaEnumeration.fixedColouring_iff
- Chemlib.Structure.PolyaEnumeration.cycleColouring_weight
- Chemlib.Structure.PolyaEnumeration.fixedColouring_sum
- Chemlib.Structure.PolyaEnumeration.polya_enumeration
- Chemlib.Structure.PolyaEnumeration.cycleMonomial_of_partition
- Chemlib.Structure.PolyaEnumeration.cycleMonomial_disjointUnion
- Chemlib.Structure.PolyaEnumeration.cycleIndex_disjointUnion
- Chemlib.Structure.PolyaEnumeration.cycleIndex_uniform
- Chemlib.Structure.PolyaEnumeration.cycleIndex_one
- Chemlib.Structure.PolyaEnumeration.benzene_fixed_pairs
- Chemlib.Structure.PolyaEnumeration.benzene_disubstitution_orbits
audited_declarations_count: 15
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-AdjacencySpectrum-v4`

```yaml
record_id: SA-M5-W19-AdjacencySpectrum-v4
entry_id: M5-W19-AdjacencySpectrum
audit_kind: catalog_entry
module: Chemlib/Structure/AdjacencySpectrum.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-AdjacencySpectrum-v3
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite simple undirected graph with unit edge weights; connectivity and bipartiteness are explicit hypotheses where used, while multiple bond orders and heteroatom weights lie outside the model.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian
- Chemlib.Structure.AdjacencySpectrum.rayleigh_one
- Chemlib.Structure.AdjacencySpectrum.adjacency_irreducible
- Chemlib.Structure.AdjacencySpectrum.radius_mem_spectrum
- Chemlib.Structure.AdjacencySpectrum.norm_eigenvalue_le_radius
- Chemlib.Structure.AdjacencySpectrum.radius_le_maxDegree
- Chemlib.Structure.AdjacencySpectrum.norm_eigenvalue_le_maxDegree
- Chemlib.Structure.AdjacencySpectrum.radius_eq_maxDegree_iff
- Chemlib.Structure.AdjacencySpectrum.maxDegree_mem_spectrum_iff
- Chemlib.Structure.AdjacencySpectrum.rayleigh_le_radius
- Chemlib.Structure.AdjacencySpectrum.rayleigh_eq_radius_iff
- Chemlib.Structure.AdjacencySpectrum.averageDegree_le_radius
- Chemlib.Structure.AdjacencySpectrum.averageDegree_lt_radius_of_nonregular
- Chemlib.Structure.AdjacencySpectrum.bipartite_of_neg_radius_mem_spectrum
- Chemlib.Structure.AdjacencySpectrum.exists_sign_conjugation
- Chemlib.Structure.AdjacencySpectrum.roots_symmetric_of_bipartite
- Chemlib.Structure.AdjacencySpectrum.bipartite_iff_symmetric_spectrum
- Chemlib.Structure.AdjacencySpectrum.even_closed_walk_of_neg_radius_mem_spectrum
- Chemlib.Structure.AdjacencySpectrum.sum_eigenvalues_eq_zero
- Chemlib.Structure.AdjacencySpectrum.sum_sq_eigenvalues_eq_trace_sq
- Chemlib.Structure.AdjacencySpectrum.trace_sq_eq_twice_card_edges
audited_declarations_count: 21
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-BrillouinTheorem-v6`

```yaml
record_id: SA-M5-W19-BrillouinTheorem-v6
entry_id: M5-W19-BrillouinTheorem
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/BrillouinTheorem.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-BrillouinTheorem-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Real orthonormal spin orbitals with a symmetric bilinear many-electron Hamiltonian and the single-substitution Slater-Condon relation; second-order singles suppression requires nonzero occupied-virtual orbital energy gaps.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.BrillouinTheorem.reference_normalized
- Chemlib.QuantumChemistry.BrillouinTheorem.rotation_expansion
- Chemlib.QuantumChemistry.BrillouinTheorem.rotation_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.energy_expansion
- Chemlib.QuantumChemistry.BrillouinTheorem.energy_derivative
- Chemlib.QuantumChemistry.BrillouinTheorem.stationary_iff_coupling_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.brillouin
- Chemlib.QuantumChemistry.BrillouinTheorem.fock_entry_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.couplings_iff_zero_block
- Chemlib.QuantumChemistry.BrillouinTheorem.reverse_fock_entry_zero
- Chemlib.QuantumChemistry.BrillouinTheorem.fock_block_diagonal
- Chemlib.QuantumChemistry.BrillouinTheorem.canonical_block_basis
- Chemlib.QuantumChemistry.BrillouinTheorem.stationary_energy_change
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_linear_contribution
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_second_order
- Chemlib.QuantumChemistry.BrillouinTheorem.model_nonempty
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_second_order_nondegenerate
- Chemlib.QuantumChemistry.BrillouinTheorem.nontrivial_hf_modelAssumptions_witness
- Chemlib.QuantumChemistry.BrillouinTheorem.modelAssumptions_nonempty
- Chemlib.QuantumChemistry.BrillouinTheorem.singles_second_order_orbital_gaps
- Chemlib.QuantumChemistry.BrillouinTheorem.twoOrbital_fock_witness
audited_declarations_count: 21
watched_files:
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-BrownianLangevin-v3`

```yaml
record_id: SA-M5-W19-BrownianLangevin-v3
entry_id: M5-W19-BrownianLangevin
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/BrownianLangevin.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-BrownianLangevin-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Stationary one-dimensional Ornstein-Uhlenbeck velocity process with linear memoryless damping and exponential velocity covariance, excluding hydrodynamic memory kernels, external potentials, and non-equilibrium transients; stokes_einstein additionally assumes unconfined spherical Stokes drag.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.BrownianLangevin.model_nonempty
- Chemlib.StatisticalMechanics.BrownianLangevin.fluctuation_dissipation
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_even
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_zero
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_of_nonneg
- Chemlib.StatisticalMechanics.BrownianLangevin.green_kubo
- Chemlib.StatisticalMechanics.BrownianLangevin.einstein_relation
- Chemlib.StatisticalMechanics.BrownianLangevin.stokes_einstein
- Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity_pos
- Chemlib.StatisticalMechanics.BrownianLangevin.integrated_covariance
- Chemlib.StatisticalMechanics.BrownianLangevin.covariance_slice
- Chemlib.StatisticalMechanics.BrownianLangevin.msd_exact
- Chemlib.StatisticalMechanics.BrownianLangevin.ballistic_limit
- Chemlib.StatisticalMechanics.BrownianLangevin.diffusive_limit
- Chemlib.StatisticalMechanics.BrownianLangevin.msd_derivative
- Chemlib.StatisticalMechanics.BrownianLangevin.asymptotic_slope
- Chemlib.StatisticalMechanics.BrownianLangevin.random_walk_diffusivity
audited_declarations_count: 17
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/BrownianLangevin.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-BubbleDewPoint-v7`

```yaml
record_id: SA-M5-W19-BubbleDewPoint-v7
entry_id: M5-W19-BubbleDewPoint
audit_kind: catalog_entry
module: Chemlib/ChemicalEngineering/BubbleDewPoint.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-BubbleDewPoint-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ChemicalEngineering.BubbleDewPoint.modelAssumptions_nonempty
- Chemlib.ChemicalEngineering.BubbleDewPoint.component_balance
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_equation
- Chemlib.ChemicalEngineering.BubbleDewPoint.liquid_fraction
- Chemlib.ChemicalEngineering.BubbleDewPoint.dew_equation
- Chemlib.ChemicalEngineering.BubbleDewPoint.distribution_ratio
- Chemlib.ChemicalEngineering.BubbleDewPoint.relative_volatility
- Chemlib.ChemicalEngineering.BubbleDewPoint.binary_bubble_pressure
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_pressure_strictMono
- Chemlib.ChemicalEngineering.BubbleDewPoint.light_enrichment
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_pressure_temperature_strictMono
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_unique
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_strictAntiOn
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_heavy_strictMonoOn
- Chemlib.ChemicalEngineering.BubbleDewPoint.dew_pressure_le_bubble_pressure
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_temperature_le_dew_temperature
- Chemlib.ChemicalEngineering.BubbleDewPoint.modelAssumptions_of_chemicalPotential
- Chemlib.ChemicalEngineering.BubbleDewPoint.bubble_dew_of_chemicalPotential
- Chemlib.ChemicalEngineering.BubbleDewPoint.isIdealVLEFromChemicalPotential_witness
audited_declarations_count: 19
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-DetailedBalance-v5`

```yaml
record_id: SA-M5-W19-DetailedBalance-v5
entry_id: M5-W19-DetailedBalance
audit_kind: catalog_entry
module: Chemlib/Dynamics/DetailedBalance.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-DetailedBalance-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite-state continuous-time Markov chains with pairwise detailed-balance rates; convergence and positive spectral-gap results require irreducibility and a positive normalized stationary distribution, excluding disconnected closed classes and infinite state spaces.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.DetailedBalance.density_action
- Chemlib.Dynamics.DetailedBalance.detailedBalance_stationary
- Chemlib.Dynamics.DetailedBalance.selfAdjoint
- Chemlib.Dynamics.DetailedBalance.dirichlet_identity
- Chemlib.Dynamics.DetailedBalance.negative_semidefinite
- Chemlib.Dynamics.DetailedBalance.kernel_iff_constant
- Chemlib.Dynamics.DetailedBalance.stationary_unique
- Chemlib.Dynamics.DetailedBalance.path_balance
- Chemlib.Dynamics.DetailedBalance.detailedBalance_cycleCriterion
- Chemlib.Dynamics.DetailedBalance.path_ratio_independent
- Chemlib.Dynamics.DetailedBalance.cycleCriterion_iff_exists
- Chemlib.Dynamics.DetailedBalance.stationary_detailedBalance_of_cycleCriterion
- Chemlib.Dynamics.DetailedBalance.selfAdjoint_iff
- Chemlib.Dynamics.DetailedBalance.transition_rowStochastic
- Chemlib.Dynamics.DetailedBalance.spectral_decomposition
- Chemlib.Dynamics.DetailedBalance.spectrum_real_nonpositive
- Chemlib.Dynamics.DetailedBalance.positive_spectral_gap
- Chemlib.Dynamics.DetailedBalance.transition_tendsto
- Chemlib.Dynamics.DetailedBalance.modelAssumptions_nonempty
audited_declarations_count: 19
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-GaussianChainSpring-v3`

```yaml
record_id: SA-M5-W19-GaussianChainSpring-v3
entry_id: M5-W19-GaussianChainSpring
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-GaussianChainSpring-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Ideal isotropic continuum Gaussian chain with the endpoint density applied for all segment counts and extensions; quantitative validity requires segments >> 1 and |r|/(segments * length) << 1, with no finite-extensibility cutoff.
- Legacy entropy and freeEnergy take the logarithm of the dimensionful Cartesian endpoint density with implicit numeric reference volume V0 = 1; entropyWithRefVolume and freeEnergyWithRefVolume make V0 > 0 explicit and prove stretching work, force, and stiffness are independent of V0.
- Internal energy is extension independent, so elasticity is purely entropic and excluded-volume interactions are omitted.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.modelAssumptions_nonempty
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density_pos
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.spherical_density
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density_normalized
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.gaussian_mean_square
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.gaussian_matches_chain
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.multiplicity_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.entropy_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stretching_work
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stretching_work_pos
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.freeEnergy_hasDerivAt
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_linear
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_decreases
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_temperature_hasDerivAt
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_temperature_deriv_pos
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.force_temperature_strictMono
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.entropyWithRefVolume_eq_add
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.entropyWithRefVolume_one
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.freeEnergyWithRefVolume_eq_sub
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stretching_work_withRefVolume
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.freeEnergyWithRefVolume_hasDerivAt
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.deriv_freeEnergyWithRefVolume
- Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_withRefVolume
audited_declarations_count: 25
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-GouyChapman-v3`

```yaml
record_id: SA-M5-W19-GouyChapman-v3
entry_id: M5-W19-GouyChapman
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/GouyChapman.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-GouyChapman-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.GouyChapman.kappa_eq
- Chemlib.Electrochemistry.GouyChapman.kappa_pos
- Chemlib.Electrochemistry.GouyChapman.potential_closed_form
- Chemlib.Electrochemistry.GouyChapman.potential_one_one
- Chemlib.Electrochemistry.GouyChapman.potential_at_wall
- Chemlib.Electrochemistry.GouyChapman.half_prefactor_at_wall
- Chemlib.Electrochemistry.GouyChapman.potential_hasDerivAt
- Chemlib.Electrochemistry.GouyChapman.potential_second_hasDerivAt
- Chemlib.Electrochemistry.GouyChapman.potential_tendsto
- Chemlib.Electrochemistry.GouyChapman.potential_deriv_tendsto
- Chemlib.Electrochemistry.GouyChapman.potential_decay_rate
- Chemlib.Electrochemistry.GouyChapman.potential_solves_poissonBoltzmann
- Chemlib.Electrochemistry.GouyChapman.grahame
- Chemlib.Electrochemistry.GouyChapman.grahame_one_one
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_neg
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_zero
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_eq_zero_iff
- Chemlib.Electrochemistry.GouyChapman.surfaceCharge_hasDerivAt
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_eq
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_neg
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_zero
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_min
- Chemlib.Electrochemistry.GouyChapman.differentialCapacitance_eq_min_iff
audited_declarations_count: 23
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Electrochemistry/GouyChapman.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-HeatCapacityRelations-v3`

```yaml
record_id: SA-M5-W19-HeatCapacityRelations-v3
entry_id: M5-W19-HeatCapacityRelations
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/HeatCapacityRelations.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-HeatCapacityRelations-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Local single-phase volume-branch hypothesis (VolumeBranch/ChartAt) requires a C² invertible pressure-volume branch and excludes spinodal, critical, and phase-coexistence regimes.
- Stability and heat-capacity-ratio inequalities take positive compressibility, positive heat capacity, and nonzero expansion as explicit local hypotheses; added _hV and _hF guards restrict theorem usage to the positive-volume C² regime.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Thermodynamics.HeatCapacityRelations.entropy_volume_eq_pressure_temperature
- Chemlib.Thermodynamics.HeatCapacityRelations.entropy_isobar_chainRule
- Chemlib.Thermodynamics.HeatCapacityRelations.pressure_implicit_partials
- Chemlib.Thermodynamics.HeatCapacityRelations.isothermalCompressibility_eq_inverse_slope
- Chemlib.Thermodynamics.HeatCapacityRelations.pressure_temperature_eq_expansion_div_compressibility
- Chemlib.Thermodynamics.HeatCapacityRelations.mayer_identity
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_internalEnergy_partial
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_eq_neg_temperature_mul_curvature
- Chemlib.Thermodynamics.HeatCapacityRelations.thermal_stability_iff
- Chemlib.Thermodynamics.HeatCapacityRelations.mechanical_stability_iff
- Chemlib.Thermodynamics.HeatCapacityRelations.cv_le_cp
- Chemlib.Thermodynamics.HeatCapacityRelations.one_le_heatCapacityRatio
- Chemlib.Thermodynamics.HeatCapacityRelations.one_lt_heatCapacityRatio
- Chemlib.Thermodynamics.HeatCapacityRelations.cp_mul_adiabaticCompressibility
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_pressure
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_volumeBranch
- Chemlib.Thermodynamics.HeatCapacityRelations.idealGas_cp_sub_cv
audited_declarations_count: 17
watched_files:
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-IsingChain-v4`

```yaml
record_id: SA-M5-W19-IsingChain-v4
entry_id: M5-W19-IsingChain
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/IsingChain.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-IsingChain-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.IsingChain.model_nonempty
- Chemlib.StatisticalMechanics.IsingChain.configuration_count
- Chemlib.StatisticalMechanics.IsingChain.partition_energy_shells
- Chemlib.StatisticalMechanics.IsingChain.pinned_sum
- Chemlib.StatisticalMechanics.IsingChain.partition_trace
- Chemlib.StatisticalMechanics.IsingChain.spectral_gap
- Chemlib.StatisticalMechanics.IsingChain.trace_powers
- Chemlib.StatisticalMechanics.IsingChain.partition_eigenvalues
- Chemlib.StatisticalMechanics.IsingChain.characteristic_roots
- Chemlib.StatisticalMechanics.IsingChain.free_energy_limit
- Chemlib.StatisticalMechanics.IsingChain.correlation_configuration_sum
- Chemlib.StatisticalMechanics.IsingChain.finite_correlation
- Chemlib.StatisticalMechanics.IsingChain.bulk_correlation
- Chemlib.StatisticalMechanics.IsingChain.correlation_decay
- Chemlib.StatisticalMechanics.IsingChain.correlation_length
- Chemlib.StatisticalMechanics.IsingChain.free_energy_analytic
- Chemlib.StatisticalMechanics.IsingChain.zero_field_temperature_analytic
- Chemlib.StatisticalMechanics.IsingChain.spontaneous_magnetization
audited_declarations_count: 18
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-LindemannFalloff-v3`

```yaml
record_id: SA-M5-W19-LindemannFalloff-v3
entry_id: M5-W19-LindemannFalloff
audit_kind: catalog_entry
module: Chemlib/Kinetics/LindemannFalloff.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-LindemannFalloff-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Constant-bath strong-collision single-intermediate Lindemann mechanism; QSSA product-rate identities hold on the stationary-intermediate nullcline rather than bounding transient error, and exact two-mode spectral ordering requires positive bath concentration.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.LindemannFalloff.mass_conservation
- Chemlib.Kinetics.LindemannFalloff.qssa_iff
- Chemlib.Kinetics.LindemannFalloff.qssa_existsUnique
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_eq
- Chemlib.Kinetics.LindemannFalloff.qssa_product_flux
- Chemlib.Kinetics.LindemannFalloff.qssa_product_rate
- Chemlib.Kinetics.LindemannFalloff.generator_mulVec
- Chemlib.Kinetics.LindemannFalloff.generator_spectrum
- Chemlib.Kinetics.LindemannFalloff.eigenvalue_order
- Chemlib.Kinetics.LindemannFalloff.slow_relative_bounds
- Chemlib.Kinetics.LindemannFalloff.slow_rate_bounds
- Chemlib.Kinetics.LindemannFalloff.slow_rate_asymptotic
- Chemlib.Kinetics.LindemannFalloff.high_pressure_limit
- Chemlib.Kinetics.LindemannFalloff.high_pressure_limit_normalized
- Chemlib.Kinetics.LindemannFalloff.high_pressure_tst
- Chemlib.Kinetics.LindemannFalloff.low_pressure_limit
- Chemlib.Kinetics.LindemannFalloff.low_pressure_product_flux
- Chemlib.Kinetics.LindemannFalloff.inverse_plot
- Chemlib.Kinetics.LindemannFalloff.secant_slope
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_strictMono
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_strictConcave
- Chemlib.Kinetics.LindemannFalloff.half_pressure_iff
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_hasDerivAt
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_second_hasDerivAt
- Chemlib.Kinetics.LindemannFalloff.effectiveRate_derivative_signs
audited_declarations_count: 25
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-NernstPlanck-v2`

```yaml
record_id: SA-M5-W19-NernstPlanck-v2
entry_id: M5-W19-NernstPlanck
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/NernstPlanck.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-NernstPlanck-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Assumes an ideal dilute isothermal one-dimensional solution with constant mobility and Nernst-Einstein diffusivity, treating concentration as activity relative to an implicit standard state.
- ghk_flux assumes steady stagnant constant-field transport with nonzero reduced field k * p != 0; transport-number full-current and binary-salt reductions require uniform electroneutrality or zero-current conditions, and limiting_current uses the zero-field Fick slab with right-face depletion b = 0.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.NernstPlanck.model_nonempty
- Chemlib.Electrochemistry.NernstPlanck.idealPotential_gradient
- Chemlib.Electrochemistry.NernstPlanck.flux_from_potential
- Chemlib.Electrochemistry.NernstPlanck.stagnant_flux
- Chemlib.Electrochemistry.NernstPlanck.equilibrium_slope
- Chemlib.Electrochemistry.NernstPlanck.equilibrium_boltzmann
- Chemlib.Electrochemistry.NernstPlanck.equilibrium_nernst
- Chemlib.Electrochemistry.NernstPlanck.ghk_flux
- Chemlib.Electrochemistry.NernstPlanck.transportNumbers_sum
- Chemlib.Electrochemistry.NernstPlanck.transportNumber_nonneg
- Chemlib.Electrochemistry.NernstPlanck.migrationCurrent_eq
- Chemlib.Electrochemistry.NernstPlanck.totalMigrationCurrent_eq
- Chemlib.Electrochemistry.NernstPlanck.partialConductivity_eq_transportNumber_mul
- Chemlib.Electrochemistry.NernstPlanck.migrationCurrent_eq_transportNumber_mul
- Chemlib.Electrochemistry.NernstPlanck.totalMigrationCurrent_ne_zero_iff
- Chemlib.Electrochemistry.NernstPlanck.migrationCurrent_fraction
- Chemlib.Electrochemistry.NernstPlanck.electroneutral_current
- Chemlib.Electrochemistry.NernstPlanck.uniform_current
- Chemlib.Electrochemistry.NernstPlanck.uniform_current_fraction
- Chemlib.Electrochemistry.NernstPlanck.binary_conductivity
- Chemlib.Electrochemistry.NernstPlanck.binary_salt_flux
- Chemlib.Electrochemistry.NernstPlanck.binary_salt_flux_of_zero_current
- Chemlib.Electrochemistry.NernstPlanck.zero_field_slab
- Chemlib.Electrochemistry.NernstPlanck.limiting_current
- Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions.gas_pos
- Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions.temperature_pos
- Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions.faraday_pos
audited_declarations_count: 27
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-PerturbationSeries-v6`

```yaml
record_id: SA-M5-W19-PerturbationSeries-v6
entry_id: M5-W19-PerturbationSeries
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/PerturbationSeries.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-PerturbationSeries-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.PerturbationSeries.model_nonempty
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row_zero
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows_zero
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbed
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.gap_ne_zero
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation_hermitian
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbed_hermitian
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.matrix_eigenpair_iff
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.eigenpair_iff
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.analytic_eigenpair
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.convergent_series
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.energy_row
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.first_order
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.first_order_expectation
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.complementary_amplitude
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.quadratic_remainder
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.second_order
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.ground_quadratic_nonpositive
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.ground_second_order
- Chemlib.QuantumChemistry.PerturbationSeries.projection_complement
- Chemlib.QuantumChemistry.PerturbationSeries.modelAssumptions_nonempty
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.amplitude_iteration_converges
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.convergent_series_on_ball
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.empty_complement_eigenpair
- Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.series_radius_lower_bound
- Chemlib.QuantumChemistry.PerturbationSeries.nontrivial_secondOrder_witness
audited_declarations_count: 26
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-PointGroupOperations-v3`

```yaml
record_id: SA-M5-W19-PointGroupOperations-v3
entry_id: M5-W19-PointGroupOperations
audit_kind: catalog_entry
module: Chemlib/Structure/PointGroupOperations.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-PointGroupOperations-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.PointGroupOperations.rotation_mul
- Chemlib.Structure.PointGroupOperations.rotation_orthogonal
- Chemlib.Structure.PointGroupOperations.det_eq_one_or_neg_one
- Chemlib.Structure.PointGroupOperations.det_rotation
- Chemlib.Structure.PointGroupOperations.reflection_orthogonal
- Chemlib.Structure.PointGroupOperations.det_reflection
- Chemlib.Structure.PointGroupOperations.inversion_orthogonal
- Chemlib.Structure.PointGroupOperations.det_inversion
- Chemlib.Structure.PointGroupOperations.improperRotation_orthogonal
- Chemlib.Structure.PointGroupOperations.det_improperRotation
- Chemlib.Structure.PointGroupOperations.orthogonal_preserves_dot
- Chemlib.Structure.PointGroupOperations.orthogonal_preserves_norm
- Chemlib.Structure.PointGroupOperations.orthogonal_preserves_distance
- Chemlib.Structure.PointGroupOperations.inverse_eq_transpose
- Chemlib.Structure.PointGroupOperations.mem_properRotations
- Chemlib.Structure.PointGroupOperations.properRotations_normal
- Chemlib.Structure.PointGroupOperations.properRotations_index
- Chemlib.Structure.PointGroupOperations.trace_identity
- Chemlib.Structure.PointGroupOperations.trace_inversion
- Chemlib.Structure.PointGroupOperations.trace_reflection
- Chemlib.Structure.PointGroupOperations.trace_rotation
- Chemlib.Structure.PointGroupOperations.trace_improperRotation
- Chemlib.Structure.PointGroupOperations.trace_similarity
- Chemlib.Structure.PointGroupOperations.trace_conjugate
- Chemlib.Structure.PointGroupOperations.rotation_pow
- Chemlib.Structure.PointGroupOperations.cyclic_rotation_pow
audited_declarations_count: 26
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W19-ReversibleFirstOrder-v5`

```yaml
record_id: SA-M5-W19-ReversibleFirstOrder-v5
entry_id: M5-W19-ReversibleFirstOrder
audit_kind: catalog_entry
module: Chemlib/Kinetics/ReversibleFirstOrder.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W19-ReversibleFirstOrder-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Ideal two-species interconversion in a closed, isothermal, constant-volume system with concentration-based equilibrium ratio; nonnegativity is guaranteed for nonnegative initial concentrations and nonnegative time.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.ReversibleFirstOrder.total_conserved
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_iff_derivatives_zero
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_iff
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_existsUnique
- Chemlib.Kinetics.ReversibleFirstOrder.equilibrium_ratio
- Chemlib.Kinetics.ReversibleFirstOrder.integrating_factor_hasDerivAt
- Chemlib.Kinetics.ReversibleFirstOrder.deviation_decay
- Chemlib.Kinetics.ReversibleFirstOrder.solution_existsUnique
- Chemlib.Kinetics.ReversibleFirstOrder.concentrations_nonneg
- Chemlib.Kinetics.ReversibleFirstOrder.concentrations_tendsto_equilibrium
- Chemlib.Kinetics.ReversibleFirstOrder.relaxation_rate_bound
- Chemlib.Kinetics.ReversibleFirstOrder.relaxation_time_bound
- Chemlib.Kinetics.ReversibleFirstOrder.modelAssumptions_nonempty
audited_declarations_count: 13
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W20-BendixsonDulac-v3`

```yaml
record_id: SA-M5-W20-BendixsonDulac-v3
entry_id: M5-W20-BendixsonDulac
audit_kind: catalog_entry
module: Chemlib/Dynamics/BendixsonDulac.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W20-BendixsonDulac-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- bendixson_no_periodicOrbit and dulac_no_periodicOrbit are conditional on an explicit PlanarRegionGreenModel M supplying simple connectedness, a Jordan interior, and Green's formula for every C^1 test field; the general Jordan-domain/Green input is assumed rather than proved in this module.
- The omega-limit conclusions omegaSet_equilibrium_or_connections and omegaSet_singleton_of_no_connections take the full Poincare-Bendixson trichotomy as an explicit hypothesis, so they are conditional implications rather than unconditional proofs.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.BendixsonDulac.divergence_rescale
- Chemlib.Dynamics.BendixsonDulac.rescaled_fluxDensity_zero
- Chemlib.Dynamics.BendixsonDulac.fluxDensity_zero
- Chemlib.Dynamics.BendixsonDulac.rescaled_boundaryFlux_zero
- Chemlib.Dynamics.BendixsonDulac.boundaryFlux_zero
- Chemlib.Dynamics.BendixsonDulac.divergence_continuousOn
- Chemlib.Dynamics.BendixsonDulac.green_rectangle
- Chemlib.Dynamics.BendixsonDulac.greenInterior_flux_ne_zero
- Chemlib.Dynamics.BendixsonDulac.bendixson_flux_obstruction
- Chemlib.Dynamics.BendixsonDulac.bendixson_no_periodicOrbit
- Chemlib.Dynamics.BendixsonDulac.dulac_no_periodicOrbit
- Chemlib.Dynamics.BendixsonDulac.massAction_rescaled_divergence
- Chemlib.Dynamics.BendixsonDulac.massAction_no_periodicOrbit
- Chemlib.Dynamics.BendixsonDulac.massAction_no_periodicOrbit_of_descent
- Chemlib.Dynamics.BendixsonDulac.omegaSet_equilibrium_or_connections
- Chemlib.Dynamics.BendixsonDulac.omegaSet_singleton_of_no_connections
audited_declarations_count: 16
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W20-ContaminantTransport-v5`

```yaml
record_id: SA-M5-W20-ContaminantTransport-v5
entry_id: M5-W20-ContaminantTransport
audit_kind: catalog_entry
module: Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W20-ContaminantTransport-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Instantaneous linear equilibrium sorption in a saturated homogeneous 1D constant-coefficient medium with whole-line initial step jump, aqueous-only flux, and no decay or rate-limited sorption.
- Added 0 < D and 0 < R guards close prior trivial totalization on stepSolution_midpoint and stepSolution_at_arrival; auxiliary algebraic identities (arrivalTime_eq, arrivalTime_fixed_discharge, stepSolution_of_pos, midpoint_hasDerivAt) remain unguarded total formulas outside positive transport parameters.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.one_le_retardation
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.neg_flux_deriv
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.retardedADE_of_massBalance
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.frontVelocity_bounds
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_eq
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictMono_distribution
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictMono_density
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_strictAntiOn_porosity
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.arrivalTime_fixed_discharge
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_zero
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_tendsto_atTop
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.erfc_tendsto_atBot
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_at_zero
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_of_pos
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_retardedADE
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_initial_trace
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_midpoint
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_at_arrival
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.midpoint_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.stepSolution_sharp_front
audited_declarations_count: 21
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W20-GaussianIntegrals-v6`

```yaml
record_id: SA-M5-W20-GaussianIntegrals-v6
entry_id: M5-W20-GaussianIntegrals
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/GaussianIntegrals.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W20-GaussianIntegrals-v5
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.GaussianIntegrals.distanceSq_eq_norm_sq
- Chemlib.QuantumChemistry.GaussianIntegrals.gaussian_product_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.gaussian_product_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_cartesian
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_zero
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_odd
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_recurrence
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_even
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_recurrence
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_pos
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_le
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_one_center
- Chemlib.QuantumChemistry.GaussianIntegrals.moment_eq_closed
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_closed_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_closed_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_ss_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_sp_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_ps_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_pp_1D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_ss_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_sp_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.overlap_pp_3D
- Chemlib.QuantumChemistry.GaussianIntegrals.g3D_memLp
- Chemlib.QuantumChemistry.GaussianIntegrals.slater_amplitude_closed
- Chemlib.QuantumChemistry.GaussianIntegrals.modelAssumptions_nonempty
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero_order_gaussian
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero_order_bounds
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_hasSum
- Chemlib.QuantumChemistry.GaussianIntegrals.boys_zero_order_asymptotic
audited_declarations_count: 30
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W20-LaSalle-v3`

```yaml
record_id: SA-M5-W20-LaSalle-v3
entry_id: M5-W20-LaSalle
audit_kind: catalog_entry
module: Chemlib/Dynamics/LaSalle.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W20-LaSalle-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Dynamics.LaSalle.invariantCore_greatest
- Chemlib.Dynamics.LaSalle.energy_antitone
- Chemlib.Dynamics.LaSalle.sublevel_forwardInvariant
- Chemlib.Dynamics.LaSalle.omega_connected
- Chemlib.Dynamics.LaSalle.omega_energy_constant
- Chemlib.Dynamics.LaSalle.laSalle_invariance
- Chemlib.Dynamics.LaSalle.bounded_orbit_approaches_invariantCore
- Chemlib.Dynamics.LaSalle.lyapunov_asymptotic_stability
- Chemlib.Dynamics.LaSalle.orbit_globalForward
- Chemlib.Dynamics.LaSalle.sublevel_asymptoticallyStable
- Chemlib.Dynamics.LaSalle.quadratic_positiveDefinite
- Chemlib.Dynamics.LaSalle.quadratic_orbitalDerivative
- Chemlib.Dynamics.LaSalle.quadratic_orbitalDerivative_neg
- Chemlib.Dynamics.LaSalle.quadratic_bounds
- Chemlib.Dynamics.LaSalle.quadratic_compact_sublevel
- Chemlib.Dynamics.LaSalle.quadratic_confinement
- Chemlib.Dynamics.LaSalle.quadratic_exponential_decay
- Chemlib.Dynamics.LaSalle.modelAssumptions_nonempty
audited_declarations_count: 18
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W20-SignalFlowGraphs-v4`

```yaml
record_id: SA-M5-W20-SignalFlowGraphs-v4
entry_id: M5-W20-SignalFlowGraphs
audit_kind: catalog_entry
module: Chemlib/Composition/SignalFlowGraphs.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W20-SignalFlowGraphs-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Composition.SignalFlowGraphs.mem_ofMatrix
- Chemlib.Composition.SignalFlowGraphs.mem_identity
- Chemlib.Composition.SignalFlowGraphs.mem_comp
- Chemlib.Composition.SignalFlowGraphs.mem_tensor
- Chemlib.Composition.SignalFlowGraphs.mem_braiding
- Chemlib.Composition.SignalFlowGraphs.comp_assoc
- Chemlib.Composition.SignalFlowGraphs.identity_comp
- Chemlib.Composition.SignalFlowGraphs.comp_identity
- Chemlib.Composition.SignalFlowGraphs.ofMatrix_mul
- Chemlib.Composition.SignalFlowGraphs.ofMatrix_injective
- Chemlib.Composition.SignalFlowGraphs.ofMatrix_one
- Chemlib.Composition.SignalFlowGraphs.tensor_comp
- Chemlib.Composition.SignalFlowGraphs.tensor_identity
- Chemlib.Composition.SignalFlowGraphs.braiding_involution
- Chemlib.Composition.SignalFlowGraphs.braiding_naturality
- Chemlib.Composition.SignalFlowGraphs.mem_feedback
- Chemlib.Composition.SignalFlowGraphs.feedback_yanking
- Chemlib.Composition.SignalFlowGraphs.feedback_tightening
- Chemlib.Composition.SignalFlowGraphs.mem_castRel
- Chemlib.Composition.SignalFlowGraphs.feedback_vanishing_zero
- Chemlib.Composition.SignalFlowGraphs.feedback_vanishing
- Chemlib.Composition.SignalFlowGraphs.feedback_superposing
- Chemlib.Composition.SignalFlowGraphs.feedback_sliding
- Chemlib.Composition.SignalFlowGraphs.mem_cap
- Chemlib.Composition.SignalFlowGraphs.mem_cup
- Chemlib.Composition.SignalFlowGraphs.feedback_cup_cap
- Chemlib.Composition.SignalFlowGraphs.feedback_as_comp
- Chemlib.Composition.SignalFlowGraphs.blockMatrix_mulVec
- Chemlib.Composition.SignalFlowGraphs.feedback_ofMatrix
- Chemlib.Composition.SignalFlowGraphs.eval_wires_substitute
- Chemlib.Composition.SignalFlowGraphs.Realization.projection
- Chemlib.Composition.SignalFlowGraphs.Realization.asFeedback
- Chemlib.Composition.SignalFlowGraphs.eval_elimination
- Chemlib.Composition.SignalFlowGraphs.eval_transfer
- Chemlib.Composition.SignalFlowGraphs.arity_strict
- Chemlib.Composition.SignalFlowGraphs.SFG.rewrite_sound
- Chemlib.Composition.SignalFlowGraphs.SFG.semanticsFunctor_eval
audited_declarations_count: 37
watched_files:
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/WiringDiagrams.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W21-FluorescenceAnisotropy-v8`

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v8
entry_id: M5-W21-FluorescenceAnisotropy
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W21-FluorescenceAnisotropy-v7
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.anisotropy_eq_zero_iff
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.anisotropy_bounds
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.azimuth_cos_sq_mean
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.azimuth_projection_mean
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.parallel_polar_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.perpendicular_polar_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.collinear_anisotropy
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.parallelEmission_eq
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.soleillet_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.limitingAnisotropy_zero_angle
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.limitingAnisotropy_right_angle
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.limitingAnisotropy_magic_angle
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.intensity_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.weighted_integral
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.perrin_equation
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
audited_declarations_count: 23
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W21-TermSymbols-v4`

```yaml
record_id: SA-M5-W21-TermSymbols-v4
entry_id: M5-W21-TermSymbols
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W21-TermSymbols-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.mem_allowedTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.card_allowedTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.sum_magneticSublevels
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_lt_iff
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_strictTotalOrder
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_lessThanHalf
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_moreThanHalf
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_lowestTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.hund_highestTwoJ
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pTwo_ground
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pThree_ground
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.dTwo_ground
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pTwo_microstates
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.pThree_microstates
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.dTwo_microstates
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.totalCasimir_expansion
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.spinOrbitEnergy_eigenstate
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.lande_interval
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.spinOrbit_barycenter
- Chemlib.SpectroscopyAndPhotochemistry.TermSymbols.ionizationThreshold_centroid
audited_declarations_count: 20
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W25-ThermalDesorption-v7`

```yaml
record_id: SA-M5-W25-ThermalDesorption-v7
entry_id: M5-W25-ThermalDesorption
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W25-ThermalDesorption-v6
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- formalization.yaml notes for M5-W25-ThermalDesorption still state that second-order recombinative desorption is excluded, whereas the module and registered declaration set include six proved second-order recombinative desorption theorems.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.arrhenius_continuousOn_Ioi
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionIntegral_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_eq_redhead_form
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_pos
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_linear_in_initial
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_initial
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.coverage_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.tpd_ode
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.tpdTraj_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.tpd_isGlobalForwardSolution
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_proportional
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_slope_zero
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_condition
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_condition_independent_of_initialCoverage
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_continuousOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_exists
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_exists_unique
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_peakFn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictAntiOn
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictMonoOn_energy
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_heatingRate
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_energy
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictAnti_preExp
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_bellShaped
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.peak_isStrictMax
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.firstOrder_inflection_iff
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.kissinger_line
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.redhead_error_bound
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondCoverage_initial
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_tpd_ode
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_condition
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictAnti_initialCoverage
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictMax
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_exists_unique
audited_declarations_count: 38
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W26-LimitingCurrent-v3`

```yaml
record_id: SA-M5-W26-LimitingCurrent-v3
entry_id: M5-W26-LimitingCurrent
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/LimitingCurrent.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W26-LimitingCurrent-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Steady stagnant planar Nernst diffusion layer with constant diffusivity, supporting electrolyte (zero migration and convection), and no interfacial kinetics.
- Added 0 < cs guard closes prior totalized log(0) in concentrationOverpotential_eq_surface; algebraic mass-transfer identities remain unguarded total expressions and limitingCurrent_hasDerivAt_thickness assumes only δ ≠ 0.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.LimitingCurrent.migration_vanishes
- Chemlib.Electrochemistry.LimitingCurrent.toFick
- Chemlib.Electrochemistry.LimitingCurrent.concentration_profile
- Chemlib.Electrochemistry.LimitingCurrent.flux_eq
- Chemlib.Electrochemistry.LimitingCurrent.faraday_current
- Chemlib.Electrochemistry.LimitingCurrent.current_eq_massTransfer
- Chemlib.Electrochemistry.LimitingCurrent.current_eq
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq_massTransfer
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_eq_current_zero
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_pos
- Chemlib.Electrochemistry.LimitingCurrent.le_limiting_iff_surface_nonneg
- Chemlib.Electrochemistry.LimitingCurrent.eq_limiting_iff_surface_zero
- Chemlib.Electrochemistry.LimitingCurrent.surface_relation
- Chemlib.Electrochemistry.LimitingCurrent.isLUB_limitingCurrent
- Chemlib.Electrochemistry.LimitingCurrent.isGreatest_limitingCurrent
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_scale_bulk
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictMono_bulk
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictMono_diffusivity
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_strictAntiOn_thickness
- Chemlib.Electrochemistry.LimitingCurrent.limitingCurrent_hasDerivAt_thickness
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_eq_surface
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_nonpos
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_strictAntiOn
- Chemlib.Electrochemistry.LimitingCurrent.concentrationOverpotential_tendsto_atBot
audited_declarations_count: 25
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W26-MeanFieldMagnetization-v2`

```yaml
record_id: SA-M5-W26-MeanFieldMagnetization-v2
entry_id: M5-W26-MeanFieldMagnetization
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W26-MeanFieldMagnetization-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The mean-field closure replaces each site's neighbors by a uniform magnetization, omitting spatial fluctuations and correlations; the derived critical exponents are therefore not exact for the three-dimensional Ising model.
- Results cover uniform zero-field ordered and disordered branches, a positive-field critical isotherm, and linear zero-field susceptibility; finite-size effects, domains, short-range order, and dynamics are outside the model.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.hasDerivAt_tanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.continuous_tanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.tanh_pos
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.tanh_lt_self
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.self_lt_tanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.hasDerivAt_artanh
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.mfFreeEnergy_hasDerivAt
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.mfFreeEnergy_deriv_eq_zero_iff
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.bwFreeEnergy_hasDerivAt
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.bwFreeEnergy_deriv_eq_zero_iff
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.selfConsistent_zero_coupling
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.mfFreeEnergy_zero_coupling
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.selfConsistent_iff_spin_average
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.beta_mul_coupling
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.subcritical_unique
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.subcritical_minimizer
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.spontaneous_mem
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.ordered_solutions
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.ordered_monotonicity
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.ordered_extrema
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.spontaneous_critical_limit
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.magnetization_temperature_limit
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_above
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_below
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_amplitude_below
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.susceptibility_amplitude_ratio
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.critical_isotherm_solution
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.critical_isotherm_limit
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.lattice_phase_diagram
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.lattice_critical_isotherm
- Chemlib.StatisticalMechanics.MeanFieldMagnetization.modelAssumptions_nonempty
audited_declarations_count: 31
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W26-RouseDynamics-v2`

```yaml
record_id: SA-M5-W26-RouseDynamics-v2
entry_id: M5-W26-RouseDynamics
audit_kind: catalog_entry
module: Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W26-RouseDynamics-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The dynamics are free-draining and Gaussian for an unentangled ideal bead-spring chain with uniform friction and free ends; hydrodynamic interactions, excluded volume, chain stiffness, and topological entanglement are omitted.
- The continuum mode integrals and their 1/2-power dynamic moduli describe the intermediate asymptotic window between the longest and microscopic relaxation rates, with a free mode-weight scale; finite discrete chains have terminal storage and loss exponents 2 and 1.
- The physical restrictions are documented in prose rather than packaged in a dedicated typed premise structure with a standalone non-vacuity witness; theorem-level positivity and regularity hypotheses are supplied individually.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.PolymerAndSoftMatter.RouseDynamics.connectivity_apply
- Chemlib.PolymerAndSoftMatter.RouseDynamics.cosine_eigenvector
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_zero
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_zero
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_strictMono
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_lt_four
- Chemlib.PolymerAndSoftMatter.RouseDynamics.cosine_orthogonal
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_ne_zero
- Chemlib.PolymerAndSoftMatter.RouseDynamics.cosine_modes_span
- Chemlib.PolymerAndSoftMatter.RouseDynamics.eigenvalue_pos
- Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq
- Chemlib.PolymerAndSoftMatter.RouseDynamics.modal_drift
- Chemlib.PolymerAndSoftMatter.RouseDynamics.longest_relaxation
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_trajectory
- Chemlib.PolymerAndSoftMatter.RouseDynamics.relaxation_rate
- Chemlib.PolymerAndSoftMatter.RouseDynamics.relaxation_spectrum_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.longest_relaxation_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.center_of_mass_diffusion
- Chemlib.PolymerAndSoftMatter.RouseDynamics.center_of_mass_variance
- Chemlib.PolymerAndSoftMatter.RouseDynamics.mode_time_correlation
- Chemlib.PolymerAndSoftMatter.RouseDynamics.shear_autocorrelation
- Chemlib.PolymerAndSoftMatter.RouseDynamics.stress_relaxation_sum
- Chemlib.PolymerAndSoftMatter.RouseDynamics.viscosity_integral
- Chemlib.PolymerAndSoftMatter.RouseDynamics.inverse_spectrum_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.viscosity_per_bead_limit
- Chemlib.PolymerAndSoftMatter.RouseDynamics.maxwell_transform
- Chemlib.PolymerAndSoftMatter.RouseDynamics.storage_terminal
- Chemlib.PolymerAndSoftMatter.RouseDynamics.loss_terminal
- Chemlib.PolymerAndSoftMatter.RouseDynamics.discrete_terminal_moduli
- Chemlib.PolymerAndSoftMatter.RouseDynamics.quartic_integrals
- Chemlib.PolymerAndSoftMatter.RouseDynamics.continuum_dynamic_moduli
audited_declarations_count: 31
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W26-SachsTheorem-v4`

```yaml
record_id: SA-M5-W26-SachsTheorem-v4
entry_id: M5-W26-SachsTheorem
audit_kind: catalog_entry
module: Chemlib/Structure/SachsTheorem.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W26-SachsTheorem-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.SachsTheorem.charPoly_monic
- Chemlib.Structure.SachsTheorem.charPoly_natDegree
- Chemlib.Structure.SachsTheorem.sachs_coeff_eq_sum_principalMinor
- Chemlib.Structure.SachsTheorem.principalMinor_eq_leibniz
- Chemlib.Structure.SachsTheorem.leibniz_fixedPoint_term_zero
- Chemlib.Structure.SachsTheorem.sign_eq_of_fixedPointFree
- Chemlib.Structure.SachsTheorem.components_card
- Chemlib.Structure.SachsTheorem.mem_sachsFigures_iff
- Chemlib.Structure.SachsTheorem.directions_card_of_cycle
- Chemlib.Structure.SachsTheorem.orientation_count
- Chemlib.Structure.SachsTheorem.orientation_fiber_card
- Chemlib.Structure.SachsTheorem.signed_det_eq_oriented
- Chemlib.Structure.SachsTheorem.signed_det_eq_figures
- Chemlib.Structure.SachsTheorem.sachs_coeff
- Chemlib.Structure.SachsTheorem.sachsPolynomial_eq_charPoly
- Chemlib.Structure.SachsTheorem.cycleCount_zero_iff_square
- Chemlib.Structure.SachsTheorem.perfect_matching_count
- Chemlib.Structure.SachsTheorem.acyclic_figure
- Chemlib.Structure.SachsTheorem.forest_coeff_even
- Chemlib.Structure.SachsTheorem.forest_coeff_odd
- Chemlib.Structure.SachsTheorem.constant_coeff_eq_det_neg
- Chemlib.Structure.SachsTheorem.det_neg_eq_perfect_matchings_add_cycles
- Chemlib.Structure.SachsTheorem.forest_det_neg_eq_perfect_matchings
- Chemlib.Structure.SachsTheorem.coeff_leading_eq_one
- Chemlib.Structure.SachsTheorem.coeff_sub_one_eq_zero
- Chemlib.Structure.SachsTheorem.coeff_sub_two_eq_neg_card_edges
- Chemlib.Structure.SachsTheorem.coeff_sub_three_eq_neg_twice_triangles
- Chemlib.Structure.SachsTheorem.charpoly_neg_eq
- Chemlib.Structure.SachsTheorem.bipartite_coeff_odd_eq_zero
- Chemlib.Structure.SachsTheorem.bipartite_roots_symmetric
- Chemlib.Structure.SachsTheorem.triangle_charPoly
- Chemlib.Structure.SachsTheorem.butadiene_charPoly
- Chemlib.Structure.SachsTheorem.cyclobutadiene_charPoly
- Chemlib.Structure.SachsTheorem.benzene_charPoly
- Chemlib.Structure.SachsTheorem.benzene_perfect_matchings
- Chemlib.Structure.SachsTheorem.integral_sq_div_sq_add_sq
- Chemlib.Structure.SachsTheorem.integrable_sq_div_sq_add_sq
- Chemlib.Structure.SachsTheorem.coulson_integral_identity
- Chemlib.Structure.SachsTheorem.coulson_summand_re
- Chemlib.Structure.SachsTheorem.coulson_logDeriv_re
- Chemlib.Structure.SachsTheorem.coulson_integral_sachsPolynomial
audited_declarations_count: 41
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W27-EquilibriumFromKinetics-v8`

```yaml
record_id: SA-M5-W27-EquilibriumFromKinetics-v8
entry_id: M5-W27-EquilibriumFromKinetics
audit_kind: catalog_entry
module: Chemlib/Kinetics/EquilibriumFromKinetics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W27-EquilibriumFromKinetics-v7
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Elementary mass-action steps at fixed temperature with positive forward and reverse rate constants and concentration-based ideal activities; non-ideal activity corrections and unconstrained composite mechanisms are excluded.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.EquilibriumFromKinetics.detailed_balance_iff_quotient
- Chemlib.Kinetics.EquilibriumFromKinetics.gibbs_at_detailed_balance
- Chemlib.Kinetics.EquilibriumFromKinetics.zero_gibbs_iff_detailed_balance
- Chemlib.Kinetics.EquilibriumFromKinetics.gibbs_sign_trichotomy
- Chemlib.Kinetics.EquilibriumFromKinetics.reversal
- Chemlib.Kinetics.EquilibriumFromKinetics.composite_quotient
- Chemlib.Kinetics.EquilibriumFromKinetics.composite_equilibrium
- Chemlib.Kinetics.EquilibriumFromKinetics.wegscheider_lewis
- Chemlib.Kinetics.EquilibriumFromKinetics.triangle_detailed_balance_iff
- Chemlib.Kinetics.EquilibriumFromKinetics.first_order_balance_decay
- Chemlib.Kinetics.EquilibriumFromKinetics.first_order_ratio_tendsto
audited_declarations_count: 11
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W27-FlashCalculation-v7`

```yaml
record_id: SA-M5-W27-FlashCalculation-v7
entry_id: M5-W27-FlashCalculation
audit_kind: catalog_entry
module: Chemlib/ChemicalEngineering/FlashCalculation.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W27-FlashCalculation-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.ChemicalEngineering.FlashCalculation.mem_poleFreeInterval_iff
- Chemlib.ChemicalEngineering.FlashCalculation.poleFreeInterval_isOpen
- Chemlib.ChemicalEngineering.FlashCalculation.poleFreeInterval_convex
- Chemlib.ChemicalEngineering.FlashCalculation.unitInterval_subset_poleFreeInterval
- Chemlib.ChemicalEngineering.FlashCalculation.component_balance_iff
- Chemlib.ChemicalEngineering.FlashCalculation.phase_normalization_iff
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_hasDerivAt
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_deriv_neg
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_strictAntiOn
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_zero
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_one
- Chemlib.ChemicalEngineering.FlashCalculation.bubble_dew_endpoint_roots
- Chemlib.ChemicalEngineering.FlashCalculation.rachfordRice_eq_zero_of_unit_ratios
- Chemlib.ChemicalEngineering.FlashCalculation.unique_closed_root_iff
- Chemlib.ChemicalEngineering.FlashCalculation.unique_interior_root_iff
- Chemlib.ChemicalEngineering.FlashCalculation.binary_root_iff
- Chemlib.ChemicalEngineering.FlashCalculation.binaryVaporFraction_strictMono
- Chemlib.ChemicalEngineering.FlashCalculation.transferFeed_model
- Chemlib.ChemicalEngineering.FlashCalculation.transfer_residual_change
- Chemlib.ChemicalEngineering.FlashCalculation.transfer_residual_pos_at_root
- Chemlib.ChemicalEngineering.FlashCalculation.transfer_increases_vapor_fraction
- Chemlib.ChemicalEngineering.FlashCalculation.modelAssumptions_nonempty
audited_declarations_count: 22
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/FlashCalculation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W28-RelaxationStability-v6`

```yaml
record_id: SA-M5-W28-RelaxationStability-v6
entry_id: M5-W28-RelaxationStability
audit_kind: catalog_entry
module: Chemlib/Kinetics/RelaxationStability.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W28-RelaxationStability-v5
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Spectral stability conclusions concern the linearized system about a steady state and do not establish global nonlinear stability; conservation laws produce zero modes so exponential relaxation acts on the stoichiometric compatibility tangent space.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.RelaxationStability.steadyState_linearization
- Chemlib.Kinetics.RelaxationStability.linearized_stability_iff
- Chemlib.Kinetics.RelaxationStability.hurwitz_exponential_decay
- Chemlib.Kinetics.RelaxationStability.positiveEigenvalue_growth
- Chemlib.Kinetics.RelaxationStability.spectrum_iff_quadratic
- Chemlib.Kinetics.RelaxationStability.routhHurwitz_iff
- Chemlib.Kinetics.RelaxationStability.planar_attraction_iff
- Chemlib.Kinetics.RelaxationStability.frequency_pos
- Chemlib.Kinetics.RelaxationStability.oscillatory_eigenvalues
- Chemlib.Kinetics.RelaxationStability.dampedSolution_initial
- Chemlib.Kinetics.RelaxationStability.dampedSolution_hasDerivAt
- Chemlib.Kinetics.RelaxationStability.dampedSolution_eq_exponential
- Chemlib.Kinetics.RelaxationStability.dampedSolution_envelope
- Chemlib.Kinetics.RelaxationStability.oscillation_period
- Chemlib.Kinetics.RelaxationStability.dampedSolution_halfPeriods
- Chemlib.Kinetics.RelaxationStability.dampedSolution_lateZeros
- Chemlib.Kinetics.RelaxationStability.pair_production
- Chemlib.Kinetics.RelaxationStability.pair_production_hasFDerivAt
- Chemlib.Kinetics.RelaxationStability.pair_detailedBalance
- Chemlib.Kinetics.RelaxationStability.pair_stoichiometric_relaxation
- Chemlib.Kinetics.RelaxationStability.pair_fixedTotal_trajectory
- Chemlib.Kinetics.RelaxationStability.detailedBalance_dissipation
- Chemlib.Kinetics.RelaxationStability.pair_spectrum_real_nonpositive
audited_declarations_count: 23
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W33-DetailedBalance-v8`

```yaml
record_id: SA-M5-W33-DetailedBalance-v8
entry_id: M5-W33-DetailedBalance
audit_kind: catalog_entry
module: Chemlib/Kinetics/DetailedBalance.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W33-DetailedBalance-v7
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Detailed balance is imposed on positive concentrations for each labelled reversible channel separately, which for parallel channels is stronger than balance of aggregated net flux.
- The steady-state equivalence assumes an existing balanced reference state, and uniqueness holds within a common positive stoichiometric compatibility class.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.DetailedBalance.balanced_iff_directedChannels
- Chemlib.Kinetics.DetailedBalance.velocity_eq_massActionVF
- Chemlib.Kinetics.DetailedBalance.balanced_iff_log
- Chemlib.Kinetics.DetailedBalance.logCycle_iff_potential
- Chemlib.Kinetics.DetailedBalance.logCycle_iff_productCycle
- Chemlib.Kinetics.DetailedBalance.exists_balanced_iff_productCycle
- Chemlib.Kinetics.DetailedBalance.productCycle_iff_chemicalPotential
- Chemlib.Kinetics.DetailedBalance.freeEnergy_nonneg
- Chemlib.Kinetics.DetailedBalance.dissipation_nonneg
- Chemlib.Kinetics.DetailedBalance.dissipation_eq_zero_iff
- Chemlib.Kinetics.DetailedBalance.freeEnergy_hasDerivAt
- Chemlib.Kinetics.DetailedBalance.freeEnergy_deriv_neg
- Chemlib.Kinetics.DetailedBalance.steady_iff_balanced
- Chemlib.Kinetics.DetailedBalance.balanced_unique
- Chemlib.Kinetics.DetailedBalance.steady_unique
- Chemlib.Kinetics.DetailedBalance.triangle_product_iff
- Chemlib.Kinetics.DetailedBalance.triangle_closed_walks
- Chemlib.Kinetics.DetailedBalance.triangle_consistent
- Chemlib.Kinetics.DetailedBalance.triangle_inconsistent
- Chemlib.Kinetics.DetailedBalance.logCycle_iff_potential_matrix
- Chemlib.Kinetics.DetailedBalance.channelDetailedBalance_logRatio_sum
- Chemlib.Kinetics.DetailedBalance.channelDetailedBalance_cycle_product
audited_declarations_count: 22
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W38-UnitsBridge-v3`

```yaml
record_id: SA-M5-W38-UnitsBridge-v3
entry_id: M5-W38-UnitsBridge
audit_kind: catalog_entry
module: Chemlib/Foundations/UnitsBridge.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M5-W38-UnitsBridge-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.UnitsBridge.gasConstantOfUnits_R
- Chemlib.Foundations.UnitsBridge.boltzmannConstantOfUnits_kB
- Chemlib.Foundations.UnitsBridge.faradayConstantOfUnits_F
- Chemlib.Foundations.UnitsBridge.planckConstantOfUnits_h
- Chemlib.Foundations.UnitsBridge.thermalStateOf_T
- Chemlib.Foundations.UnitsBridge.thermalStateOf_R
- Chemlib.Foundations.UnitsBridge.thermalStateOfQuantity_value
- Chemlib.Foundations.UnitsBridge.gasConstantOfUnits_eq_avogadro_mul_boltzmann
- Chemlib.Foundations.UnitsBridge.faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge
- Chemlib.Foundations.UnitsBridge.molarEnergy_eq_avogadro_mul_molecularEnergy
- Chemlib.Foundations.UnitsBridge.gasConstant_dimension_sub_boltzmann
audited_declarations_count: 11
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W1-ChemicalPotential-v4`

```yaml
record_id: SA-M6-W1-ChemicalPotential-v4
entry_id: M6-W1-ChemicalPotential
audit_kind: catalog_entry
module: Chemlib/Thermodynamics/ChemicalPotential.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W1-ChemicalPotential-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_pos
- Chemlib.Thermodynamics.ChemicalPotential.log_partitionConstant
- Chemlib.Thermodynamics.ChemicalPotential.log_activity_ratio_of_phaseEquilibrium
- Chemlib.Thermodynamics.ChemicalPotential.activity_ratio_of_phaseEquilibrium
- Chemlib.Thermodynamics.ChemicalPotential.idealGasLiquid_law
- Chemlib.Thermodynamics.ChemicalPotential.raoult_of_phaseEquilibrium
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientInt_eq_real
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio_eq_int
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio_eq_real
- Chemlib.Thermodynamics.ChemicalPotential.log_reactionQuotientInt
- Chemlib.Thermodynamics.ChemicalPotential.log_reactionQuotientNatRatio
- Chemlib.Thermodynamics.ChemicalPotential.phaseEquilibrium_witness
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotient_equivalence_witness
- Chemlib.Thermodynamics.ChemicalPotential.chemicalPotential_one
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_self
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientInt_zero
- Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio_same
- Chemlib.Thermodynamics.ChemicalPotential.chemicalPotential_mono_activity
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_mono_muB0
- Chemlib.Thermodynamics.ChemicalPotential.partitionConstant_anti_muA0
audited_declarations_count: 20
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W1-InterfaceKinetics-v8`

```yaml
record_id: SA-M6-W1-InterfaceKinetics-v8
entry_id: M6-W1-InterfaceKinetics
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/InterfaceKinetics.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W1-InterfaceKinetics-v7
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Single charge-transfer step with a shared prefactor and equilibrium barrier, excluding mass-transport resistance, double-layer corrections, and multistep pathways.
- Linear barrier partitioning assumes a constant transfer coefficient in (0, 1); the exact Marcus reduction covers symmetric alpha = 1/2 self-exchange and loses global branch monotonicity in the inverted region.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage_pos
- Chemlib.Electrochemistry.InterfaceKinetics.nernstSlope_mul_inverseThermalVoltage
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_zero
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_strictMono
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_eq_zero_iff
- Chemlib.Electrochemistry.InterfaceKinetics.reverse_to_forward_ratio
- Chemlib.Electrochemistry.InterfaceKinetics.bv_isInterfaceKinetics
- Chemlib.Electrochemistry.InterfaceKinetics.isInterfaceKinetics_witness
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_forward_eq_bvForward
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_reverse_eq_bvReverse
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_net_eq_bvCurrent
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_electrochemical_barrier_diff
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_electrochemical_ratio
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_barrier_linearization_remainder
- Chemlib.Electrochemistry.InterfaceKinetics.marcus_rate_eq_symmetric_bv_mul_gaussian
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_zero_apply
- Chemlib.Electrochemistry.InterfaceKinetics.netCurrent_self
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_zero_barrier
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_zero_prefactor
- Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage_zero_n
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_mono_prefactor
- Chemlib.Electrochemistry.InterfaceKinetics.activatedRate_anti_barrier
- Chemlib.Electrochemistry.InterfaceKinetics.inverseThermalVoltage_mono_n
audited_declarations_count: 23
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W1-Occupancy-v7`

```yaml
record_id: SA-M6-W1-Occupancy-v7
entry_id: M6-W1-Occupancy
audit_kind: catalog_entry
module: Chemlib/SurfaceAndCatalysis/Occupancy.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W1-Occupancy-v6
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveDenom_pos
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_pos
- Chemlib.SurfaceAndCatalysis.Occupancy.vacancy_competitiveCoverage
- Chemlib.SurfaceAndCatalysis.Occupancy.vacancy_eq_inv_denom
- Chemlib.SurfaceAndCatalysis.Occupancy.coverage_eq_competitive
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_isSiteEquilibrium
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_unit_eq_langmuir
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_bool_true_eq
- Chemlib.SurfaceAndCatalysis.Occupancy.competitiveCoverage_bool_false_eq
- Chemlib.SurfaceAndCatalysis.Occupancy.isSiteEquilibrium_witness
audited_declarations_count: 10
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W2-StoichCore-v5`

```yaml
record_id: SA-M6-W2-StoichCore-v5
entry_id: M6-W2-StoichCore
audit_kind: catalog_entry
module: Chemlib/Kinetics/StoichCore.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W2-StoichCore-v4
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Closed isothermal reaction network with no reservoir or electron exchange and ideal mass-action kinetics on the positive orthant with dimensionless activities and thermal-energy chemical potential units.
- Channel detailed balance and compatible potentials are explicit hypotheses, and parallel-channel aggregation can mask individual channel imbalances.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.StoichCore.rxnVec_eq_intStoich
- Chemlib.Kinetics.StoichCore.isDetailedBalanced_of_channelDetailedBalanced
- Chemlib.Kinetics.StoichCore.isComplexBalanced_of_detailedBalanced
- Chemlib.Kinetics.StoichCore.isPosEquilibrium_of_channelDetailedBalanced
- Chemlib.Kinetics.StoichCore.reversibleMassAction_vectorField_apply
- Chemlib.Kinetics.StoichCore.reversibleMassAction_flux_ratio
- Chemlib.Kinetics.StoichCore.reversibleMassAction_entropyProduction_nonneg
- Chemlib.Kinetics.StoichCore.reversibleMassAction_entropyProduction_eq_zero_iff
- Chemlib.Kinetics.StoichCore.reversibleMassAction_wegscheider_zpow
- Chemlib.Kinetics.StoichCore.stoichCore_witness
audited_declarations_count: 10
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W3-GrandCanonical-v4`

```yaml
record_id: SA-M6-W3-GrandCanonical-v4
entry_id: M6-W3-GrandCanonical
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/GrandCanonical.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W3-GrandCanonical-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.GrandCanonical.weight_nonneg
- Chemlib.StatisticalMechanics.GrandCanonical.partition_pos
- Chemlib.StatisticalMechanics.GrandCanonical.moment_hasDerivAt_curve
- Chemlib.StatisticalMechanics.GrandCanonical.moment_hasDerivAt_coord
- Chemlib.StatisticalMechanics.GrandCanonical.logPartition_hasDerivAt_coord
- Chemlib.StatisticalMechanics.GrandCanonical.covariance_eq_mean_mul_sub
- Chemlib.StatisticalMechanics.GrandCanonical.covariance_symm
- Chemlib.StatisticalMechanics.GrandCanonical.variance_nonneg
- Chemlib.StatisticalMechanics.GrandCanonical.mean_hasDerivAt_coord
- Chemlib.StatisticalMechanics.GrandCanonical.maxwell_linkage
- Chemlib.StatisticalMechanics.GrandCanonical.mean_monotone_coord
- Chemlib.StatisticalMechanics.GrandCanonical.boltzmann_specialization
- Chemlib.StatisticalMechanics.GrandCanonical.isGrandEnsemble_witness
audited_declarations_count: 13
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W3-HarmonicOscillatorEnsemble-v4`

```yaml
record_id: SA-M6-W3-HarmonicOscillatorEnsemble-v4
entry_id: M6-W3-HarmonicOscillatorEnsemble
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W3-HarmonicOscillatorEnsemble-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitation_hasSum
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition_pos
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpe_hasSum
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpePartition_eq_exp_mul_excitation
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpePartition_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.finitePartition_tendsto_zpe
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.meanOccupation_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.log_excitationPartition_hasDerivAt
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.log_zpePartition_hasDerivAt
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.zpeMeanEnergy_eq
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.meanOccupation_hasDerivAt_fluctuation
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_eq_sinh
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.excitationPartition_anti
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.meanExcitation_anti
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_tendsto_one
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_tendsto_zero
audited_declarations_count: 17
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-DipoleSelection-v4`

```yaml
record_id: SA-M6-W4-DipoleSelection-v4
entry_id: M6-W4-DipoleSelection
audit_kind: catalog_entry
module: Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-DipoleSelection-v3
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- The dipole operator is a reduced symmetric nearest-neighbour ladder with one representative state per J multiplet rather than the full M-resolved direction-cosine matrix; line strength weights the second index by its Boltzmann population proxy.
- Stark convergence results apply within the finite isolated Sector model with separated gaps and convergence radius delta/(8B).
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.dipole_symmetric
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.casimir_identity
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.allowed_iff
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.forbidden
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.branch_ratio
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.nondegenerate
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.jet_coefficients
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.field_convergence
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.ground_gap
- Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection.linear_gap
audited_declarations_count: 10
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-ElectronicStructureCore-v4`

```yaml
record_id: SA-M6-W4-ElectronicStructureCore-v4
entry_id: M6-W4-ElectronicStructureCore
audit_kind: catalog_entry
module: Chemlib/QuantumChemistry/ElectronicStructureCore.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-ElectronicStructureCore-v3
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite real spin-orbital basis with an occupied/virtual partition; single-substitution Fock relations and Hermiticity are premise fields of FiniteBasisSystem, and canonical second-order corrections require a diagonal Fock matrix with nonzero occupied-virtual gaps.
- Gaussian overlap theorems cover one-dimensional s-type primitives with a common positive exponent, and perturbative corrections treat a compressed single-occupied-orbital versus virtual-block sector.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.QuantumChemistry.ElectronicStructureCore.stationary_iff_zero_block
- Chemlib.QuantumChemistry.ElectronicStructureCore.rotation_response
- Chemlib.QuantumChemistry.ElectronicStructureCore.reference_coordinates
- Chemlib.QuantumChemistry.ElectronicStructureCore.occupied_rotation
- Chemlib.QuantumChemistry.ElectronicStructureCore.gaussian_entries
- Chemlib.QuantumChemistry.ElectronicStructureCore.canonical_corrections
- Chemlib.QuantumChemistry.ElectronicStructureCore.twoOrbital
audited_declarations_count: 7
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/ElectronicStructureCore.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-EnsembleBridge-v2`

```yaml
record_id: SA-M6-W4-EnsembleBridge-v2
entry_id: M6-W4-EnsembleBridge
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/EnsembleBridge.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-EnsembleBridge-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite discrete spectra with temperature-independent energy levels; canonical, shell, and ideal-gas identities are finite-sum algebraic relations without a thermodynamic limit, and the gas model restricts particle counts to 0..n.
- The chemical-equilibrium bridge assumes the standard-state convention mu0_i = (S i).freeEnergy with dimensionless positive activities; standard-state partition functions and activity coefficients are not constructed.
- Microcanonical shell results require a finite nonempty exact energy shell and positive entropy unit k; broadened or continuous densities of states are not covered.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.EnsembleBridge.meanE_hasDerivAt_perParticle
- Chemlib.StatisticalMechanics.EnsembleBridge.meanE_hasDerivAt_molar
- Chemlib.StatisticalMechanics.EnsembleBridge.ofFintype_eq_boltzmann
- Chemlib.StatisticalMechanics.EnsembleBridge.ofFintype_eq_grandCanonical
- Chemlib.StatisticalMechanics.EnsembleBridge.grandZ_eq_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.grandMeanN_eq_mean
- Chemlib.StatisticalMechanics.EnsembleBridge.grandVarN_eq_variance
- Chemlib.StatisticalMechanics.EnsembleBridge.shellWeight_eq_exp_entropy
- Chemlib.StatisticalMechanics.EnsembleBridge.shellProbability_eq_exp_div_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.chemicalPotential_eq_log_activity_div_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.standardReactionGibbs_eq_log_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.equilibriumConstant_eq_partition
- Chemlib.StatisticalMechanics.EnsembleBridge.equilibriumConstant_eq_partition_ratio
- Chemlib.StatisticalMechanics.EnsembleBridge.reactionGibbs_eq_zero_iff_partition
audited_declarations_count: 14
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleBridge.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-MolecularCore-v4`

```yaml
record_id: SA-M6-W4-MolecularCore-v4
entry_id: M6-W4-MolecularCore
audit_kind: catalog_entry
module: Chemlib/Structure/MolecularCore.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-MolecularCore-v3
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Structure.MolecularCore.unsaturation
- Chemlib.Structure.MolecularCore.organicBalance
- Chemlib.Structure.MolecularCore.carbonHydrogens
- Chemlib.Structure.MolecularCore.chargeConservation
- Chemlib.Structure.MolecularCore.duplicateLigands
- Chemlib.Structure.MolecularCore.oddRelabel
- Chemlib.Structure.MolecularCore.evenRelabel
- Chemlib.Structure.MolecularCore.methane
- Chemlib.Structure.MolecularCore.bromochlorofluoromethane
audited_declarations_count: 9
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularCore.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-NernstGuards-v2`

```yaml
record_id: SA-M6-W4-NernstGuards-v2
entry_id: M6-W4-NernstGuards
audit_kind: catalog_entry
module: Chemlib/Electrochemistry/NernstGuards.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-NernstGuards-v1
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- All laws concern the ideal, reversible, zero-current Nernst model inherited from NernstEquation.ModelAssumptions (positive R, T, n, F, Q and ideal activities; kinetic overpotentials, junction potentials, ohmic drop, and non-ideal activity coefficients are excluded).
- standardCell is an illustrative numerical witness using rounded SI constants (R = 8.314, F = 96485) and E0 = 1.10 V rather than a measured cell specification.
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Electrochemistry.NernstGuards.physicalLaws
- Chemlib.Electrochemistry.NernstGuards.modelLaws
- Chemlib.Electrochemistry.NernstGuards.PhysicalLaws.gibbsDerivatives
- Chemlib.Electrochemistry.NernstGuards.PhysicalLaws.enthalpy
- Chemlib.Electrochemistry.NernstGuards.standardCell
audited_declarations_count: 5
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstGuards.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-OpenStoichiometryBridge-v3`

```yaml
record_id: SA-M6-W4-OpenStoichiometryBridge-v3
entry_id: M6-W4-OpenStoichiometryBridge
audit_kind: catalog_entry
module: Chemlib/Kinetics/OpenStoichiometryBridge.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-OpenStoichiometryBridge-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Kinetics.OpenStoichiometryBridge.netStoichMatrix_eq_intStoich
- Chemlib.Kinetics.OpenStoichiometryBridge.netStoichMatrix_apply
- Chemlib.Kinetics.OpenStoichiometryBridge.castReal_intStoich_col_eq_rxnVec
- Chemlib.Kinetics.OpenStoichiometryBridge.toOpenStoichWithReservoir_empty
- Chemlib.Kinetics.OpenStoichiometryBridge.vectorField_eq_internal_mulVec
- Chemlib.Kinetics.OpenStoichiometryBridge.reversibleMassAction_vectorField_apply
- Chemlib.Kinetics.OpenStoichiometryBridge.full_element_conservation
- Chemlib.Kinetics.OpenStoichiometryBridge.internal_conservation_of_closed
- Chemlib.Kinetics.OpenStoichiometryBridge.toNetReaction_apply
- Chemlib.Kinetics.OpenStoichiometryBridge.petri_incidence_eq_netStoichMatrix
- Chemlib.Kinetics.OpenStoichiometryBridge.petri_netChange_eq_toNetReaction
- Chemlib.Kinetics.OpenStoichiometryBridge.openNetwork_bridge_witness
audited_declarations_count: 12
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/OpenStoichiometryBridge.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W4-UnitsAdapters-v3`

```yaml
record_id: SA-M6-W4-UnitsAdapters-v3
entry_id: M6-W4-UnitsAdapters
audit_kind: catalog_entry
module: Chemlib/Foundations/UnitsAdapters.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_faithful
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W4-UnitsAdapters-v2
auditors:
  deepseek_v4_1_flash: verified_faithful
  kimi_k3_1_pro: verified_faithful
caveats: []
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.Foundations.UnitsAdapters.temperatureQuantity_pos
- Chemlib.Foundations.UnitsAdapters.gasConstantQuantity_pos
- Chemlib.Foundations.UnitsAdapters.boltzmannQuantity_pos
- Chemlib.Foundations.UnitsAdapters.faradayQuantity_pos
- Chemlib.Foundations.UnitsAdapters.planckQuantity_pos
- Chemlib.Foundations.UnitsAdapters.molarThermalEnergyQuantity_pos
- Chemlib.Foundations.UnitsAdapters.molecularThermalEnergyQuantity_pos
- Chemlib.Foundations.UnitsAdapters.temperatureOf_temperatureQuantity
- Chemlib.Foundations.UnitsAdapters.temperatureQuantity_thermalStateOfQuantity
- Chemlib.Foundations.UnitsAdapters.gasConstantQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.boltzmannQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.faradayQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.planckQuantity_ofUnits
- Chemlib.Foundations.UnitsAdapters.toUnits_pos
- Chemlib.Foundations.UnitsAdapters.ofUnits_pos
- Chemlib.Foundations.UnitsAdapters.thermalStateOfUnits_reading
- Chemlib.Foundations.UnitsAdapters.thermalStateOfUnits_toUnits
- Chemlib.Foundations.UnitsAdapters.toUnits_molarThermalEnergy
- Chemlib.Foundations.UnitsAdapters.toUnits_molecularThermalEnergy
- Chemlib.Foundations.UnitsAdapters.dimensionless_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.molar_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.molecular_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.potential_ratio_unit_invariant
- Chemlib.Foundations.UnitsAdapters.thermalEnergy_avogadro
- Chemlib.Foundations.UnitsAdapters.thermochemScale_kilocaloriePerMole
- Chemlib.Foundations.UnitsAdapters.thermal_ratio_298_15
audited_declarations_count: 26
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsAdapters.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M6-W5-FinsetEnsemble-v3`

```yaml
record_id: SA-M6-W5-FinsetEnsemble-v3
entry_id: M6-W5-FinsetEnsemble
audit_kind: catalog_entry
module: Chemlib/StatisticalMechanics/FinsetEnsemble.lean
audited_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
verdict: verified_with_caveats
scope: independent dual-blind semantic freshness re-audit after Track 1 docstring/import narrowing and core typeclass expansion (semantics unchanged)
derived_status: fresh
supersedes: SA-M6-W5-FinsetEnsemble-v2
auditors:
  deepseek_v4_1_flash: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
caveats:
- Finite classical state space with counting measure and one Boltzmann factor per state, excluding quantum statistics, continuum density of states, and thermodynamic-limit corrections.
- 'Added physical-domain guards (_hβ : 0 < β on zwanzig and _hkT : 0 < kT on kT-form theorems) restrict theorem usage to positive thermal scales, while the underlying freeEnergy definition remains Lean-totalized at β = 0.'
provenance:
  generating_model_families:
  - claude
  - google
  - openai
  independent_of_author: true
  review_commit: abe42dc67c9816ff9bfbbd79662e92529e367937
audited_declarations:
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_sum
- Chemlib.StatisticalMechanics.FinsetEnsemble.weight_on_shell
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_const
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_scale
- Chemlib.StatisticalMechanics.FinsetEnsemble.reweight
- Chemlib.StatisticalMechanics.FinsetEnsemble.zwanzig
- Chemlib.StatisticalMechanics.FinsetEnsemble.gibbs_upper
- Chemlib.StatisticalMechanics.FinsetEnsemble.gibbs_bogoliubov
- Chemlib.StatisticalMechanics.FinsetEnsemble.variance_nonneg
- Chemlib.StatisticalMechanics.FinsetEnsemble.variance_eq_centered
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_hasDerivAt
- Chemlib.StatisticalMechanics.FinsetEnsemble.freeEnergy_path_hasDerivAt
- Chemlib.StatisticalMechanics.FinsetEnsemble.moment_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.partition_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.log_partition_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.expectation_energy_hasDerivAt_beta
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_ratio
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_le_of_energy_le
- Chemlib.StatisticalMechanics.FinsetEnsemble.boltzmannWeight_lt_one_of_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypePartition_pos
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypePartition_ge_lowest
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeFreeEnergy_le_energy
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeWeights_sum_one
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeAverage_const
- Chemlib.StatisticalMechanics.FinsetEnsemble.fintypeAverage_bounds
audited_declarations_count: 28
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
```
