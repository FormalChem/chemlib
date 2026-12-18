# Semantic Audit Ledger (`FormalChem/chemlib`)

> Bilingual mirror: [中文版](zh-CN/SEMANTIC_AUDIT.md)

This ledger records independent dual-blind semantic audits covering all **141 proved catalog entries** (2,677 registered theorems) and the **`Chemlib.Foundations.Premises`** infrastructure module (12 shared declarations) in `FormalChem/chemlib`.
All historical `v0.5.0`, `v0.5.1`, `v0.6.0`, and `v0.7.0` records (anchored through `411d1287`) remain preserved verbatim below; the `v0.8.0` records (5 new core modules, 10 upgraded modules, and 36 transitive downstream entries, plus the `SA-CORE-STRUCT-01-v2` lint-fix refresh at `52f7b616`) are anchored through `52f7b616` with full transitive internal import closures, `lakefile.toml` coverage, and Schema v2 caveats/provenance.

## Coverage Summary (`v0.8.0`)

- **Latest anchor commit**: `52f7b6167054c0505fe7f0798ab15444a5b6c52d`
- **Previous release anchor (`v0.7.0`)**: `411d1287fca30006627d24632f687978ce0f7d24`
- **Migration root (`v0.5.0`)**: `696e092a6e8635726713ac25f0e589c747c655e6` (origin `FormalChem/FormalChem@a6f0e4470e54b9083764becb2a1c4a9040cddfb7`, merged at `2bba3ddb9f57c41160c17241b1bb4ba2137c9399`)
- **Migration module map SHA-256** (`catalog/v05_module_map.json`): `878ed4527b74c74d336d4837044251aaff71a59458f5a686bc03dc9105facbf7`
- **Migration FQN map SHA-256** (`catalog/v05_fqn_map.json`): `693ab3014c3c960c6269b4a223763d61ddac879a92829fc5d744308b3abe96ce`
- **Catalog entries audited**: **141 / 141 (100%)** — **73** `verified_faithful`, **68** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`
- **Infrastructure modules audited**: **1 / 1** (`Chemlib/Foundations/Premises.lean`, 12 declarations, `verified_faithful`)
- **Total audited declarations**: **2,689** (2,677 catalog theorems + 12 shared foundation declarations)

## Audit Records

### `SA-CORE-META-01-v1` (Chemlib/Meta/Status.lean)

Upstream narrative review & caveats: [`SA-CORE-META-01-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-core-meta-01-v2)

```yaml
record_id: SA-CORE-META-01-v1
audit_kind: catalog_entry
entry_id: CORE-META-01
module: Chemlib/Meta/Status.lean
watched_files:
- Chemlib/Meta/Status.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-CORE-META-01-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 2
audited_declarations:
- Chemlib.Meta.isKernelVerified_proved_standard
- Chemlib.Meta.isKernelVerified_pending_false
```

### `SA-CORE-FOUND-01-v1` (Chemlib/Foundations/Units.lean)

Upstream narrative review & caveats: [`SA-CORE-FOUND-01-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-core-found-01-v2)

```yaml
record_id: SA-CORE-FOUND-01-v1
audit_kind: catalog_entry
entry_id: CORE-FOUND-01
module: Chemlib/Foundations/Units.lean
watched_files:
- Chemlib/Foundations/Units.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-CORE-FOUND-01-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
```

### `SA-M1-Network-v1` (Chemlib/Kinetics/Network.lean)

Upstream narrative review & caveats: [`SA-M1-Network-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m1-network-v2)

```yaml
record_id: SA-M1-Network-v1
audit_kind: catalog_entry
entry_id: M1-Network
module: Chemlib/Kinetics/Network.lean
watched_files:
- Chemlib/Kinetics/Network.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M1-Network-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M1-MassAction-v1` (Chemlib/Kinetics/MassAction.lean)

Upstream narrative review & caveats: [`SA-M1-MassAction-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m1-massaction-v2)

```yaml
record_id: SA-M1-MassAction-v1
audit_kind: catalog_entry
entry_id: M1-MassAction
module: Chemlib/Kinetics/MassAction.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M1-MassAction-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
- Chemlib.Kinetics.ReactionNetwork.sum_laplacian
- Chemlib.Kinetics.ReactionNetwork.massActionVF_eq_sum
- Chemlib.Kinetics.ReactionNetwork.massActionVF_apply
- Chemlib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
```

### `SA-M1-Simplex-v1` (Chemlib/SurfaceAndCatalysis/Simplex.lean)

Upstream narrative review & caveats: [`SA-M1-Simplex-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m1-simplex-v2)

```yaml
record_id: SA-M1-Simplex-v1
audit_kind: catalog_entry
entry_id: M1-Simplex
module: Chemlib/SurfaceAndCatalysis/Simplex.lean
watched_files:
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M1-Simplex-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 5
audited_declarations:
- Chemlib.SurfaceAndCatalysis.dropVacancy_withVacancy
- Chemlib.SurfaceAndCatalysis.withVacancy_dropVacancy
- Chemlib.SurfaceAndCatalysis.sum_withVacancy
- Chemlib.SurfaceAndCatalysis.withVacancy_closed_iff
- Chemlib.SurfaceAndCatalysis.withVacancy_open_iff
```

### `SA-M1-ButlerVolmer-v1` (Chemlib/Electrochemistry/ButlerVolmer.lean)

Upstream narrative review & caveats: [`SA-M1-ButlerVolmer-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m1-butlervolmer-v2)

```yaml
record_id: SA-M1-ButlerVolmer-v1
audit_kind: catalog_entry
entry_id: M1-ButlerVolmer
module: Chemlib/Electrochemistry/ButlerVolmer.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M1-ButlerVolmer-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
- Chemlib.Electrochemistry.hasDerivAt_real_exp
- Chemlib.Electrochemistry.bvForward_pos
- Chemlib.Electrochemistry.bvReverse_pos
- Chemlib.Electrochemistry.bv_ratio
```

### `SA-M1-Flow-v1` (Chemlib/Dynamics/Flow.lean)

Upstream narrative review & caveats: [`SA-M1-Flow-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m1-flow-v2)

```yaml
record_id: SA-M1-Flow-v1
audit_kind: catalog_entry
entry_id: M1-Flow
module: Chemlib/Dynamics/Flow.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M1-Flow-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 2
audited_declarations:
- Chemlib.Dynamics.isGlobalForwardSolution_iff_ici
- Chemlib.Dynamics.hornJacksonEnergy_nonneg
```

### `SA-M1-A3-v1` (Chemlib/Thermodynamics/OpenThermodynamics.lean)

Upstream narrative review & caveats: [`SA-M1-A3-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m1-a3-v2)

```yaml
record_id: SA-M1-A3-v1
audit_kind: catalog_entry
entry_id: M1-A3
module: Chemlib/Thermodynamics/OpenThermodynamics.lean
watched_files:
- Chemlib/Thermodynamics/OpenThermodynamics.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M1-A3-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M2-Stoichiometry-v1` (Chemlib/Foundations/Stoichiometry.lean)

Upstream narrative review & caveats: [`SA-M2-Stoichiometry-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m2-stoichiometry-v2)

```yaml
record_id: SA-M2-Stoichiometry-v1
audit_kind: catalog_entry
entry_id: M2-Stoichiometry
module: Chemlib/Foundations/Stoichiometry.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M2-Stoichiometry-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M2-Farkas-v1` (Chemlib/Foundations/Farkas.lean)

Upstream narrative review & caveats: [`SA-M2-Farkas-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m2-farkas-v2)

```yaml
record_id: SA-M2-Farkas-v1
audit_kind: catalog_entry
entry_id: M2-Farkas
module: Chemlib/Foundations/Farkas.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M2-Farkas-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M2-LegendreStability-v1` (Chemlib/Thermodynamics/LegendreStability.lean)

Upstream narrative review & caveats: [`SA-M2-LegendreStability-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m2-legendrestability-v2)

```yaml
record_id: SA-M2-LegendreStability-v1
audit_kind: catalog_entry
entry_id: M2-LegendreStability
module: Chemlib/Thermodynamics/LegendreStability.lean
watched_files:
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M2-LegendreStability-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M2-GibbsDuhem-v1` (Chemlib/Thermodynamics/GibbsDuhem.lean)

Upstream narrative review & caveats: [`SA-M2-GibbsDuhem-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m2-gibbsduhem-v2)

```yaml
record_id: SA-M2-GibbsDuhem-v1
audit_kind: catalog_entry
entry_id: M2-GibbsDuhem
module: Chemlib/Thermodynamics/GibbsDuhem.lean
watched_files:
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M2-GibbsDuhem-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M2-GibbsPhaseRule-v1` (Chemlib/Thermodynamics/GibbsPhaseRule.lean)

Upstream narrative review & caveats: [`SA-M2-GibbsPhaseRule-v3`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m2-gibbsphaserule-v3)

```yaml
record_id: SA-M2-GibbsPhaseRule-v1
audit_kind: catalog_entry
entry_id: M2-GibbsPhaseRule
module: Chemlib/Thermodynamics/GibbsPhaseRule.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M2-GibbsPhaseRule-v3
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M3-AcidBase-v1` (Chemlib/AnalyticalChemistry/AcidBase.lean)

Upstream narrative review & caveats: [`SA-M3-AcidBase-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-acidbase-v2)

```yaml
record_id: SA-M3-AcidBase-v1
audit_kind: catalog_entry
entry_id: M3-AcidBase
module: Chemlib/AnalyticalChemistry/AcidBase.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-AcidBase-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 26
audited_declarations:
- Chemlib.AnalyticalChemistry.AcidBase.hOfPH_pos
- Chemlib.AnalyticalChemistry.AcidBase.pH_hOfPH
- Chemlib.AnalyticalChemistry.AcidBase.hOfPH_pH
- Chemlib.AnalyticalChemistry.AcidBase.hasDerivAt_hOfPH
- Chemlib.AnalyticalChemistry.AcidBase.cbExactOfH_iff_chargeBalance
- Chemlib.AnalyticalChemistry.AcidBase.henderson_hasselbalch
- Chemlib.AnalyticalChemistry.AcidBase.hendersonHasselbalch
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

### `SA-M3-Chromatography-v1` (Chemlib/AnalyticalChemistry/Chromatography.lean)

Upstream narrative review & caveats: [`SA-M3-Chromatography-v3`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-chromatography-v3)

```yaml
record_id: SA-M3-Chromatography-v1
audit_kind: catalog_entry
entry_id: M3-Chromatography
module: Chemlib/AnalyticalChemistry/Chromatography.lean
watched_files:
- Chemlib/AnalyticalChemistry/Chromatography.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-Chromatography-v3
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M3-FloryHuggins-v1` (Chemlib/PolymerAndSoftMatter/FloryHuggins.lean)

Upstream narrative review & caveats: [`SA-M3-FloryHuggins-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-floryhuggins-v2)

```yaml
record_id: SA-M3-FloryHuggins-v1
audit_kind: catalog_entry
entry_id: M3-FloryHuggins
module: Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-FloryHuggins-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M3-Marcus-v1` (Chemlib/Electrochemistry/Marcus.lean)

Upstream narrative review & caveats: [`SA-M3-Marcus-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-marcus-v2)

```yaml
record_id: SA-M3-Marcus-v1
audit_kind: catalog_entry
entry_id: M3-Marcus
module: Chemlib/Electrochemistry/Marcus.lean
watched_files:
- Chemlib/Electrochemistry/Marcus.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-Marcus-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M3-Reactors-v1` (Chemlib/ChemicalEngineering/Reactors.lean)

Upstream narrative review & caveats: [`SA-M3-Reactors-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-reactors-v2)

```yaml
record_id: SA-M3-Reactors-v1
audit_kind: catalog_entry
entry_id: M3-Reactors
module: Chemlib/ChemicalEngineering/Reactors.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-Reactors-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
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
```

### `SA-M3-Transport-v1` (Chemlib/ChemicalEngineering/Transport.lean)

Upstream narrative review & caveats: [`SA-M3-Transport-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-transport-v2)

```yaml
record_id: SA-M3-Transport-v1
audit_kind: catalog_entry
entry_id: M3-Transport
module: Chemlib/ChemicalEngineering/Transport.lean
watched_files:
- Chemlib/ChemicalEngineering/Transport.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-Transport-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 12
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
```

### `SA-M3-DecayChains-v1` (Chemlib/NuclearAndRadiochemistry/DecayChains.lean)

Upstream narrative review & caveats: [`SA-M3-DecayChains-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-decaychains-v2)

```yaml
record_id: SA-M3-DecayChains-v1
audit_kind: catalog_entry
entry_id: M3-DecayChains
module: Chemlib/NuclearAndRadiochemistry/DecayChains.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-DecayChains-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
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
```

### `SA-M3-IsotopeAndStability-v1` (Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean)

Upstream narrative review & caveats: [`SA-M3-IsotopeAndStability-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-isotopeandstability-v2)

```yaml
record_id: SA-M3-IsotopeAndStability-v1
audit_kind: catalog_entry
entry_id: M3-IsotopeAndStability
module: Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-IsotopeAndStability-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M3-MolecularGraph-v1` (Chemlib/Structure/MolecularGraph.lean)

Upstream narrative review & caveats: [`SA-M3-MolecularGraph-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-moleculargraph-v2)

```yaml
record_id: SA-M3-MolecularGraph-v1
audit_kind: catalog_entry
entry_id: M3-MolecularGraph
module: Chemlib/Structure/MolecularGraph.lean
watched_files:
- Chemlib/Structure/MolecularGraph.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-MolecularGraph-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 11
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
```

### `SA-M3-VariationalPrinciple-v1` (Chemlib/QuantumChemistry/VariationalPrinciple.lean)

Upstream narrative review & caveats: [`SA-M3-VariationalPrinciple-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-variationalprinciple-v2)

```yaml
record_id: SA-M3-VariationalPrinciple-v1
audit_kind: catalog_entry
entry_id: M3-VariationalPrinciple
module: Chemlib/QuantumChemistry/VariationalPrinciple.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-VariationalPrinciple-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M3-BoltzmannGibbs-v1` (Chemlib/StatisticalMechanics/BoltzmannGibbs.lean)

Upstream narrative review & caveats: [`SA-M3-BoltzmannGibbs-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-boltzmanngibbs-v2)

```yaml
record_id: SA-M3-BoltzmannGibbs-v1
audit_kind: catalog_entry
entry_id: M3-BoltzmannGibbs
module: Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
watched_files:
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-BoltzmannGibbs-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 18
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
```

### `SA-M3-IdealGasAndEnsembles-v1` (Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean)

Upstream narrative review & caveats: [`SA-M3-IdealGasAndEnsembles-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m3-idealgasandensembles-v2)

```yaml
record_id: SA-M3-IdealGasAndEnsembles-v1
audit_kind: catalog_entry
entry_id: M3-IdealGasAndEnsembles
module: Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
watched_files:
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M3-IdealGasAndEnsembles-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 10
audited_declarations:
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.sackurTetrode_extensive
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.gibbs_gap
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.mixing_entropy_corrected
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.adiabat_pvGamma
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.adiabaticT_strictAnti
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.carnot_efficiency_le
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.carnot_reversible_eq
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.meanN_hasDerivAt
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.grandVarN_nonneg
- Chemlib.StatisticalMechanics.IdealGasAndEnsembles.grandVarN_eq_zero_iff
```

### `SA-M4-W1-IdealSolutionMixing-v1` (Chemlib/Thermodynamics/IdealSolutionMixing.lean)

Upstream narrative review & caveats: [`SA-M4-W1-IdealSolutionMixing-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-idealsolutionmixing-v2)

```yaml
record_id: SA-M4-W1-IdealSolutionMixing-v1
audit_kind: catalog_entry
entry_id: M4-W1-IdealSolutionMixing
module: Chemlib/Thermodynamics/IdealSolutionMixing.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-IdealSolutionMixing-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 26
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
- Chemlib.Thermodynamics.IdealSolutionMixing.modelAssumptions_nonempty
```

### `SA-M4-W1-ArrheniusLaw-v1` (Chemlib/Kinetics/ArrheniusLaw.lean)

Upstream narrative review & caveats: [`SA-M4-W1-ArrheniusLaw-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-arrheniuslaw-v2)

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v1
audit_kind: catalog_entry
entry_id: M4-W1-ArrheniusLaw
module: Chemlib/Kinetics/ArrheniusLaw.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-ArrheniusLaw-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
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
- Chemlib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
```

### `SA-M4-W1-SpinHalf-v1` (Chemlib/QuantumChemistry/SpinHalf.lean)

Upstream narrative review & caveats: [`SA-M4-W1-SpinHalf-v3`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-spinhalf-v3)

```yaml
record_id: SA-M4-W1-SpinHalf-v1
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: Chemlib/QuantumChemistry/SpinHalf.lean
watched_files:
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-SpinHalf-v3
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

### `SA-M4-W1-Equipartition-v1` (Chemlib/StatisticalMechanics/Equipartition.lean)

Upstream narrative review & caveats: [`SA-M4-W1-Equipartition-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-equipartition-v2)

```yaml
record_id: SA-M4-W1-Equipartition-v1
audit_kind: catalog_entry
entry_id: M4-W1-Equipartition
module: Chemlib/StatisticalMechanics/Equipartition.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-Equipartition-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.StatisticalMechanics.Equipartition.modelAssumptions_nonempty
```

### `SA-M4-W1-LangmuirIsotherm-v1` (Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean)

Upstream narrative review & caveats: [`SA-M4-W1-LangmuirIsotherm-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-langmuirisotherm-v2)

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v1
audit_kind: catalog_entry
entry_id: M4-W1-LangmuirIsotherm
module: Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-LangmuirIsotherm-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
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
```

### `SA-M4-W1-NernstEquation-v1` (Chemlib/Electrochemistry/NernstEquation.lean)

Upstream narrative review & caveats: [`SA-M4-W1-NernstEquation-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-nernstequation-v2)

```yaml
record_id: SA-M4-W1-NernstEquation-v1
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-NernstEquation-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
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
```

### `SA-M4-W1-StokesEinstein-v1` (Chemlib/PolymerAndSoftMatter/StokesEinstein.lean)

Upstream narrative review & caveats: [`SA-M4-W1-StokesEinstein-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-stokeseinstein-v2)

```yaml
record_id: SA-M4-W1-StokesEinstein-v1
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
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-StokesEinstein-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W1-HeatExchangerLMTD-v1` (Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean)

Upstream narrative review & caveats: [`SA-M4-W1-HeatExchangerLMTD-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w1-heatexchangerlmtd-v2)

```yaml
record_id: SA-M4-W1-HeatExchangerLMTD-v1
audit_kind: catalog_entry
entry_id: M4-W1-HeatExchangerLMTD
module: Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
watched_files:
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W1-HeatExchangerLMTD-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 24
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
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.modelAssumptions_nonempty
```

### `SA-M4-W2-BurnsideOrbits-v1` (Chemlib/Structure/BurnsideOrbits.lean)

Upstream narrative review & caveats: [`SA-M4-W2-BurnsideOrbits-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w2-burnsideorbits-v2)

```yaml
record_id: SA-M4-W2-BurnsideOrbits-v1
audit_kind: catalog_entry
entry_id: M4-W2-BurnsideOrbits
module: Chemlib/Structure/BurnsideOrbits.lean
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W2-BurnsideOrbits-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Structure.BurnsideOrbits.modelAssumptions_nonempty
```

### `SA-M4-W2-HammettEquation-v1` (Chemlib/OrganicAndInorganic/HammettEquation.lean)

Upstream narrative review & caveats: [`SA-M4-W2-HammettEquation-v3`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w2-hammettequation-v3)

```yaml
record_id: SA-M4-W2-HammettEquation-v1
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: Chemlib/OrganicAndInorganic/HammettEquation.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W2-HammettEquation-v3
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

### `SA-M4-W2-RotationalSpectrum-v1` (Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean)

Upstream narrative review & caveats: [`SA-M4-W2-RotationalSpectrum-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w2-rotationalspectrum-v2)

```yaml
record_id: SA-M4-W2-RotationalSpectrum-v1
audit_kind: catalog_entry
entry_id: M4-W2-RotationalSpectrum
module: Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W2-RotationalSpectrum-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.modelAssumptions_nonempty
```

### `SA-M4-W2-RadiocarbonDating-v1` (Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean)

Upstream narrative review & caveats: [`SA-M4-W2-RadiocarbonDating-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w2-radiocarbondating-v2)

```yaml
record_id: SA-M4-W2-RadiocarbonDating-v1
audit_kind: catalog_entry
entry_id: M4-W2-RadiocarbonDating
module: Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W2-RadiocarbonDating-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.modelAssumptions_nonempty
```

### `SA-M4-W2-JensenConvexity-v1` (Chemlib/Foundations/JensenConvexity.lean)

Upstream narrative review & caveats: [`SA-M4-W2-JensenConvexity-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w2-jensenconvexity-v2)

```yaml
record_id: SA-M4-W2-JensenConvexity-v1
audit_kind: catalog_entry
entry_id: M4-W2-JensenConvexity
module: Chemlib/Foundations/JensenConvexity.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W2-JensenConvexity-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.JensenConvexity.modelAssumptions_nonempty
```

### `SA-M4-W2-LogisticGrowth-v1` (Chemlib/Dynamics/LogisticGrowth.lean)

Upstream narrative review & caveats: [`SA-M4-W2-LogisticGrowth-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w2-logisticgrowth-v2)

```yaml
record_id: SA-M4-W2-LogisticGrowth-v1
audit_kind: catalog_entry
entry_id: M4-W2-LogisticGrowth
module: Chemlib/Dynamics/LogisticGrowth.lean
watched_files:
- Chemlib/Dynamics/LogisticGrowth.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W2-LogisticGrowth-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Dynamics.LogisticGrowth.modelAssumptions_nonempty
```

### `SA-M4-W3-LeverRule-v1` (Chemlib/Thermodynamics/LeverRule.lean)

Upstream narrative review & caveats: [`SA-M4-W3-LeverRule-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w3-leverrule-v2)

```yaml
record_id: SA-M4-W3-LeverRule-v1
audit_kind: catalog_entry
entry_id: M4-W3-LeverRule
module: Chemlib/Thermodynamics/LeverRule.lean
watched_files:
- Chemlib/Thermodynamics/LeverRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W3-LeverRule-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Thermodynamics.LeverRule.modelAssumptions_nonempty
```

### `SA-M4-W3-CollisionTheory-v1` (Chemlib/Kinetics/CollisionTheory.lean)

Upstream narrative review & caveats: [`SA-M4-W3-CollisionTheory-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w3-collisiontheory-v2)

```yaml
record_id: SA-M4-W3-CollisionTheory-v1
audit_kind: catalog_entry
entry_id: M4-W3-CollisionTheory
module: Chemlib/Kinetics/CollisionTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W3-CollisionTheory-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Kinetics.CollisionTheory.modelAssumptions_nonempty
```

### `SA-M4-W3-TafelKinetics-v1` (Chemlib/Electrochemistry/TafelKinetics.lean)

Upstream narrative review & caveats: [`SA-M4-W3-TafelKinetics-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w3-tafelkinetics-v2)

```yaml
record_id: SA-M4-W3-TafelKinetics-v1
audit_kind: catalog_entry
entry_id: M4-W3-TafelKinetics
module: Chemlib/Electrochemistry/TafelKinetics.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W3-TafelKinetics-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_eq_forward_scaled
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_pos
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_ratio_tendsto_one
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
- Chemlib.Electrochemistry.TafelKinetics.modelAssumptions_nonempty
```

### `SA-M4-W3-DeterminantExpansion-v1` (Chemlib/QuantumChemistry/DeterminantExpansion.lean)

Upstream narrative review & caveats: [`SA-M4-W3-DeterminantExpansion-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w3-determinantexpansion-v2)

```yaml
record_id: SA-M4-W3-DeterminantExpansion-v1
audit_kind: catalog_entry
entry_id: M4-W3-DeterminantExpansion
module: Chemlib/QuantumChemistry/DeterminantExpansion.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W3-DeterminantExpansion-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.QuantumChemistry.DeterminantExpansion.modelAssumptions_nonempty
```

### `SA-M4-W3-StoichiometricMonoid-v1` (Chemlib/Composition/StoichiometricMonoid.lean)

Upstream narrative review & caveats: [`SA-M4-W3-StoichiometricMonoid-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w3-stoichiometricmonoid-v2)

```yaml
record_id: SA-M4-W3-StoichiometricMonoid-v1
audit_kind: catalog_entry
entry_id: M4-W3-StoichiometricMonoid
module: Chemlib/Composition/StoichiometricMonoid.lean
watched_files:
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W3-StoichiometricMonoid-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Composition.StoichiometricMonoid.modelAssumptions_nonempty
```

### `SA-M4-W3-CompetitiveLangmuir-v1` (Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean)

Upstream narrative review & caveats: [`SA-M4-W3-CompetitiveLangmuir-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w3-competitivelangmuir-v2)

```yaml
record_id: SA-M4-W3-CompetitiveLangmuir-v1
audit_kind: catalog_entry
entry_id: M4-W3-CompetitiveLangmuir
module: Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
watched_files:
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W3-CompetitiveLangmuir-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.modelAssumptions_nonempty
```

### `SA-Electrochemistry-TafelIdentifiability-v1` (Chemlib/Electrochemistry/TafelIdentifiability)

Upstream narrative review & caveats: [`SA-Electrochemistry-TafelIdentifiability-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-electrochemistry-tafelidentifiability-v2)

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v1
audit_kind: catalog_entry
entry_id: Electrochemistry-TafelIdentifiability
module: Chemlib/Electrochemistry/TafelIdentifiability
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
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
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-Electrochemistry-TafelIdentifiability-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M4-W5-FickDiffusion-v1` (Chemlib/ChemicalEngineering/FickDiffusion.lean)

Upstream narrative review & caveats: [`SA-M4-W5-FickDiffusion-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-fickdiffusion-v2)

```yaml
record_id: SA-M4-W5-FickDiffusion-v1
audit_kind: catalog_entry
entry_id: M4-W5-FickDiffusion
module: Chemlib/ChemicalEngineering/FickDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-FickDiffusion-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
```

### `SA-M4-W5-HenryLaw-v1` (Chemlib/ChemicalEngineering/HenryLaw.lean)

Upstream narrative review & caveats: [`SA-M4-W5-HenryLaw-v3`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-henrylaw-v3)

```yaml
record_id: SA-M4-W5-HenryLaw-v1
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: Chemlib/ChemicalEngineering/HenryLaw.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-HenryLaw-v3
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W5-PetriNet-v1` (Chemlib/Composition/PetriNet.lean)

Upstream narrative review & caveats: [`SA-M4-W5-PetriNet-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-petrinet-v2)

```yaml
record_id: SA-M4-W5-PetriNet-v1
audit_kind: catalog_entry
entry_id: M4-W5-PetriNet
module: Chemlib/Composition/PetriNet.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-PetriNet-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Composition.PetriNet.modelAssumptions_nonempty
```

### `SA-M4-W5-WiringDiagrams-v1` (Chemlib/Composition/WiringDiagrams.lean)

Upstream narrative review & caveats: [`SA-M4-W5-WiringDiagrams-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-wiringdiagrams-v2)

```yaml
record_id: SA-M4-W5-WiringDiagrams-v1
audit_kind: catalog_entry
entry_id: M4-W5-WiringDiagrams
module: Chemlib/Composition/WiringDiagrams.lean
watched_files:
- Chemlib/Composition/WiringDiagrams.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-WiringDiagrams-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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
- Chemlib.Composition.WiringDiagrams.modelAssumptions_nonempty
```

### `SA-M4-W5-FirstIntegrals-v1` (Chemlib/Dynamics/FirstIntegrals.lean)

Upstream narrative review & caveats: [`SA-M4-W5-FirstIntegrals-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-firstintegrals-v2)

```yaml
record_id: SA-M4-W5-FirstIntegrals-v1
audit_kind: catalog_entry
entry_id: M4-W5-FirstIntegrals
module: Chemlib/Dynamics/FirstIntegrals.lean
watched_files:
- Chemlib/Dynamics/FirstIntegrals.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-FirstIntegrals-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Dynamics.FirstIntegrals.modelAssumptions_nonempty
```

### `SA-M4-W5-LinearSystems-v1` (Chemlib/Dynamics/LinearSystems.lean)

Upstream narrative review & caveats: [`SA-M4-W5-LinearSystems-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-linearsystems-v2)

```yaml
record_id: SA-M4-W5-LinearSystems-v1
audit_kind: catalog_entry
entry_id: M4-W5-LinearSystems
module: Chemlib/Dynamics/LinearSystems.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-LinearSystems-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Dynamics.LinearSystems.modelAssumptions_nonempty
```

### `SA-M4-W5-ScalarFlows-v1` (Chemlib/Dynamics/ScalarFlows.lean)

Upstream narrative review & caveats: [`SA-M4-W5-ScalarFlows-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-scalarflows-v2)

```yaml
record_id: SA-M4-W5-ScalarFlows-v1
audit_kind: catalog_entry
entry_id: M4-W5-ScalarFlows
module: Chemlib/Dynamics/ScalarFlows.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-ScalarFlows-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Dynamics.ScalarFlows.modelAssumptions_nonempty
```

### `SA-M4-W5-ElectrochemicalPotential-v1` (Chemlib/Electrochemistry/ElectrochemicalPotential.lean)

Upstream narrative review & caveats: [`SA-M4-W5-ElectrochemicalPotential-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-electrochemicalpotential-v2)

```yaml
record_id: SA-M4-W5-ElectrochemicalPotential-v1
audit_kind: catalog_entry
entry_id: M4-W5-ElectrochemicalPotential
module: Chemlib/Electrochemistry/ElectrochemicalPotential.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-ElectrochemicalPotential-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.ElectrochemicalPotential.modelAssumptions_nonempty
```

### `SA-M4-W5-FirstOrderRateLaws-v1` (Chemlib/Kinetics/FirstOrderRateLaws.lean)

Upstream narrative review & caveats: [`SA-M4-W5-FirstOrderRateLaws-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-firstorderratelaws-v2)

```yaml
record_id: SA-M4-W5-FirstOrderRateLaws-v1
audit_kind: catalog_entry
entry_id: M4-W5-FirstOrderRateLaws
module: Chemlib/Kinetics/FirstOrderRateLaws.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-FirstOrderRateLaws-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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
- Chemlib.Kinetics.FirstOrderRateLaws.modelAssumptions_nonempty
```

### `SA-M4-W5-DulongPetit-v1` (Chemlib/MaterialsAndSolidState/DulongPetit.lean)

Upstream narrative review & caveats: [`SA-M4-W5-DulongPetit-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-dulongpetit-v2)

```yaml
record_id: SA-M4-W5-DulongPetit-v1
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: Chemlib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-DulongPetit-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

### `SA-M4-W5-AngularMomentum-v1` (Chemlib/QuantumChemistry/AngularMomentum.lean)

Upstream narrative review & caveats: [`SA-M4-W5-AngularMomentum-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-angularmomentum-v2)

```yaml
record_id: SA-M4-W5-AngularMomentum-v1
audit_kind: catalog_entry
entry_id: M4-W5-AngularMomentum
module: Chemlib/QuantumChemistry/AngularMomentum.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-AngularMomentum-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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
- Chemlib.QuantumChemistry.AngularMomentum.modelAssumptions_nonempty
```

### `SA-M4-W5-SlaterDeterminant-v1` (Chemlib/QuantumChemistry/SlaterDeterminant.lean)

Upstream narrative review & caveats: [`SA-M4-W5-SlaterDeterminant-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-slaterdeterminant-v2)

```yaml
record_id: SA-M4-W5-SlaterDeterminant-v1
audit_kind: catalog_entry
entry_id: M4-W5-SlaterDeterminant
module: Chemlib/QuantumChemistry/SlaterDeterminant.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-SlaterDeterminant-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.QuantumChemistry.SlaterDeterminant.modelAssumptions_nonempty
```

### `SA-M4-W5-KoopmansIonization-v1` (Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean)

Upstream narrative review & caveats: [`SA-M4-W5-KoopmansIonization-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-koopmansionization-v2)

```yaml
record_id: SA-M4-W5-KoopmansIonization-v1
audit_kind: catalog_entry
entry_id: M4-W5-KoopmansIonization
module: Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-KoopmansIonization-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W5-MicrocanonicalEnsemble-v1` (Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean)

Upstream narrative review & caveats: [`SA-M4-W5-MicrocanonicalEnsemble-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-microcanonicalensemble-v2)

```yaml
record_id: SA-M4-W5-MicrocanonicalEnsemble-v1
audit_kind: catalog_entry
entry_id: M4-W5-MicrocanonicalEnsemble
module: Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
watched_files:
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-MicrocanonicalEnsemble-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W5-DegreeSequences-v1` (Chemlib/Structure/DegreeSequences.lean)

Upstream narrative review & caveats: [`SA-M4-W5-DegreeSequences-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-degreesequences-v2)

```yaml
record_id: SA-M4-W5-DegreeSequences-v1
audit_kind: catalog_entry
entry_id: M4-W5-DegreeSequences
module: Chemlib/Structure/DegreeSequences.lean
watched_files:
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-DegreeSequences-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Structure.DegreeSequences.modelAssumptions_nonempty
```

### `SA-M4-W5-ArrheniusLaw-v1` (Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean)

Upstream narrative review & caveats: [`SA-M4-W5-ArrheniusLaw-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-arrheniuslaw-v2)

```yaml
record_id: SA-M4-W5-ArrheniusLaw-v1
audit_kind: catalog_entry
entry_id: M4-W5-ArrheniusLaw
module: Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-ArrheniusLaw-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.modelAssumptions_nonempty
```

### `SA-M4-W5-MaxwellRelations-v1` (Chemlib/Thermodynamics/MaxwellRelations.lean)

Upstream narrative review & caveats: [`SA-M4-W5-MaxwellRelations-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w5-maxwellrelations-v2)

```yaml
record_id: SA-M4-W5-MaxwellRelations-v1
audit_kind: catalog_entry
entry_id: M4-W5-MaxwellRelations
module: Chemlib/Thermodynamics/MaxwellRelations.lean
watched_files:
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W5-MaxwellRelations-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M4-W7-LatticeClosureIteration-v1` (Chemlib/Foundations/LatticeClosureIteration.lean)

Upstream narrative review & caveats: [`SA-M4-W7-LatticeClosureIteration-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w7-latticeclosureiteration-v2)

```yaml
record_id: SA-M4-W7-LatticeClosureIteration-v1
audit_kind: catalog_entry
entry_id: M4-W7-LatticeClosureIteration
module: Chemlib/Foundations/LatticeClosureIteration.lean
watched_files:
- Chemlib/Foundations/LatticeClosureIteration.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W7-LatticeClosureIteration-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.LatticeClosureIteration.modelAssumptions_nonempty
```

### `SA-M4-W7-RadiationAttenuation-v1` (Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean)

Upstream narrative review & caveats: [`SA-M4-W7-RadiationAttenuation-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w7-radiationattenuation-v2)

```yaml
record_id: SA-M4-W7-RadiationAttenuation-v1
audit_kind: catalog_entry
entry_id: M4-W7-RadiationAttenuation
module: Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W7-RadiationAttenuation-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.modelAssumptions_nonempty
```

### `SA-M4-W6-RandomWalkDiffusion-v1` (Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean)

Upstream narrative review & caveats: [`SA-M4-W6-RandomWalkDiffusion-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w6-randomwalkdiffusion-v2)

```yaml
record_id: SA-M4-W6-RandomWalkDiffusion-v1
audit_kind: catalog_entry
entry_id: M4-W6-RandomWalkDiffusion
module: Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
watched_files:
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W6-RandomWalkDiffusion-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.modelAssumptions_nonempty
```

### `SA-M4-W10-RadiativeForcing-v1` (Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean)

Upstream narrative review & caveats: [`SA-M4-W10-RadiativeForcing-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-radiativeforcing-v2)

```yaml
record_id: SA-M4-W10-RadiativeForcing-v1
audit_kind: catalog_entry
entry_id: M4-W10-RadiativeForcing
module: Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-RadiativeForcing-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M4-W10-DiffusionControlled-v1` (Chemlib/Kinetics/DiffusionControlled.lean)

Upstream narrative review & caveats: [`SA-M4-W10-DiffusionControlled-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-diffusioncontrolled-v2)

```yaml
record_id: SA-M4-W10-DiffusionControlled-v1
audit_kind: catalog_entry
entry_id: M4-W10-DiffusionControlled
module: Chemlib/Kinetics/DiffusionControlled.lean
watched_files:
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-DiffusionControlled-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Kinetics.DiffusionControlled.modelAssumptions_nonempty
```

### `SA-M4-W10-AvramiKinetics-v1` (Chemlib/MaterialsAndSolidState/AvramiKinetics.lean)

Upstream narrative review & caveats: [`SA-M4-W10-AvramiKinetics-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-avramikinetics-v2)

```yaml
record_id: SA-M4-W10-AvramiKinetics-v1
audit_kind: catalog_entry
entry_id: M4-W10-AvramiKinetics
module: Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-AvramiKinetics-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
```

### `SA-M4-W10-BornLandeLattice-v1` (Chemlib/MaterialsAndSolidState/BornLandeLattice.lean)

Upstream narrative review & caveats: [`SA-M4-W10-BornLandeLattice-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-bornlandelattice-v2)

```yaml
record_id: SA-M4-W10-BornLandeLattice-v1
audit_kind: catalog_entry
entry_id: M4-W10-BornLandeLattice
module: Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
watched_files:
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-BornLandeLattice-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.MaterialsAndSolidState.BornLandeLattice.modelAssumptions_nonempty
```

### `SA-M4-W8-CarbocationHyperconjugationStability-v1` (Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean)

Upstream narrative review & caveats: [`SA-M4-W8-CarbocationHyperconjugationStability-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w8-carbocationhyperconjugationstability-v2)

```yaml
record_id: SA-M4-W8-CarbocationHyperconjugationStability-v1
audit_kind: catalog_entry
entry_id: M4-W8-CarbocationHyperconjugationStability
module: Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean
watched_files:
- Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W8-CarbocationHyperconjugationStability-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.modelAssumptions_nonempty
```

### `SA-M4-W10-OsmoticVirial-v1` (Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean)

Upstream narrative review & caveats: [`SA-M4-W10-OsmoticVirial-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-osmoticvirial-v2)

```yaml
record_id: SA-M4-W10-OsmoticVirial-v1
audit_kind: catalog_entry
entry_id: M4-W10-OsmoticVirial
module: Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-OsmoticVirial-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W10-WettingCapillarity-v1` (Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean)

Upstream narrative review & caveats: [`SA-M4-W10-WettingCapillarity-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-wettingcapillarity-v2)

```yaml
record_id: SA-M4-W10-WettingCapillarity-v1
audit_kind: catalog_entry
entry_id: M4-W10-WettingCapillarity
module: Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-WettingCapillarity-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.modelAssumptions_nonempty
```

### `SA-M4-W10-CatalyticCycle-v1` (Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean)

Upstream narrative review & caveats: [`SA-M4-W10-CatalyticCycle-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-catalyticcycle-v2)

```yaml
record_id: SA-M4-W10-CatalyticCycle-v1
audit_kind: catalog_entry
entry_id: M4-W10-CatalyticCycle
module: Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-CatalyticCycle-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.modelAssumptions_nonempty
```

### `SA-M4-W10-EleyRideal-v1` (Chemlib/SurfaceAndCatalysis/EleyRideal.lean)

Upstream narrative review & caveats: [`SA-M4-W10-EleyRideal-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w10-eleyrideal-v2)

```yaml
record_id: SA-M4-W10-EleyRideal-v1
audit_kind: catalog_entry
entry_id: M4-W10-EleyRideal
module: Chemlib/SurfaceAndCatalysis/EleyRideal.lean
watched_files:
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W10-EleyRideal-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_eq
- Chemlib.SurfaceAndCatalysis.EleyRideal.impact_rate_of_site_balance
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
- Chemlib.SurfaceAndCatalysis.EleyRideal.modelAssumptions_nonempty
```

### `SA-M4-W9-OpenNetworks-v1` (Chemlib/Composition/OpenNetworks.lean)

Upstream narrative review & caveats: [`SA-M4-W9-OpenNetworks-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-opennetworks-v2)

```yaml
record_id: SA-M4-W9-OpenNetworks-v1
audit_kind: catalog_entry
entry_id: M4-W9-OpenNetworks
module: Chemlib/Composition/OpenNetworks.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-OpenNetworks-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Composition.OpenNetworks.modelAssumptions_nonempty
```

### `SA-M4-W9-DebyeHuckelActivity-v1` (Chemlib/Electrochemistry/DebyeHuckelActivity.lean)

Upstream narrative review & caveats: [`SA-M4-W9-DebyeHuckelActivity-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-debyehuckelactivity-v2)

```yaml
record_id: SA-M4-W9-DebyeHuckelActivity-v1
audit_kind: catalog_entry
entry_id: M4-W9-DebyeHuckelActivity
module: Chemlib/Electrochemistry/DebyeHuckelActivity.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-DebyeHuckelActivity-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.DebyeHuckelActivity.modelAssumptions_nonempty
```

### `SA-M4-W13-PhaseBoundaryClapeyron-v1` (Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean)

Upstream narrative review & caveats: [`SA-M4-W13-PhaseBoundaryClapeyron-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w13-phaseboundaryclapeyron-v2)

```yaml
record_id: SA-M4-W13-PhaseBoundaryClapeyron-v1
audit_kind: catalog_entry
entry_id: M4-W13-PhaseBoundaryClapeyron
module: Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W13-PhaseBoundaryClapeyron-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.twoPhase_degreesOfFreedom
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.chemicalPotential_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_tangent
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_enthalpy_jump
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.zero_volume_jump_forces_zero_entropy_jump
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clapeyron_entropy_slope
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clapeyron_enthalpy_slope
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.pressure_slope_pos_iff
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_pressure_strictMonoOn
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.idealVapour_volume_jump
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.idealVapour_log_slope_finiteLiquid
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_pressure_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_log_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_two_temperatures
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_realizable
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_nonempty
```

### `SA-M4-W9-CourantFischer-v1` (Chemlib/Foundations/CourantFischer.lean)

Upstream narrative review & caveats: [`SA-M4-W9-CourantFischer-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-courantfischer-v2)

```yaml
record_id: SA-M4-W9-CourantFischer-v1
audit_kind: catalog_entry
entry_id: M4-W9-CourantFischer
module: Chemlib/Foundations/CourantFischer.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-CourantFischer-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.CourantFischer.modelAssumptions_nonempty
```

### `SA-M4-W9-MatrixTree-v1` (Chemlib/Foundations/MatrixTree.lean)

Upstream narrative review & caveats: [`SA-M4-W9-MatrixTree-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-matrixtree-v2)

```yaml
record_id: SA-M4-W9-MatrixTree-v1
audit_kind: catalog_entry
entry_id: M4-W9-MatrixTree
module: Chemlib/Foundations/MatrixTree.lean
watched_files:
- Chemlib/Foundations/MatrixTree.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-MatrixTree-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.MatrixTree.modelAssumptions_nonempty
```

### `SA-M4-W9-PerronFrobenius-v1` (Chemlib/Foundations/PerronFrobenius.lean)

Upstream narrative review & caveats: [`SA-M4-W9-PerronFrobenius-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-perronfrobenius-v2)

```yaml
record_id: SA-M4-W9-PerronFrobenius-v1
audit_kind: catalog_entry
entry_id: M4-W9-PerronFrobenius
module: Chemlib/Foundations/PerronFrobenius.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-PerronFrobenius-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M4-W9-EinsteinHeatCapacity-v1` (Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean)

Upstream narrative review & caveats: [`SA-M4-W9-EinsteinHeatCapacity-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-einsteinheatcapacity-v2)

```yaml
record_id: SA-M4-W9-EinsteinHeatCapacity-v1
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinHeatCapacity
module: Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-EinsteinHeatCapacity-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W9-FreelyJointedChain-v1` (Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean)

Upstream narrative review & caveats: [`SA-M4-W9-FreelyJointedChain-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-freelyjointedchain-v2)

```yaml
record_id: SA-M4-W9-FreelyJointedChain-v1
audit_kind: catalog_entry
entry_id: M4-W9-FreelyJointedChain
module: Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-FreelyJointedChain-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M4-W9-EinsteinCoefficients-v1` (Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean)

Upstream narrative review & caveats: [`SA-M4-W9-EinsteinCoefficients-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-einsteincoefficients-v2)

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v1
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinCoefficients
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-EinsteinCoefficients-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_remediation_and_linter_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
```

### `SA-M4-W9-VibrationalNormalModes-v1` (Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean)

Upstream narrative review & caveats: [`SA-M4-W9-VibrationalNormalModes-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-vibrationalnormalmodes-v2)

```yaml
record_id: SA-M4-W9-VibrationalNormalModes-v1
audit_kind: catalog_entry
entry_id: M4-W9-VibrationalNormalModes
module: Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-VibrationalNormalModes-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.modelAssumptions_nonempty
```

### `SA-M4-W9-ActivityCoefficients-v1` (Chemlib/Thermodynamics/ActivityCoefficients.lean)

Upstream narrative review & caveats: [`SA-M4-W9-ActivityCoefficients-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w9-activitycoefficients-v2)

```yaml
record_id: SA-M4-W9-ActivityCoefficients-v1
audit_kind: catalog_entry
entry_id: M4-W9-ActivityCoefficients
module: Chemlib/Thermodynamics/ActivityCoefficients.lean
watched_files:
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W9-ActivityCoefficients-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W11-SolventExtractionDistribution-v1` (Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean)

Upstream narrative review & caveats: [`SA-M4-W11-SolventExtractionDistribution-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w11-solventextractiondistribution-v2)

```yaml
record_id: SA-M4-W11-SolventExtractionDistribution-v1
audit_kind: catalog_entry
entry_id: M4-W11-SolventExtractionDistribution
module: Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W11-SolventExtractionDistribution-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W11-ProteinLigandBindingAdair-v1` (Chemlib/Biochemistry/ProteinLigandBindingAdair.lean)

Upstream narrative review & caveats: [`SA-M4-W11-ProteinLigandBindingAdair-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w11-proteinligandbindingadair-v2)

```yaml
record_id: SA-M4-W11-ProteinLigandBindingAdair-v1
audit_kind: catalog_entry
entry_id: M4-W11-ProteinLigandBindingAdair
module: Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W11-ProteinLigandBindingAdair-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
```

### `SA-M4-W12-ImplicitSolvationContinuum-v1` (Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean)

Upstream narrative review & caveats: [`SA-M4-W12-ImplicitSolvationContinuum-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w12-implicitsolvationcontinuum-v2)

```yaml
record_id: SA-M4-W12-ImplicitSolvationContinuum-v1
audit_kind: catalog_entry
entry_id: M4-W12-ImplicitSolvationContinuum
module: Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W12-ImplicitSolvationContinuum-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.modelAssumptions_nonempty
```

### `SA-M4-W12-NudgedElasticBand-v1` (Chemlib/ComputationalChemistry/NudgedElasticBand.lean)

Upstream narrative review & caveats: [`SA-M4-W12-NudgedElasticBand-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w12-nudgedelasticband-v2)

```yaml
record_id: SA-M4-W12-NudgedElasticBand-v1
audit_kind: catalog_entry
entry_id: M4-W12-NudgedElasticBand
module: Chemlib/ComputationalChemistry/NudgedElasticBand.lean
watched_files:
- Chemlib/ComputationalChemistry/NudgedElasticBand.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W12-NudgedElasticBand-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.ComputationalChemistry.NudgedElasticBand.modelAssumptions_nonempty
```

### `SA-M4-W12-QMMMEnergyPartitioning-v1` (Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean)

Upstream narrative review & caveats: [`SA-M4-W12-QMMMEnergyPartitioning-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w12-qmmmenergypartitioning-v2)

```yaml
record_id: SA-M4-W12-QMMMEnergyPartitioning-v1
audit_kind: catalog_entry
entry_id: M4-W12-QMMMEnergyPartitioning
module: Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
watched_files:
- Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W12-QMMMEnergyPartitioning-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.modelAssumptions_nonempty
```

### `SA-M4-W12-NagumoTangency-v1` (Chemlib/Dynamics/NagumoTangency.lean)

Upstream narrative review & caveats: [`SA-M4-W12-NagumoTangency-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w12-nagumotangency-v2)

```yaml
record_id: SA-M4-W12-NagumoTangency-v1
audit_kind: catalog_entry
entry_id: M4-W12-NagumoTangency
module: Chemlib/Dynamics/NagumoTangency.lean
watched_files:
- Chemlib/Dynamics/NagumoTangency.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W12-NagumoTangency-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Dynamics.NagumoTangency.modelAssumptions_nonempty
```

### `SA-M4-W12-BatteryThermodynamics-v1` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

Upstream narrative review & caveats: [`SA-M4-W12-BatteryThermodynamics-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w12-batterythermodynamics-v2)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v1
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W12-BatteryThermodynamics-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
- Chemlib.Electrochemistry.BatteryThermodynamics.model_realizable
```

### `SA-M4-W14-StarkEffect-v1` (Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean)

Upstream narrative review & caveats: [`SA-M4-W14-StarkEffect-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w14-starkeffect-v2)

```yaml
record_id: SA-M4-W14-StarkEffect-v1
audit_kind: catalog_entry
entry_id: M4-W14-StarkEffect
module: Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W14-StarkEffect-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.modelAssumptions_nonempty
```

### `SA-M4-W15-TemkinIsotherm-v1` (Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean)

Upstream narrative review & caveats: [`SA-M4-W15-TemkinIsotherm-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w15-temkinisotherm-v2)

```yaml
record_id: SA-M4-W15-TemkinIsotherm-v1
audit_kind: catalog_entry
entry_id: M4-W15-TemkinIsotherm
module: Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
watched_files:
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W15-TemkinIsotherm-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.modelAssumptions_nonempty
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

### `SA-M4-W15-MarsVanKrevelen-v1` (Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean)

Upstream narrative review & caveats: [`SA-M4-W15-MarsVanKrevelen-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w15-marsvankrevelen-v2)

```yaml
record_id: SA-M4-W15-MarsVanKrevelen-v1
audit_kind: catalog_entry
entry_id: M4-W15-MarsVanKrevelen
module: Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W15-MarsVanKrevelen-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W15-MetalDispersion-v1` (Chemlib/SurfaceAndCatalysis/MetalDispersion.lean)

Upstream narrative review & caveats: [`SA-M4-W15-MetalDispersion-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w15-metaldispersion-v2)

```yaml
record_id: SA-M4-W15-MetalDispersion-v1
audit_kind: catalog_entry
entry_id: M4-W15-MetalDispersion
module: Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W15-MetalDispersion-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
- Chemlib.SurfaceAndCatalysis.MetalDispersion.modelAssumptions_nonempty
```

### `SA-M4-W15-WymanLinkage-v1` (Chemlib/Biochemistry/WymanLinkage.lean)

Upstream narrative review & caveats: [`SA-M4-W15-WymanLinkage-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w15-wymanlinkage-v2)

```yaml
record_id: SA-M4-W15-WymanLinkage-v1
audit_kind: catalog_entry
entry_id: M4-W15-WymanLinkage
module: Chemlib/Biochemistry/WymanLinkage.lean
watched_files:
- Chemlib/Biochemistry/WymanLinkage.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W15-WymanLinkage-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W15-MotzkinTransposition-v1` (Chemlib/Foundations/MotzkinTransposition.lean)

Upstream narrative review & caveats: [`SA-M4-W15-MotzkinTransposition-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w15-motzkintransposition-v2)

```yaml
record_id: SA-M4-W15-MotzkinTransposition-v1
audit_kind: catalog_entry
entry_id: M4-W15-MotzkinTransposition
module: Chemlib/Foundations/MotzkinTransposition.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/MotzkinTransposition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W15-MotzkinTransposition-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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
- Chemlib.Foundations.MotzkinTransposition.modelAssumptions_satisfiable
- Chemlib.Foundations.MotzkinTransposition.closed_cone_separation
- Chemlib.Foundations.MotzkinTransposition.cone_separation
- Chemlib.Foundations.MotzkinTransposition.relative_interior_iff
- Chemlib.Foundations.MotzkinTransposition.strict_farkas_relative_interior
```

### `SA-M4-W16-FowlerGuggenheim-v1` (Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean)

Upstream narrative review & caveats: [`SA-M4-W16-FowlerGuggenheim-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w16-fowlerguggenheim-v2)

```yaml
record_id: SA-M4-W16-FowlerGuggenheim-v1
audit_kind: catalog_entry
entry_id: M4-W16-FowlerGuggenheim
module: Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W16-FowlerGuggenheim-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.modelAssumptions_nonempty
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

### `SA-M4-W16-EyringTST-v1` (Chemlib/SurfaceAndCatalysis/EyringTST.lean)

Upstream narrative review & caveats: [`SA-M4-W16-EyringTST-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w16-eyringtst-v2)

```yaml
record_id: SA-M4-W16-EyringTST-v1
audit_kind: catalog_entry
entry_id: M4-W16-EyringTST
module: Chemlib/SurfaceAndCatalysis/EyringTST.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W16-EyringTST-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EyringTST.quasiEquilibrium_partitionRatio
- Chemlib.SurfaceAndCatalysis.EyringTST.oscillatorPartition_eq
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
- Chemlib.SurfaceAndCatalysis.EyringTST.modelAssumptions_nonempty_witness
```

### `SA-M4-W16-TransitionStateTheory-v1` (Chemlib/Kinetics/TransitionStateTheory.lean)

Upstream narrative review & caveats: [`SA-M4-W16-TransitionStateTheory-v3`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w16-transitionstatetheory-v3)

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v1
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: Chemlib/Kinetics/TransitionStateTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W16-TransitionStateTheory-v3
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M4-W16-KineticIsotopeEffect-v1` (Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean)

Upstream narrative review & caveats: [`SA-M4-W16-KineticIsotopeEffect-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m4-w16-kineticisotopeeffect-v2)

```yaml
record_id: SA-M4-W16-KineticIsotopeEffect-v1
audit_kind: catalog_entry
entry_id: M4-W16-KineticIsotopeEffect
module: Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M4-W16-KineticIsotopeEffect-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.modelAssumptions_nonempty
```

### `SA-M5-W19-PerturbationSeries-v1` (Chemlib/QuantumChemistry/PerturbationSeries.lean)

Upstream narrative review & caveats: [`SA-M5-W19-PerturbationSeries-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-perturbationseries-v2)

```yaml
record_id: SA-M5-W19-PerturbationSeries-v1
audit_kind: catalog_entry
entry_id: M5-W19-PerturbationSeries
module: Chemlib/QuantumChemistry/PerturbationSeries.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-PerturbationSeries-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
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
```

### `SA-M5-W19-BrillouinTheorem-v1` (Chemlib/QuantumChemistry/BrillouinTheorem.lean)

Upstream narrative review & caveats: [`SA-M5-W19-BrillouinTheorem-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-brillouintheorem-v2)

```yaml
record_id: SA-M5-W19-BrillouinTheorem-v1
audit_kind: catalog_entry
entry_id: M5-W19-BrillouinTheorem
module: Chemlib/QuantumChemistry/BrillouinTheorem.lean
watched_files:
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-BrillouinTheorem-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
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
- Chemlib.QuantumChemistry.BrillouinTheorem.modelAssumptions_nonempty
```

### `SA-M5-W19-BubbleDewPoint-v1` (Chemlib/ChemicalEngineering/BubbleDewPoint.lean)

Upstream narrative review & caveats: [`SA-M5-W19-BubbleDewPoint-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-bubbledewpoint-v2)

```yaml
record_id: SA-M5-W19-BubbleDewPoint-v1
audit_kind: catalog_entry
entry_id: M5-W19-BubbleDewPoint
module: Chemlib/ChemicalEngineering/BubbleDewPoint.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-BubbleDewPoint-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- Chemlib.ChemicalEngineering.BubbleDewPoint.raoult_of_equilibrium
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
```

### `SA-M5-W19-DetailedBalance-v1` (Chemlib/Dynamics/DetailedBalance.lean)

Upstream narrative review & caveats: [`SA-M5-W19-DetailedBalance-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-detailedbalance-v2)

```yaml
record_id: SA-M5-W19-DetailedBalance-v1
audit_kind: catalog_entry
entry_id: M5-W19-DetailedBalance
module: Chemlib/Dynamics/DetailedBalance.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-DetailedBalance-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W19-IsingChain-v1` (Chemlib/StatisticalMechanics/IsingChain.lean)

Upstream narrative review & caveats: [`SA-M5-W19-IsingChain-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-isingchain-v2)

```yaml
record_id: SA-M5-W19-IsingChain-v1
audit_kind: catalog_entry
entry_id: M5-W19-IsingChain
module: Chemlib/StatisticalMechanics/IsingChain.lean
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-IsingChain-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W19-AdjacencySpectrum-v1` (Chemlib/Structure/AdjacencySpectrum.lean)

Upstream narrative review & caveats: [`SA-M5-W19-AdjacencySpectrum-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-adjacencyspectrum-v2)

```yaml
record_id: SA-M5-W19-AdjacencySpectrum-v1
audit_kind: catalog_entry
entry_id: M5-W19-AdjacencySpectrum
module: Chemlib/Structure/AdjacencySpectrum.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-AdjacencySpectrum-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W19-SymmetricMonoidalNetworks-v1` (Chemlib/Composition/SymmetricMonoidalNetworks.lean)

Upstream narrative review & caveats: [`SA-M5-W19-SymmetricMonoidalNetworks-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-symmetricmonoidalnetworks-v2)

```yaml
record_id: SA-M5-W19-SymmetricMonoidalNetworks-v1
audit_kind: catalog_entry
entry_id: M5-W19-SymmetricMonoidalNetworks
module: Chemlib/Composition/SymmetricMonoidalNetworks.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-SymmetricMonoidalNetworks-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W19-PlaceInvariants-v1` (Chemlib/Composition/PlaceInvariants.lean)

Upstream narrative review & caveats: [`SA-M5-W19-PlaceInvariants-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-placeinvariants-v2)

```yaml
record_id: SA-M5-W19-PlaceInvariants-v1
audit_kind: catalog_entry
entry_id: M5-W19-PlaceInvariants
module: Chemlib/Composition/PlaceInvariants.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/PlaceInvariants.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-PlaceInvariants-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 14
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
- Chemlib.Composition.PlaceInvariants.modelAssumptions_bridge
- Chemlib.Composition.PlaceInvariants.modelAssumptions_nonempty
```

### `SA-M5-W19-ReversibleFirstOrder-v1` (Chemlib/Kinetics/ReversibleFirstOrder.lean)

Upstream narrative review & caveats: [`SA-M5-W19-ReversibleFirstOrder-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w19-reversiblefirstorder-v2)

```yaml
record_id: SA-M5-W19-ReversibleFirstOrder-v1
audit_kind: catalog_entry
entry_id: M5-W19-ReversibleFirstOrder
module: Chemlib/Kinetics/ReversibleFirstOrder.lean
watched_files:
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W19-ReversibleFirstOrder-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W20-GibbsHelmholtz-v1` (Chemlib/Thermodynamics/GibbsHelmholtz.lean)

Upstream narrative review & caveats: [`SA-M5-W20-GibbsHelmholtz-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w20-gibbshelmholtz-v2)

```yaml
record_id: SA-M5-W20-GibbsHelmholtz-v1
audit_kind: catalog_entry
entry_id: M5-W20-GibbsHelmholtz
module: Chemlib/Thermodynamics/GibbsHelmholtz.lean
watched_files:
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W20-GibbsHelmholtz-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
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

### `SA-M5-W20-TInvariants-v1` (Chemlib/Composition/TInvariants.lean)

Upstream narrative review & caveats: [`SA-M5-W20-TInvariants-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w20-tinvariants-v2)

```yaml
record_id: SA-M5-W20-TInvariants-v1
audit_kind: catalog_entry
entry_id: M5-W20-TInvariants
module: Chemlib/Composition/TInvariants.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/TInvariants.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W20-TInvariants-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W20-GaussianIntegrals-v1` (Chemlib/QuantumChemistry/GaussianIntegrals.lean)

Upstream narrative review & caveats: [`SA-M5-W20-GaussianIntegrals-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w20-gaussianintegrals-v2)

```yaml
record_id: SA-M5-W20-GaussianIntegrals-v1
audit_kind: catalog_entry
entry_id: M5-W20-GaussianIntegrals
module: Chemlib/QuantumChemistry/GaussianIntegrals.lean
watched_files:
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W20-GaussianIntegrals-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 26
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
```

### `SA-M5-W21-TermSymbols-v1` (Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean)

Upstream narrative review & caveats: [`SA-M5-W21-TermSymbols-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w21-termsymbols-v2)

```yaml
record_id: SA-M5-W21-TermSymbols-v1
audit_kind: catalog_entry
entry_id: M5-W21-TermSymbols
module: Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W21-TermSymbols-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W21-FluorescenceAnisotropy-v1` (Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean)

Upstream narrative review & caveats: [`SA-M5-W21-FluorescenceAnisotropy-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w21-fluorescenceanisotropy-v2)

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v1
audit_kind: catalog_entry
entry_id: M5-W21-FluorescenceAnisotropy
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W21-FluorescenceAnisotropy-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 25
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
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_bridge
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_nonempty
```

### `SA-M5-W25-ThermalDesorption-v1` (Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean)

Upstream narrative review & caveats: [`SA-M5-W25-ThermalDesorption-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w25-thermaldesorption-v2)

```yaml
record_id: SA-M5-W25-ThermalDesorption-v1
audit_kind: catalog_entry
entry_id: M5-W25-ThermalDesorption
module: Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W25-ThermalDesorption-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 40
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
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

### `SA-M5-W26-ChemicalEquilibrium-v1` (Chemlib/Thermodynamics/ChemicalEquilibrium.lean)

Upstream narrative review & caveats: [`SA-M5-W26-ChemicalEquilibrium-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w26-chemicalequilibrium-v2)

```yaml
record_id: SA-M5-W26-ChemicalEquilibrium-v1
audit_kind: catalog_entry
entry_id: M5-W26-ChemicalEquilibrium
module: Chemlib/Thermodynamics/ChemicalEquilibrium.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W26-ChemicalEquilibrium-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 32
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
```

### `SA-M5-W26-SachsTheorem-v1` (Chemlib/Structure/SachsTheorem.lean)

Upstream narrative review & caveats: [`SA-M5-W26-SachsTheorem-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w26-sachstheorem-v2)

```yaml
record_id: SA-M5-W26-SachsTheorem-v1
audit_kind: catalog_entry
entry_id: M5-W26-SachsTheorem
module: Chemlib/Structure/SachsTheorem.lean
watched_files:
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/SachsTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W26-SachsTheorem-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W27-EquilibriumFromKinetics-v1` (Chemlib/Kinetics/EquilibriumFromKinetics.lean)

Upstream narrative review & caveats: [`SA-M5-W27-EquilibriumFromKinetics-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w27-equilibriumfromkinetics-v2)

```yaml
record_id: SA-M5-W27-EquilibriumFromKinetics-v1
audit_kind: catalog_entry
entry_id: M5-W27-EquilibriumFromKinetics
module: Chemlib/Kinetics/EquilibriumFromKinetics.lean
watched_files:
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W27-EquilibriumFromKinetics-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W27-FlashCalculation-v1` (Chemlib/ChemicalEngineering/FlashCalculation.lean)

Upstream narrative review & caveats: [`SA-M5-W27-FlashCalculation-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w27-flashcalculation-v2)

```yaml
record_id: SA-M5-W27-FlashCalculation-v1
audit_kind: catalog_entry
entry_id: M5-W27-FlashCalculation
module: Chemlib/ChemicalEngineering/FlashCalculation.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/FlashCalculation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W27-FlashCalculation-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W28-RelaxationStability-v1` (Chemlib/Kinetics/RelaxationStability.lean)

Upstream narrative review & caveats: [`SA-M5-W28-RelaxationStability-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w28-relaxationstability-v2)

```yaml
record_id: SA-M5-W28-RelaxationStability-v1
audit_kind: catalog_entry
entry_id: M5-W28-RelaxationStability
module: Chemlib/Kinetics/RelaxationStability.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W28-RelaxationStability-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W33-DetailedBalance-v1` (Chemlib/Kinetics/DetailedBalance.lean)

Upstream narrative review & caveats: [`SA-M5-W33-DetailedBalance-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w33-detailedbalance-v2)

```yaml
record_id: SA-M5-W33-DetailedBalance-v1
audit_kind: catalog_entry
entry_id: M5-W33-DetailedBalance
module: Chemlib/Kinetics/DetailedBalance.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W33-DetailedBalance-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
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
```

### `SA-M5-W34-VanTHoffEquation-v1` (Chemlib/Thermodynamics/VanTHoffEquation.lean)

Upstream narrative review & caveats: [`SA-M5-W34-VanTHoffEquation-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w34-vanthoffequation-v2)

```yaml
record_id: SA-M5-W34-VanTHoffEquation-v1
audit_kind: catalog_entry
entry_id: M5-W34-VanTHoffEquation
module: Chemlib/Thermodynamics/VanTHoffEquation.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W34-VanTHoffEquation-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W34-ClapeyronEquation-v1` (Chemlib/Thermodynamics/ClapeyronEquation.lean)

Upstream narrative review & caveats: [`SA-M5-W34-ClapeyronEquation-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-m5-w34-clapeyronequation-v2)

```yaml
record_id: SA-M5-W34-ClapeyronEquation-v1
audit_kind: catalog_entry
entry_id: M5-W34-ClapeyronEquation
module: Chemlib/Thermodynamics/ClapeyronEquation.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-M5-W34-ClapeyronEquation-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

### `SA-INFRA-Premises-v1` (Chemlib/Foundations/Premises.lean)

Upstream narrative review & caveats: [`SA-INFRA-Premises-v2`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/SEMANTIC_AUDIT.md#sa-infra-premises-v2)

```yaml
record_id: SA-INFRA-Premises-v1
audit_kind: infrastructure_module
entry_id: null
module: Chemlib/Foundations/Premises.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
audited_commit: 696e092a6e8635726713ac25f0e589c747c655e6
origin_repo: FormalChem/FormalChem
origin_record_id: SA-INFRA-Premises-v2
origin_commit: a6f0e4470e54b9083764becb2a1c4a9040cddfb7
scope: delta_linter_and_docstring_refresh
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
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

## Active Audit Records (`v0.5.1`)

### `SA-CORE-META-01-v2` (Chemlib/Meta/Status.lean)

```yaml
record_id: SA-CORE-META-01-v2
audit_kind: catalog_entry
entry_id: CORE-META-01
module: Chemlib/Meta/Status.lean
watched_files:
- Chemlib/Meta/Status.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-META-01-v1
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

### `SA-CORE-FOUND-01-v2` (Chemlib/Foundations/Units.lean)

```yaml
record_id: SA-CORE-FOUND-01-v2
audit_kind: catalog_entry
entry_id: CORE-FOUND-01
module: Chemlib/Foundations/Units.lean
watched_files:
- Chemlib/Foundations/Units.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-01-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 25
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
```

### `SA-CORE-FOUND-02-v1` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v1
audit_kind: catalog_entry
entry_id: CORE-FOUND-02
module: Chemlib/Foundations/DimensionalLaws.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: full_dual_blind_semantic_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 10
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_nonempty
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_bridge
```

### `SA-M1-Network-v2` (Chemlib/Kinetics/Network.lean)

```yaml
record_id: SA-M1-Network-v2
audit_kind: catalog_entry
entry_id: M1-Network
module: Chemlib/Kinetics/Network.lean
watched_files:
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M1-Network-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M1-MassAction-v2` (Chemlib/Kinetics/MassAction.lean)

```yaml
record_id: SA-M1-MassAction-v2
audit_kind: catalog_entry
entry_id: M1-MassAction
module: Chemlib/Kinetics/MassAction.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-MassAction-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
- Chemlib.Kinetics.ReactionNetwork.sum_laplacian
- Chemlib.Kinetics.ReactionNetwork.massActionVF_eq_sum
- Chemlib.Kinetics.ReactionNetwork.massActionVF_apply
- Chemlib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
```

### `SA-M1-Simplex-v2` (Chemlib/SurfaceAndCatalysis/Simplex.lean)

```yaml
record_id: SA-M1-Simplex-v2
audit_kind: catalog_entry
entry_id: M1-Simplex
module: Chemlib/SurfaceAndCatalysis/Simplex.lean
watched_files:
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-Simplex-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 5
audited_declarations:
- Chemlib.SurfaceAndCatalysis.dropVacancy_withVacancy
- Chemlib.SurfaceAndCatalysis.withVacancy_dropVacancy
- Chemlib.SurfaceAndCatalysis.sum_withVacancy
- Chemlib.SurfaceAndCatalysis.withVacancy_closed_iff
- Chemlib.SurfaceAndCatalysis.withVacancy_open_iff
```

### `SA-M1-ButlerVolmer-v2` (Chemlib/Electrochemistry/ButlerVolmer.lean)

```yaml
record_id: SA-M1-ButlerVolmer-v2
audit_kind: catalog_entry
entry_id: M1-ButlerVolmer
module: Chemlib/Electrochemistry/ButlerVolmer.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-ButlerVolmer-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 10
audited_declarations:
- Chemlib.Electrochemistry.bvForward_pos
- Chemlib.Electrochemistry.bvReverse_pos
- Chemlib.Electrochemistry.bv_ratio
- Chemlib.Electrochemistry.bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_strictMono
- Chemlib.Electrochemistry.hasDerivAt_bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_anodic_rel_error
- Chemlib.Electrochemistry.modelAssumptions_bridge
- Chemlib.Electrochemistry.modelAssumptions_nonempty
```

### `SA-M1-Flow-v2` (Chemlib/Dynamics/Flow.lean)

```yaml
record_id: SA-M1-Flow-v2
audit_kind: catalog_entry
entry_id: M1-Flow
module: Chemlib/Dynamics/Flow.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-Flow-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 2
audited_declarations:
- Chemlib.Dynamics.isGlobalForwardSolution_iff_ici
- Chemlib.Dynamics.hornJacksonEnergy_nonneg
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-A3-v1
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M2-Stoichiometry-v1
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M2-Farkas-v1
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M2-LegendreStability-v1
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M2-GibbsDuhem-v1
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M2-GibbsPhaseRule-v1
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

### `SA-M3-AcidBase-v2` (Chemlib/AnalyticalChemistry/AcidBase.lean)

```yaml
record_id: SA-M3-AcidBase-v2
audit_kind: catalog_entry
entry_id: M3-AcidBase
module: Chemlib/AnalyticalChemistry/AcidBase.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-AcidBase-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M3-Chromatography-v1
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

### `SA-M3-FloryHuggins-v2` (Chemlib/PolymerAndSoftMatter/FloryHuggins.lean)

```yaml
record_id: SA-M3-FloryHuggins-v2
audit_kind: catalog_entry
entry_id: M3-FloryHuggins
module: Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-FloryHuggins-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-Marcus-v1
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

### `SA-M3-Reactors-v2` (Chemlib/ChemicalEngineering/Reactors.lean)

```yaml
record_id: SA-M3-Reactors-v2
audit_kind: catalog_entry
entry_id: M3-Reactors
module: Chemlib/ChemicalEngineering/Reactors.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-Reactors-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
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
```

### `SA-M3-Transport-v2` (Chemlib/ChemicalEngineering/Transport.lean)

```yaml
record_id: SA-M3-Transport-v2
audit_kind: catalog_entry
entry_id: M3-Transport
module: Chemlib/ChemicalEngineering/Transport.lean
watched_files:
- Chemlib/ChemicalEngineering/Transport.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-Transport-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 12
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
```

### `SA-M3-DecayChains-v2` (Chemlib/NuclearAndRadiochemistry/DecayChains.lean)

```yaml
record_id: SA-M3-DecayChains-v2
audit_kind: catalog_entry
entry_id: M3-DecayChains
module: Chemlib/NuclearAndRadiochemistry/DecayChains.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-DecayChains-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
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
```

### `SA-M3-IsotopeAndStability-v2` (Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean)

```yaml
record_id: SA-M3-IsotopeAndStability-v2
audit_kind: catalog_entry
entry_id: M3-IsotopeAndStability
module: Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-IsotopeAndStability-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M3-MolecularGraph-v2` (Chemlib/Structure/MolecularGraph.lean)

```yaml
record_id: SA-M3-MolecularGraph-v2
audit_kind: catalog_entry
entry_id: M3-MolecularGraph
module: Chemlib/Structure/MolecularGraph.lean
watched_files:
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-MolecularGraph-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 11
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-VariationalPrinciple-v1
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

### `SA-M3-BoltzmannGibbs-v2` (Chemlib/StatisticalMechanics/BoltzmannGibbs.lean)

```yaml
record_id: SA-M3-BoltzmannGibbs-v2
audit_kind: catalog_entry
entry_id: M3-BoltzmannGibbs
module: Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
watched_files:
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-BoltzmannGibbs-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 18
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
```

### `SA-M3-IdealGasAndEnsembles-v2` (Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean)

```yaml
record_id: SA-M3-IdealGasAndEnsembles-v2
audit_kind: catalog_entry
entry_id: M3-IdealGasAndEnsembles
module: Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
watched_files:
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-IdealGasAndEnsembles-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 11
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
```

### `SA-M4-W1-IdealSolutionMixing-v2` (Chemlib/Thermodynamics/IdealSolutionMixing.lean)

```yaml
record_id: SA-M4-W1-IdealSolutionMixing-v2
audit_kind: catalog_entry
entry_id: M4-W1-IdealSolutionMixing
module: Chemlib/Thermodynamics/IdealSolutionMixing.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-IdealSolutionMixing-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 26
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
- Chemlib.Thermodynamics.IdealSolutionMixing.modelAssumptions_nonempty
```

### `SA-M4-W1-ArrheniusLaw-v2` (Chemlib/Kinetics/ArrheniusLaw.lean)

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v2
audit_kind: catalog_entry
entry_id: M4-W1-ArrheniusLaw
module: Chemlib/Kinetics/ArrheniusLaw.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W1-ArrheniusLaw-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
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
- Chemlib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
```

### `SA-M4-W1-SpinHalf-v2` (Chemlib/QuantumChemistry/SpinHalf.lean)

```yaml
record_id: SA-M4-W1-SpinHalf-v2
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: Chemlib/QuantumChemistry/SpinHalf.lean
watched_files:
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W1-SpinHalf-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

### `SA-M4-W1-Equipartition-v2` (Chemlib/StatisticalMechanics/Equipartition.lean)

```yaml
record_id: SA-M4-W1-Equipartition-v2
audit_kind: catalog_entry
entry_id: M4-W1-Equipartition
module: Chemlib/StatisticalMechanics/Equipartition.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W1-Equipartition-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.StatisticalMechanics.Equipartition.modelAssumptions_nonempty
```

### `SA-M4-W1-LangmuirIsotherm-v2` (Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean)

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v2
audit_kind: catalog_entry
entry_id: M4-W1-LangmuirIsotherm
module: Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-LangmuirIsotherm-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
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
```

### `SA-M4-W1-NernstEquation-v2` (Chemlib/Electrochemistry/NernstEquation.lean)

```yaml
record_id: SA-M4-W1-NernstEquation-v2
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-NernstEquation-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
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
```

### `SA-M4-W1-StokesEinstein-v2` (Chemlib/PolymerAndSoftMatter/StokesEinstein.lean)

```yaml
record_id: SA-M4-W1-StokesEinstein-v2
audit_kind: catalog_entry
entry_id: M4-W1-StokesEinstein
module: Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W1-StokesEinstein-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W1-HeatExchangerLMTD-v2` (Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean)

```yaml
record_id: SA-M4-W1-HeatExchangerLMTD-v2
audit_kind: catalog_entry
entry_id: M4-W1-HeatExchangerLMTD
module: Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
watched_files:
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-HeatExchangerLMTD-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 24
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
- Chemlib.ChemicalEngineering.HeatExchangerLMTD.modelAssumptions_nonempty
```

### `SA-M4-W2-BurnsideOrbits-v2` (Chemlib/Structure/BurnsideOrbits.lean)

```yaml
record_id: SA-M4-W2-BurnsideOrbits-v2
audit_kind: catalog_entry
entry_id: M4-W2-BurnsideOrbits
module: Chemlib/Structure/BurnsideOrbits.lean
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W2-BurnsideOrbits-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Structure.BurnsideOrbits.modelAssumptions_nonempty
```

### `SA-M4-W2-HammettEquation-v2` (Chemlib/OrganicAndInorganic/HammettEquation.lean)

```yaml
record_id: SA-M4-W2-HammettEquation-v2
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: Chemlib/OrganicAndInorganic/HammettEquation.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W2-HammettEquation-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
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
- Chemlib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
- Chemlib.OrganicAndInorganic.HammettEquation.nontrivial_modelAssumptions_witness
```

### `SA-M4-W2-RotationalSpectrum-v2` (Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean)

```yaml
record_id: SA-M4-W2-RotationalSpectrum-v2
audit_kind: catalog_entry
entry_id: M4-W2-RotationalSpectrum
module: Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W2-RotationalSpectrum-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.modelAssumptions_nonempty
```

### `SA-M4-W2-RadiocarbonDating-v2` (Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean)

```yaml
record_id: SA-M4-W2-RadiocarbonDating-v2
audit_kind: catalog_entry
entry_id: M4-W2-RadiocarbonDating
module: Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W2-RadiocarbonDating-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.modelAssumptions_nonempty
```

### `SA-M4-W2-JensenConvexity-v2` (Chemlib/Foundations/JensenConvexity.lean)

```yaml
record_id: SA-M4-W2-JensenConvexity-v2
audit_kind: catalog_entry
entry_id: M4-W2-JensenConvexity
module: Chemlib/Foundations/JensenConvexity.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W2-JensenConvexity-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.JensenConvexity.modelAssumptions_nonempty
```

### `SA-M4-W2-LogisticGrowth-v2` (Chemlib/Dynamics/LogisticGrowth.lean)

```yaml
record_id: SA-M4-W2-LogisticGrowth-v2
audit_kind: catalog_entry
entry_id: M4-W2-LogisticGrowth
module: Chemlib/Dynamics/LogisticGrowth.lean
watched_files:
- Chemlib/Dynamics/LogisticGrowth.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W2-LogisticGrowth-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Dynamics.LogisticGrowth.modelAssumptions_nonempty
```

### `SA-M4-W3-LeverRule-v2` (Chemlib/Thermodynamics/LeverRule.lean)

```yaml
record_id: SA-M4-W3-LeverRule-v2
audit_kind: catalog_entry
entry_id: M4-W3-LeverRule
module: Chemlib/Thermodynamics/LeverRule.lean
watched_files:
- Chemlib/Thermodynamics/LeverRule.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W3-LeverRule-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Thermodynamics.LeverRule.modelAssumptions_nonempty
```

### `SA-M4-W3-CollisionTheory-v2` (Chemlib/Kinetics/CollisionTheory.lean)

```yaml
record_id: SA-M4-W3-CollisionTheory-v2
audit_kind: catalog_entry
entry_id: M4-W3-CollisionTheory
module: Chemlib/Kinetics/CollisionTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W3-CollisionTheory-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Kinetics.CollisionTheory.modelAssumptions_nonempty
```

### `SA-M4-W3-TafelKinetics-v2` (Chemlib/Electrochemistry/TafelKinetics.lean)

```yaml
record_id: SA-M4-W3-TafelKinetics-v2
audit_kind: catalog_entry
entry_id: M4-W3-TafelKinetics
module: Chemlib/Electrochemistry/TafelKinetics.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-TafelKinetics-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_eq_forward_scaled
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_pos
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_ratio_tendsto_one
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
- Chemlib.Electrochemistry.TafelKinetics.netAnodicCurrent_eq_bvCurrent
- Chemlib.Electrochemistry.TafelKinetics.modelAssumptions_nonempty
```

### `SA-M4-W3-DeterminantExpansion-v2` (Chemlib/QuantumChemistry/DeterminantExpansion.lean)

```yaml
record_id: SA-M4-W3-DeterminantExpansion-v2
audit_kind: catalog_entry
entry_id: M4-W3-DeterminantExpansion
module: Chemlib/QuantumChemistry/DeterminantExpansion.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-DeterminantExpansion-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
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
- Chemlib.QuantumChemistry.DeterminantExpansion.modelAssumptions_bridge
- Chemlib.QuantumChemistry.DeterminantExpansion.modelAssumptions_nonempty
```

### `SA-M4-W3-StoichiometricMonoid-v2` (Chemlib/Composition/StoichiometricMonoid.lean)

```yaml
record_id: SA-M4-W3-StoichiometricMonoid-v2
audit_kind: catalog_entry
entry_id: M4-W3-StoichiometricMonoid
module: Chemlib/Composition/StoichiometricMonoid.lean
watched_files:
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-StoichiometricMonoid-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Composition.StoichiometricMonoid.modelAssumptions_nonempty
```

### `SA-M4-W3-CompetitiveLangmuir-v2` (Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean)

```yaml
record_id: SA-M4-W3-CompetitiveLangmuir-v2
audit_kind: catalog_entry
entry_id: M4-W3-CompetitiveLangmuir
module: Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-CompetitiveLangmuir-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.modelAssumptions_nonempty
```

### `SA-Electrochemistry-TafelIdentifiability-v2` (Chemlib/Electrochemistry/TafelIdentifiability)

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v2
audit_kind: catalog_entry
entry_id: Electrochemistry-TafelIdentifiability
module: Chemlib/Electrochemistry/TafelIdentifiability
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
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
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-Electrochemistry-TafelIdentifiability-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_faithful
verdict: verified_with_caveats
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

### `SA-M4-W5-FickDiffusion-v2` (Chemlib/ChemicalEngineering/FickDiffusion.lean)

```yaml
record_id: SA-M4-W5-FickDiffusion-v2
audit_kind: catalog_entry
entry_id: M4-W5-FickDiffusion
module: Chemlib/ChemicalEngineering/FickDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-FickDiffusion-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
```

### `SA-M4-W5-HenryLaw-v2` (Chemlib/ChemicalEngineering/HenryLaw.lean)

```yaml
record_id: SA-M4-W5-HenryLaw-v2
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: Chemlib/ChemicalEngineering/HenryLaw.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-HenryLaw-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W5-PetriNet-v2` (Chemlib/Composition/PetriNet.lean)

```yaml
record_id: SA-M4-W5-PetriNet-v2
audit_kind: catalog_entry
entry_id: M4-W5-PetriNet
module: Chemlib/Composition/PetriNet.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-PetriNet-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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
- Chemlib.Composition.PetriNet.modelAssumptions_nonempty
- Chemlib.Composition.PetriNet.nontrivial_modelAssumptions_witness
```

### `SA-M4-W5-WiringDiagrams-v2` (Chemlib/Composition/WiringDiagrams.lean)

```yaml
record_id: SA-M4-W5-WiringDiagrams-v2
audit_kind: catalog_entry
entry_id: M4-W5-WiringDiagrams
module: Chemlib/Composition/WiringDiagrams.lean
watched_files:
- Chemlib/Composition/WiringDiagrams.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W5-WiringDiagrams-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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
- Chemlib.Composition.WiringDiagrams.modelAssumptions_nonempty
```

### `SA-M4-W5-FirstIntegrals-v2` (Chemlib/Dynamics/FirstIntegrals.lean)

```yaml
record_id: SA-M4-W5-FirstIntegrals-v2
audit_kind: catalog_entry
entry_id: M4-W5-FirstIntegrals
module: Chemlib/Dynamics/FirstIntegrals.lean
watched_files:
- Chemlib/Dynamics/FirstIntegrals.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W5-FirstIntegrals-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Dynamics.FirstIntegrals.modelAssumptions_nonempty
```

### `SA-M4-W5-LinearSystems-v2` (Chemlib/Dynamics/LinearSystems.lean)

```yaml
record_id: SA-M4-W5-LinearSystems-v2
audit_kind: catalog_entry
entry_id: M4-W5-LinearSystems
module: Chemlib/Dynamics/LinearSystems.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-LinearSystems-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Dynamics.LinearSystems.modelAssumptions_nonempty
```

### `SA-M4-W5-ScalarFlows-v2` (Chemlib/Dynamics/ScalarFlows.lean)

```yaml
record_id: SA-M4-W5-ScalarFlows-v2
audit_kind: catalog_entry
entry_id: M4-W5-ScalarFlows
module: Chemlib/Dynamics/ScalarFlows.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-ScalarFlows-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Dynamics.ScalarFlows.modelAssumptions_nonempty
```

### `SA-M4-W5-ElectrochemicalPotential-v2` (Chemlib/Electrochemistry/ElectrochemicalPotential.lean)

```yaml
record_id: SA-M4-W5-ElectrochemicalPotential-v2
audit_kind: catalog_entry
entry_id: M4-W5-ElectrochemicalPotential
module: Chemlib/Electrochemistry/ElectrochemicalPotential.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W5-ElectrochemicalPotential-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.ElectrochemicalPotential.modelAssumptions_nonempty
```

### `SA-M4-W5-FirstOrderRateLaws-v2` (Chemlib/Kinetics/FirstOrderRateLaws.lean)

```yaml
record_id: SA-M4-W5-FirstOrderRateLaws-v2
audit_kind: catalog_entry
entry_id: M4-W5-FirstOrderRateLaws
module: Chemlib/Kinetics/FirstOrderRateLaws.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-FirstOrderRateLaws-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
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
- Chemlib.Kinetics.FirstOrderRateLaws.modelAssumptions_nonempty
```

### `SA-M4-W5-DulongPetit-v2` (Chemlib/MaterialsAndSolidState/DulongPetit.lean)

```yaml
record_id: SA-M4-W5-DulongPetit-v2
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: Chemlib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-DulongPetit-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

### `SA-M4-W5-AngularMomentum-v2` (Chemlib/QuantumChemistry/AngularMomentum.lean)

```yaml
record_id: SA-M4-W5-AngularMomentum-v2
audit_kind: catalog_entry
entry_id: M4-W5-AngularMomentum
module: Chemlib/QuantumChemistry/AngularMomentum.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-AngularMomentum-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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
- Chemlib.QuantumChemistry.AngularMomentum.modelAssumptions_nonempty
```

### `SA-M4-W5-SlaterDeterminant-v2` (Chemlib/QuantumChemistry/SlaterDeterminant.lean)

```yaml
record_id: SA-M4-W5-SlaterDeterminant-v2
audit_kind: catalog_entry
entry_id: M4-W5-SlaterDeterminant
module: Chemlib/QuantumChemistry/SlaterDeterminant.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-SlaterDeterminant-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.QuantumChemistry.SlaterDeterminant.modelAssumptions_nonempty
```

### `SA-M4-W5-KoopmansIonization-v2` (Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean)

```yaml
record_id: SA-M4-W5-KoopmansIonization-v2
audit_kind: catalog_entry
entry_id: M4-W5-KoopmansIonization
module: Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W5-KoopmansIonization-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W5-MicrocanonicalEnsemble-v2` (Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean)

```yaml
record_id: SA-M4-W5-MicrocanonicalEnsemble-v2
audit_kind: catalog_entry
entry_id: M4-W5-MicrocanonicalEnsemble
module: Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
watched_files:
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W5-MicrocanonicalEnsemble-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W5-DegreeSequences-v2` (Chemlib/Structure/DegreeSequences.lean)

```yaml
record_id: SA-M4-W5-DegreeSequences-v2
audit_kind: catalog_entry
entry_id: M4-W5-DegreeSequences
module: Chemlib/Structure/DegreeSequences.lean
watched_files:
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-DegreeSequences-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Structure.DegreeSequences.modelAssumptions_nonempty
```

### `SA-M4-W5-ArrheniusLaw-v2` (Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean)

```yaml
record_id: SA-M4-W5-ArrheniusLaw-v2
audit_kind: catalog_entry
entry_id: M4-W5-ArrheniusLaw
module: Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-ArrheniusLaw-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.modelAssumptions_nonempty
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-MaxwellRelations-v1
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

### `SA-M4-W7-LatticeClosureIteration-v2` (Chemlib/Foundations/LatticeClosureIteration.lean)

```yaml
record_id: SA-M4-W7-LatticeClosureIteration-v2
audit_kind: catalog_entry
entry_id: M4-W7-LatticeClosureIteration
module: Chemlib/Foundations/LatticeClosureIteration.lean
watched_files:
- Chemlib/Foundations/LatticeClosureIteration.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W7-LatticeClosureIteration-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.LatticeClosureIteration.modelAssumptions_nonempty
```

### `SA-M4-W7-RadiationAttenuation-v2` (Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean)

```yaml
record_id: SA-M4-W7-RadiationAttenuation-v2
audit_kind: catalog_entry
entry_id: M4-W7-RadiationAttenuation
module: Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W7-RadiationAttenuation-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.modelAssumptions_nonempty
```

### `SA-M4-W6-RandomWalkDiffusion-v2` (Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean)

```yaml
record_id: SA-M4-W6-RandomWalkDiffusion-v2
audit_kind: catalog_entry
entry_id: M4-W6-RandomWalkDiffusion
module: Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
watched_files:
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W6-RandomWalkDiffusion-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.StatisticalMechanics.RandomWalkDiffusion.modelAssumptions_nonempty
```

### `SA-M4-W10-RadiativeForcing-v2` (Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean)

```yaml
record_id: SA-M4-W10-RadiativeForcing-v2
audit_kind: catalog_entry
entry_id: M4-W10-RadiativeForcing
module: Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-RadiativeForcing-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M4-W10-DiffusionControlled-v2` (Chemlib/Kinetics/DiffusionControlled.lean)

```yaml
record_id: SA-M4-W10-DiffusionControlled-v2
audit_kind: catalog_entry
entry_id: M4-W10-DiffusionControlled
module: Chemlib/Kinetics/DiffusionControlled.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-DiffusionControlled-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Kinetics.DiffusionControlled.modelAssumptions_nonempty
```

### `SA-M4-W10-AvramiKinetics-v2` (Chemlib/MaterialsAndSolidState/AvramiKinetics.lean)

```yaml
record_id: SA-M4-W10-AvramiKinetics-v2
audit_kind: catalog_entry
entry_id: M4-W10-AvramiKinetics
module: Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-AvramiKinetics-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W10-BornLandeLattice-v2` (Chemlib/MaterialsAndSolidState/BornLandeLattice.lean)

```yaml
record_id: SA-M4-W10-BornLandeLattice-v2
audit_kind: catalog_entry
entry_id: M4-W10-BornLandeLattice
module: Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
watched_files:
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-BornLandeLattice-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.MaterialsAndSolidState.BornLandeLattice.modelAssumptions_nonempty
```

### `SA-M4-W8-CarbocationHyperconjugationStability-v2` (Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean)

```yaml
record_id: SA-M4-W8-CarbocationHyperconjugationStability-v2
audit_kind: catalog_entry
entry_id: M4-W8-CarbocationHyperconjugationStability
module: Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean
watched_files:
- Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W8-CarbocationHyperconjugationStability-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.modelAssumptions_nonempty
```

### `SA-M4-W10-OsmoticVirial-v2` (Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean)

```yaml
record_id: SA-M4-W10-OsmoticVirial-v2
audit_kind: catalog_entry
entry_id: M4-W10-OsmoticVirial
module: Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-OsmoticVirial-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W10-WettingCapillarity-v2` (Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean)

```yaml
record_id: SA-M4-W10-WettingCapillarity-v2
audit_kind: catalog_entry
entry_id: M4-W10-WettingCapillarity
module: Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-WettingCapillarity-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.PolymerAndSoftMatter.WettingCapillarity.modelAssumptions_nonempty
```

### `SA-M4-W10-CatalyticCycle-v2` (Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean)

```yaml
record_id: SA-M4-W10-CatalyticCycle-v2
audit_kind: catalog_entry
entry_id: M4-W10-CatalyticCycle
module: Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-CatalyticCycle-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.CatalyticCycle.modelAssumptions_nonempty
```

### `SA-M4-W10-EleyRideal-v2` (Chemlib/SurfaceAndCatalysis/EleyRideal.lean)

```yaml
record_id: SA-M4-W10-EleyRideal-v2
audit_kind: catalog_entry
entry_id: M4-W10-EleyRideal
module: Chemlib/SurfaceAndCatalysis/EleyRideal.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-EleyRideal-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EleyRideal.rate_eq
- Chemlib.SurfaceAndCatalysis.EleyRideal.impact_rate_of_site_balance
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
- Chemlib.SurfaceAndCatalysis.EleyRideal.modelAssumptions_nonempty
```

### `SA-M4-W9-OpenNetworks-v2` (Chemlib/Composition/OpenNetworks.lean)

```yaml
record_id: SA-M4-W9-OpenNetworks-v2
audit_kind: catalog_entry
entry_id: M4-W9-OpenNetworks
module: Chemlib/Composition/OpenNetworks.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-OpenNetworks-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.Composition.OpenNetworks.modelAssumptions_nonempty
```

### `SA-M4-W9-DebyeHuckelActivity-v2` (Chemlib/Electrochemistry/DebyeHuckelActivity.lean)

```yaml
record_id: SA-M4-W9-DebyeHuckelActivity-v2
audit_kind: catalog_entry
entry_id: M4-W9-DebyeHuckelActivity
module: Chemlib/Electrochemistry/DebyeHuckelActivity.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-DebyeHuckelActivity-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.DebyeHuckelActivity.modelAssumptions_nonempty
```

### `SA-M4-W13-PhaseBoundaryClapeyron-v2` (Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean)

```yaml
record_id: SA-M4-W13-PhaseBoundaryClapeyron-v2
audit_kind: catalog_entry
entry_id: M4-W13-PhaseBoundaryClapeyron
module: Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W13-PhaseBoundaryClapeyron-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.twoPhase_degreesOfFreedom
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.chemicalPotential_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_tangent
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_enthalpy_jump
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.zero_volume_jump_forces_zero_entropy_jump
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clapeyron_entropy_slope
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clapeyron_enthalpy_slope
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.pressure_slope_pos_iff
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_pressure_strictMonoOn
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.idealVapour_volume_jump
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.idealVapour_log_slope_finiteLiquid
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_pressure_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_log_hasDerivAt
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_two_temperatures
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_realizable
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_nonempty
```

### `SA-M4-W9-CourantFischer-v2` (Chemlib/Foundations/CourantFischer.lean)

```yaml
record_id: SA-M4-W9-CourantFischer-v2
audit_kind: catalog_entry
entry_id: M4-W9-CourantFischer
module: Chemlib/Foundations/CourantFischer.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W9-CourantFischer-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Foundations.CourantFischer.modelAssumptions_nonempty
```

### `SA-M4-W9-MatrixTree-v2` (Chemlib/Foundations/MatrixTree.lean)

```yaml
record_id: SA-M4-W9-MatrixTree-v2
audit_kind: catalog_entry
entry_id: M4-W9-MatrixTree
module: Chemlib/Foundations/MatrixTree.lean
watched_files:
- Chemlib/Foundations/MatrixTree.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-MatrixTree-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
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
- Chemlib.Foundations.MatrixTree.modelAssumptions_nonempty
- Chemlib.Foundations.MatrixTree.nontrivial_modelAssumptions_witness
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W9-PerronFrobenius-v1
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

### `SA-M4-W9-EinsteinHeatCapacity-v2` (Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean)

```yaml
record_id: SA-M4-W9-EinsteinHeatCapacity-v2
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinHeatCapacity
module: Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinHeatCapacity-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W9-FreelyJointedChain-v1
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

### `SA-M4-W9-EinsteinCoefficients-v2` (Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean)

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v2
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinCoefficients
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinCoefficients-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
```

### `SA-M4-W9-VibrationalNormalModes-v2` (Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean)

```yaml
record_id: SA-M4-W9-VibrationalNormalModes-v2
audit_kind: catalog_entry
entry_id: M4-W9-VibrationalNormalModes
module: Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-VibrationalNormalModes-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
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
```

### `SA-M4-W9-ActivityCoefficients-v2` (Chemlib/Thermodynamics/ActivityCoefficients.lean)

```yaml
record_id: SA-M4-W9-ActivityCoefficients-v2
audit_kind: catalog_entry
entry_id: M4-W9-ActivityCoefficients
module: Chemlib/Thermodynamics/ActivityCoefficients.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-ActivityCoefficients-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
```

### `SA-M4-W11-SolventExtractionDistribution-v2` (Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean)

```yaml
record_id: SA-M4-W11-SolventExtractionDistribution-v2
audit_kind: catalog_entry
entry_id: M4-W11-SolventExtractionDistribution
module: Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W11-SolventExtractionDistribution-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W11-ProteinLigandBindingAdair-v2` (Chemlib/Biochemistry/ProteinLigandBindingAdair.lean)

```yaml
record_id: SA-M4-W11-ProteinLigandBindingAdair-v2
audit_kind: catalog_entry
entry_id: M4-W11-ProteinLigandBindingAdair
module: Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W11-ProteinLigandBindingAdair-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
```

### `SA-M4-W12-ImplicitSolvationContinuum-v2` (Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean)

```yaml
record_id: SA-M4-W12-ImplicitSolvationContinuum-v2
audit_kind: catalog_entry
entry_id: M4-W12-ImplicitSolvationContinuum
module: Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W12-ImplicitSolvationContinuum-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.modelAssumptions_nonempty
```

### `SA-M4-W12-NudgedElasticBand-v2` (Chemlib/ComputationalChemistry/NudgedElasticBand.lean)

```yaml
record_id: SA-M4-W12-NudgedElasticBand-v2
audit_kind: catalog_entry
entry_id: M4-W12-NudgedElasticBand
module: Chemlib/ComputationalChemistry/NudgedElasticBand.lean
watched_files:
- Chemlib/ComputationalChemistry/NudgedElasticBand.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W12-NudgedElasticBand-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.ComputationalChemistry.NudgedElasticBand.modelAssumptions_nonempty
```

### `SA-M4-W12-QMMMEnergyPartitioning-v2` (Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean)

```yaml
record_id: SA-M4-W12-QMMMEnergyPartitioning-v2
audit_kind: catalog_entry
entry_id: M4-W12-QMMMEnergyPartitioning
module: Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
watched_files:
- Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W12-QMMMEnergyPartitioning-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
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
- Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.modelAssumptions_nonempty
```

### `SA-M4-W12-NagumoTangency-v2` (Chemlib/Dynamics/NagumoTangency.lean)

```yaml
record_id: SA-M4-W12-NagumoTangency-v2
audit_kind: catalog_entry
entry_id: M4-W12-NagumoTangency
module: Chemlib/Dynamics/NagumoTangency.lean
watched_files:
- Chemlib/Dynamics/NagumoTangency.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W12-NagumoTangency-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.Dynamics.NagumoTangency.modelAssumptions_nonempty
```

### `SA-M4-W12-BatteryThermodynamics-v2` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v2
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W12-BatteryThermodynamics-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
- Chemlib.Electrochemistry.BatteryThermodynamics.model_realizable
```

### `SA-M4-W14-StarkEffect-v2` (Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean)

```yaml
record_id: SA-M4-W14-StarkEffect-v2
audit_kind: catalog_entry
entry_id: M4-W14-StarkEffect
module: Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W14-StarkEffect-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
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
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.modelAssumptions_nonempty
```

### `SA-M4-W15-TemkinIsotherm-v2` (Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean)

```yaml
record_id: SA-M4-W15-TemkinIsotherm-v2
audit_kind: catalog_entry
entry_id: M4-W15-TemkinIsotherm
module: Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-TemkinIsotherm-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.modelAssumptions_nonempty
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

### `SA-M4-W15-MarsVanKrevelen-v2` (Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean)

```yaml
record_id: SA-M4-W15-MarsVanKrevelen-v2
audit_kind: catalog_entry
entry_id: M4-W15-MarsVanKrevelen
module: Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-MarsVanKrevelen-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W15-MetalDispersion-v2` (Chemlib/SurfaceAndCatalysis/MetalDispersion.lean)

```yaml
record_id: SA-M4-W15-MetalDispersion-v2
audit_kind: catalog_entry
entry_id: M4-W15-MetalDispersion
module: Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-MetalDispersion-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
- Chemlib.SurfaceAndCatalysis.MetalDispersion.modelAssumptions_nonempty
```

### `SA-M4-W15-WymanLinkage-v2` (Chemlib/Biochemistry/WymanLinkage.lean)

```yaml
record_id: SA-M4-W15-WymanLinkage-v2
audit_kind: catalog_entry
entry_id: M4-W15-WymanLinkage
module: Chemlib/Biochemistry/WymanLinkage.lean
watched_files:
- Chemlib/Biochemistry/WymanLinkage.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W15-WymanLinkage-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M4-W15-MotzkinTransposition-v2` (Chemlib/Foundations/MotzkinTransposition.lean)

```yaml
record_id: SA-M4-W15-MotzkinTransposition-v2
audit_kind: catalog_entry
entry_id: M4-W15-MotzkinTransposition
module: Chemlib/Foundations/MotzkinTransposition.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/MotzkinTransposition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-MotzkinTransposition-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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
- Chemlib.Foundations.MotzkinTransposition.modelAssumptions_satisfiable
- Chemlib.Foundations.MotzkinTransposition.closed_cone_separation
- Chemlib.Foundations.MotzkinTransposition.cone_separation
- Chemlib.Foundations.MotzkinTransposition.relative_interior_iff
- Chemlib.Foundations.MotzkinTransposition.strict_farkas_relative_interior
```

### `SA-M4-W16-FowlerGuggenheim-v2` (Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean)

```yaml
record_id: SA-M4-W16-FowlerGuggenheim-v2
audit_kind: catalog_entry
entry_id: M4-W16-FowlerGuggenheim
module: Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-FowlerGuggenheim-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.modelAssumptions_nonempty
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

### `SA-M4-W16-EyringTST-v2` (Chemlib/SurfaceAndCatalysis/EyringTST.lean)

```yaml
record_id: SA-M4-W16-EyringTST-v2
audit_kind: catalog_entry
entry_id: M4-W16-EyringTST
module: Chemlib/SurfaceAndCatalysis/EyringTST.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-EyringTST-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- Chemlib.SurfaceAndCatalysis.EyringTST.quasiEquilibrium_partitionRatio
- Chemlib.SurfaceAndCatalysis.EyringTST.oscillatorPartition_eq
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
- Chemlib.SurfaceAndCatalysis.EyringTST.modelAssumptions_nonempty_witness
```

### `SA-M4-W16-TransitionStateTheory-v2` (Chemlib/Kinetics/TransitionStateTheory.lean)

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v2
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: Chemlib/Kinetics/TransitionStateTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M4-W16-TransitionStateTheory-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M4-W16-KineticIsotopeEffect-v2` (Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean)

```yaml
record_id: SA-M4-W16-KineticIsotopeEffect-v2
audit_kind: catalog_entry
entry_id: M4-W16-KineticIsotopeEffect
module: Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-KineticIsotopeEffect-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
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
- Chemlib.OrganicAndInorganic.KineticIsotopeEffect.modelAssumptions_nonempty
```

### `SA-M5-W19-PerturbationSeries-v2` (Chemlib/QuantumChemistry/PerturbationSeries.lean)

```yaml
record_id: SA-M5-W19-PerturbationSeries-v2
audit_kind: catalog_entry
entry_id: M5-W19-PerturbationSeries
module: Chemlib/QuantumChemistry/PerturbationSeries.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-PerturbationSeries-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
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
```

### `SA-M5-W19-BrillouinTheorem-v2` (Chemlib/QuantumChemistry/BrillouinTheorem.lean)

```yaml
record_id: SA-M5-W19-BrillouinTheorem-v2
audit_kind: catalog_entry
entry_id: M5-W19-BrillouinTheorem
module: Chemlib/QuantumChemistry/BrillouinTheorem.lean
watched_files:
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-BrillouinTheorem-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 19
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
```

### `SA-M5-W19-BubbleDewPoint-v2` (Chemlib/ChemicalEngineering/BubbleDewPoint.lean)

```yaml
record_id: SA-M5-W19-BubbleDewPoint-v2
audit_kind: catalog_entry
entry_id: M5-W19-BubbleDewPoint
module: Chemlib/ChemicalEngineering/BubbleDewPoint.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-BubbleDewPoint-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- Chemlib.ChemicalEngineering.BubbleDewPoint.raoult_of_equilibrium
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
```

### `SA-M5-W19-DetailedBalance-v2` (Chemlib/Dynamics/DetailedBalance.lean)

```yaml
record_id: SA-M5-W19-DetailedBalance-v2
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
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-DetailedBalance-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W19-IsingChain-v2` (Chemlib/StatisticalMechanics/IsingChain.lean)

```yaml
record_id: SA-M5-W19-IsingChain-v2
audit_kind: catalog_entry
entry_id: M5-W19-IsingChain
module: Chemlib/StatisticalMechanics/IsingChain.lean
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M5-W19-IsingChain-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W19-AdjacencySpectrum-v2` (Chemlib/Structure/AdjacencySpectrum.lean)

```yaml
record_id: SA-M5-W19-AdjacencySpectrum-v2
audit_kind: catalog_entry
entry_id: M5-W19-AdjacencySpectrum
module: Chemlib/Structure/AdjacencySpectrum.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-AdjacencySpectrum-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W19-SymmetricMonoidalNetworks-v2` (Chemlib/Composition/SymmetricMonoidalNetworks.lean)

```yaml
record_id: SA-M5-W19-SymmetricMonoidalNetworks-v2
audit_kind: catalog_entry
entry_id: M5-W19-SymmetricMonoidalNetworks
module: Chemlib/Composition/SymmetricMonoidalNetworks.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- Chemlib/Foundations/Stoichiometry.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-SymmetricMonoidalNetworks-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W19-PlaceInvariants-v2` (Chemlib/Composition/PlaceInvariants.lean)

```yaml
record_id: SA-M5-W19-PlaceInvariants-v2
audit_kind: catalog_entry
entry_id: M5-W19-PlaceInvariants
module: Chemlib/Composition/PlaceInvariants.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/PlaceInvariants.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-PlaceInvariants-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 14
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
- Chemlib.Composition.PlaceInvariants.modelAssumptions_bridge
- Chemlib.Composition.PlaceInvariants.modelAssumptions_nonempty
```

### `SA-M5-W19-ReversibleFirstOrder-v2` (Chemlib/Kinetics/ReversibleFirstOrder.lean)

```yaml
record_id: SA-M5-W19-ReversibleFirstOrder-v2
audit_kind: catalog_entry
entry_id: M5-W19-ReversibleFirstOrder
module: Chemlib/Kinetics/ReversibleFirstOrder.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-ReversibleFirstOrder-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W20-GibbsHelmholtz-v1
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

### `SA-M5-W20-TInvariants-v2` (Chemlib/Composition/TInvariants.lean)

```yaml
record_id: SA-M5-W20-TInvariants-v2
audit_kind: catalog_entry
entry_id: M5-W20-TInvariants
module: Chemlib/Composition/TInvariants.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/TInvariants.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W20-TInvariants-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W20-GaussianIntegrals-v2` (Chemlib/QuantumChemistry/GaussianIntegrals.lean)

```yaml
record_id: SA-M5-W20-GaussianIntegrals-v2
audit_kind: catalog_entry
entry_id: M5-W20-GaussianIntegrals
module: Chemlib/QuantumChemistry/GaussianIntegrals.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W20-GaussianIntegrals-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 26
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
```

### `SA-M5-W21-TermSymbols-v2` (Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean)

```yaml
record_id: SA-M5-W21-TermSymbols-v2
audit_kind: catalog_entry
entry_id: M5-W21-TermSymbols
module: Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_transitive_watch_and_config_refresh
derived_status: fresh
supersedes: SA-M5-W21-TermSymbols-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W21-FluorescenceAnisotropy-v2` (Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean)

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v2
audit_kind: catalog_entry
entry_id: M5-W21-FluorescenceAnisotropy
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W21-FluorescenceAnisotropy-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 25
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
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_bridge
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_nonempty
```

### `SA-M5-W25-ThermalDesorption-v2` (Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean)

```yaml
record_id: SA-M5-W25-ThermalDesorption-v2
audit_kind: catalog_entry
entry_id: M5-W25-ThermalDesorption
module: Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W25-ThermalDesorption-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 40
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
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

### `SA-M5-W26-ChemicalEquilibrium-v2` (Chemlib/Thermodynamics/ChemicalEquilibrium.lean)

```yaml
record_id: SA-M5-W26-ChemicalEquilibrium-v2
audit_kind: catalog_entry
entry_id: M5-W26-ChemicalEquilibrium
module: Chemlib/Thermodynamics/ChemicalEquilibrium.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W26-ChemicalEquilibrium-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 32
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
```

### `SA-M5-W26-SachsTheorem-v2` (Chemlib/Structure/SachsTheorem.lean)

```yaml
record_id: SA-M5-W26-SachsTheorem-v2
audit_kind: catalog_entry
entry_id: M5-W26-SachsTheorem
module: Chemlib/Structure/SachsTheorem.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W26-SachsTheorem-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W27-EquilibriumFromKinetics-v2` (Chemlib/Kinetics/EquilibriumFromKinetics.lean)

```yaml
record_id: SA-M5-W27-EquilibriumFromKinetics-v2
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
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W27-EquilibriumFromKinetics-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W27-FlashCalculation-v2` (Chemlib/ChemicalEngineering/FlashCalculation.lean)

```yaml
record_id: SA-M5-W27-FlashCalculation-v2
audit_kind: catalog_entry
entry_id: M5-W27-FlashCalculation
module: Chemlib/ChemicalEngineering/FlashCalculation.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/FlashCalculation.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W27-FlashCalculation-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W28-RelaxationStability-v2` (Chemlib/Kinetics/RelaxationStability.lean)

```yaml
record_id: SA-M5-W28-RelaxationStability-v2
audit_kind: catalog_entry
entry_id: M5-W28-RelaxationStability
module: Chemlib/Kinetics/RelaxationStability.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W28-RelaxationStability-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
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

### `SA-M5-W33-DetailedBalance-v2` (Chemlib/Kinetics/DetailedBalance.lean)

```yaml
record_id: SA-M5-W33-DetailedBalance-v2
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
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W33-DetailedBalance-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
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
```

### `SA-M5-W34-VanTHoffEquation-v2` (Chemlib/Thermodynamics/VanTHoffEquation.lean)

```yaml
record_id: SA-M5-W34-VanTHoffEquation-v2
audit_kind: catalog_entry
entry_id: M5-W34-VanTHoffEquation
module: Chemlib/Thermodynamics/VanTHoffEquation.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W34-VanTHoffEquation-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M5-W34-ClapeyronEquation-v2` (Chemlib/Thermodynamics/ClapeyronEquation.lean)

```yaml
record_id: SA-M5-W34-ClapeyronEquation-v2
audit_kind: catalog_entry
entry_id: M5-W34-ClapeyronEquation
module: Chemlib/Thermodynamics/ClapeyronEquation.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W34-ClapeyronEquation-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-INFRA-Premises-v2` (Chemlib/Foundations/Premises.lean)

```yaml
record_id: SA-INFRA-Premises-v2
audit_kind: infrastructure_module
entry_id: null
module: Chemlib/Foundations/Premises.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 55797e8d14f6775218459b287dc2f26d9a8145dd
scope: v051_hardening_dual_blind_audit
derived_status: fresh
supersedes: SA-INFRA-Premises-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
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

### `SA-M6-W1-ChemicalPotential-v1` (Chemlib/Thermodynamics/ChemicalPotential.lean)

```yaml
record_id: SA-M6-W1-ChemicalPotential-v1
audit_kind: catalog_entry
entry_id: M6-W1-ChemicalPotential
module: Chemlib/Thermodynamics/ChemicalPotential.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_faithful
verdict: verified_with_caveats
caveats:
- log_partitionConstant and partitionConstant_pos are unconditional in R and T, relying on Lean division-by-zero totalization at R * T = 0; physical activity-ratio recovery requires R * T != 0.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 13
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
```

### `SA-M6-W1-InterfaceKinetics-v1` (Chemlib/Electrochemistry/InterfaceKinetics.lean)

```yaml
record_id: SA-M6-W1-InterfaceKinetics-v1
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
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Barrier-to-rate identities omit explicit R * T != 0 hypotheses and rely on Lean totalized division outside the positive-parameter regime documented in ModelAssumptions.
- The Marcus reduction models single-level outer-sphere self-exchange with equal-curvature parabolas (yielding alpha = 1/2 at eta = 0), rather than metallic-electrode Marcus-Hush-Chidsey DOS integration.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 15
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
```

### `SA-M6-W1-Occupancy-v1` (Chemlib/SurfaceAndCatalysis/Occupancy.lean)

```yaml
record_id: SA-M6-W1-Occupancy-v1
audit_kind: catalog_entry
entry_id: M6-W1-Occupancy
module: Chemlib/SurfaceAndCatalysis/Occupancy.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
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

### `SA-M4-W5-HenryLaw-v3` (Chemlib/ChemicalEngineering/HenryLaw.lean)

```yaml
record_id: SA-M4-W5-HenryLaw-v3
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: Chemlib/ChemicalEngineering/HenryLaw.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-HenryLaw-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_faithful
verdict: verified_with_caveats
caveats:
- ModelAssumptions.liquid_model fixes the liquid activity to the mole fraction (unit activity coefficient), so modelAssumptions_bridge captures only the ideal-dilute Henry limit; finite nonideality enters via infinite_dilution_limit.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 16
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
```

### `SA-M4-W1-IdealSolutionMixing-v3` (Chemlib/Thermodynamics/IdealSolutionMixing.lean)

```yaml
record_id: SA-M4-W1-IdealSolutionMixing-v3
audit_kind: catalog_entry
entry_id: M4-W1-IdealSolutionMixing
module: Chemlib/Thermodynamics/IdealSolutionMixing.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-IdealSolutionMixing-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 26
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
- Chemlib.Thermodynamics.IdealSolutionMixing.modelAssumptions_nonempty
```

### `SA-M4-W1-NernstEquation-v3` (Chemlib/Electrochemistry/NernstEquation.lean)

```yaml
record_id: SA-M4-W1-NernstEquation-v3
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-NernstEquation-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_faithful
verdict: verified_with_caveats
caveats:
- Several algebraic and derivative Nernst identities omit explicit positivity hypotheses on n, F, R, or T and rely on Lean totalized division when n * F = 0 or R * T = 0; physical positivity is enforced in ModelAssumptions and explicitly-hypothesized theorems.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 23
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
```

### `SA-M1-ButlerVolmer-v3` (Chemlib/Electrochemistry/ButlerVolmer.lean)

```yaml
record_id: SA-M1-ButlerVolmer-v3
audit_kind: catalog_entry
entry_id: M1-ButlerVolmer
module: Chemlib/Electrochemistry/ButlerVolmer.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-ButlerVolmer-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 10
audited_declarations:
- Chemlib.Electrochemistry.bvForward_pos
- Chemlib.Electrochemistry.bvReverse_pos
- Chemlib.Electrochemistry.bv_ratio
- Chemlib.Electrochemistry.bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_strictMono
- Chemlib.Electrochemistry.hasDerivAt_bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_anodic_rel_error
- Chemlib.Electrochemistry.modelAssumptions_bridge
- Chemlib.Electrochemistry.modelAssumptions_nonempty
```

### `SA-M4-W3-TafelKinetics-v3` (Chemlib/Electrochemistry/TafelKinetics.lean)

```yaml
record_id: SA-M4-W3-TafelKinetics-v3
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
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-TafelKinetics-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.TafelKinetics.modelAssumptions_nonempty
```

### `SA-M4-W5-FickDiffusion-v3` (Chemlib/ChemicalEngineering/FickDiffusion.lean)

```yaml
record_id: SA-M4-W5-FickDiffusion-v3
audit_kind: catalog_entry
entry_id: M4-W5-FickDiffusion
module: Chemlib/ChemicalEngineering/FickDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-FickDiffusion-v2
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
```

### `SA-M5-W19-BubbleDewPoint-v3` (Chemlib/ChemicalEngineering/BubbleDewPoint.lean)

```yaml
record_id: SA-M5-W19-BubbleDewPoint-v3
audit_kind: catalog_entry
entry_id: M5-W19-BubbleDewPoint
module: Chemlib/ChemicalEngineering/BubbleDewPoint.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-BubbleDewPoint-v2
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

### `SA-M3-Transport-v3` (Chemlib/ChemicalEngineering/Transport.lean)

```yaml
record_id: SA-M3-Transport-v3
audit_kind: catalog_entry
entry_id: M3-Transport
module: Chemlib/ChemicalEngineering/Transport.lean
watched_files:
- Chemlib/ChemicalEngineering/Transport.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-Transport-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- IsSphereReactionDiffusion starts from the reduced 1D equation D u'' = k u on u(r) = r c(r) with u(0) = 0 and averages r * (k * u r) over [0, R], rather than deriving the reduced ODE from the 3D spherical radial Laplacian.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 20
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
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-Reactors-v2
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

### `SA-M4-W10-EleyRideal-v3` (Chemlib/SurfaceAndCatalysis/EleyRideal.lean)

```yaml
record_id: SA-M4-W10-EleyRideal-v3
audit_kind: catalog_entry
entry_id: M4-W10-EleyRideal
module: Chemlib/SurfaceAndCatalysis/EleyRideal.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-EleyRideal-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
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

### `SA-M5-W27-FlashCalculation-v3` (Chemlib/ChemicalEngineering/FlashCalculation.lean)

```yaml
record_id: SA-M5-W27-FlashCalculation-v3
audit_kind: catalog_entry
entry_id: M5-W27-FlashCalculation
module: Chemlib/ChemicalEngineering/FlashCalculation.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/FlashCalculation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W27-FlashCalculation-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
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

### `SA-M4-W9-ActivityCoefficients-v3` (Chemlib/Thermodynamics/ActivityCoefficients.lean)

```yaml
record_id: SA-M4-W9-ActivityCoefficients-v3
audit_kind: catalog_entry
entry_id: M4-W9-ActivityCoefficients
module: Chemlib/Thermodynamics/ActivityCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-ActivityCoefficients-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- modelAssumptions_nonempty instantiates ModelAssumptions with the trivial ideal excess Gibbs energy G = 0 on univ, and FitsExcess has no standalone non-ideal realizability witness outside the separate symmetric Margules theorems.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 16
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
```

### `SA-Electrochemistry-TafelIdentifiability-v3` (Chemlib/Electrochemistry/TafelIdentifiability)

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v3
audit_kind: catalog_entry
entry_id: Electrochemistry-TafelIdentifiability
module: Chemlib/Electrochemistry/TafelIdentifiability
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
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
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-Electrochemistry-TafelIdentifiability-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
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

### `SA-M4-W12-BatteryThermodynamics-v3` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v3
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W12-BatteryThermodynamics-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 15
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
- Chemlib.Electrochemistry.BatteryThermodynamics.model_realizable
```

### `SA-CORE-FOUND-02-v2` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v2
audit_kind: catalog_entry
entry_id: CORE-FOUND-02
module: Chemlib/Foundations/DimensionalLaws.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 227f785a99e89010b3534714ac56c4e817fce788
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-02-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_faithful
verdict: verified_with_caveats
caveats:
- thermalPotential_div_eq_nernstSlope and nernst_eq omit explicit positivity hypotheses (T > 0, n != 0, Q > 0), relying on Lean totalized division and Real.log zero-extension outside the physical domain.
provenance:
  independent_of_author: true
  review_commit: 227f785a99e89010b3534714ac56c4e817fce788
audited_declarations_count: 10
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_nonempty
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_bridge
```

### `SA-M6-W2-StoichCore-v1` (Chemlib/Kinetics/StoichCore.lean)

```yaml
record_id: SA-M6-W2-StoichCore-v1
audit_kind: catalog_entry
entry_id: M6-W2-StoichCore
module: Chemlib/Kinetics/StoichCore.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed isothermal reaction network with no external reservoir or electron exchange (PEmpty reservoirs and zero electron stoichiometry in toOpenStoich).
- Ideal mass-action kinetics on the strictly positive orthant with dimensionless concentrations acting as ideal activities (a_i = x_i) and chemical potentials in thermal-energy units (R * T = 1).
- Channel detailed balance and a compatible potential mu0 are explicit hypotheses for local detailed balance and Wegscheider identities; parallel-channel aggregation can mask individual channel imbalances.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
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

### `SA-M5-W27-EquilibriumFromKinetics-v3` (Chemlib/Kinetics/EquilibriumFromKinetics.lean)

```yaml
record_id: SA-M5-W27-EquilibriumFromKinetics-v3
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
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W27-EquilibriumFromKinetics-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Elementary mass-action steps at fixed temperature with strictly positive forward and reverse rate coefficients; non-elementary composite mechanisms and activity-coefficient corrections are excluded.
- Dimensionless concentrations relative to the standard state act as ideal activities, and the kinetic standard Gibbs energy is inferred from rate ratios.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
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

### `SA-M5-W33-DetailedBalance-v3` (Chemlib/Kinetics/DetailedBalance.lean)

```yaml
record_id: SA-M5-W33-DetailedBalance-v3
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
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W33-DetailedBalance-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed isothermal deterministic mass-action dynamics with strictly positive dimensionless concentrations acting as ideal activities and fixed rate pairs.
- Per-channel detailed balance (Balanced) is strictly stronger than summed complex-pair balance when parallel channels share endpoints; cycle criteria span the finite stoichiometric cycle space.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 19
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
```

### `SA-M4-W5-ElectrochemicalPotential-v3` (Chemlib/Electrochemistry/ElectrochemicalPotential.lean)

```yaml
record_id: SA-M4-W5-ElectrochemicalPotential-v3
audit_kind: catalog_entry
entry_id: M4-W5-ElectrochemicalPotential
module: Chemlib/Electrochemistry/ElectrochemicalPotential.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-ElectrochemicalPotential-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isothermal bulk-phase local equilibrium for one exchangeable ionic species with ideal-solution chemical potentials mu = mu0 + R * T * log(a) sharing a common standard potential mu0 across phases.
- Excludes interfacial space charge, electrical double-layer structure, distinct solvent standard states, and multi-ion electroneutrality coupling; z != 0 is required to fix the Galvani drop.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 18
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
```

### `SA-M4-W9-DebyeHuckelActivity-v3` (Chemlib/Electrochemistry/DebyeHuckelActivity.lean)

```yaml
record_id: SA-M4-W9-DebyeHuckelActivity-v3
audit_kind: catalog_entry
entry_id: M4-W9-DebyeHuckelActivity
module: Chemlib/Electrochemistry/DebyeHuckelActivity.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-DebyeHuckelActivity-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Linearized spherical Poisson-Boltzmann continuum dielectric model for a point charge valid only in the dilute limiting-law regime, excluding excluded ion volume, ion pairing, dielectric saturation, and nonlinear near-field behavior without enforcing a numerical ionic-strength cutoff.
- IsLinearizedSphericalPB postulates the 1D radial reduction u(r) = r * psi(r), u'' = k^2 * u, with point-source boundary condition u(0) = q / (4 * pi * eps) and decay at infinity; the reversible charging integral holds k fixed during test-ion charging.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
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
- Chemlib.Electrochemistry.DebyeHuckelActivity.modelAssumptions_nonempty
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_mul_charge_sq_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_sq_eq_pb_screening
- Chemlib.Electrochemistry.DebyeHuckelActivity.screenedPotential_isLinearizedSphericalPB
- Chemlib.Electrochemistry.DebyeHuckelActivity.linearizedSphericalPB_unique
- Chemlib.Electrochemistry.DebyeHuckelActivity.isLinearizedSphericalPB_witness
```

### `SA-M4-W2-RotationalSpectrum-v3` (Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean)

```yaml
record_id: SA-M4-W2-RotationalSpectrum-v3
audit_kind: catalog_entry
entry_id: M4-W2-RotationalSpectrum
module: Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W2-RotationalSpectrum-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-constant rigid linear rotor Hamiltonian H = B * L^2 in hbar = 1 units, excluding centrifugal distortion, rovibrational coupling, symmetric or asymmetric top structure, and internal rotation.
- The Delta J = +/- 1 selection rule is supplied externally rather than derived from dipole matrix elements, and lineIntensity is a degeneracy-weighted Boltzmann population proxy omitting dipole and frequency factors.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 20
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
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.modelAssumptions_nonempty
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_hamiltonian_eigenvalue
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_degeneracy
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.rigidRotor_transition_energy
- Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.isRigidRotorMultiplet_witness
```

### `SA-M4-W9-EinsteinCoefficients-v3` (Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean)

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v3
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinCoefficients
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinCoefficients-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Sharp isolated two-level transition with temperature-independent frequency and Einstein coefficients in an isotropic equilibrium radiation field, omitting line broadening, optical coherence, multi-level cascades, and refractive-index effects.
- Takes the classical vacuum cavity mode density 8 * pi * nu^2 / c^3 as an external input rather than deriving it from Maxwell boundary conditions, and sets the harmonic-mode energy origin at the ground state.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 20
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
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.harmonicModePartition_eq
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.harmonicModeMeanOccupation_eq
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity_eq_modeDensity_mul_meanOccupation
- Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.equilibrium_of_boltzmann_and_harmonicMode
```

### `SA-CORE-FOUND-02-v3` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v3
audit_kind: catalog_entry
entry_id: CORE-FOUND-02
module: Chemlib/Foundations/DimensionalLaws.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-02-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes coherent SI units and wraps idealized scalar models (ideal gas law, fixed-temperature first-order decay, constant-barrier Arrhenius rate, and dimensionless-quotient Nernst equation).
- thermalPotential_div_eq_nernstSlope and nernst_eq omit explicit positivity hypotheses (T > 0, n != 0, Q > 0), relying on Lean totalized division and Real.log zero-extension outside the physical domain.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 10
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_nonempty
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_bridge
```

### `SA-M4-W1-NernstEquation-v4` (Chemlib/Electrochemistry/NernstEquation.lean)

```yaml
record_id: SA-M4-W1-NernstEquation-v4
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-NernstEquation-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isothermal reversible electrochemical cell at zero net current with ideal-solution activities referenced to unit activity and equal electron chemical potential in both metallic leads.
- Excludes kinetic overpotentials, liquid-junction potentials, ohmic drop, and non-ideal activity coefficients, with no numerical ionic-strength or current-density threshold.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 23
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
```

### `SA-M4-W3-TafelKinetics-v4` (Chemlib/Electrochemistry/TafelKinetics.lean)

```yaml
record_id: SA-M4-W3-TafelKinetics-v4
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
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-TafelKinetics-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-step one-electron Butler-Volmer kinetics with constant transfer coefficient 0 < alpha < 1 and positive exchange current i_0; the affine Tafel law holds asymptotically at large anodic overpotential.
- Excludes mass-transport limitations, multistep rate-determining shifts, porous-electrode dispersion, and surface coverage effects.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.TafelKinetics.modelAssumptions_nonempty
```

### `SA-M4-W12-BatteryThermodynamics-v4` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v4
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W12-BatteryThermodynamics-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isobaric, fixed-composition reversible electrochemical cell at open circuit or quasi-static equilibrium with molar reversible work n * F * E, excluding irreversible polarization heat, side reactions, hysteresis, and coupled composition drift.
- Host insertion voltage identities assume a differentiable single-variable host free energy evaluated at an interior local minimum.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 15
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
- Chemlib.Electrochemistry.BatteryThermodynamics.model_realizable
```

### `SA-M6-W1-InterfaceKinetics-v2` (Chemlib/Electrochemistry/InterfaceKinetics.lean)

```yaml
record_id: SA-M6-W1-InterfaceKinetics-v2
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
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W1-InterfaceKinetics-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single charge-transfer step with shared prefactor and equilibrium barrier, excluding mass-transport resistance, Frumkin double-layer corrections, and multistep pathways.
- Linear barrier partitioning assumes constant 0 < alpha < 1 (retained as a physical-regime guard in LinearBarriers), while the exact Marcus Gaussian reduction covers symmetric alpha = 1/2 self-exchange and loses global monotonicity in the inverted region.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 15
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
```

### `SA-M4-W9-VibrationalNormalModes-v3` (Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean)

```yaml
record_id: SA-M4-W9-VibrationalNormalModes-v3
audit_kind: catalog_entry
entry_id: M4-W9-VibrationalNormalModes
module: Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-VibrationalNormalModes-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Small-amplitude harmonic quadratic potential about an equilibrium geometry with positive diagonal nuclear masses and a positive semidefinite Cartesian Hessian, excluding anharmonicity, Coriolis coupling, centrifugal distortion, and saddle-point modes.
- IsolatedMoleculeAssumptions postulates translational and rotational invariance of the Cartesian Hessian (rigid_zero) as an explicit premise.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 21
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
```

### `SA-M4-W14-StarkEffect-v3` (Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean)

```yaml
record_id: SA-M4-W14-StarkEffect-v3
audit_kind: catalog_entry
entry_id: M4-W14-StarkEffect
module: Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W14-StarkEffect-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Algebraic first- and second-order Rayleigh-Schrodinger perturbation equations (EnergyJet) in an isolated rigid-rotor symmetry sector using closed-form direction-cosine matrix elements rather than deriving them from spherical harmonics or Wigner D-functions.
- Asserts no convergence of the perturbation series, excludes degenerate or avoided-crossing regimes, and enforces no numerical weak-field cutoff.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 16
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
- Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.modelAssumptions_nonempty
```

### `SA-M5-W21-FluorescenceAnisotropy-v3` (Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean)

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v3
audit_kind: catalog_entry
entry_id: M5-W21-FluorescenceAnisotropy
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W21-FluorescenceAnisotropy-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-photon cos^2 theta photoselection in an isotropic ensemble with fixed angle beta between absorption and emission dipoles, single-exponential fluorescence lifetime, and isotropic spherical rotational depolarization (Stokes-Einstein-Debye).
- Excludes multi-exponential lifetimes, anisotropic rotors, hindered segmental motion, and resonance energy transfer.
provenance:
  independent_of_author: true
  review_commit: 70d2efd872b7128f046882c3fc569f71bf49ad15
audited_declarations_count: 25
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
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_bridge
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_nonempty
```

### `SA-M6-W3-HarmonicOscillatorEnsemble-v1` (Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean)

```yaml
record_id: SA-M6-W3-HarmonicOscillatorEnsemble-v1
audit_kind: catalog_entry
entry_id: M6-W3-HarmonicOscillatorEnsemble
module: Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
watched_files:
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 13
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
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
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

### `SA-M6-W3-GrandCanonical-v1` (Chemlib/StatisticalMechanics/GrandCanonical.lean)

```yaml
record_id: SA-M6-W3-GrandCanonical-v1
audit_kind: catalog_entry
entry_id: M6-W3-GrandCanonical
module: Chemlib/StatisticalMechanics/GrandCanonical.lean
watched_files:
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'boltzmann_specialization omits [Nonempty ι] and 0 < β: it is exact on every nonempty finite state space, whereas on an empty carrier both sides vanish vacuously via Lean''s 0 / 0 = 0 convention rather than asserting a normalized Boltzmann law.'
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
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

### `SA-M4-W9-EinsteinCoefficients-v4` (Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean)

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v4
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinCoefficients
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinCoefficients-v3
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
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

### `SA-M4-W9-EinsteinHeatCapacity-v3` (Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean)

```yaml
record_id: SA-M4-W9-EinsteinHeatCapacity-v3
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinHeatCapacity
module: Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinHeatCapacity-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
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

### `SA-M4-W16-EyringTST-v3` (Chemlib/SurfaceAndCatalysis/EyringTST.lean)

```yaml
record_id: SA-M4-W16-EyringTST-v3
audit_kind: catalog_entry
entry_id: M4-W16-EyringTST
module: Chemlib/SurfaceAndCatalysis/EyringTST.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-EyringTST-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- quasiEquilibrium_partitionRatio and eyringPolanyi_limit require [Nonempty S] but omit [Nonempty A] and [Nonempty B], so an empty reactant spectrum makes both sides vanish via Lean's division-by-zero convention (whereas eyring_gibbs and modelAssumptions_bridge enforce nonempty reactant spectra).
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 15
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
- Chemlib.SurfaceAndCatalysis.EyringTST.modelAssumptions_nonempty_witness
```

### `SA-M4-W13-PhaseBoundaryClapeyron-v3` (Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean)

```yaml
record_id: SA-M4-W13-PhaseBoundaryClapeyron-v3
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
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W13-PhaseBoundaryClapeyron-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_faithful
verdict: verified_with_caveats
caveats:
- The ModelAssumptions validity bullet for clausiusClapeyron_two_temperatures omits positive absolute temperature, the ideal-gas relation P * molarVolume second = R * t, and 0 < R, all of which the theorem also requires throughout the interval.
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 6
audited_declarations:
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.pressure_slope_pos_iff
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.coexistence_pressure_strictMonoOn
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.idealVapour_log_slope_finiteLiquid
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.clausiusClapeyron_two_temperatures
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_realizable
- Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.modelAssumptions_nonempty
```

### `SA-M5-W34-ClapeyronEquation-v3` (Chemlib/Thermodynamics/ClapeyronEquation.lean)

```yaml
record_id: SA-M5-W34-ClapeyronEquation-v3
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
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W34-ClapeyronEquation-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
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

### `SA-CORE-FOUND-02-v4` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v4
audit_kind: catalog_entry
entry_id: CORE-FOUND-02
module: Chemlib/Foundations/DimensionalLaws.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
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
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-02-v3
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 10
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_nonempty
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_bridge
```

### `SA-M4-W15-WymanLinkage-v3` (Chemlib/Biochemistry/WymanLinkage.lean)

```yaml
record_id: SA-M4-W15-WymanLinkage-v3
audit_kind: catalog_entry
entry_id: M4-W15-WymanLinkage
module: Chemlib/Biochemistry/WymanLinkage.lean
watched_files:
- Chemlib/Biochemistry/WymanLinkage.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-WymanLinkage-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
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

### `SA-M4-W11-ProteinLigandBindingAdair-v3` (Chemlib/Biochemistry/ProteinLigandBindingAdair.lean)

```yaml
record_id: SA-M4-W11-ProteinLigandBindingAdair-v3
audit_kind: catalog_entry
entry_id: M4-W11-ProteinLigandBindingAdair
module: Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W11-ProteinLigandBindingAdair-v2
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- meanOccupancy_eq_grandMean and occupancyVariance_eq_grandVariance guard 0 < x but omit ModelAssumptions n β, so for degenerate coefficient tables where bindingPolynomial n β x = 0 both sides agree only via Lean's 0 / 0 = 0 convention (under ModelAssumptions n β the denominator is strictly positive).
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 18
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
```

### `SA-M4-W9-VibrationalNormalModes-v4` (Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean)

```yaml
record_id: SA-M4-W9-VibrationalNormalModes-v4
audit_kind: catalog_entry
entry_id: M4-W9-VibrationalNormalModes
module: Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-VibrationalNormalModes-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- IsEuclideanInvariantEquilibrium requires global differentiability (hasGrad) and global SE(3) invariance on all of Cartesian N rather than on an open collision-free neighborhood of equilibrium, so singular pair potentials must be restricted or regularized before instantiating it.
- The premise-structure bullet in the module docstring names only ModelAssumptions and does not enumerate all fields of IsEuclideanInvariantEquilibrium (including global hasGrad and equilibrium hasHessian).
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 28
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
```

### `SA-M4-W9-DebyeHuckelActivity-v4` (Chemlib/Electrochemistry/DebyeHuckelActivity.lean)

```yaml
record_id: SA-M4-W9-DebyeHuckelActivity-v4
audit_kind: catalog_entry
entry_id: M4-W9-DebyeHuckelActivity
module: Chemlib/Electrochemistry/DebyeHuckelActivity.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-DebyeHuckelActivity-v3
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- inverseDebyeLength_eq omits concentration nonnegativity and log_singleIonActivity / meanActivityAt_eq_exp allow arbitrary real I, relying on Lean's Real.sqrt returning 0 on negative inputs outside the physical 0 ≤ I regime enforced by ModelAssumptions and modelAssumptions_bridge.
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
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
- Chemlib.Electrochemistry.DebyeHuckelActivity.modelAssumptions_nonempty
- Chemlib.Electrochemistry.DebyeHuckelActivity.ionicStrength_mul_charge_sq_eq
- Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength_sq_eq_pb_screening
- Chemlib.Electrochemistry.DebyeHuckelActivity.screenedPotential_isLinearizedSphericalPB
- Chemlib.Electrochemistry.DebyeHuckelActivity.linearizedSphericalPB_unique
- Chemlib.Electrochemistry.DebyeHuckelActivity.isLinearizedSphericalPB_witness
```

### `SA-M5-W21-FluorescenceAnisotropy-v4` (Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean)

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v4
audit_kind: catalog_entry
entry_id: M5-W21-FluorescenceAnisotropy
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
scope: v06_core_refinement_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W21-FluorescenceAnisotropy-v3
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: a3cb91a99213154a8a228d8f5fe543c1436298a0
audited_declarations_count: 25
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
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_bridge
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_nonempty
```

### `SA-CORE-META-02-v1` (Chemlib/Meta/Attributes.lean)

```yaml
record_id: SA-CORE-META-02-v1
audit_kind: catalog_entry
entry_id: CORE-META-02
module: Chemlib/Meta/Attributes.lean
watched_files:
- Chemlib/Meta/Attributes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 4
audited_declarations:
- Chemlib.Meta.Attributes.dim_add_sub_cancel
- Chemlib.Meta.Attributes.dim_smul_sub_self
- Chemlib.Meta.Attributes.dim_sub_self
- Chemlib.Meta.Attributes.dim_sub_add_cancel
```

### `SA-CORE-META-03-v1` (Chemlib/Meta/Positivity.lean)

```yaml
record_id: SA-CORE-META-03-v1
audit_kind: catalog_entry
entry_id: CORE-META-03
module: Chemlib/Meta/Positivity.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 14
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
```

### `SA-CORE-FOUND-01-v3` (Chemlib/Foundations/Units.lean)

```yaml
record_id: SA-CORE-FOUND-01-v3
audit_kind: catalog_entry
entry_id: CORE-FOUND-01
module: Chemlib/Foundations/Units.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-01-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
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

### `SA-CORE-FOUND-02-v5` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v5
audit_kind: catalog_entry
entry_id: CORE-FOUND-02
module: Chemlib/Foundations/DimensionalLaws.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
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
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-02-v4
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 19
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_nonempty
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_bridge
- Chemlib.Foundations.DimensionalLaws.idealGas_scale_amount
- Chemlib.Foundations.DimensionalLaws.henryPressure_value
- Chemlib.Foundations.DimensionalLaws.henryPressure_strictMono_of_pos_H
- Chemlib.Foundations.DimensionalLaws.henryPressure_strictMono_of_pos_x
- Chemlib.Foundations.DimensionalLaws.molarThermalEnergy_eq_avogadro_mul_thermalEnergy
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_eq_mul_exp
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_pos
- Chemlib.Foundations.DimensionalLaws.nernstPotential_value
- Chemlib.Foundations.DimensionalLaws.nernstPotential_at_one
```

### `SA-M4-W5-HenryLaw-v4` (Chemlib/ChemicalEngineering/HenryLaw.lean)

```yaml
record_id: SA-M4-W5-HenryLaw-v4
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: Chemlib/ChemicalEngineering/HenryLaw.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-HenryLaw-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- ModelAssumptions.liquid_model fixes the liquid activity to the mole fraction (unit activity coefficient), so modelAssumptions_bridge captures only the ideal-dilute Henry limit; finite nonideality enters via infinite_dilution_limit.
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 22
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
```

### `SA-M1-ButlerVolmer-v4` (Chemlib/Electrochemistry/ButlerVolmer.lean)

```yaml
record_id: SA-M1-ButlerVolmer-v4
audit_kind: catalog_entry
entry_id: M1-ButlerVolmer
module: Chemlib/Electrochemistry/ButlerVolmer.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Meta/Attributes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M1-ButlerVolmer-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 19
audited_declarations:
- Chemlib.Electrochemistry.bvForward_pos
- Chemlib.Electrochemistry.bvReverse_pos
- Chemlib.Electrochemistry.bv_ratio
- Chemlib.Electrochemistry.bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_eq_zero_iff
- Chemlib.Electrochemistry.bvCurrent_strictMono
- Chemlib.Electrochemistry.hasDerivAt_bvCurrent_zero
- Chemlib.Electrochemistry.bvCurrent_anodic_rel_error
- Chemlib.Electrochemistry.modelAssumptions_bridge
- Chemlib.Electrochemistry.modelAssumptions_nonempty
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

### `SA-M4-W1-NernstEquation-v5` (Chemlib/Electrochemistry/NernstEquation.lean)

```yaml
record_id: SA-M4-W1-NernstEquation-v5
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-NernstEquation-v4
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isothermal reversible electrochemical cell at zero net current with ideal-solution activities referenced to unit activity and equal electron chemical potential in both metallic leads.
- Excludes kinetic overpotentials, liquid-junction potentials, ohmic drop, and non-ideal activity coefficients, with no numerical ionic-strength or current-density threshold.
- Several algebraic and derivative identities remain formal under Lean's totalized division when n * F = 0 or R * T = 0; their physical interpretation requires the positive-parameter hypotheses collected in ModelAssumptions or supplied explicitly.
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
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

### `SA-Electrochemistry-TafelIdentifiability-v4` (Chemlib/Electrochemistry/TafelIdentifiability)

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v4
audit_kind: catalog_entry
entry_id: Electrochemistry-TafelIdentifiability
module: Chemlib/Electrochemistry/TafelIdentifiability
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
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
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-Electrochemistry-TafelIdentifiability-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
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

### `SA-M4-W12-BatteryThermodynamics-v5` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v5
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W12-BatteryThermodynamics-v4
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isobaric, fixed-composition reversible electrochemical cell at open circuit or quasi-static equilibrium with molar reversible work n * F * E, excluding irreversible polarization heat, side reactions, hysteresis, and coupled composition drift.
- Host insertion voltage identities assume a differentiable single-variable host free energy evaluated at an interior local minimum.
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 15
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
- Chemlib.Electrochemistry.BatteryThermodynamics.model_realizable
```

### `SA-M4-W15-MetalDispersion-v3` (Chemlib/SurfaceAndCatalysis/MetalDispersion.lean)

```yaml
record_id: SA-M4-W15-MetalDispersion-v3
audit_kind: catalog_entry
entry_id: M4-W15-MetalDispersion
module: Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-MetalDispersion-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 15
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
- Chemlib.SurfaceAndCatalysis.MetalDispersion.modelAssumptions_nonempty
```

### `SA-M4-W3-TafelKinetics-v5` (Chemlib/Electrochemistry/TafelKinetics.lean)

```yaml
record_id: SA-M4-W3-TafelKinetics-v5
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
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-TafelKinetics-v4
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-step one-electron Butler-Volmer kinetics with constant transfer coefficient 0 < alpha < 1 and positive exchange current i_0; the affine Tafel law holds asymptotically at large anodic overpotential.
- Excludes mass-transport limitations, multistep rate-determining shifts, porous-electrode dispersion, and surface coverage effects.
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.TafelKinetics.modelAssumptions_nonempty
```

### `SA-M4-W5-DulongPetit-v3` (Chemlib/MaterialsAndSolidState/DulongPetit.lean)

```yaml
record_id: SA-M4-W5-DulongPetit-v3
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: Chemlib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-DulongPetit-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Independent harmonic fixed-frequency modes only (six quadratic phase-space terms per atom with positive temperature, positive characteristic temperature theta, and positive Boltzmann constant); excludes anharmonicity, electronic heat capacity, and lattice expansion (C_p - C_V).
- The Debye low-temperature theorem proves convergence to zero as T/theta tends to zero but does not establish the T^3 asymptotic law or its coefficient.
- Covers the 16 registered declarations; modelAssumptions_bridge remains public in source but outside verified_declarations.
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 16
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
- Chemlib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

### `SA-M6-W1-InterfaceKinetics-v3` (Chemlib/Electrochemistry/InterfaceKinetics.lean)

```yaml
record_id: SA-M6-W1-InterfaceKinetics-v3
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
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W1-InterfaceKinetics-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single charge-transfer step with shared prefactor and equilibrium barrier, excluding mass-transport resistance, Frumkin double-layer corrections, and multistep pathways.
- Linear barrier partitioning assumes constant 0 < alpha < 1 (retained as a physical-regime guard in LinearBarriers), while the exact Marcus Gaussian reduction covers symmetric alpha = 1/2 self-exchange and loses global monotonicity in the inverted region.
- Barrier-to-rate identities omit explicit R * T != 0 hypotheses and rely on Lean's totalized division outside the positive-parameter regime documented in ModelAssumptions.
provenance:
  independent_of_author: true
  review_commit: 411d1287fca30006627d24632f687978ce0f7d24
audited_declarations_count: 15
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
- lakefile.toml
- lean-toolchain
audited_commit: 411d1287fca30006627d24632f687978ce0f7d24
scope: v07_infrastructure_and_automation_dual_blind_audit
derived_status: fresh
supersedes: SA-INFRA-Premises-v2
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

### `SA-CORE-FOUND-01-v4` (Chemlib/Foundations/Units.lean)

```yaml
record_id: SA-CORE-FOUND-01-v4
audit_kind: catalog_entry
entry_id: CORE-FOUND-01
module: Chemlib/Foundations/Units.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-01-v3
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

### `SA-CORE-FOUND-02-v6` (Chemlib/Foundations/DimensionalLaws.lean)

```yaml
record_id: SA-CORE-FOUND-02-v6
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
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Positivity.lean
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
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-FOUND-02-v5
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 26
audited_declarations:
- Chemlib.Foundations.DimensionalLaws.idealGas_iff
- Chemlib.Foundations.DimensionalLaws.idealGas_iff_molar
- Chemlib.Foundations.DimensionalLaws.idealGas_of_idealVapourAt
- Chemlib.Foundations.DimensionalLaws.halfLife_iff
- Chemlib.Foundations.DimensionalLaws.molarActivationRatio_eq_particle
- Chemlib.Foundations.DimensionalLaws.arrheniusRate_value
- Chemlib.Foundations.DimensionalLaws.thermalPotential_div_eq_nernstSlope
- Chemlib.Foundations.DimensionalLaws.nernst_eq
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_nonempty
- Chemlib.Foundations.DimensionalLaws.modelAssumptions_bridge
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

### `SA-CORE-FOUND-03-v1` (Chemlib/Foundations/UnitSystems.lean)

```yaml
record_id: SA-CORE-FOUND-03-v1
audit_kind: catalog_entry
entry_id: CORE-FOUND-03
module: Chemlib/Foundations/UnitSystems.lean
watched_files:
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 26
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
```

### `SA-CORE-META-03-v2` (Chemlib/Meta/Positivity.lean)

```yaml
record_id: SA-CORE-META-03-v2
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
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Positivity.lean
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
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-CORE-META-03-v1
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-CORE-META-04-v1` (Chemlib/Meta/Automation.lean)

```yaml
record_id: SA-CORE-META-04-v1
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
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Automation.lean
- Chemlib/Meta/Positivity.lean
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
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 6
audited_declarations:
- Chemlib.Meta.Automation.scaledHenryConstant_pos
- Chemlib.Meta.Automation.adsorptionLoading_dimension
- Chemlib.Meta.Automation.activatedArrhenius_mono
- Chemlib.Meta.Automation.henryPressure_si
- Chemlib.Meta.Automation.weightedActivatedRate_pos
- Chemlib.Meta.Automation.activatedArrhenius_zero_barriers
```

### `SA-CORE-STATMECH-01-v1` (Chemlib/StatisticalMechanics/EnsembleCore.lean)

```yaml
record_id: SA-CORE-STATMECH-01-v1
audit_kind: catalog_entry
entry_id: CORE-STATMECH-01
module: Chemlib/StatisticalMechanics/EnsembleCore.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- At beta = 0, freeEnergy uses Lean totalized division 1 / 0 = 0 and carries no physical Helmholtz free-energy interpretation; shift and product free-energy laws explicitly require beta != 0.
- The ChemicalPotential phase-equilibrium bridge evaluates SummableEnsemble at beta = 1 / (R * T), so energies and free energies must use consistent molar (or per-particle k_B) conventions.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 26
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
```

### `SA-CORE-STRUCT-01-v1` (Chemlib/Structure/ChemicalGraph.lean)

```yaml
record_id: SA-CORE-STRUCT-01-v1
audit_kind: catalog_entry
entry_id: CORE-STRUCT-01
module: Chemlib/Structure/ChemicalGraph.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: null
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- achiral_of_duplicate_ligand_label proves existence of a label-preserving odd permutation flipping determinant orientation, characterizing combinatorial achirality on an ideal tetrahedral site rather than constructing an ambient spatial reflection for arbitrary distorted geometries.
- chiralSign records signed oriented tetrahedral volume (positive, negative, or zero) and does not assign IUPAC CIP R/S priorities.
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

### `SA-Electrochemistry-TafelIdentifiability-v5` (Chemlib/Electrochemistry/TafelIdentifiability)

```yaml
record_id: SA-Electrochemistry-TafelIdentifiability-v5
audit_kind: catalog_entry
entry_id: Electrochemistry-TafelIdentifiability
module: Chemlib/Electrochemistry/TafelIdentifiability
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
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
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-Electrochemistry-TafelIdentifiability-v4
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M3-BoltzmannGibbs-v3` (Chemlib/StatisticalMechanics/BoltzmannGibbs.lean)

```yaml
record_id: SA-M3-BoltzmannGibbs-v3
audit_kind: catalog_entry
entry_id: M3-BoltzmannGibbs
module: Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
watched_files:
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M3-BoltzmannGibbs-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W1-ArrheniusLaw-v3` (Chemlib/Kinetics/ArrheniusLaw.lean)

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v3
audit_kind: catalog_entry
entry_id: M4-W1-ArrheniusLaw
module: Chemlib/Kinetics/ArrheniusLaw.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-ArrheniusLaw-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 29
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
- Chemlib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_zero_barrier
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_zero_prefactor
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_mono_prefactor
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_anti_barrier
- Chemlib.Kinetics.ArrheniusLaw.arrhenius_mono_temp
```

### `SA-M4-W1-IdealSolutionMixing-v4` (Chemlib/Thermodynamics/IdealSolutionMixing.lean)

```yaml
record_id: SA-M4-W1-IdealSolutionMixing-v4
audit_kind: catalog_entry
entry_id: M4-W1-IdealSolutionMixing
module: Chemlib/Thermodynamics/IdealSolutionMixing.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-IdealSolutionMixing-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 30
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
- Chemlib.Thermodynamics.IdealSolutionMixing.modelAssumptions_nonempty
- Chemlib.Thermodynamics.IdealSolutionMixing.entropyMixing_single
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_single
- Chemlib.Thermodynamics.IdealSolutionMixing.gibbsMixing_anti_temp
- Chemlib.Thermodynamics.IdealSolutionMixing.totalPressure_mono_pStar
```

### `SA-M4-W1-LangmuirIsotherm-v3` (Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean)

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v3
audit_kind: catalog_entry
entry_id: M4-W1-LangmuirIsotherm
module: Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-LangmuirIsotherm-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W1-NernstEquation-v6` (Chemlib/Electrochemistry/NernstEquation.lean)

```yaml
record_id: SA-M4-W1-NernstEquation-v6
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: Chemlib/Electrochemistry/NernstEquation.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W1-NernstEquation-v5
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isothermal reversible electrochemical cell at zero net current with ideal-solution activities referenced to unit activity and equal electron chemical potential in both metallic leads.
- Excludes kinetic overpotentials, liquid-junction potentials, ohmic drop, and non-ideal activity coefficients, with no numerical ionic-strength or current-density threshold.
- Several algebraic and derivative identities remain formal under Lean's totalized division when n * F = 0 or R * T = 0; their physical interpretation requires the positive-parameter hypotheses collected in ModelAssumptions or supplied explicitly.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W10-DiffusionControlled-v3` (Chemlib/Kinetics/DiffusionControlled.lean)

```yaml
record_id: SA-M4-W10-DiffusionControlled-v3
audit_kind: catalog_entry
entry_id: M4-W10-DiffusionControlled
module: Chemlib/Kinetics/DiffusionControlled.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-DiffusionControlled-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
- Chemlib.Kinetics.DiffusionControlled.modelAssumptions_nonempty
```

### `SA-M4-W10-EleyRideal-v4` (Chemlib/SurfaceAndCatalysis/EleyRideal.lean)

```yaml
record_id: SA-M4-W10-EleyRideal-v4
audit_kind: catalog_entry
entry_id: M4-W10-EleyRideal
module: Chemlib/SurfaceAndCatalysis/EleyRideal.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-EleyRideal-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W10-RadiativeForcing-v3` (Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean)

```yaml
record_id: SA-M4-W10-RadiativeForcing-v3
audit_kind: catalog_entry
entry_id: M4-W10-RadiativeForcing
module: Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W10-RadiativeForcing-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W11-ProteinLigandBindingAdair-v4` (Chemlib/Biochemistry/ProteinLigandBindingAdair.lean)

```yaml
record_id: SA-M4-W11-ProteinLigandBindingAdair-v4
audit_kind: catalog_entry
entry_id: M4-W11-ProteinLigandBindingAdair
module: Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W11-ProteinLigandBindingAdair-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- meanOccupancy_eq_grandMean and occupancyVariance_eq_grandVariance guard 0 < x but omit ModelAssumptions n β, so for degenerate coefficient tables where bindingPolynomial n β x = 0 both sides agree only via Lean's 0 / 0 = 0 convention (under ModelAssumptions n β the denominator is strictly positive).
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 18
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
```

### `SA-M4-W12-BatteryThermodynamics-v6` (Chemlib/Electrochemistry/BatteryThermodynamics.lean)

```yaml
record_id: SA-M4-W12-BatteryThermodynamics-v6
audit_kind: catalog_entry
entry_id: M4-W12-BatteryThermodynamics
module: Chemlib/Electrochemistry/BatteryThermodynamics.lean
watched_files:
- Chemlib/Electrochemistry/BatteryThermodynamics.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W12-BatteryThermodynamics-v5
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isobaric, fixed-composition reversible electrochemical cell at open circuit or quasi-static equilibrium with molar reversible work n * F * E, excluding irreversible polarization heat, side reactions, hysteresis, and coupled composition drift.
- Host insertion voltage identities assume a differentiable single-variable host free energy evaluated at an interior local minimum.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 15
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
- Chemlib.Electrochemistry.BatteryThermodynamics.model_realizable
```

### `SA-M4-W15-MetalDispersion-v4` (Chemlib/SurfaceAndCatalysis/MetalDispersion.lean)

```yaml
record_id: SA-M4-W15-MetalDispersion-v4
audit_kind: catalog_entry
entry_id: M4-W15-MetalDispersion
module: Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
watched_files:
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-MetalDispersion-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 15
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
- Chemlib.SurfaceAndCatalysis.MetalDispersion.modelAssumptions_nonempty
```

### `SA-M4-W15-TemkinIsotherm-v3` (Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean)

```yaml
record_id: SA-M4-W15-TemkinIsotherm-v3
audit_kind: catalog_entry
entry_id: M4-W15-TemkinIsotherm
module: Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-TemkinIsotherm-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.TemkinIsotherm.modelAssumptions_nonempty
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

### `SA-M4-W15-WymanLinkage-v4` (Chemlib/Biochemistry/WymanLinkage.lean)

```yaml
record_id: SA-M4-W15-WymanLinkage-v4
audit_kind: catalog_entry
entry_id: M4-W15-WymanLinkage
module: Chemlib/Biochemistry/WymanLinkage.lean
watched_files:
- Chemlib/Biochemistry/WymanLinkage.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W15-WymanLinkage-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W16-EyringTST-v4` (Chemlib/SurfaceAndCatalysis/EyringTST.lean)

```yaml
record_id: SA-M4-W16-EyringTST-v4
audit_kind: catalog_entry
entry_id: M4-W16-EyringTST
module: Chemlib/SurfaceAndCatalysis/EyringTST.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-EyringTST-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- quasiEquilibrium_partitionRatio and eyringPolanyi_limit require [Nonempty S] but omit [Nonempty A] and [Nonempty B], so an empty reactant spectrum makes both sides vanish via Lean's division-by-zero convention (whereas eyring_gibbs and modelAssumptions_bridge enforce nonempty reactant spectra).
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 15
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
- Chemlib.SurfaceAndCatalysis.EyringTST.modelAssumptions_nonempty_witness
```

### `SA-M4-W16-FowlerGuggenheim-v3` (Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean)

```yaml
record_id: SA-M4-W16-FowlerGuggenheim-v3
audit_kind: catalog_entry
entry_id: M4-W16-FowlerGuggenheim
module: Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-FowlerGuggenheim-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 15
audited_declarations:
- Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.modelAssumptions_nonempty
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

### `SA-M4-W16-TransitionStateTheory-v3` (Chemlib/Kinetics/TransitionStateTheory.lean)

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v3
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: Chemlib/Kinetics/TransitionStateTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W16-TransitionStateTheory-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W3-CollisionTheory-v3` (Chemlib/Kinetics/CollisionTheory.lean)

```yaml
record_id: SA-M4-W3-CollisionTheory-v3
audit_kind: catalog_entry
entry_id: M4-W3-CollisionTheory
module: Chemlib/Kinetics/CollisionTheory.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-CollisionTheory-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
- Chemlib.Kinetics.CollisionTheory.modelAssumptions_nonempty
```

### `SA-M4-W3-CompetitiveLangmuir-v3` (Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean)

```yaml
record_id: SA-M4-W3-CompetitiveLangmuir-v3
audit_kind: catalog_entry
entry_id: M4-W3-CompetitiveLangmuir
module: Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-CompetitiveLangmuir-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.modelAssumptions_nonempty
```

### `SA-M4-W3-TafelKinetics-v6` (Chemlib/Electrochemistry/TafelKinetics.lean)

```yaml
record_id: SA-M4-W3-TafelKinetics-v6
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
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W3-TafelKinetics-v5
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-step one-electron Butler-Volmer kinetics with constant transfer coefficient 0 < alpha < 1 and positive exchange current i_0; the affine Tafel law holds asymptotically at large anodic overpotential.
- Excludes mass-transport limitations, multistep rate-determining shifts, porous-electrode dispersion, and surface coverage effects.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
- Chemlib.Electrochemistry.TafelKinetics.modelAssumptions_nonempty
```

### `SA-M4-W5-ArrheniusLaw-v3` (Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean)

```yaml
record_id: SA-M4-W5-ArrheniusLaw-v3
audit_kind: catalog_entry
entry_id: M4-W5-ArrheniusLaw
module: Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-ArrheniusLaw-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
- Chemlib.SurfaceAndCatalysis.ArrheniusLaw.modelAssumptions_nonempty
```

### `SA-M4-W5-DulongPetit-v4` (Chemlib/MaterialsAndSolidState/DulongPetit.lean)

```yaml
record_id: SA-M4-W5-DulongPetit-v4
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: Chemlib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-DulongPetit-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Independent harmonic fixed-frequency modes only (six quadratic phase-space terms per atom with positive temperature, positive characteristic temperature theta, and positive Boltzmann constant); excludes anharmonicity, electronic heat capacity, and lattice expansion (C_p - C_V).
- The Debye low-temperature theorem proves convergence to zero as T/theta tends to zero but does not establish the T^3 asymptotic law or its coefficient.
- Covers the 16 registered declarations; modelAssumptions_bridge remains public in source but outside verified_declarations.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
- Chemlib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

### `SA-M4-W5-ElectrochemicalPotential-v4` (Chemlib/Electrochemistry/ElectrochemicalPotential.lean)

```yaml
record_id: SA-M4-W5-ElectrochemicalPotential-v4
audit_kind: catalog_entry
entry_id: M4-W5-ElectrochemicalPotential
module: Chemlib/Electrochemistry/ElectrochemicalPotential.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-ElectrochemicalPotential-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isothermal bulk-phase local equilibrium for one exchangeable ionic species with ideal-solution chemical potentials mu = mu0 + R * T * log(a) sharing a common standard potential mu0 across phases.
- Excludes interfacial space charge, electrical double-layer structure, distinct solvent standard states, and multi-ion electroneutrality coupling; z != 0 is required to fix the Galvani drop.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 18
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
```

### `SA-M4-W5-FickDiffusion-v4` (Chemlib/ChemicalEngineering/FickDiffusion.lean)

```yaml
record_id: SA-M4-W5-FickDiffusion-v4
audit_kind: catalog_entry
entry_id: M4-W5-FickDiffusion
module: Chemlib/ChemicalEngineering/FickDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-FickDiffusion-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 19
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
```

### `SA-M4-W5-FirstOrderRateLaws-v3` (Chemlib/Kinetics/FirstOrderRateLaws.lean)

```yaml
record_id: SA-M4-W5-FirstOrderRateLaws-v3
audit_kind: catalog_entry
entry_id: M4-W5-FirstOrderRateLaws
module: Chemlib/Kinetics/FirstOrderRateLaws.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-FirstOrderRateLaws-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 17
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
- Chemlib.Kinetics.FirstOrderRateLaws.modelAssumptions_nonempty
```

### `SA-M4-W5-HenryLaw-v5` (Chemlib/ChemicalEngineering/HenryLaw.lean)

```yaml
record_id: SA-M4-W5-HenryLaw-v5
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: Chemlib/ChemicalEngineering/HenryLaw.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W5-HenryLaw-v4
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- ModelAssumptions.liquid_model fixes the liquid activity to the mole fraction (unit activity coefficient), so modelAssumptions_bridge captures only the ideal-dilute Henry limit; finite nonideality enters via infinite_dilution_limit.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 22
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
```

### `SA-M4-W9-ActivityCoefficients-v4` (Chemlib/Thermodynamics/ActivityCoefficients.lean)

```yaml
record_id: SA-M4-W9-ActivityCoefficients-v4
audit_kind: catalog_entry
entry_id: M4-W9-ActivityCoefficients
module: Chemlib/Thermodynamics/ActivityCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-ActivityCoefficients-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- modelAssumptions_nonempty instantiates ModelAssumptions with the trivial ideal excess Gibbs energy G = 0 on univ, and FitsExcess has no standalone non-ideal realizability witness outside the separate symmetric Margules theorems.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 16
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
```

### `SA-M4-W9-EinsteinCoefficients-v5` (Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean)

```yaml
record_id: SA-M4-W9-EinsteinCoefficients-v5
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinCoefficients
module: Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinCoefficients-v4
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M4-W9-EinsteinHeatCapacity-v4` (Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean)

```yaml
record_id: SA-M4-W9-EinsteinHeatCapacity-v4
audit_kind: catalog_entry
entry_id: M4-W9-EinsteinHeatCapacity
module: Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M4-W9-EinsteinHeatCapacity-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M5-W19-BubbleDewPoint-v4` (Chemlib/ChemicalEngineering/BubbleDewPoint.lean)

```yaml
record_id: SA-M5-W19-BubbleDewPoint-v4
audit_kind: catalog_entry
entry_id: M5-W19-BubbleDewPoint
module: Chemlib/ChemicalEngineering/BubbleDewPoint.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-BubbleDewPoint-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M5-W19-ReversibleFirstOrder-v3` (Chemlib/Kinetics/ReversibleFirstOrder.lean)

```yaml
record_id: SA-M5-W19-ReversibleFirstOrder-v3
audit_kind: catalog_entry
entry_id: M5-W19-ReversibleFirstOrder
module: Chemlib/Kinetics/ReversibleFirstOrder.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W19-ReversibleFirstOrder-v2
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M5-W21-FluorescenceAnisotropy-v5` (Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean)

```yaml
record_id: SA-M5-W21-FluorescenceAnisotropy-v5
audit_kind: catalog_entry
entry_id: M5-W21-FluorescenceAnisotropy
module: Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W21-FluorescenceAnisotropy-v4
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 25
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
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_bridge
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.linear_perrin_plot
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rotor_perrin
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.viscosity_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.volume_strictMonoOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.temperature_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.lifetime_strictAntiOn
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.rigid_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.fast_tumbling_limit
- Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.modelAssumptions_nonempty
```

### `SA-M5-W25-ThermalDesorption-v3` (Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean)

```yaml
record_id: SA-M5-W25-ThermalDesorption-v3
audit_kind: catalog_entry
entry_id: M5-W25-ThermalDesorption
module: Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W25-ThermalDesorption-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 40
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
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge
- Chemlib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

### `SA-M5-W27-EquilibriumFromKinetics-v4` (Chemlib/Kinetics/EquilibriumFromKinetics.lean)

```yaml
record_id: SA-M5-W27-EquilibriumFromKinetics-v4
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
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W27-EquilibriumFromKinetics-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Elementary mass-action steps at fixed temperature with strictly positive forward and reverse rate coefficients; non-elementary composite mechanisms and activity-coefficient corrections are excluded.
- Dimensionless concentrations relative to the standard state act as ideal activities, and the kinetic standard Gibbs energy is inferred from rate ratios.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M5-W27-FlashCalculation-v4` (Chemlib/ChemicalEngineering/FlashCalculation.lean)

```yaml
record_id: SA-M5-W27-FlashCalculation-v4
audit_kind: catalog_entry
entry_id: M5-W27-FlashCalculation
module: Chemlib/ChemicalEngineering/FlashCalculation.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/FlashCalculation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W27-FlashCalculation-v3
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M5-W28-RelaxationStability-v3` (Chemlib/Kinetics/RelaxationStability.lean)

```yaml
record_id: SA-M5-W28-RelaxationStability-v3
audit_kind: catalog_entry
entry_id: M5-W28-RelaxationStability
module: Chemlib/Kinetics/RelaxationStability.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W28-RelaxationStability-v2
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Retains baseline verified_with_caveats physical-regime scope from prior audit; upstream v0.8.0 additions are purely additive with zero signature or definition changes.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M5-W33-DetailedBalance-v4` (Chemlib/Kinetics/DetailedBalance.lean)

```yaml
record_id: SA-M5-W33-DetailedBalance-v4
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
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M5-W33-DetailedBalance-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed isothermal deterministic mass-action dynamics with strictly positive dimensionless concentrations acting as ideal activities and fixed rate pairs.
- Per-channel detailed balance (Balanced) is strictly stronger than summed complex-pair balance when parallel channels share endpoints; cycle criteria span the finite stoichiometric cycle space.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
audited_declarations_count: 19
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
```

### `SA-M6-W1-ChemicalPotential-v2` (Chemlib/Thermodynamics/ChemicalPotential.lean)

```yaml
record_id: SA-M6-W1-ChemicalPotential-v2
audit_kind: catalog_entry
entry_id: M6-W1-ChemicalPotential
module: Chemlib/Thermodynamics/ChemicalPotential.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W1-ChemicalPotential-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- log_partitionConstant and partitionConstant_pos are unconditional in R and T, relying on Lean division-by-zero totalization at R * T = 0; physical activity-ratio recovery requires R * T != 0.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M6-W1-InterfaceKinetics-v4` (Chemlib/Electrochemistry/InterfaceKinetics.lean)

```yaml
record_id: SA-M6-W1-InterfaceKinetics-v4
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
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W1-InterfaceKinetics-v3
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single charge-transfer step with shared prefactor and equilibrium barrier, excluding mass-transport resistance, Frumkin double-layer corrections, and multistep pathways.
- Linear barrier partitioning assumes constant 0 < alpha < 1 (retained as a physical-regime guard in LinearBarriers), while the exact Marcus Gaussian reduction covers symmetric alpha = 1/2 self-exchange and loses global monotonicity in the inverted region.
- Barrier-to-rate identities omit explicit R * T != 0 hypotheses and rely on Lean's totalized division outside the positive-parameter regime documented in ModelAssumptions.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M6-W1-Occupancy-v2` (Chemlib/SurfaceAndCatalysis/Occupancy.lean)

```yaml
record_id: SA-M6-W1-Occupancy-v2
audit_kind: catalog_entry
entry_id: M6-W1-Occupancy
module: Chemlib/SurfaceAndCatalysis/Occupancy.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W1-Occupancy-v1
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M6-W2-StoichCore-v2` (Chemlib/Kinetics/StoichCore.lean)

```yaml
record_id: SA-M6-W2-StoichCore-v2
audit_kind: catalog_entry
entry_id: M6-W2-StoichCore
module: Chemlib/Kinetics/StoichCore.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W2-StoichCore-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed isothermal reaction network with no external reservoir or electron exchange (PEmpty reservoirs and zero electron stoichiometry in toOpenStoich).
- Ideal mass-action kinetics on the strictly positive orthant with dimensionless concentrations acting as ideal activities (a_i = x_i) and chemical potentials in thermal-energy units (R * T = 1).
- Channel detailed balance and a compatible potential mu0 are explicit hypotheses for local detailed balance and Wegscheider identities; parallel-channel aggregation can mask individual channel imbalances.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M6-W3-GrandCanonical-v2` (Chemlib/StatisticalMechanics/GrandCanonical.lean)

```yaml
record_id: SA-M6-W3-GrandCanonical-v2
audit_kind: catalog_entry
entry_id: M6-W3-GrandCanonical
module: Chemlib/StatisticalMechanics/GrandCanonical.lean
watched_files:
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_downstream_refresh_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W3-GrandCanonical-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'boltzmann_specialization omits [Nonempty ι] and 0 < β: it is exact on every nonempty finite state space, whereas on an empty carrier both sides vanish vacuously via Lean''s 0 / 0 = 0 convention rather than asserting a normalized Boltzmann law.'
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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

### `SA-M6-W3-HarmonicOscillatorEnsemble-v2` (Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean)

```yaml
record_id: SA-M6-W3-HarmonicOscillatorEnsemble-v2
audit_kind: catalog_entry
entry_id: M6-W3-HarmonicOscillatorEnsemble
module: Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
watched_files:
- Chemlib/Meta/Attributes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
scope: v08_core_upgrade_dual_blind_audit
derived_status: fresh
supersedes: SA-M6-W3-HarmonicOscillatorEnsemble-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- singleModeHeatCapacity_zero and singleModeHeatCapacity_neg are algebraic totalized-division properties of the closed formula; physical harmonic-oscillator interpretation requires strictly positive dimensionless spacing x = beta * hbar * omega > 0.
provenance:
  independent_of_author: true
  review_commit: 3b34b02f90c9a6a81907a39b4ff07dd7d7cc73b0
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
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_zero
- Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble.singleModeHeatCapacity_neg
```

### `SA-CORE-STRUCT-01-v2` (Chemlib/Structure/ChemicalGraph.lean)

```yaml
record_id: SA-CORE-STRUCT-01-v2
audit_kind: catalog_entry
entry_id: CORE-STRUCT-01
module: Chemlib/Structure/ChemicalGraph.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- lake-manifest.json
- lakefile.toml
- lean-toolchain
audited_commit: 52f7b6167054c0505fe7f0798ab15444a5b6c52d
scope: v08_core_lint_fix_dual_blind_refresh
derived_status: fresh
supersedes: SA-CORE-STRUCT-01-v1
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 52f7b6167054c0505fe7f0798ab15444a5b6c52d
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
