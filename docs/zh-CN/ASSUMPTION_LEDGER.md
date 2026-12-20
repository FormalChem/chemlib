# Chemlib 前提账目

> 英文版：[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md)；本页为中文镜像，条目与数据与英文版逐一对应。

本页由 `scripts/docs_build.py` 扫描 `Chemlib/**/*.lean` 源码生成，记录每个承载前提的结构体：完整的 Lean 限定名与声明位置、`where` 块中的本地显式字段、`extends` 列出的父结构、沿继承链来自 `Chemlib/Foundations/Premises.lean` 共享前提底座的字段数，以及同文件中构造该结构体实例的公开见证声明。

阅读约定：结构体名称以 `Assumptions`、`Hypotheses`、`Premise` 或 `Regularity` 结尾，或属于显式列出的承载前提结构体。`结构` 与 `见证` 列给出 Lean 限定名，链接指向源文件中的声明行；`本地字段` 列出结构体 `where` 块内的显式字段名，经 `extends` 继承的字段属于父结构，不在子结构处重复计数；`父结构` 为 `extends` 子句列出的父结构；`继承自 Premises` 为沿继承链继承自共享前提底座的字段数。

## 域汇总

| 域 | 结构体 | 本地字段 | 继承自 Premises | 见证 |
|---|---:|---:|---:|---:|
| `AnalyticalChemistry` | 3 | 11 | 0 | 3 |
| `Biochemistry` | 2 | 9 | 0 | 2 |
| `ChemicalEngineering` | 15 | 134 | 4 | 15 |
| `Composition` | 6 | 31 | 0 | 6 |
| `ComputationalChemistry` | 3 | 23 | 0 | 3 |
| `Dynamics` | 9 | 41 | 0 | 9 |
| `Electrochemistry` | 18 | 160 | 22 | 18 |
| `EnvironmentalAndGeochemistry` | 4 | 27 | 0 | 4 |
| `Foundations` | 14 | 34 | 4 | 14 |
| `Kinetics` | 7 | 53 | 12 | 7 |
| `MaterialsAndSolidState` | 5 | 33 | 4 | 5 |
| `NuclearAndRadiochemistry` | 3 | 16 | 0 | 3 |
| `OrganicAndInorganic` | 3 | 28 | 4 | 3 |
| `PolymerAndSoftMatter` | 5 | 36 | 8 | 5 |
| `QuantumChemistry` | 9 | 39 | 0 | 9 |
| `SpectroscopyAndPhotochemistry` | 12 | 63 | 4 | 12 |
| `StatisticalMechanics` | 8 | 47 | 4 | 8 |
| `Structure` | 5 | 14 | 0 | 5 |
| `SurfaceAndCatalysis` | 11 | 92 | 12 | 11 |
| `Thermodynamics` | 18 | 76 | 4 | 18 |
| 合计 | 160 | 967 | 82 | 160 |

## 域明细

### `AnalyticalChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.AnalyticalChemistry.AcidBase.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/AcidBase.lean#L62) | `ka_pos`, `ca_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/AcidBase.lean#L66) |
| [`Chemlib.AnalyticalChemistry.Chromatography.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/Chromatography.lean#L75) | `length_pos`, `eddy_nonneg`, `diffusion_pos`, `massTransfer_pos`, `selectivity_gt_one`, `retention_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/Chromatography.lean#L83) |
| [`Chemlib.AnalyticalChemistry.SolventExtractionDistribution.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean#L44) | `partition_pos`, `aqueous_volume_pos`, `organic_volume_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean#L49) |

### `Biochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Biochemistry.ProteinLigandBindingAdair.ModelAssumptions`](../../Chemlib/Biochemistry/ProteinLigandBindingAdair.lean#L110) | `sites_pos`, `unbound`, `nonnegative`, `fully_bound_pos` | — | 0 | [`fourSite_cooperativity_counterexample`](../../Chemlib/Biochemistry/ProteinLigandBindingAdair.lean#L372) |
| [`Chemlib.Biochemistry.WymanLinkage.ModelAssumptions`](../../Chemlib/Biochemistry/WymanLinkage.lean#L57) | `countX`, `countY`, `coeff`, `nonneg`, `supported` | — | 0 | [`twoSiteExample`](../../Chemlib/Biochemistry/WymanLinkage.lean#L299) |

### `ChemicalEngineering`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.ChemicalEngineering.BubbleDewPoint.IsIdealVLEFromChemicalPotential`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L84) | `R_pos`, `T_pos`, `pressure_pos`, `ref_pos`, `sat_pos`, `liquid_nonneg`, `liquid_sum`, `partialP_nonneg`, `partialP_sum`, `vapor_def`, `pure_equilibrium`, `mixture_equilibrium`, `zero_component_partialP` | — | 0 | [`isIdealVLEFromChemicalPotential_witness`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L145) |
| [`Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L43) | `P`, `x`, `y`, `sat`, `partialP`, `pressure_pos`, `sat_pos`, `liquid_nonneg`, `vapor_nonneg`, `liquid_sum`, `vapor_sum`, `raoult`, `dalton` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L63) |
| [`Chemlib.ChemicalEngineering.FickDiffusion.IsDiluteMobilityTransport`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L77) | `mobility_pos`, `R_pos`, `T_pos`, `thickness_pos`, `left_value`, `right_value`, `concentration_continuous`, `flux_continuous`, `concentration_pos`, `mobility_flux`, `steady` | — | 0 | [`isDiluteMobilityTransport_witness`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L132) |
| [`Chemlib.ChemicalEngineering.FickDiffusion.ModelAssumptions`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L66) | `diffusivity_pos`, `thickness_pos`, `left_value`, `right_value`, `concentration_continuous`, `flux_continuous`, `fick`, `steady` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L319) |
| [`Chemlib.ChemicalEngineering.FlashCalculation.ModelAssumptions`](../../Chemlib/ChemicalEngineering/FlashCalculation.lean#L40) | `feed_pos`, `feed_sum`, `ratio_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/FlashCalculation.lean#L350) |
| [`Chemlib.ChemicalEngineering.HagenPoiseuille.ModelAssumptions`](../../Chemlib/ChemicalEngineering/HagenPoiseuille.lean#L64) | `dp`, `dp_pos`, `mu`, `mu_pos`, `L`, `L_pos`, `R`, `R_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/HagenPoiseuille.lean#L286) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.CocurrentBalance`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L307) | `U_pos`, `Ch_pos`, `Cc_pos`, `A_pos`, `hot_ode`, `cold_ode`, `driving_pos` | — | 0 | [`cocurrentBalance_witness`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L536) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.CountercurrentBalance`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L297) | `U_pos`, `Ch_pos`, `Cc_pos`, `A_pos`, `hot_ode`, `cold_ode`, `driving_pos` | — | 0 | [`countercurrentBalance_witness`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L531) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.ModelAssumptions`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L48) | `dT1`, `dT1_pos`, `dT2`, `dT2_pos`, `Q`, `Q_pos`, `U`, `U_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L528) |
| [`Chemlib.ChemicalEngineering.HenryLaw.ModelAssumptions`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L242) | `U`, `z`, `differentiable`, `minimum`, `pRef`, `p`, `x`, `gas`, `liq`, `pRef_pos`, `p_pos`, `x_pos`, `gas_model`, `liquid_model` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L343) |
| [`Chemlib.ChemicalEngineering.HenryLaw.NonIdealModelAssumptions`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L285) | `R_pos`, `T_pos`, `pRef_pos`, `p_pos`, `x_pos`, `x_le_one`, `gamma_pos`, `realization` | — | 0 | [`nonIdeal_witness`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L347) |
| [`Chemlib.ChemicalEngineering.Reactors.IsSteadyCSTRBalance`](../../Chemlib/ChemicalEngineering/Reactors.lean#L329) | `Q_pos`, `V_pos`, `rate_pos`, `balance` | — | 0 | [`isSteadyCSTRBalance_witness`](../../Chemlib/ChemicalEngineering/Reactors.lean#L385) |
| [`Chemlib.ChemicalEngineering.Reactors.IsSteadyPFRProfile`](../../Chemlib/ChemicalEngineering/Reactors.lean#L336) | `v_pos`, `L_pos`, `inlet_gt_outlet`, `inlet_value`, `outlet_value`, `rate_continuous`, `rate_pos`, `profile_in_range`, `ode` | — | 0 | [`isSteadyPFRProfile_witness`](../../Chemlib/ChemicalEngineering/Reactors.lean#L389) |
| [`Chemlib.ChemicalEngineering.Transport.IsSlabReactionDiffusion`](../../Chemlib/ChemicalEngineering/Transport.lean#L271) | `D_pos`, `k_pos`, `L_pos`, `cs_pos`, `continuous_c`, `continuous_deriv`, `hasDerivAt_c`, `ode`, `symmetry_zero`, `surface_value` | — | 0 | [`isSlabReactionDiffusion_witness`](../../Chemlib/ChemicalEngineering/Transport.lean#L481) |
| [`Chemlib.ChemicalEngineering.Transport.IsSphereReactionDiffusion`](../../Chemlib/ChemicalEngineering/Transport.lean#L288) | `D_pos`, `k_pos`, `R_pos`, `cs_pos`, `u_eq`, `u_zero`, `u_surface`, `continuous_u`, `continuous_deriv_u`, `hasDerivAt_u`, `ode` | — | 0 | [`isSphereReactionDiffusion_witness`](../../Chemlib/ChemicalEngineering/Transport.lean#L565) |

### `Composition`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Composition.OpenNetworks.ModelAssumptions`](../../Chemlib/Composition/OpenNetworks.lean#L376) | `first`, `second`, `labelFirst`, `labelSecond`, `compatible` | — | 0 | [`nontrivial_composition_witness`](../../Chemlib/Composition/OpenNetworks.lean#L406) |
| [`Chemlib.Composition.PetriNet.ModelAssumptions`](../../Chemlib/Composition/PetriNet.lean#L244) | `net`, `initial`, `finalMarking`, `sequence`, `execution`, `weight`, `invariant` | — | 0 | [`nontrivial_modelAssumptions_witness`](../../Chemlib/Composition/PetriNet.lean#L266) |
| [`Chemlib.Composition.PlaceInvariants.ModelAssumptions`](../../Chemlib/Composition/PlaceInvariants.lean#L168) | `net`, `initial`, `observed`, `reachable`, `weight`, `positive`, `balance` | — | 0 | [`nontrivial_conservation_witness`](../../Chemlib/Composition/PlaceInvariants.lean#L188) |
| [`Chemlib.Composition.SignalFlowGraphs.ModelAssumptions`](../../Chemlib/Composition/SignalFlowGraphs.lean#L630) | `diagram`, `pivot` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Composition/SignalFlowGraphs.lean#L905) |
| [`Chemlib.Composition.StoichiometricMonoid.ModelAssumptions`](../../Chemlib/Composition/StoichiometricMonoid.lean#L87) | `elem`, `r`, `s`, `balanced_r`, `balanced_s` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Composition/StoichiometricMonoid.lean#L189) |
| [`Chemlib.Composition.WiringDiagrams.ModelAssumptions`](../../Chemlib/Composition/WiringDiagrams.lean#L389) | `diagram`, `slot`, `inserted`, `outerSystems`, `innerSystems` | — | 0 | [`nontrivial_wiring_witness`](../../Chemlib/Composition/WiringDiagrams.lean#L415) |

### `ComputationalChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.ComputationalChemistry.ImplicitSolvationContinuum.ModelAssumptions`](../../Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean#L421) | `charge`, `perm`, `dielectric`, `radius`, `beta`, `density`, `ionCharge`, `charge_ne`, `perm_pos`, `dielectric_gt_one`, `radius_pos`, `beta_pos`, `density_nonneg`, `carrier`, `neutral` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean#L485) |
| [`Chemlib.ComputationalChemistry.NudgedElasticBand.ModelAssumptions`](../../Chemlib/ComputationalChemistry/NudgedElasticBand.lean#L463) | `differentiable`, `unitTangent`, `positiveLeft`, `positiveRight` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ComputationalChemistry/NudgedElasticBand.lean#L487) |
| [`Chemlib.ComputationalChemistry.QMMMEnergyPartitioning.ModelAssumptions`](../../Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean#L202) | `low`, `high`, `forceField`, `consistent` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean#L223) |

### `Dynamics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Dynamics.BoundedSpeedDescent`](../../Chemlib/Dynamics/Flow.lean#L130) | `compactSet`, `compact`, `confined`, `speedBound`, `speed`, `continuousDissipation`, `nonneg`, `lowerBound`, `boundedBelow`, `descent` | — | 0 | [`exponentialDescent`](../../Chemlib/Dynamics/Flow.lean#L146) |
| [`Chemlib.Dynamics.DetailedBalance.IsGenerator`](../../Chemlib/Dynamics/DetailedBalance.lean#L114) | `row_sum`, `offDiag` | — | 0 | [`twoState_generator`](../../Chemlib/Dynamics/DetailedBalance.lean#L530) |
| [`Chemlib.Dynamics.DetailedBalance.ModelAssumptions`](../../Chemlib/Dynamics/DetailedBalance.lean#L123) | `generator`, `irreducible`, `positive`, `normalized`, `balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/DetailedBalance.lean#L524) |
| [`Chemlib.Dynamics.FirstIntegrals.ModelAssumptions`](../../Chemlib/Dynamics/FirstIntegrals.lean#L58) | `field`, `energy`, `fieldC1`, `energyC1`, `annihilates` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/FirstIntegrals.lean#L332) |
| [`Chemlib.Dynamics.LaSalle.ModelAssumptions`](../../Chemlib/Dynamics/LaSalle.lean#L39) | `flow`, `solves` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/LaSalle.lean#L520) |
| [`Chemlib.Dynamics.LinearSystems.ModelAssumptions`](../../Chemlib/Dynamics/LinearSystems.lean#L60) | `generator`, `initial` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/LinearSystems.lean#L509) |
| [`Chemlib.Dynamics.LogisticGrowth.ModelAssumptions`](../../Chemlib/Dynamics/LogisticGrowth.lean#L52) | `K`, `K_pos`, `r`, `r_pos`, `x0`, `x0_pos`, `x0_lt_K` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/LogisticGrowth.lean#L437) |
| [`Chemlib.Dynamics.NagumoTangency.ModelAssumptions`](../../Chemlib/Dynamics/NagumoTangency.lean#L312) | `closed`, `convex`, `regular` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/NagumoTangency.lean#L330) |
| [`Chemlib.Dynamics.ScalarFlows.ModelAssumptions`](../../Chemlib/Dynamics/ScalarFlows.lean#L484) | `interiorPoint`, `continuousField`, `equilibrium`, `linearization`, `simple` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/ScalarFlows.lean#L504) |

### `Electrochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Electrochemistry.BatteryThermodynamics.ModelAssumptions`](../../Chemlib/Electrochemistry/BatteryThermodynamics.lean#L175) | `H`, `S`, `E`, `n`, `s`, `q`, `electrons_pos`, `entropy_slope`, `isobaric`, `electrical`, `first_law` | `PositiveTemperature`, `FaradayConstant` | 4 | [`model_realizable`](../../Chemlib/Electrochemistry/BatteryThermodynamics.lean#L201) |
| [`Chemlib.Electrochemistry.DebyeHuckelActivity.IsLinearizedSphericalPB`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L120) | `eps_pos`, `k_pos`, `u_eq`, `continuous_u`, `continuous_deriv_u`, `hasDerivAt_u`, `ode`, `point_charge_bc`, `decay_at_infinity` | — | 0 | [`isLinearizedSphericalPB_witness`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L211) |
| [`Chemlib.Electrochemistry.DebyeHuckelActivity.ModelAssumptions`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L376) | `permittivity_pos`, `thermal_pos`, `chargeUnit_pos`, `concentration_nonneg`, `cationMultiplicity_pos`, `anionMultiplicity_pos`, `cationValence_pos`, `anionValence_neg`, `neutral` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L407) |
| [`Chemlib.Electrochemistry.ElectrochemicalPotential.IsIdealElectrochemEquilibrium`](../../Chemlib/Electrochemistry/ElectrochemicalPotential.lean#L91) | `R_pos`, `T_pos`, `F_pos`, `z_ne`, `a1_pos`, `a2_pos`, `balance` | — | 0 | [`isIdealElectrochemEquilibrium_witness`](../../Chemlib/Electrochemistry/ElectrochemicalPotential.lean#L295) |
| [`Chemlib.Electrochemistry.InterfaceKinetics.IsInterfaceKinetics`](../../Chemlib/Electrochemistry/InterfaceKinetics.lean#L52) | `i0_pos`, `f_pos`, `jFwd_pos`, `jRev_pos`, `jFwd_zero`, `jRev_zero`, `detailed_balance_ratio`, `jFwd_strictMono`, `jRev_strictAnti` | — | 0 | [`isInterfaceKinetics_witness`](../../Chemlib/Electrochemistry/InterfaceKinetics.lean#L114) |
| [`Chemlib.Electrochemistry.ModelAssumptions`](../../Chemlib/Electrochemistry/ButlerVolmer.lean#L82) | `i0`, `alpha`, `f`, `i0_pos`, `alpha_pos`, `alpha_lt_one`, `f_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/ButlerVolmer.lean#L95) |
| [`Chemlib.Electrochemistry.NernstEquation.ModelAssumptions`](../../Chemlib/Electrochemistry/NernstEquation.lean#L67) | `E0`, `n`, `n_pos`, `Q`, `Q_pos` | `ThermalState`, `FaradayConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/NernstEquation.lean#L413) |
| [`Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions`](../../Chemlib/Electrochemistry/NernstPlanck.lean#L74) | `z`, `u`, `charged`, `mobility_pos` | `ThermalState`, `FaradayConstant` | 6 | [`model_nonempty`](../../Chemlib/Electrochemistry/NernstPlanck.lean#L91) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ECParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean#L34) | `k1p0`, `k1m0`, `kc`, `kcm`, `β1`, `f`, `k1p0_pos`, `k1m0_pos`, `kc_pos`, `kcm_pos`, `β1_pos`, `β1_lt_one`, `f_pos` | — | 0 | [`ecParams_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean#L322) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.FrumkinParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean#L38) | `K0`, `g`, `γ`, `f`, `K0_pos`, `g_gt`, `γ_mem`, `f_pos` | — | 0 | [`interactingFrumkinParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean#L654) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.ModelAssumptions`](../../Chemlib/Electrochemistry/TafelIdentifiability/Main.lean#L50) | `f`, `c`, `M`, `g`, `f_pos`, `c_pos`, `M_gt_one`, `g_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/TafelIdentifiability/Main.lean#L710) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.EffectiveTwoStatePreEquilibrium`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L97) | `site_balance`, `terminal_balance` | — | 0 | [`twoState_preEquilibrium_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L405) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.ThreeStateCompetitivePreEquilibrium`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L253) | `site_balance`, `first_balance`, `second_balance` | — | 0 | [`threeState_zero_slope_error_example`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L387) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.ThreeStateMultistepQEParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L216) | `K10`, `K20`, `kr`, `β`, `f`, `mr`, `nr`, `q`, `K10_pos`, `K20_pos`, `kr_pos`, `β_pos`, `β_lt_one`, `f_pos`, `nr_le_one`, `q_pos` | — | 0 | [`threeState_zero_slope_error_example`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L387) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.TwoStateMultistepQEParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L64) | `Kpre0`, `kr`, `β`, `f`, `np`, `mp`, `mr`, `nr`, `q`, `Kpre0_pos`, `kr_pos`, `β_pos`, `β_lt_one`, `f_pos`, `nr_le_one`, `q_pos`, `stoich_pos` | — | 0 | [`twoState_preEquilibrium_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L405) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.VHModel.VHParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean#L34) | `k1p0`, `k1m0`, `k2p0`, `k2m0`, `β1`, `β2`, `f`, `k1p0_pos`, `k1m0_pos`, `k2p0_pos`, `k2m0_pos`, `β1_pos`, `β1_lt_one`, `β2_pos`, `β2_lt_one`, `f_pos` | — | 0 | [`vhParams_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean#L368) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.VTModel.VTParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean#L35) | `k1p0`, `k1m0`, `kT`, `β1`, `f`, `k1p0_pos`, `k1m0_pos`, `kT_pos`, `β1_pos`, `β1_lt_one`, `f_pos` | — | 0 | [`recombinationParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean#L441) |
| [`Chemlib.Electrochemistry.TafelKinetics.ModelAssumptions`](../../Chemlib/Electrochemistry/TafelKinetics.lean#L68) | `i0`, `i0_pos`, `alpha`, `alpha_pos`, `alpha_lt_one` | `ThermalState`, `FaradayConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/TafelKinetics.lean#L239) |

### `EnvironmentalAndGeochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean#L91) | `porosity_pos`, `density_nonneg`, `distribution_nonneg`, `dispersion_pos`, `equilibrium`, `time_regular`, `space_regular`, `gradient_regular`, `mass_balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean#L389) |
| [`Chemlib.EnvironmentalAndGeochemistry.DarcyFlow.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean#L114) | `K`, `K_pos`, `theta`, `theta_pos`, `theta_lt_one`, `L`, `L_pos`, `h1`, `h2`, `h2_lt_h1` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean#L384) |
| [`Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean#L43) | `temperature_pos`, `volume_jump_ne` | `CoexistenceAt ph P T` | 0 | [`modelAssumptions_realizable`](../../Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean#L137) |
| [`Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean#L75) | `decay`, `decay_pos`, `contrast`, `contrast_pos`, `edge`, `unitDepth` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean#L189) |

### `Foundations`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Foundations.CourantFischer.ModelAssumptions`](../../Chemlib/Foundations/CourantFischer.lean#L388) | `matrix`, `hermitian`, `state`, `nonzero` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/CourantFischer.lean#L406) |
| [`Chemlib.Foundations.DimensionalLaws.ModelAssumptions`](../../Chemlib/Foundations/DimensionalLaws.lean#L282) | `T`, `k`, `Ea`, `T_pos`, `k_pos`, `Ea_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/DimensionalLaws.lean#L293) |
| [`Chemlib.Foundations.JensenConvexity.ModelAssumptions`](../../Chemlib/Foundations/JensenConvexity.lean#L51) | `w`, `x`, `w_nonneg`, `w_sum` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/JensenConvexity.lean#L242) |
| [`Chemlib.Foundations.LatticeClosureIteration.ModelAssumptions`](../../Chemlib/Foundations/LatticeClosureIteration.lean#L89) | `monotone`, `heightBound` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/LatticeClosureIteration.lean#L246) |
| [`Chemlib.Foundations.MatrixTree.ModelAssumptions`](../../Chemlib/Foundations/MatrixTree.lean#L494) | `loopless`, `connected` | — | 0 | [`nontrivial_modelAssumptions_witness`](../../Chemlib/Foundations/MatrixTree.lean#L506) |
| [`Chemlib.Foundations.MotzkinTransposition.ModelAssumptions`](../../Chemlib/Foundations/MotzkinTransposition.lean#L281) | `nonnegative`, `strict` | — | 0 | [`modelAssumptions_satisfiable`](../../Chemlib/Foundations/MotzkinTransposition.lean#L291) |
| [`Chemlib.Foundations.PerronFrobenius.ModelAssumptions`](../../Chemlib/Foundations/PerronFrobenius.lean#L566) | `nonnegative`, `positive_power` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/PerronFrobenius.lean#L588) |
| [`Chemlib.Foundations.Premises.BoltzmannConstant`](../../Chemlib/Foundations/Premises.lean#L49) | `kB`, `kB_pos` | — | 0 | [`boltzmannConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L75) |
| [`Chemlib.Foundations.Premises.FaradayConstant`](../../Chemlib/Foundations/Premises.lean#L55) | `F`, `F_pos` | — | 0 | [`faradayConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L78) |
| [`Chemlib.Foundations.Premises.GasConstant`](../../Chemlib/Foundations/Premises.lean#L43) | `R`, `R_pos` | — | 0 | [`gasConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L72) |
| [`Chemlib.Foundations.Premises.PlanckConstant`](../../Chemlib/Foundations/Premises.lean#L61) | `h`, `h_pos` | — | 0 | [`planckConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L81) |
| [`Chemlib.Foundations.Premises.PositiveTemperature`](../../Chemlib/Foundations/Premises.lean#L37) | `T`, `T_pos` | — | 0 | [`positiveTemperature_nonempty`](../../Chemlib/Foundations/Premises.lean#L69) |
| [`Chemlib.Foundations.Premises.ThermalState`](../../Chemlib/Foundations/Premises.lean#L67) | — | `PositiveTemperature`, `GasConstant` | 4 | [`thermalState_nonempty`](../../Chemlib/Foundations/Premises.lean#L84) |
| [`Chemlib.Foundations.UnitSystems.UnitScale`](../../Chemlib/Foundations/UnitSystems.lean#L35) | `scale`, `scale_pos` | — | 0 | [`unitScale_nonempty`](../../Chemlib/Foundations/UnitSystems.lean#L236) |

### `Kinetics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Kinetics.ArrheniusLaw.ModelAssumptions`](../../Chemlib/Kinetics/ArrheniusLaw.lean#L68) | `A`, `A_pos`, `Ea`, `Ea_pos` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/ArrheniusLaw.lean#L530) |
| [`Chemlib.Kinetics.CollisionTheory.ModelAssumptions`](../../Chemlib/Kinetics/CollisionTheory.lean#L122) | `k`, `k_pos`, `mu`, `mu_pos`, `sigma`, `sigma_pos`, `nA`, `nA_pos`, `nB`, `nB_pos` | `Foundations.Premises.PositiveTemperature` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/CollisionTheory.lean#L291) |
| [`Chemlib.Kinetics.DiffusionControlled.ModelAssumptions`](../../Chemlib/Kinetics/DiffusionControlled.lean#L272) | `radius`, `diffusion`, `bulkConcentration`, `reactivity`, `concentration`, `slope`, `radius_pos`, `diffusion_pos`, `bulk_pos`, `reactivity_nonneg`, `exterior`, `boundary` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/DiffusionControlled.lean#L299) |
| [`Chemlib.Kinetics.DiffusionControlled.SteadyExterior`](../../Chemlib/Kinetics/DiffusionControlled.lean#L75) | `gradient`, `conservation`, `farField` | — | 0 | [`steadyExterior_witness`](../../Chemlib/Kinetics/DiffusionControlled.lean#L309) |
| [`Chemlib.Kinetics.FirstOrderRateLaws.ModelAssumptions`](../../Chemlib/Kinetics/FirstOrderRateLaws.lean#L50) | `k`, `c`, `rate_pos`, `initial_pos`, `balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/FirstOrderRateLaws.lean#L178) |
| [`Chemlib.Kinetics.ReversibleFirstOrder.ModelAssumptions`](../../Chemlib/Kinetics/ReversibleFirstOrder.lean#L38) | `kf`, `kr`, `forward_pos`, `reverse_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/ReversibleFirstOrder.lean#L238) |
| [`Chemlib.Kinetics.TransitionStateTheory.ModelAssumptions`](../../Chemlib/Kinetics/TransitionStateTheory.lean#L76) | `mass`, `planck`, `trans`, `surface`, `reactant`, `qSurface`, `qReactant`, `mass_pos`, `planck_pos`, `trans_nonneg`, `trans_le_one`, `reactant_pos`, `qSurface_pos`, `qReactant_pos`, `quasiEquilibrium` | `ThermalState`, `BoltzmannConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/TransitionStateTheory.lean#L300) |

### `MaterialsAndSolidState`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.MaterialsAndSolidState.AvramiKinetics.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/AvramiKinetics.lean#L66) | `nucleation_pos`, `shape_pos`, `speed_pos`, `initial`, `impingement` | — | 0 | [`spherical_growth_modelAssumptions_witness`](../../Chemlib/MaterialsAndSolidState/AvramiKinetics.lean#L266) |
| [`Chemlib.MaterialsAndSolidState.BornLandeLattice.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/BornLandeLattice.lean#L333) | `madelung`, `valence`, `chargeUnit`, `permittivity`, `avogadro`, `repulsion`, `exponent`, `volumeFactor`, `madelung_pos`, `valence_ne_zero`, `chargeUnit_pos`, `permittivity_pos`, `avogadro_pos`, `repulsion_pos`, `exponent_gt_one`, `volumeFactor_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/BornLandeLattice.lean#L391) |
| [`Chemlib.MaterialsAndSolidState.DulongPetit.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/DulongPetit.lean#L179) | `atoms`, `atoms_pos`, `theta`, `theta_pos` | `PositiveTemperature`, `BoltzmannConstant` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/DulongPetit.lean#L947) |
| [`Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L55) | `atoms_pos`, `planck_pos`, `frequency_pos`, `boltzmann_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L271) |
| [`Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.Solid`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L44) | `atoms`, `planck`, `frequency`, `boltzmann` | — | 0 | [`solid_witness`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L274) |

### `NuclearAndRadiochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.NuclearAndRadiochemistry.DecayChains.SerialChain`](../../Chemlib/NuclearAndRadiochemistry/DecayChains.lean#L57) | `lam`, `lam_pos`, `N`, `S`, `ode` | — | 0 | [`batemanChain`](../../Chemlib/NuclearAndRadiochemistry/DecayChains.lean#L506) |
| [`Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean#L44) | `mu`, `beam`, `mu_pos`, `incident_pos`, `balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean#L229) |
| [`Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean#L47) | `lam`, `lam_pos`, `A0`, `A0_pos`, `A`, `A_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean#L249) |

### `OrganicAndInorganic`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.OrganicAndInorganic.CarbocationHyperconjugationStability.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean#L280) | `sigma`, `p`, `beta`, `induction`, `levels_ordered`, `coupled`, `induction_nonneg`, `hydride`, `neutralOffset`, `background`, `ion`, `alkane`, `ion_balance`, `alkane_balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/OrganicAndInorganic/CarbocationHyperconjugationStability.lean#L316) |
| [`Chemlib.OrganicAndInorganic.HammettEquation.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/HammettEquation.lean#L57) | `rho`, `sigma`, `Kref`, `Kref_pos` | `ThermalState` | 4 | [`nontrivial_modelAssumptions_witness`](../../Chemlib/OrganicAndInorganic/HammettEquation.lean#L215) |
| [`Chemlib.OrganicAndInorganic.KineticIsotopeEffect.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean#L385) | `light`, `heavy`, `reactant`, `transition`, `temperature`, `light_pos`, `mass_order`, `transition_pos`, `softening`, `temperature_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/OrganicAndInorganic/KineticIsotopeEffect.lean#L402) |

### `PolymerAndSoftMatter`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean#L321) | `segments`, `segments_pos`, `length`, `length_pos` | — | 0 | [`unitChain`](../../Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean#L330) |
| [`Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean#L69) | `internalEnergy` | `Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions`, `Chemlib.Foundations.Premises.BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean#L74) |
| [`Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean#L56) | `Mn`, `V1`, `vBar`, `χ`, `Mn_pos`, `V1_pos`, `vBar_pos` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean#L228) |
| [`Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/StokesEinstein.lean#L49) | `k`, `k_pos`, `eta`, `eta_pos`, `a`, `a_pos`, `kappa`, `kappa_pos` | `PositiveTemperature` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/StokesEinstein.lean#L302) |
| [`Chemlib.PolymerAndSoftMatter.WettingCapillarity.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean#L250) | `sv`, `sl`, `lv`, `density`, `gravity`, `radius`, `height`, `pressureJump`, `curvature`, `tension_pos`, `density_pos`, `gravity_pos`, `radius_pos`, `wall_projection`, `hydrostatic`, `stationary` | — | 0 | [`nontrivial_capillary_rise_witness`](../../Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean#L290) |

### `QuantumChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.QuantumChemistry.AngularMomentum.Cartesian`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L57) | `xy`, `yz`, `zx` | — | 0 | [`spinHalf_cartesian`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L72) |
| [`Chemlib.QuantumChemistry.AngularMomentum.LadderBasis`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L235) | `highest`, `weight`, `top_killed`, `bottom_killed`, `basis`, `basis_eq` | — | 0 | [`spinHalf_ladderBasis`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L367) |
| [`Chemlib.QuantumChemistry.AngularMomentum.ModelAssumptions`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L333) | `x`, `y`, `z`, `relations`, `irreducible` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L362) |
| [`Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions`](../../Chemlib/QuantumChemistry/BrillouinTheorem.lean#L125) | `H`, `symmetric`, `h`, `g`, `rule`, `hermitian`, `stationary` | — | 0 | [`nontrivial_hf_modelAssumptions_witness`](../../Chemlib/QuantumChemistry/BrillouinTheorem.lean#L222) |
| [`Chemlib.QuantumChemistry.DeterminantExpansion.ModelAssumptions`](../../Chemlib/QuantumChemistry/DeterminantExpansion.lean#L70) | `psi`, `occupied` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/DeterminantExpansion.lean#L184) |
| [`Chemlib.QuantumChemistry.GaussianIntegrals.ModelAssumptions`](../../Chemlib/QuantumChemistry/GaussianIntegrals.lean#L458) | `exponent`, `exponent_pos`, `position`, `angular` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/GaussianIntegrals.lean#L493) |
| [`Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions`](../../Chemlib/QuantumChemistry/PerturbationSeries.lean#L70) | `base`, `level`, `simple`, `diagonal`, `coupling`, `block`, `hermitian` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/PerturbationSeries.lean#L587) |
| [`Chemlib.QuantumChemistry.SlaterDeterminant.ModelAssumptions`](../../Chemlib/QuantumChemistry/SlaterDeterminant.lean#L233) | `basis`, `orbitals`, `orthonormal` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/SlaterDeterminant.lean#L250) |
| [`Chemlib.QuantumChemistry.SpinHalf.ModelAssumptions`](../../Chemlib/QuantumChemistry/SpinHalf.lean#L89) | `psi`, `pure` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/SpinHalf.lean#L278) |

### `SpectroscopyAndPhotochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L102) | `lower_pos`, `boltzmann`, `balance` | — | 0 | [`planckEquilibrium_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L316) |
| [`Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L63) | `nu`, `c`, `g1`, `g2`, `nu_pos`, `c_pos`, `g1_pos`, `g2_pos` | `PlanckConstant`, `BoltzmannConstant` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L77) |
| [`Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean#L147) | `intensity_pos`, `lifetime_pos`, `correlation_pos`, `intensity_law`, `anisotropy_law` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean#L278) |
| [`Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean#L320) | `h`, `J`, `K`, `J_symm`, `K_symm`, `JK_self`, `S`, `homo`, `homo_mem`, `homo_max`, `virtual`, `virtual_not_mem` | — | 0 | [`interacting_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean#L374) |
| [`Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.IsRigidRotorMultiplet`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L121) | `B_pos`, `relations`, `ladder`, `hamiltonian_eq` | — | 0 | [`isRigidRotorMultiplet_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L175) |
| [`Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L60) | `B`, `B_pos`, `kT`, `kT_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L494) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.EnergyJet`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L76) | `u`, `v`, `firstCentre`, `firstSide`, `secondCentre`, `secondSide` | — | 0 | [`groundRotor_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L323) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L295) | `B`, `B_pos`, `mu`, `polar`, `field`, `applied` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L320) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.Sector`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L45) | `gap`, `diagonal`, `coupling`, `block` | — | 0 | [`groundRotor_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L323) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsEuclideanInvariantEquilibrium`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L556) | `hasGrad`, `equilibrium`, `hasHessian`, `trans_invariant`, `rot_invariant` | — | 0 | [`isEuclideanInvariantEquilibrium_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L781) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L370) | `rigid_zero` | `ModelAssumptions N` | 0 | [`diatomic_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L478) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L359) | `position`, `mass`, `mass_pos`, `force`, `force_psd` | — | 0 | [`diatomic_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L478) |

### `StatisticalMechanics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions`](../../Chemlib/StatisticalMechanics/BrownianLangevin.lean#L51) | `k`, `m`, `γ`, `Γ`, `k_pos`, `m_pos`, `γ_pos`, `moment`, `moment_ode`, `equilibrium` | `PositiveTemperature` | 2 | [`model_nonempty`](../../Chemlib/StatisticalMechanics/BrownianLangevin.lean#L68) |
| [`Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble`](../../Chemlib/StatisticalMechanics/EnsembleCore.lean#L54) | `nonempty`, `summable_weight`, `summable_energy`, `summable_sq` | `DiscreteEnsemble ι` | 0 | [`summableEnsemble_nonempty`](../../Chemlib/StatisticalMechanics/EnsembleCore.lean#L425) |
| [`Chemlib.StatisticalMechanics.Equipartition.ModelAssumptions`](../../Chemlib/StatisticalMechanics/Equipartition.lean#L81) | `k`, `k_pos`, `c`, `c_pos` | `PositiveTemperature` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/Equipartition.lean#L89) |
| [`Chemlib.StatisticalMechanics.GrandCanonical.IsGrandEnsemble`](../../Chemlib/StatisticalMechanics/GrandCanonical.lean#L37) | `nonneg`, `supported` | — | 0 | [`isGrandEnsemble_witness`](../../Chemlib/StatisticalMechanics/GrandCanonical.lean#L201) |
| [`Chemlib.StatisticalMechanics.IsingChain.ModelAssumptions`](../../Chemlib/StatisticalMechanics/IsingChain.lean#L39) | `β`, `J`, `h`, `positive` | — | 0 | [`model_nonempty`](../../Chemlib/StatisticalMechanics/IsingChain.lean#L48) |
| [`Chemlib.StatisticalMechanics.MeanFieldMagnetization.ModelAssumptions`](../../Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean#L737) | `exchange_pos`, `coordination_pos`, `boltzmann_pos`, `temperature_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean#L794) |
| [`Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.ModelAssumptions`](../../Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean#L217) | `State`, `shells`, `energy`, `level`, `occupied`, `k`, `k_pos`, `count`, `interpolates`, `slope`, `count_deriv`, `growth`, `caloric`, `caloric_regular`, `caloric_inverse` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean#L243) |
| [`Chemlib.StatisticalMechanics.RandomWalkDiffusion.ModelAssumptions`](../../Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean#L241) | `stepLength`, `stepTime`, `length_pos`, `time_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean#L249) |

### `Structure`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Structure.AutomorphismActions.ModelAssumptions`](../../Chemlib/Structure/AutomorphismActions.lean#L101) | `Gr`, `lab`, `lab_invariant`, `v` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Structure/AutomorphismActions.lean#L416) |
| [`Chemlib.Structure.BurnsideOrbits.ModelAssumptions`](../../Chemlib/Structure/BurnsideOrbits.lean#L76) | `nonempty_sites` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Structure/BurnsideOrbits.lean#L289) |
| [`Chemlib.Structure.ChemicalGraph.LabeledMolecularGraph`](../../Chemlib/Structure/ChemicalGraph.lean#L40) | `graph`, `elem`, `bondOrder`, `formalCharge`, `bondOrder_eq_zero_of_not_mem`, `bondOrder_pos_of_mem` | — | 0 | [`waterGraph`](../../Chemlib/Structure/ChemicalGraph.lean#L276) |
| [`Chemlib.Structure.DegreeSequences.ModelAssumptions`](../../Chemlib/Structure/DegreeSequences.lean#L669) | `nonincreasing`, `valence_bound` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Structure/DegreeSequences.lean#L687) |
| [`Chemlib.Structure.PolyaEnumeration.ModelAssumptions`](../../Chemlib/Structure/PolyaEnumeration.lean#L301) | `available_colour` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Structure/PolyaEnumeration.lean#L314) |

### `SurfaceAndCatalysis`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.SurfaceAndCatalysis.ArrheniusLaw.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean#L45) | `A`, `A_pos`, `Ea`, `Ea_pos`, `B`, `B_pos`, `Hads`, `p`, `p_pos` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean#L211) |
| [`Chemlib.SurfaceAndCatalysis.CatalyticCycle.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean#L292) | `a`, `b`, `c`, `d`, `loading`, `x`, `y`, `forwardOne_pos`, `reverseOne_pos`, `forwardTwo_pos`, `reverseTwo_pos`, `loading_pos`, `siteBalance`, `fluxBalance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean#L332) |
| [`Chemlib.SurfaceAndCatalysis.CompetitiveLangmuir.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean#L75) | `K1`, `K1_pos`, `K2`, `K2_pos`, `p1`, `p1_pos`, `p2`, `p2_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean#L214) |
| [`Chemlib.SurfaceAndCatalysis.EyringTST.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/EyringTST.lean#L271) | `E0`, `reactantA`, `reactantB`, `activated` | `PositiveTemperature`, `BoltzmannConstant`, `PlanckConstant` | 6 | [`modelAssumptions_nonempty_witness`](../../Chemlib/SurfaceAndCatalysis/EyringTST.lean#L303) |
| [`Chemlib.SurfaceAndCatalysis.FowlerGuggenheim.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean#L79) | `k`, `z`, `w`, `p`, `p0`, `x`, `k_pos`, `z_pos`, `p_pos`, `p0_pos`, `interior_coverage` | `Foundations.Premises.PositiveTemperature` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean#L108) |
| [`Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean#L61) | `ka`, `ka_pos`, `kd`, `kd_pos`, `nMax`, `nMax_pos`, `p`, `p_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean#L409) |
| [`Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean#L76) | `kRed`, `kOx`, `pR`, `pO`, `kRed_pos`, `kOx_pos`, `pR_pos`, `pO_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean#L90) |
| [`Chemlib.SurfaceAndCatalysis.MetalDispersion.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/MetalDispersion.lean#L83) | `atomicVolume`, `footprint`, `diameter`, `volume_pos`, `footprint_pos`, `diameter_pos`, `sites_le_atoms` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/MetalDispersion.lean#L235) |
| [`Chemlib.SurfaceAndCatalysis.Occupancy.IsSiteEquilibrium`](../../Chemlib/SurfaceAndCatalysis/Occupancy.lean#L50) | `ka_pos`, `kd_pos`, `p_pos`, `simplex`, `balance` | — | 0 | [`isSiteEquilibrium_witness`](../../Chemlib/SurfaceAndCatalysis/Occupancy.lean#L124) |
| [`Chemlib.SurfaceAndCatalysis.TemkinIsotherm.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean#L56) | `K`, `a`, `p`, `K_pos`, `a_pos`, `p_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean#L67) |
| [`Chemlib.SurfaceAndCatalysis.ThermalDesorption.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean#L63) | `energy`, `prefactor`, `heatingRate`, `gasConstant`, `initialTemp`, `initialCoverage`, `energy_pos`, `prefactor_pos`, `heatingRate_pos`, `gasConstant_pos`, `initialTemp_pos`, `initialCoverage_mem` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean#L767) |

### `Thermodynamics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Thermodynamics.ActivityCoefficients.ModelAssumptions`](../../Chemlib/Thermodynamics/ActivityCoefficients.lean#L148) | `open_domain`, `homogeneous`, `differentiable`, `thermal_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/ActivityCoefficients.lean#L301) |
| [`Chemlib.Thermodynamics.ActivityKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L141) | `kForward`, `kReverse`, `kForward_pos`, `kReverse_pos`, `activity`, `activity_pos`, `ratio` | — | 0 | [`exchangeActivity`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L270) |
| [`Chemlib.Thermodynamics.ClapeyronEquation.IdealVapourAt`](../../Chemlib/Thermodynamics/ClapeyronEquation.lean#L107) | `temperature_pos`, `pressure_pos`, `gasConstant_pos`, `idealGas`, `condensedVolume` | `CoexistenceAt ph p T` | 0 | [`idealVapourAt_witness`](../../Chemlib/Thermodynamics/ClapeyronEquation.lean#L336) |
| [`Chemlib.Thermodynamics.ClausiusInequality.ModelAssumptions`](../../Chemlib/Thermodynamics/ClausiusInequality.lean#L97) | `reference`, `origin`, `possible`, `compose`, `kelvinPlanck`, `carnot`, `access` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/ClausiusInequality.lean#L301) |
| [`Chemlib.Thermodynamics.EquilibriumReservoirs`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L204) | `referencePotential`, `exactAffinity` | — | 0 | [`exchangeReservoirs`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L306) |
| [`Chemlib.Thermodynamics.FreeEnergyPotential`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L198) | `energy`, `gradient` | — | 0 | [`exchangeFreeEnergy`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L293) |
| [`Chemlib.Thermodynamics.GibbsDuhem.ExtensiveOn`](../../Chemlib/Thermodynamics/GibbsDuhem.lean#L35) | `isOpen`, `smul_mem`, `map_smul` | — | 0 | [`extensiveOn_witness`](../../Chemlib/Thermodynamics/GibbsDuhem.lean#L176) |
| [`Chemlib.Thermodynamics.GibbsHelmholtz.GibbsAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L47) | `energy`, `state`, `temp_eq`, `pressure_eq` | — | 0 | [`quadratic_gibbsAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L202) |
| [`Chemlib.Thermodynamics.GibbsHelmholtz.HelmholtzAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L54) | `energy`, `entropy`, `temp_eq` | — | 0 | [`quadratic_helmholtzAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L191) |
| [`Chemlib.Thermodynamics.IdealSolutionMixing.ModelAssumptions`](../../Chemlib/Thermodynamics/IdealSolutionMixing.lean#L77) | `n_pos`, `pStar`, `pStar_pos`, `N`, `N_pos` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/IdealSolutionMixing.lean#L86) |
| [`Chemlib.Thermodynamics.LeverRule.ModelAssumptions`](../../Chemlib/Thermodynamics/LeverRule.lean#L85) | `xL`, `xV`, `x`, `hsep`, `hxL`, `hxV` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/LeverRule.lean#L96) |
| [`Chemlib.Thermodynamics.LocalDetailedBalance`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L120) | `muX`, `muY`, `muElectron`, `balance` | — | 0 | [`exchangeBalance`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L282) |
| [`Chemlib.Thermodynamics.MaxwellRelations.ChartAt`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L170) | `through`, `smooth`, `solves` | — | 0 | [`chartAt_witness`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L350) |
| [`Chemlib.Thermodynamics.MaxwellRelations.ModelAssumptions`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L303) | `energySmooth`, `temperatureVolume`, `entropyPressure`, `temperaturePressure` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L310) |
| [`Chemlib.Thermodynamics.PhaseCoexistence.CoexistenceAt`](../../Chemlib/Thermodynamics/PhaseCoexistence.lean#L64) | `first_diff`, `second_diff`, `pressure_diff`, `equilibrium` | — | 0 | [`coexistenceAt_witness`](../../Chemlib/Thermodynamics/PhaseCoexistence.lean#L157) |
| [`Chemlib.Thermodynamics.PositiveKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L51) | `domain`, `forward`, `reverse`, `forward_pos`, `reverse_pos` | — | 0 | [`exchangeKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L262) |
| [`Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions`](../../Chemlib/Thermodynamics/VanDerWaals.lean#L79) | `attraction_pos`, `excludedVolume_pos`, `gasConstant_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/VanDerWaals.lean#L88) |
| [`Chemlib.Thermodynamics.VanTHoffEquation.ModelAssumptions`](../../Chemlib/Thermodynamics/VanTHoffEquation.lean#L45) | `gas_pos`, `interval`, `temp_pos`, `products`, `reactants` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/VanTHoffEquation.lean#L321) |
