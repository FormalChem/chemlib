# Chemlib 前提账目

> 英文版：[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md)；本页为中文镜像，条目与数据与英文版逐一对应。

本页由 `scripts/docs_build.py` 扫描 `Chemlib/**/*.lean` 源码生成，记录每个承载前提的结构体：完整的 Lean 限定名与声明位置、`where` 块中的本地显式字段、`extends` 列出的父结构、沿继承链来自 `Chemlib/Foundations/Premises.lean` 共享前提底座的字段数，以及同文件中构造该结构体实例的公开见证声明。

阅读约定：结构体名称以 `Assumptions`、`Hypotheses`、`Premise` 或 `Regularity` 结尾，或属于显式列出的承载前提结构体。`结构` 与 `见证` 列给出 Lean 限定名，链接指向源文件中的声明行；`本地字段` 列出结构体 `where` 块内的显式字段名，经 `extends` 继承的字段属于父结构，不在子结构处重复计数；`父结构` 为 `extends` 子句列出的父结构；`继承自 Premises` 为沿继承链继承自共享前提底座的字段数。

## 域汇总

| 域 | 结构体 | 本地字段 | 继承自 Premises | 见证 |
|---|---:|---:|---:|---:|
| `AnalyticalChemistry` | 6 | 29 | 0 | 6 |
| `Biochemistry` | 5 | 37 | 0 | 5 |
| `ChemicalEngineering` | 13 | 118 | 4 | 13 |
| `ComputationalChemistry` | 1 | 9 | 0 | 1 |
| `Dynamics` | 5 | 23 | 0 | 5 |
| `Electrochemistry` | 15 | 132 | 18 | 15 |
| `EnvironmentalAndGeochemistry` | 4 | 14 | 0 | 4 |
| `Foundations` | 15 | 24 | 16 | 15 |
| `Kinetics` | 6 | 52 | 12 | 6 |
| `MaterialsAndSolidState` | 6 | 30 | 2 | 6 |
| `NuclearAndRadiochemistry` | 5 | 44 | 0 | 5 |
| `OrganicAndInorganic` | 2 | 28 | 0 | 2 |
| `PolymerAndSoftMatter` | 7 | 38 | 12 | 7 |
| `QuantumChemistry` | 5 | 27 | 0 | 5 |
| `SpectroscopyAndPhotochemistry` | 9 | 48 | 4 | 9 |
| `StatisticalMechanics` | 9 | 59 | 6 | 9 |
| `Structure` | 2 | 12 | 0 | 2 |
| `SurfaceAndCatalysis` | 3 | 21 | 0 | 3 |
| `Thermodynamics` | 20 | 89 | 0 | 20 |
| 合计 | 138 | 834 | 74 | 138 |

## 域明细

### `AnalyticalChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.AnalyticalChemistry.AcidBase.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/AcidBase.lean#L64) | `ka_pos`, `ca_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/AcidBase.lean#L68) |
| [`Chemlib.AnalyticalChemistry.Chromatography.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/Chromatography.lean#L77) | `length_pos`, `eddy_nonneg`, `diffusion_pos`, `massTransfer_pos`, `selectivity_gt_one`, `retention_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/Chromatography.lean#L85) |
| [`Chemlib.AnalyticalChemistry.KineticMethodsOfAnalysis.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/KineticMethodsOfAnalysis.lean#L51) | `k`, `c`, `k_pos`, `initial_nonneg`, `ode` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/KineticMethodsOfAnalysis.lean#L60) |
| [`Chemlib.AnalyticalChemistry.QualityControlCharts.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/QualityControlCharts.lean#L54) | `target`, `v`, `size_pos`, `variance_pos`, `reading`, `law`, `independent` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/QualityControlCharts.lean#L70) |
| [`Chemlib.AnalyticalChemistry.SolventExtractionDistribution.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean#L46) | `partition_pos`, `aqueous_volume_pos`, `organic_volume_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean#L51) |
| [`Chemlib.AnalyticalChemistry.WeightedCalibrationRegression.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/WeightedCalibrationRegression.lean#L262) | `design`, `scale_pos`, `square_integrable`, `independent`, `response_mean`, `response_variance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/WeightedCalibrationRegression.lean#L277) |

### `Biochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Biochemistry.EnzymeTemperatureOptimum.ModelAssumptions`](../../Chemlib/Biochemistry/EnzymeTemperatureOptimum.lean#L310) | `Ac`, `Ea`, `Ad`, `Ed`, `R`, `t`, `k`, `Ac_pos`, `Ea_pos`, `Ad_pos`, `Ed_pos`, `R_pos`, `t_nonneg`, `k_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Biochemistry/EnzymeTemperatureOptimum.lean#L341) |
| [`Chemlib.Biochemistry.KineticProofreading.ModelAssumptions`](../../Chemlib/Biochemistry/KineticProofreading.lean#L207) | `gap`, `thermal`, `k`, `drive`, `gap_pos`, `thermal_pos`, `k_pos`, `drive_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Biochemistry/KineticProofreading.lean#L226) |
| [`Chemlib.Biochemistry.MetabolicControlAnalysis.ModelAssumptions`](../../Chemlib/Biochemistry/MetabolicControlAnalysis.lean#L79) | `state_one`, `kinetics_one`, `state_diff`, `kinetics_diff`, `steady`, `regular` | — | 0 | [`modelAssumptions_satisfiable`](../../Chemlib/Biochemistry/MetabolicControlAnalysis.lean#L272) |
| [`Chemlib.Biochemistry.ProteinLigandBindingAdair.ModelAssumptions`](../../Chemlib/Biochemistry/ProteinLigandBindingAdair.lean#L116) | `sites_pos`, `unbound`, `nonnegative`, `fully_bound_pos` | — | 0 | [`fourSite_cooperativity_counterexample`](../../Chemlib/Biochemistry/ProteinLigandBindingAdair.lean#L378) |
| [`Chemlib.Biochemistry.WymanLinkage.ModelAssumptions`](../../Chemlib/Biochemistry/WymanLinkage.lean#L59) | `countX`, `countY`, `coeff`, `nonneg`, `supported` | — | 0 | [`twoSiteExample`](../../Chemlib/Biochemistry/WymanLinkage.lean#L301) |

### `ChemicalEngineering`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.ChemicalEngineering.BubbleDewPoint.IsIdealVLEFromChemicalPotential`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L85) | `R_pos`, `T_pos`, `pressure_pos`, `ref_pos`, `sat_pos`, `liquid_nonneg`, `liquid_sum`, `partialP_nonneg`, `partialP_sum`, `vapor_def`, `pure_equilibrium`, `mixture_equilibrium`, `zero_component_partialP` | — | 0 | [`isIdealVLEFromChemicalPotential_witness`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L146) |
| [`Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L44) | `P`, `x`, `y`, `sat`, `partialP`, `pressure_pos`, `sat_pos`, `liquid_nonneg`, `vapor_nonneg`, `liquid_sum`, `vapor_sum`, `raoult`, `dalton` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L64) |
| [`Chemlib.ChemicalEngineering.FickDiffusion.IsDiluteMobilityTransport`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L79) | `mobility_pos`, `R_pos`, `T_pos`, `thickness_pos`, `left_value`, `right_value`, `concentration_continuous`, `flux_continuous`, `concentration_pos`, `mobility_flux`, `steady` | — | 0 | [`isDiluteMobilityTransport_witness`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L134) |
| [`Chemlib.ChemicalEngineering.FickDiffusion.ModelAssumptions`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L68) | `diffusivity_pos`, `thickness_pos`, `left_value`, `right_value`, `concentration_continuous`, `flux_continuous`, `fick`, `steady` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L321) |
| [`Chemlib.ChemicalEngineering.FlashCalculation.ModelAssumptions`](../../Chemlib/ChemicalEngineering/FlashCalculation.lean#L42) | `feed_pos`, `feed_sum`, `ratio_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/FlashCalculation.lean#L399) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.CocurrentBalance`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L290) | `U_pos`, `Ch_pos`, `Cc_pos`, `A_pos`, `hot_ode`, `cold_ode`, `driving_pos` | — | 0 | [`cocurrentBalance_witness`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L518) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.CountercurrentBalance`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L280) | `U_pos`, `Ch_pos`, `Cc_pos`, `A_pos`, `hot_ode`, `cold_ode`, `driving_pos` | — | 0 | [`countercurrentBalance_witness`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L512) |
| [`Chemlib.ChemicalEngineering.HenryLaw.ModelAssumptions`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L247) | `U`, `z`, `differentiable`, `minimum`, `pRef`, `p`, `x`, `gas`, `liq`, `pRef_pos`, `p_pos`, `x_pos`, `gas_model`, `liquid_model` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L348) |
| [`Chemlib.ChemicalEngineering.HenryLaw.NonIdealModelAssumptions`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L290) | `R_pos`, `T_pos`, `pRef_pos`, `p_pos`, `x_pos`, `x_le_one`, `gamma_pos`, `realization` | — | 0 | [`nonIdeal_witness`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L352) |
| [`Chemlib.ChemicalEngineering.Reactors.IsSteadyCSTRBalance`](../../Chemlib/ChemicalEngineering/Reactors.lean#L334) | `Q_pos`, `V_pos`, `rate_pos`, `balance` | — | 0 | [`isSteadyCSTRBalance_witness`](../../Chemlib/ChemicalEngineering/Reactors.lean#L390) |
| [`Chemlib.ChemicalEngineering.Reactors.IsSteadyPFRProfile`](../../Chemlib/ChemicalEngineering/Reactors.lean#L341) | `v_pos`, `L_pos`, `inlet_gt_outlet`, `inlet_value`, `outlet_value`, `rate_continuous`, `rate_pos`, `profile_in_range`, `ode` | — | 0 | [`isSteadyPFRProfile_witness`](../../Chemlib/ChemicalEngineering/Reactors.lean#L394) |
| [`Chemlib.ChemicalEngineering.Transport.IsSlabReactionDiffusion`](../../Chemlib/ChemicalEngineering/Transport.lean#L276) | `D_pos`, `k_pos`, `L_pos`, `cs_pos`, `continuous_c`, `continuous_deriv`, `hasDerivAt_c`, `ode`, `symmetry_zero`, `surface_value` | — | 0 | [`isSlabReactionDiffusion_witness`](../../Chemlib/ChemicalEngineering/Transport.lean#L486) |
| [`Chemlib.ChemicalEngineering.Transport.IsSphereReactionDiffusion`](../../Chemlib/ChemicalEngineering/Transport.lean#L293) | `D_pos`, `k_pos`, `R_pos`, `cs_pos`, `u_eq`, `u_zero`, `u_surface`, `continuous_u`, `continuous_deriv_u`, `hasDerivAt_u`, `ode` | — | 0 | [`isSphereReactionDiffusion_witness`](../../Chemlib/ChemicalEngineering/Transport.lean#L570) |

### `ComputationalChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.ComputationalChemistry.CoupledClusterExponential.ModelAssumptions`](../../Chemlib/ComputationalChemistry/CoupledClusterExponential.lean#L56) | `H`, `T`, `ref`, `grade`, `electrons`, `hermitian`, `ref_grade`, `bounded`, `excitation` | — | 0 | [`model_exists`](../../Chemlib/ComputationalChemistry/CoupledClusterExponential.lean#L392) |

### `Dynamics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Dynamics.BoundedSpeedDescent`](../../Chemlib/Dynamics/Flow.lean#L130) | `compactSet`, `compact`, `confined`, `speedBound`, `speed`, `continuousDissipation`, `nonneg`, `lowerBound`, `boundedBelow`, `descent` | — | 0 | [`exponentialDescent`](../../Chemlib/Dynamics/Flow.lean#L146) |
| [`Chemlib.Dynamics.Brusselator.ModelAssumptions`](../../Chemlib/Dynamics/Brusselator.lean#L40) | `A`, `B`, `A_pos`, `B_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/Brusselator.lean#L366) |
| [`Chemlib.Dynamics.DetailedBalance.IsGenerator`](../../Chemlib/Dynamics/DetailedBalance.lean#L119) | `row_sum`, `offDiag` | — | 0 | [`twoState_generator`](../../Chemlib/Dynamics/DetailedBalance.lean#L535) |
| [`Chemlib.Dynamics.DetailedBalance.ModelAssumptions`](../../Chemlib/Dynamics/DetailedBalance.lean#L128) | `generator`, `irreducible`, `positive`, `normalized`, `balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/DetailedBalance.lean#L529) |
| [`Chemlib.Dynamics.LaSalle.ModelAssumptions`](../../Chemlib/Dynamics/LaSalle.lean#L39) | `flow`, `solves` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/LaSalle.lean#L520) |

### `Electrochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Electrochemistry.DebyeHuckelActivity.IsLinearizedSphericalPB`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L122) | `eps_pos`, `k_pos`, `u_eq`, `continuous_u`, `continuous_deriv_u`, `hasDerivAt_u`, `ode`, `point_charge_bc`, `decay_at_infinity` | — | 0 | [`isLinearizedSphericalPB_witness`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L213) |
| [`Chemlib.Electrochemistry.ElectrochemicalPotential.IsIdealElectrochemEquilibrium`](../../Chemlib/Electrochemistry/ElectrochemicalPotential.lean#L95) | `R_pos`, `T_pos`, `F_pos`, `z_ne`, `a1_pos`, `a2_pos`, `balance` | — | 0 | [`isIdealElectrochemEquilibrium_witness`](../../Chemlib/Electrochemistry/ElectrochemicalPotential.lean#L299) |
| [`Chemlib.Electrochemistry.InterfaceKinetics.IsInterfaceKinetics`](../../Chemlib/Electrochemistry/InterfaceKinetics.lean#L53) | `i0_pos`, `f_pos`, `jFwd_pos`, `jRev_pos`, `jFwd_zero`, `jRev_zero`, `detailed_balance_ratio`, `jFwd_strictMono`, `jRev_strictAnti` | — | 0 | [`isInterfaceKinetics_witness`](../../Chemlib/Electrochemistry/InterfaceKinetics.lean#L115) |
| [`Chemlib.Electrochemistry.LiquidJunction.ModelAssumptions`](../../Chemlib/Electrochemistry/LiquidJunction.lean#L83) | `z`, `D`, `charged`, `diff_pos` | `ThermalState`, `FaradayConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/LiquidJunction.lean#L404) |
| [`Chemlib.Electrochemistry.NernstEquation.ModelAssumptions`](../../Chemlib/Electrochemistry/NernstEquation.lean#L73) | `E0`, `n`, `n_pos`, `Q`, `Q_pos` | `ThermalState`, `FaradayConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/NernstEquation.lean#L438) |
| [`Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions`](../../Chemlib/Electrochemistry/NernstPlanck.lean#L76) | `z`, `u`, `charged`, `mobility_pos` | `ThermalState`, `FaradayConstant` | 6 | [`model_nonempty`](../../Chemlib/Electrochemistry/NernstPlanck.lean#L93) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ECParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean#L34) | `k1p0`, `k1m0`, `kc`, `kcm`, `β1`, `f`, `k1p0_pos`, `k1m0_pos`, `kc_pos`, `kcm_pos`, `β1_pos`, `β1_lt_one`, `f_pos` | — | 0 | [`ecParams_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean#L322) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.FrumkinParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean#L43) | `K0`, `g`, `γ`, `f`, `K0_pos`, `g_gt`, `γ_mem`, `f_pos` | — | 0 | [`interactingFrumkinParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean#L659) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.ModelAssumptions`](../../Chemlib/Electrochemistry/TafelIdentifiability/Main.lean#L50) | `f`, `c`, `M`, `g`, `f_pos`, `c_pos`, `M_gt_one`, `g_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/TafelIdentifiability/Main.lean#L710) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.EffectiveTwoStatePreEquilibrium`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L97) | `site_balance`, `terminal_balance` | — | 0 | [`twoState_preEquilibrium_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L405) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.ThreeStateCompetitivePreEquilibrium`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L253) | `site_balance`, `first_balance`, `second_balance` | — | 0 | [`threeState_zero_slope_error_example`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L387) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.ThreeStateMultistepQEParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L216) | `K10`, `K20`, `kr`, `β`, `f`, `mr`, `nr`, `q`, `K10_pos`, `K20_pos`, `kr_pos`, `β_pos`, `β_lt_one`, `f_pos`, `nr_le_one`, `q_pos` | — | 0 | [`threeState_zero_slope_error_example`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L387) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.TwoStateMultistepQEParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L64) | `Kpre0`, `kr`, `β`, `f`, `np`, `mp`, `mr`, `nr`, `q`, `Kpre0_pos`, `kr_pos`, `β_pos`, `β_lt_one`, `f_pos`, `nr_le_one`, `q_pos`, `stoich_pos` | — | 0 | [`twoState_preEquilibrium_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L405) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.VHModel.VHParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean#L34) | `k1p0`, `k1m0`, `k2p0`, `k2m0`, `β1`, `β2`, `f`, `k1p0_pos`, `k1m0_pos`, `k2p0_pos`, `k2m0_pos`, `β1_pos`, `β1_lt_one`, `β2_pos`, `β2_lt_one`, `f_pos` | — | 0 | [`vhParams_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean#L368) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.VTModel.VTParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean#L35) | `k1p0`, `k1m0`, `kT`, `β1`, `f`, `k1p0_pos`, `k1m0_pos`, `kT_pos`, `β1_pos`, `β1_lt_one`, `f_pos` | — | 0 | [`recombinationParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean#L441) |

### `EnvironmentalAndGeochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.EnvironmentalAndGeochemistry.MetalSpeciation.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/MetalSpeciation.lean#L44) | `capacity_pos`, `free_normalized`, `complex_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/MetalSpeciation.lean#L328) |
| [`Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean#L45) | `temperature_pos`, `volume_jump_ne` | `CoexistenceAt ph P T` | 0 | [`modelAssumptions_realizable`](../../Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean#L139) |
| [`Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean#L77) | `decay`, `decay_pos`, `contrast`, `contrast_pos`, `edge`, `unitDepth` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean#L191) |
| [`Chemlib.EnvironmentalAndGeochemistry.SolubilityProduct.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/SolubilityProduct.lean#L43) | `m_pos`, `n_pos`, `ksp_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/SolubilityProduct.lean#L207) |

### `Foundations`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Foundations.PerronFrobenius.ModelAssumptions`](../../Chemlib/Foundations/PerronFrobenius.lean#L566) | `nonnegative`, `positive_power` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/PerronFrobenius.lean#L588) |
| [`Chemlib.Foundations.Premises.BoltzmannConstant`](../../Chemlib/Foundations/Premises.lean#L59) | `kB`, `kB_pos` | — | 0 | [`boltzmannConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L85) |
| [`Chemlib.Foundations.Premises.FaradayConstant`](../../Chemlib/Foundations/Premises.lean#L65) | `F`, `F_pos` | — | 0 | [`faradayConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L88) |
| [`Chemlib.Foundations.Premises.FluidState`](../../Chemlib/Foundations/Premises.lean#L128) | — | `ThermalState`, `PositiveVolume` | 6 | [`fluidState_nonempty`](../../Chemlib/Foundations/Premises.lean#L148) |
| [`Chemlib.Foundations.Premises.GasConstant`](../../Chemlib/Foundations/Premises.lean#L53) | `R`, `R_pos` | — | 0 | [`gasConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L82) |
| [`Chemlib.Foundations.Premises.PlanckConstant`](../../Chemlib/Foundations/Premises.lean#L71) | `h`, `h_pos` | — | 0 | [`planckConstant_nonempty`](../../Chemlib/Foundations/Premises.lean#L91) |
| [`Chemlib.Foundations.Premises.PositiveActivity`](../../Chemlib/Foundations/Premises.lean#L122) | `a`, `a_pos` | — | 0 | [`positiveActivity_nonempty`](../../Chemlib/Foundations/Premises.lean#L145) |
| [`Chemlib.Foundations.Premises.PositiveAmount`](../../Chemlib/Foundations/Premises.lean#L110) | `n`, `n_pos` | — | 0 | [`positiveAmount_nonempty`](../../Chemlib/Foundations/Premises.lean#L139) |
| [`Chemlib.Foundations.Premises.PositiveConcentration`](../../Chemlib/Foundations/Premises.lean#L116) | `c`, `c_pos` | — | 0 | [`positiveConcentration_nonempty`](../../Chemlib/Foundations/Premises.lean#L142) |
| [`Chemlib.Foundations.Premises.PositivePressure`](../../Chemlib/Foundations/Premises.lean#L104) | `P`, `P_pos` | — | 0 | [`positivePressure_nonempty`](../../Chemlib/Foundations/Premises.lean#L136) |
| [`Chemlib.Foundations.Premises.PositiveTemperature`](../../Chemlib/Foundations/Premises.lean#L47) | `T`, `T_pos` | — | 0 | [`positiveTemperature_nonempty`](../../Chemlib/Foundations/Premises.lean#L79) |
| [`Chemlib.Foundations.Premises.PositiveVolume`](../../Chemlib/Foundations/Premises.lean#L98) | `V`, `V_pos` | — | 0 | [`positiveVolume_nonempty`](../../Chemlib/Foundations/Premises.lean#L133) |
| [`Chemlib.Foundations.Premises.SolutionState`](../../Chemlib/Foundations/Premises.lean#L131) | — | `ThermalState`, `PositiveConcentration` | 6 | [`solutionState_nonempty`](../../Chemlib/Foundations/Premises.lean#L151) |
| [`Chemlib.Foundations.Premises.ThermalState`](../../Chemlib/Foundations/Premises.lean#L77) | — | `PositiveTemperature`, `GasConstant` | 4 | [`thermalState_nonempty`](../../Chemlib/Foundations/Premises.lean#L94) |
| [`Chemlib.Foundations.UnitSystems.UnitScale`](../../Chemlib/Foundations/UnitSystems.lean#L39) | `scale`, `scale_pos` | — | 0 | [`unitScale_nonempty`](../../Chemlib/Foundations/UnitSystems.lean#L240) |

### `Kinetics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Kinetics.Autocatalysis.ModelAssumptions`](../../Chemlib/Kinetics/Autocatalysis.lean#L50) | `rate`, `total`, `gain`, `loss`, `rate_pos`, `total_pos`, `gain_pos`, `loss_pos`, `bistable` | — | 0 | [`exampleModel`](../../Chemlib/Kinetics/Autocatalysis.lean#L701) |
| [`Chemlib.Kinetics.DiffusionControlled.SteadyExterior`](../../Chemlib/Kinetics/DiffusionControlled.lean#L73) | `gradient`, `conservation`, `farField` | — | 0 | [`steadyExterior_witness`](../../Chemlib/Kinetics/DiffusionControlled.lean#L269) |
| [`Chemlib.Kinetics.RRKMRate.ModelAssumptions`](../../Chemlib/Kinetics/RRKMRate.lean#L236) | `ts`, `rho`, `barrier`, `barrier_pos`, `ts_cont`, `rho_meas`, `ts_pos`, `rho_pos`, `ts_integrable`, `rho_integrable` | `PositiveTemperature`, `BoltzmannConstant`, `PlanckConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/RRKMRate.lean#L412) |
| [`Chemlib.Kinetics.ReversibleFirstOrder.ModelAssumptions`](../../Chemlib/Kinetics/ReversibleFirstOrder.lean#L43) | `kf`, `kr`, `forward_pos`, `reverse_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/ReversibleFirstOrder.lean#L258) |
| [`Chemlib.Kinetics.SensitivityControl.ModelAssumptions`](../../Chemlib/Kinetics/SensitivityControl.lean#L58) | `N`, `e`, `s`, `φ`, `dφ`, `enzyme_pos`, `concentration_pos`, `flux_ne`, `specificRate_deriv`, `steady`, `stable` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/SensitivityControl.lean#L609) |
| [`Chemlib.Kinetics.TransitionStateTheory.ModelAssumptions`](../../Chemlib/Kinetics/TransitionStateTheory.lean#L79) | `mass`, `planck`, `trans`, `surface`, `reactant`, `qSurface`, `qReactant`, `mass_pos`, `planck_pos`, `trans_nonneg`, `trans_le_one`, `reactant_pos`, `qSurface_pos`, `qReactant_pos`, `quasiEquilibrium` | `ThermalState`, `BoltzmannConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/TransitionStateTheory.lean#L303) |

### `MaterialsAndSolidState`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.MaterialsAndSolidState.AvramiKinetics.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/AvramiKinetics.lean#L68) | `nucleation_pos`, `shape_pos`, `speed_pos`, `initial`, `impingement` | — | 0 | [`spherical_growth_modelAssumptions_witness`](../../Chemlib/MaterialsAndSolidState/AvramiKinetics.lean#L268) |
| [`Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L57) | `atoms_pos`, `planck_pos`, `frequency_pos`, `boltzmann_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L295) |
| [`Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.Solid`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L46) | `atoms`, `planck`, `frequency`, `boltzmann` | — | 0 | [`solid_witness`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L298) |
| [`Chemlib.MaterialsAndSolidState.SolidStateDiffusion.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean#L91) | `concentration_diff`, `diffusivity_diff`, `gradient_diff`, `conservation` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean#L308) |
| [`Chemlib.MaterialsAndSolidState.SommerfeldGas.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/SommerfeldGasCore.lean#L55) | `volume`, `mass`, `hbar`, `density`, `volume_pos`, `mass_pos`, `hbar_pos`, `density_pos` | `BoltzmannConstant` | 2 | [`model_exists`](../../Chemlib/MaterialsAndSolidState/SommerfeldGasCore.lean#L251) |
| [`Chemlib.MaterialsAndSolidState.WulffConstruction.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/WulffConstruction.lean#L59) | `innerRadius`, `outerRadius`, `positive`, `lower`, `upper` | — | 0 | [`model_exists`](../../Chemlib/MaterialsAndSolidState/WulffConstruction.lean#L458) |

### `NuclearAndRadiochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.NuclearAndRadiochemistry.AlphaDecayGamowTheory.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean#L72) | `attempt_pos`, `coupling_pos`, `mass_pos`, `hbar_pos`, `radius_pos`, `energy_pos`, `below_barrier` | — | 0 | [`model_exists`](../../Chemlib/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean#L365) |
| [`Chemlib.NuclearAndRadiochemistry.ComptonScatteringKinematics.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean#L41) | `incident_pos`, `rest_pos`, `energy`, `momentum_x`, `momentum_y`, `mass_shell` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean#L173) |
| [`Chemlib.NuclearAndRadiochemistry.DecayChains.SerialChain`](../../Chemlib/NuclearAndRadiochemistry/DecayChains.lean#L66) | `lam`, `lam_pos`, `N`, `S`, `ode` | — | 0 | [`batemanChain`](../../Chemlib/NuclearAndRadiochemistry/DecayChains.lean#L515) |
| [`Chemlib.NuclearAndRadiochemistry.DeuteronBoundState.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/DeuteronBoundState.lean#L513) | `radius_pos`, `mass_pos`, `hbar_pos`, `above_first`, `through_second` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/DeuteronBoundState.lean#L573) |
| [`Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean#L52) | `A`, `aC`, `aA`, `mH`, `mn`, `R0`, `α`, `f`, `c`, `T`, `k`, `μH`, `μD`, `ωH`, `ωD`, `drop`, `masses`, `reservoir`, `thermal`, `isotopes`, `modes` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean#L97) |

### `OrganicAndInorganic`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.OrganicAndInorganic.FrontierOrbitalPerturbation.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/FrontierOrbitalPerturbation.lean#L50) | `homo`, `lumo`, `coupling`, `penalty`, `occupiedOverlap`, `donorCharge`, `acceptorCharge`, `dielectric`, `distance`, `energy_order`, `penalty_nonneg`, `dielectric_pos`, `distance_pos` | — | 0 | [`model_exists`](../../Chemlib/OrganicAndInorganic/FrontierOrbitalPerturbation.lean#L228) |
| [`Chemlib.OrganicAndInorganic.WadeMingosClusterRules.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/WadeMingosClusterRules.lean#L60) | `sites`, `holes`, `parentSize`, `removedFromParent`, `sitesRemain`, `edges`, `faces`, `euler`, `incidence`, `singlet`, `singlet_mem`, `radial`, `tangent`, `radialGround`, `paired` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/OrganicAndInorganic/WadeMingosClusterRules.lean#L115) |

### `PolymerAndSoftMatter`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.PolymerAndSoftMatter.FloryExponent.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/FloryExponent.lean#L43) | `thermalEnergy`, `b`, `v`, `thermalEnergy_pos`, `b_pos`, `v_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/FloryExponent.lean#L54) |
| [`Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean#L327) | `segments`, `segments_pos`, `length`, `length_pos` | — | 0 | [`unitChain`](../../Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean#L336) |
| [`Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean#L70) | `internalEnergy` | `Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions`, `Chemlib.Foundations.Premises.BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean#L75) |
| [`Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean#L60) | `Mn`, `V1`, `vBar`, `χ`, `Mn_pos`, `V1_pos`, `vBar_pos` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean#L232) |
| [`Chemlib.PolymerAndSoftMatter.RouseDynamics.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/RouseDynamics.lean#L671) | `beads`, `beads_pos`, `friction`, `friction_pos`, `length`, `length_pos`, `springConstant`, `springConstant_pos`, `gaussian_spring` | `PositiveTemperature`, `BoltzmannConstant` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/RouseDynamics.lean#L687) |
| [`Chemlib.PolymerAndSoftMatter.StepGrowth.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/StepGrowth.lean#L119) | `conversion`, `equalReactivity`, `noCyclization` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/StepGrowth.lean#L671) |
| [`Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/StokesEinstein.lean#L53) | `k`, `k_pos`, `eta`, `eta_pos`, `a`, `a_pos`, `kappa`, `kappa_pos` | `PositiveTemperature` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/StokesEinstein.lean#L313) |

### `QuantumChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.QuantumChemistry.AngularMomentum.Cartesian`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L51) | `xy`, `yz`, `zx` | — | 0 | [`spinHalf_cartesian`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L66) |
| [`Chemlib.QuantumChemistry.AngularMomentum.LadderBasis`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L229) | `highest`, `weight`, `top_killed`, `bottom_killed`, `basis`, `basis_eq` | — | 0 | [`spinHalf_ladderBasis`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L329) |
| [`Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions`](../../Chemlib/QuantumChemistry/BrillouinTheorem.lean#L125) | `H`, `symmetric`, `h`, `g`, `rule`, `hermitian`, `stationary` | — | 0 | [`nontrivial_hf_modelAssumptions_witness`](../../Chemlib/QuantumChemistry/BrillouinTheorem.lean#L222) |
| [`Chemlib.QuantumChemistry.GaussianIntegrals.ModelAssumptions`](../../Chemlib/QuantumChemistry/GaussianIntegrals.lean#L458) | `exponent`, `exponent_pos`, `position`, `angular` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/GaussianIntegrals.lean#L493) |
| [`Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions`](../../Chemlib/QuantumChemistry/PerturbationSeries.lean#L72) | `base`, `level`, `simple`, `diagonal`, `coupling`, `block`, `hermitian` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/PerturbationSeries.lean#L597) |

### `SpectroscopyAndPhotochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L116) | `lower_pos`, `boltzmann`, `balance` | — | 0 | [`planckEquilibrium_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L330) |
| [`Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L67) | `nu`, `c`, `g1`, `g2`, `nu_pos`, `c_pos`, `g1_pos`, `g2_pos` | `PlanckConstant`, `BoltzmannConstant` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L81) |
| [`Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean#L326) | `h`, `J`, `K`, `J_symm`, `K_symm`, `JK_self`, `S`, `homo`, `homo_mem`, `homo_max`, `virtual`, `virtual_not_mem` | — | 0 | [`interacting_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean#L380) |
| [`Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.IsRigidRotorMultiplet`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L119) | `B_pos`, `relations`, `ladder`, `hamiltonian_eq` | — | 0 | [`isRigidRotorMultiplet_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L173) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.EnergyJet`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L87) | `u`, `v`, `firstCentre`, `firstSide`, `secondCentre`, `secondSide` | — | 0 | [`groundRotor_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L317) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.Sector`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L46) | `gap`, `diagonal`, `coupling`, `block` | — | 0 | [`groundRotor_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L317) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsEuclideanInvariantEquilibrium`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L502) | `hasGrad`, `equilibrium`, `hasHessian`, `trans_invariant`, `rot_invariant` | — | 0 | [`isEuclideanInvariantEquilibrium_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L725) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L333) | `rigid_zero` | `ModelAssumptions N` | 0 | [`diatomic_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L432) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L323) | `position`, `mass`, `mass_pos`, `force`, `force_psd` | — | 0 | [`diatomic_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L432) |

### `StatisticalMechanics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions`](../../Chemlib/StatisticalMechanics/BrownianLangevin.lean#L52) | `k`, `m`, `γ`, `Γ`, `k_pos`, `m_pos`, `γ_pos`, `moment`, `moment_ode`, `equilibrium` | `PositiveTemperature` | 2 | [`model_nonempty`](../../Chemlib/StatisticalMechanics/BrownianLangevin.lean#L69) |
| [`Chemlib.StatisticalMechanics.DebyeModel.ModelAssumptions`](../../Chemlib/StatisticalMechanics/DebyeModel.lean#L48) | `N`, `V`, `soundSpeed`, `hbar`, `sites_pos`, `volume_pos`, `speed_pos`, `hbar_pos` | `BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/DebyeModel.lean#L62) |
| [`Chemlib.StatisticalMechanics.EinsteinSolid.ModelAssumptions`](../../Chemlib/StatisticalMechanics/EinsteinSolid.lean#L47) | `N`, `hbar`, `omega`, `sites_pos`, `hbar_pos`, `omega_pos` | `BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/EinsteinSolid.lean#L58) |
| [`Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble`](../../Chemlib/StatisticalMechanics/EnsembleCore.lean#L60) | `nonempty`, `summable_weight`, `summable_energy`, `summable_sq` | `DiscreteEnsemble ι` | 0 | [`summableEnsemble_nonempty`](../../Chemlib/StatisticalMechanics/EnsembleCore.lean#L445) |
| [`Chemlib.StatisticalMechanics.GrandCanonical.IsGrandEnsemble`](../../Chemlib/StatisticalMechanics/GrandCanonical.lean#L41) | `nonneg`, `supported` | — | 0 | [`isGrandEnsemble_witness`](../../Chemlib/StatisticalMechanics/GrandCanonical.lean#L205) |
| [`Chemlib.StatisticalMechanics.IsingChain.ModelAssumptions`](../../Chemlib/StatisticalMechanics/IsingChain.lean#L42) | `β`, `J`, `h`, `positive` | — | 0 | [`model_nonempty`](../../Chemlib/StatisticalMechanics/IsingChain.lean#L51) |
| [`Chemlib.StatisticalMechanics.MeanFieldMagnetization.ModelAssumptions`](../../Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean#L704) | `exchange_pos`, `coordination_pos`, `boltzmann_pos`, `temperature_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean#L794) |
| [`Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.ModelAssumptions`](../../Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean#L220) | `State`, `shells`, `energy`, `level`, `occupied`, `k`, `k_pos`, `count`, `interpolates`, `slope`, `count_deriv`, `growth`, `caloric`, `caloric_regular`, `caloric_inverse` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean#L246) |
| [`Chemlib.StatisticalMechanics.TwoLevelSystem.ModelAssumptions`](../../Chemlib/StatisticalMechanics/TwoLevelSystem.lean#L47) | `N`, `gap`, `k`, `N_pos`, `gap_pos`, `k_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/TwoLevelSystem.lean#L58) |

### `Structure`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Structure.ChemicalGraph.LabeledMolecularGraph`](../../Chemlib/Structure/ChemicalGraph.lean#L40) | `graph`, `elem`, `bondOrder`, `formalCharge`, `bondOrder_eq_zero_of_not_mem`, `bondOrder_pos_of_mem` | — | 0 | [`waterGraph`](../../Chemlib/Structure/ChemicalGraph.lean#L276) |
| [`Chemlib.Structure.CoulsonFormula.ModelAssumptions`](../../Chemlib/Structure/CoulsonFormula.lean#L184) | `siteEnergy`, `hopping`, `hopping_neg`, `level`, `level_eq`, `symmetricSpectrum` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Structure/CoulsonFormula.lean#L571) |

### `SurfaceAndCatalysis`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean#L69) | `ka`, `ka_pos`, `kd`, `kd_pos`, `nMax`, `nMax_pos`, `p`, `p_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean#L426) |
| [`Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean#L78) | `kRed`, `kOx`, `pR`, `pO`, `kRed_pos`, `kOx_pos`, `pR_pos`, `pO_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean#L92) |
| [`Chemlib.SurfaceAndCatalysis.Occupancy.IsSiteEquilibrium`](../../Chemlib/SurfaceAndCatalysis/Occupancy.lean#L52) | `ka_pos`, `kd_pos`, `p_pos`, `simplex`, `balance` | — | 0 | [`isSiteEquilibrium_witness`](../../Chemlib/SurfaceAndCatalysis/Occupancy.lean#L126) |

### `Thermodynamics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Thermodynamics.ActivityCoefficients.ModelAssumptions`](../../Chemlib/Thermodynamics/ActivityCoefficients.lean#L150) | `open_domain`, `homogeneous`, `differentiable`, `thermal_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/ActivityCoefficients.lean#L303) |
| [`Chemlib.Thermodynamics.ActivityKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L144) | `kForward`, `kReverse`, `kForward_pos`, `kReverse_pos`, `activity`, `activity_pos`, `ratio` | — | 0 | [`exchangeActivity`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L273) |
| [`Chemlib.Thermodynamics.ClapeyronEquation.IdealVapourAt`](../../Chemlib/Thermodynamics/ClapeyronEquation.lean#L110) | `temperature_pos`, `pressure_pos`, `gasConstant_pos`, `idealGas`, `condensedVolume` | `CoexistenceAt ph p T` | 0 | [`idealVapourAt_witness`](../../Chemlib/Thermodynamics/ClapeyronEquation.lean#L339) |
| [`Chemlib.Thermodynamics.ClausiusInequality.ModelAssumptions`](../../Chemlib/Thermodynamics/ClausiusInequality.lean#L105) | `reference`, `origin`, `possible`, `compose`, `kelvinPlanck`, `carnot`, `access` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/ClausiusInequality.lean#L309) |
| [`Chemlib.Thermodynamics.DeDonderAffinity.ModelAssumptions`](../../Chemlib/Thermodynamics/DeDonderAffinity.lean#L154) | `gas_pos`, `temp_pos`, `forward_pos`, `backward_pos`, `detailed_balance` | — | 0 | [`reversible_isomerization`](../../Chemlib/Thermodynamics/DeDonderAffinity.lean#L231) |
| [`Chemlib.Thermodynamics.EquilibriumReservoirs`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L207) | `referencePotential`, `exactAffinity` | — | 0 | [`exchangeReservoirs`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L309) |
| [`Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions`](../../Chemlib/Thermodynamics/FirstLawCycle.lean#L82) | `accessible`, `heat_append`, `workBy_append`, `cycle_balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/FirstLawCycle.lean#L101) |
| [`Chemlib.Thermodynamics.FreeEnergyPotential`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L201) | `energy`, `gradient` | — | 0 | [`exchangeFreeEnergy`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L296) |
| [`Chemlib.Thermodynamics.GibbsDuhem.ExtensiveOn`](../../Chemlib/Thermodynamics/GibbsDuhem.lean#L38) | `isOpen`, `smul_mem`, `map_smul` | — | 0 | [`extensiveOn_witness`](../../Chemlib/Thermodynamics/GibbsDuhem.lean#L179) |
| [`Chemlib.Thermodynamics.GibbsHelmholtz.GibbsAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L49) | `energy`, `state`, `temp_eq`, `pressure_eq` | — | 0 | [`quadratic_gibbsAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L204) |
| [`Chemlib.Thermodynamics.GibbsHelmholtz.HelmholtzAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L56) | `energy`, `entropy`, `temp_eq` | — | 0 | [`quadratic_helmholtzAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L193) |
| [`Chemlib.Thermodynamics.LocalDetailedBalance`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L123) | `muX`, `muY`, `muElectron`, `balance` | — | 0 | [`exchangeBalance`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L285) |
| [`Chemlib.Thermodynamics.MaxwellRelations.ChartAt`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L174) | `through`, `smooth`, `solves` | — | 0 | [`chartAt_witness`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L354) |
| [`Chemlib.Thermodynamics.MaxwellRelations.ModelAssumptions`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L307) | `energySmooth`, `temperatureVolume`, `entropyPressure`, `temperaturePressure` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L314) |
| [`Chemlib.Thermodynamics.PhaseCoexistence.CoexistenceAt`](../../Chemlib/Thermodynamics/PhaseCoexistence.lean#L66) | `first_diff`, `second_diff`, `pressure_diff`, `equilibrium` | — | 0 | [`coexistenceAt_witness`](../../Chemlib/Thermodynamics/PhaseCoexistence.lean#L182) |
| [`Chemlib.Thermodynamics.PositiveKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L54) | `domain`, `forward`, `reverse`, `forward_pos`, `reverse_pos` | — | 0 | [`exchangeKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L265) |
| [`Chemlib.Thermodynamics.Thermochemistry.ModelAssumptions`](../../Chemlib/Thermodynamics/Thermochemistry.lean#L161) | `ordered`, `enthalpyContinuous`, `molarDerivative`, `capacityIntegrable` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/Thermochemistry.lean#L171) |
| [`Chemlib.Thermodynamics.ThermodynamicManifold.Equilibrium`](../../Chemlib/Thermodynamics/ThermodynamicManifold.lean#L47) | `U`, `S`, `V`, `T`, `P`, `energy`, `entropy`, `volume`, `temperature`, `pressure`, `contact` | — | 0 | [`idealGas`](../../Chemlib/Thermodynamics/ThermodynamicManifold.lean#L98) |
| [`Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions`](../../Chemlib/Thermodynamics/VanDerWaals.lean#L83) | `attraction_pos`, `excludedVolume_pos`, `gasConstant_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/VanDerWaals.lean#L92) |
| [`Chemlib.Thermodynamics.VanTHoffEquation.ModelAssumptions`](../../Chemlib/Thermodynamics/VanTHoffEquation.lean#L47) | `gas_pos`, `interval`, `temp_pos`, `products`, `reactants` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/VanTHoffEquation.lean#L323) |
