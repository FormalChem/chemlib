# Chemlib 前提账目

> 英文版：[`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md)；本页为中文镜像，条目与数据与英文版逐一对应。

本页由 `scripts/docs_build.py` 扫描 `Chemlib/**/*.lean` 源码生成，记录每个承载前提的结构体：完整的 Lean 限定名与声明位置、`where` 块中的本地显式字段、`extends` 列出的父结构、沿继承链来自 `Chemlib/Foundations/Premises.lean` 共享前提底座的字段数，以及同文件中构造该结构体实例的公开见证声明。

阅读约定：结构体名称以 `Assumptions`、`Hypotheses`、`Premise` 或 `Regularity` 结尾，或属于显式列出的承载前提结构体。`结构` 与 `见证` 列给出 Lean 限定名，链接指向源文件中的声明行；`本地字段` 列出结构体 `where` 块内的显式字段名，经 `extends` 继承的字段属于父结构，不在子结构处重复计数；`父结构` 为 `extends` 子句列出的父结构；`继承自 Premises` 为沿继承链继承自共享前提底座的字段数。

## 域汇总

| 域 | 结构体 | 本地字段 | 继承自 Premises | 见证 |
|---|---:|---:|---:|---:|
| `AnalyticalChemistry` | 6 | 29 | 0 | 6 |
| `Biochemistry` | 5 | 37 | 0 | 5 |
| `Bridges` | 2 | 7 | 0 | 2 |
| `ChemicalEngineering` | 13 | 118 | 4 | 13 |
| `ComputationalChemistry` | 1 | 9 | 0 | 1 |
| `Dynamics` | 7 | 29 | 0 | 7 |
| `Electrochemistry` | 15 | 132 | 18 | 15 |
| `EnvironmentalAndGeochemistry` | 4 | 14 | 0 | 4 |
| `Foundations` | 15 | 24 | 16 | 15 |
| `Kinetics` | 6 | 52 | 12 | 6 |
| `MaterialsAndSolidState` | 6 | 30 | 2 | 6 |
| `NuclearAndRadiochemistry` | 5 | 44 | 0 | 5 |
| `OrganicAndInorganic` | 2 | 28 | 0 | 2 |
| `PolymerAndSoftMatter` | 7 | 38 | 12 | 7 |
| `QuantumChemistry` | 6 | 32 | 0 | 6 |
| `SpectroscopyAndPhotochemistry` | 9 | 48 | 4 | 9 |
| `StatisticalMechanics` | 9 | 59 | 6 | 9 |
| `Structure` | 2 | 12 | 0 | 2 |
| `SurfaceAndCatalysis` | 3 | 21 | 0 | 3 |
| `Thermodynamics` | 20 | 89 | 0 | 20 |
| 合计 | 143 | 852 | 74 | 143 |

## 域明细

### `AnalyticalChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.AnalyticalChemistry.AcidBase.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/AcidBase.lean#L67) | `ka_pos`, `ca_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/AcidBase.lean#L71) |
| [`Chemlib.AnalyticalChemistry.Chromatography.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/Chromatography.lean#L78) | `length_pos`, `eddy_nonneg`, `diffusion_pos`, `massTransfer_pos`, `selectivity_gt_one`, `retention_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/Chromatography.lean#L86) |
| [`Chemlib.AnalyticalChemistry.KineticMethodsOfAnalysis.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/KineticMethodsOfAnalysis.lean#L58) | `k`, `c`, `k_pos`, `initial_nonneg`, `ode` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/KineticMethodsOfAnalysis.lean#L67) |
| [`Chemlib.AnalyticalChemistry.QualityControlCharts.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/QualityControlCharts.lean#L58) | `target`, `v`, `size_pos`, `variance_pos`, `reading`, `law`, `independent` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/QualityControlCharts.lean#L74) |
| [`Chemlib.AnalyticalChemistry.SolventExtractionDistribution.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean#L47) | `partition_pos`, `aqueous_volume_pos`, `organic_volume_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/SolventExtractionDistribution.lean#L52) |
| [`Chemlib.AnalyticalChemistry.WeightedCalibrationRegression.ModelAssumptions`](../../Chemlib/AnalyticalChemistry/WeightedCalibrationRegression.lean#L265) | `design`, `scale_pos`, `square_integrable`, `independent`, `response_mean`, `response_variance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/AnalyticalChemistry/WeightedCalibrationRegression.lean#L280) |

### `Biochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Biochemistry.EnzymeTemperatureOptimum.ModelAssumptions`](../../Chemlib/Biochemistry/EnzymeTemperatureOptimum.lean#L313) | `Ac`, `Ea`, `Ad`, `Ed`, `R`, `t`, `k`, `Ac_pos`, `Ea_pos`, `Ad_pos`, `Ed_pos`, `R_pos`, `t_nonneg`, `k_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Biochemistry/EnzymeTemperatureOptimum.lean#L344) |
| [`Chemlib.Biochemistry.KineticProofreading.ModelAssumptions`](../../Chemlib/Biochemistry/KineticProofreading.lean#L209) | `gap`, `thermal`, `k`, `drive`, `gap_pos`, `thermal_pos`, `k_pos`, `drive_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Biochemistry/KineticProofreading.lean#L228) |
| [`Chemlib.Biochemistry.MetabolicControlAnalysis.ModelAssumptions`](../../Chemlib/Biochemistry/MetabolicControlAnalysis.lean#L86) | `state_one`, `kinetics_one`, `state_diff`, `kinetics_diff`, `steady`, `regular` | — | 0 | [`modelAssumptions_satisfiable`](../../Chemlib/Biochemistry/MetabolicControlAnalysis.lean#L279) |
| [`Chemlib.Biochemistry.ProteinLigandBindingAdair.ModelAssumptions`](../../Chemlib/Biochemistry/ProteinLigandBindingAdair.lean#L117) | `sites_pos`, `unbound`, `nonnegative`, `fully_bound_pos` | — | 0 | [`fourSite_cooperativity_counterexample`](../../Chemlib/Biochemistry/ProteinLigandBindingAdair.lean#L379) |
| [`Chemlib.Biochemistry.WymanLinkage.ModelAssumptions`](../../Chemlib/Biochemistry/WymanLinkage.lean#L60) | `countX`, `countY`, `coeff`, `nonneg`, `supported` | — | 0 | [`twoSiteExample`](../../Chemlib/Biochemistry/WymanLinkage.lean#L302) |

### `Bridges`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Bridges.HamiltonianSymmetryBridge.Symmetry`](../../Chemlib/Bridges/HamiltonianSymmetryBridge.lean#L44) | `unitary`, `domain`, `commute` | — | 0 | [`trivial_symmetry`](../../Chemlib/Bridges/HamiltonianSymmetryBridge.lean#L54) |
| [`Chemlib.Bridges.PhaseCanonicalBridge.Corresponds`](../../Chemlib/Bridges/PhaseCanonicalBridge.lean#L78) | `beta`, `energy`, `entropy`, `response` | — | 0 | [`singleton_correspondence`](../../Chemlib/Bridges/PhaseCanonicalBridge.lean#L89) |

### `ChemicalEngineering`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.ChemicalEngineering.BubbleDewPoint.IsIdealVLEFromChemicalPotential`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L90) | `R_pos`, `T_pos`, `pressure_pos`, `ref_pos`, `sat_pos`, `liquid_nonneg`, `liquid_sum`, `partialP_nonneg`, `partialP_sum`, `vapor_def`, `pure_equilibrium`, `mixture_equilibrium`, `zero_component_partialP` | — | 0 | [`isIdealVLEFromChemicalPotential_witness`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L151) |
| [`Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L49) | `P`, `x`, `y`, `sat`, `partialP`, `pressure_pos`, `sat_pos`, `liquid_nonneg`, `vapor_nonneg`, `liquid_sum`, `vapor_sum`, `raoult`, `dalton` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/BubbleDewPoint.lean#L69) |
| [`Chemlib.ChemicalEngineering.FickDiffusion.IsDiluteMobilityTransport`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L79) | `mobility_pos`, `R_pos`, `T_pos`, `thickness_pos`, `left_value`, `right_value`, `concentration_continuous`, `flux_continuous`, `concentration_pos`, `mobility_flux`, `steady` | — | 0 | [`isDiluteMobilityTransport_witness`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L134) |
| [`Chemlib.ChemicalEngineering.FickDiffusion.ModelAssumptions`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L68) | `diffusivity_pos`, `thickness_pos`, `left_value`, `right_value`, `concentration_continuous`, `flux_continuous`, `fick`, `steady` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/FickDiffusion.lean#L321) |
| [`Chemlib.ChemicalEngineering.FlashCalculation.ModelAssumptions`](../../Chemlib/ChemicalEngineering/FlashCalculation.lean#L45) | `feed_pos`, `feed_sum`, `ratio_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/FlashCalculation.lean#L402) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.CocurrentBalance`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L291) | `U_pos`, `Ch_pos`, `Cc_pos`, `A_pos`, `hot_ode`, `cold_ode`, `driving_pos` | — | 0 | [`cocurrentBalance_witness`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L519) |
| [`Chemlib.ChemicalEngineering.HeatExchangerLMTD.CountercurrentBalance`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L281) | `U_pos`, `Ch_pos`, `Cc_pos`, `A_pos`, `hot_ode`, `cold_ode`, `driving_pos` | — | 0 | [`countercurrentBalance_witness`](../../Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean#L513) |
| [`Chemlib.ChemicalEngineering.HenryLaw.ModelAssumptions`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L251) | `U`, `z`, `differentiable`, `minimum`, `pRef`, `p`, `x`, `gas`, `liq`, `pRef_pos`, `p_pos`, `x_pos`, `gas_model`, `liquid_model` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L352) |
| [`Chemlib.ChemicalEngineering.HenryLaw.NonIdealModelAssumptions`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L294) | `R_pos`, `T_pos`, `pRef_pos`, `p_pos`, `x_pos`, `x_le_one`, `gamma_pos`, `realization` | — | 0 | [`nonIdeal_witness`](../../Chemlib/ChemicalEngineering/HenryLaw.lean#L356) |
| [`Chemlib.ChemicalEngineering.Reactors.IsSteadyCSTRBalance`](../../Chemlib/ChemicalEngineering/Reactors.lean#L334) | `Q_pos`, `V_pos`, `rate_pos`, `balance` | — | 0 | [`isSteadyCSTRBalance_witness`](../../Chemlib/ChemicalEngineering/Reactors.lean#L390) |
| [`Chemlib.ChemicalEngineering.Reactors.IsSteadyPFRProfile`](../../Chemlib/ChemicalEngineering/Reactors.lean#L341) | `v_pos`, `L_pos`, `inlet_gt_outlet`, `inlet_value`, `outlet_value`, `rate_continuous`, `rate_pos`, `profile_in_range`, `ode` | — | 0 | [`isSteadyPFRProfile_witness`](../../Chemlib/ChemicalEngineering/Reactors.lean#L394) |
| [`Chemlib.ChemicalEngineering.Transport.IsSlabReactionDiffusion`](../../Chemlib/ChemicalEngineering/Transport.lean#L276) | `D_pos`, `k_pos`, `L_pos`, `cs_pos`, `continuous_c`, `continuous_deriv`, `hasDerivAt_c`, `ode`, `symmetry_zero`, `surface_value` | — | 0 | [`isSlabReactionDiffusion_witness`](../../Chemlib/ChemicalEngineering/Transport.lean#L486) |
| [`Chemlib.ChemicalEngineering.Transport.IsSphereReactionDiffusion`](../../Chemlib/ChemicalEngineering/Transport.lean#L293) | `D_pos`, `k_pos`, `R_pos`, `cs_pos`, `u_eq`, `u_zero`, `u_surface`, `continuous_u`, `continuous_deriv_u`, `hasDerivAt_u`, `ode` | — | 0 | [`isSphereReactionDiffusion_witness`](../../Chemlib/ChemicalEngineering/Transport.lean#L570) |

### `ComputationalChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.ComputationalChemistry.CoupledClusterExponential.ModelAssumptions`](../../Chemlib/ComputationalChemistry/CoupledClusterExponential.lean#L58) | `H`, `T`, `ref`, `grade`, `electrons`, `hermitian`, `ref_grade`, `bounded`, `excitation` | — | 0 | [`model_exists`](../../Chemlib/ComputationalChemistry/CoupledClusterExponential.lean#L394) |

### `Dynamics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Dynamics.BoundedSpeedDescent`](../../Chemlib/Dynamics/Flow.lean#L133) | `compactSet`, `compact`, `confined`, `speedBound`, `speed`, `continuousDissipation`, `nonneg`, `lowerBound`, `boundedBelow`, `descent` | — | 0 | [`exponentialDescent`](../../Chemlib/Dynamics/Flow.lean#L149) |
| [`Chemlib.Dynamics.Brusselator.ModelAssumptions`](../../Chemlib/Dynamics/Brusselator.lean#L45) | `A`, `B`, `A_pos`, `B_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/Brusselator.lean#L371) |
| [`Chemlib.Dynamics.DetailedBalance.IsGenerator`](../../Chemlib/Dynamics/DetailedBalance.lean#L124) | `row_sum`, `offDiag` | — | 0 | [`twoState_generator`](../../Chemlib/Dynamics/DetailedBalance.lean#L540) |
| [`Chemlib.Dynamics.DetailedBalance.ModelAssumptions`](../../Chemlib/Dynamics/DetailedBalance.lean#L133) | `generator`, `irreducible`, `positive`, `normalized`, `balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/DetailedBalance.lean#L534) |
| [`Chemlib.Dynamics.LaSalle.ModelAssumptions`](../../Chemlib/Dynamics/LaSalle.lean#L44) | `flow`, `solves` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Dynamics/LaSalle.lean#L525) |
| [`Chemlib.Dynamics.NeumannPoincareRD.ForwardMultiFlow.ForwardSpatialGap`](../../Chemlib/Dynamics/NeumannPoincareRD.lean#L267) | `positive`, `poincare`, `dissipative` | — | 0 | [`exists_spatialGap`](../../Chemlib/Dynamics/NeumannPoincareRD.lean#L673) |
| [`Chemlib.Dynamics.ReactionDiffusionPDE.MultiFlow.SpatialGap`](../../Chemlib/Dynamics/ReactionDiffusionPDE.lean#L342) | `positive`, `poincare`, `dissipative` | — | 0 | [`single_cell_gap`](../../Chemlib/Dynamics/ReactionDiffusionPDE.lean#L362) |

### `Electrochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Electrochemistry.DebyeHuckelActivity.IsLinearizedSphericalPB`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L124) | `eps_pos`, `k_pos`, `u_eq`, `continuous_u`, `continuous_deriv_u`, `hasDerivAt_u`, `ode`, `point_charge_bc`, `decay_at_infinity` | — | 0 | [`isLinearizedSphericalPB_witness`](../../Chemlib/Electrochemistry/DebyeHuckelActivity.lean#L215) |
| [`Chemlib.Electrochemistry.ElectrochemicalPotential.IsIdealElectrochemEquilibrium`](../../Chemlib/Electrochemistry/ElectrochemicalPotential.lean#L98) | `R_pos`, `T_pos`, `F_pos`, `z_ne`, `a1_pos`, `a2_pos`, `balance` | — | 0 | [`isIdealElectrochemEquilibrium_witness`](../../Chemlib/Electrochemistry/ElectrochemicalPotential.lean#L302) |
| [`Chemlib.Electrochemistry.InterfaceKinetics.IsInterfaceKinetics`](../../Chemlib/Electrochemistry/InterfaceKinetics.lean#L54) | `i0_pos`, `f_pos`, `jFwd_pos`, `jRev_pos`, `jFwd_zero`, `jRev_zero`, `detailed_balance_ratio`, `jFwd_strictMono`, `jRev_strictAnti` | — | 0 | [`isInterfaceKinetics_witness`](../../Chemlib/Electrochemistry/InterfaceKinetics.lean#L116) |
| [`Chemlib.Electrochemistry.LiquidJunction.ModelAssumptions`](../../Chemlib/Electrochemistry/LiquidJunction.lean#L87) | `z`, `D`, `charged`, `diff_pos` | `ThermalState`, `FaradayConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/LiquidJunction.lean#L408) |
| [`Chemlib.Electrochemistry.NernstEquation.ModelAssumptions`](../../Chemlib/Electrochemistry/NernstEquation.lean#L75) | `E0`, `n`, `n_pos`, `Q`, `Q_pos` | `ThermalState`, `FaradayConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/NernstEquation.lean#L440) |
| [`Chemlib.Electrochemistry.NernstPlanck.ModelAssumptions`](../../Chemlib/Electrochemistry/NernstPlanck.lean#L78) | `z`, `u`, `charged`, `mobility_pos` | `ThermalState`, `FaradayConstant` | 6 | [`model_nonempty`](../../Chemlib/Electrochemistry/NernstPlanck.lean#L95) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.ECModel.ECParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean#L36) | `k1p0`, `k1m0`, `kc`, `kcm`, `β1`, `f`, `k1p0_pos`, `k1m0_pos`, `kc_pos`, `kcm_pos`, `β1_pos`, `β1_lt_one`, `f_pos` | — | 0 | [`ecParams_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/ECModel.lean#L324) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.FrumkinModel.FrumkinParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean#L45) | `K0`, `g`, `γ`, `f`, `K0_pos`, `g_gt`, `γ_mem`, `f_pos` | — | 0 | [`interactingFrumkinParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/FrumkinModel.lean#L661) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.ModelAssumptions`](../../Chemlib/Electrochemistry/TafelIdentifiability/Main.lean#L53) | `f`, `c`, `M`, `g`, `f_pos`, `c_pos`, `M_gt_one`, `g_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Electrochemistry/TafelIdentifiability/Main.lean#L713) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.EffectiveTwoStatePreEquilibrium`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L99) | `site_balance`, `terminal_balance` | — | 0 | [`twoState_preEquilibrium_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L407) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.ThreeStateCompetitivePreEquilibrium`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L255) | `site_balance`, `first_balance`, `second_balance` | — | 0 | [`threeState_zero_slope_error_example`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L389) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.ThreeStateMultistepQEParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L218) | `K10`, `K20`, `kr`, `β`, `f`, `mr`, `nr`, `q`, `K10_pos`, `K20_pos`, `kr_pos`, `β_pos`, `β_lt_one`, `f_pos`, `nr_le_one`, `q_pos` | — | 0 | [`threeState_zero_slope_error_example`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L389) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.MultistepModel.TwoStateMultistepQEParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L66) | `Kpre0`, `kr`, `β`, `f`, `np`, `mp`, `mr`, `nr`, `q`, `Kpre0_pos`, `kr_pos`, `β_pos`, `β_lt_one`, `f_pos`, `nr_le_one`, `q_pos`, `stoich_pos` | — | 0 | [`twoState_preEquilibrium_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/MultistepModel.lean#L407) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.VHModel.VHParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean#L36) | `k1p0`, `k1m0`, `k2p0`, `k2m0`, `β1`, `β2`, `f`, `k1p0_pos`, `k1m0_pos`, `k2p0_pos`, `k2m0_pos`, `β1_pos`, `β1_lt_one`, `β2_pos`, `β2_lt_one`, `f_pos` | — | 0 | [`vhParams_witness`](../../Chemlib/Electrochemistry/TafelIdentifiability/VHModel.lean#L370) |
| [`Chemlib.Electrochemistry.TafelIdentifiability.VTModel.VTParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean#L37) | `k1p0`, `k1m0`, `kT`, `β1`, `f`, `k1p0_pos`, `k1m0_pos`, `kT_pos`, `β1_pos`, `β1_lt_one`, `f_pos` | — | 0 | [`recombinationParams`](../../Chemlib/Electrochemistry/TafelIdentifiability/VTModel.lean#L443) |

### `EnvironmentalAndGeochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.EnvironmentalAndGeochemistry.MetalSpeciation.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/MetalSpeciation.lean#L46) | `capacity_pos`, `free_normalized`, `complex_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/MetalSpeciation.lean#L330) |
| [`Chemlib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean#L50) | `temperature_pos`, `volume_jump_ne` | `CoexistenceAt ph P T` | 0 | [`modelAssumptions_realizable`](../../Chemlib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean#L144) |
| [`Chemlib.EnvironmentalAndGeochemistry.RadiativeForcing.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean#L79) | `decay`, `decay_pos`, `contrast`, `contrast_pos`, `edge`, `unitDepth` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean#L193) |
| [`Chemlib.EnvironmentalAndGeochemistry.SolubilityProduct.ModelAssumptions`](../../Chemlib/EnvironmentalAndGeochemistry/SolubilityProduct.lean#L45) | `m_pos`, `n_pos`, `ksp_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/EnvironmentalAndGeochemistry/SolubilityProduct.lean#L209) |

### `Foundations`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Foundations.PerronFrobenius.ModelAssumptions`](../../Chemlib/Foundations/PerronFrobenius.lean#L567) | `nonnegative`, `positive_power` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Foundations/PerronFrobenius.lean#L612) |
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
| [`Chemlib.Kinetics.Autocatalysis.ModelAssumptions`](../../Chemlib/Kinetics/Autocatalysis.lean#L51) | `rate`, `total`, `gain`, `loss`, `rate_pos`, `total_pos`, `gain_pos`, `loss_pos`, `bistable` | — | 0 | [`exampleModel`](../../Chemlib/Kinetics/Autocatalysis.lean#L702) |
| [`Chemlib.Kinetics.DiffusionControlled.SteadyExterior`](../../Chemlib/Kinetics/DiffusionControlled.lean#L75) | `gradient`, `conservation`, `farField` | — | 0 | [`steadyExterior_witness`](../../Chemlib/Kinetics/DiffusionControlled.lean#L271) |
| [`Chemlib.Kinetics.RRKMRate.ModelAssumptions`](../../Chemlib/Kinetics/RRKMRate.lean#L239) | `ts`, `rho`, `barrier`, `barrier_pos`, `ts_cont`, `rho_meas`, `ts_pos`, `rho_pos`, `ts_integrable`, `rho_integrable` | `PositiveTemperature`, `BoltzmannConstant`, `PlanckConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/RRKMRate.lean#L415) |
| [`Chemlib.Kinetics.ReversibleFirstOrder.ModelAssumptions`](../../Chemlib/Kinetics/ReversibleFirstOrder.lean#L44) | `kf`, `kr`, `forward_pos`, `reverse_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/ReversibleFirstOrder.lean#L259) |
| [`Chemlib.Kinetics.SensitivityControl.ModelAssumptions`](../../Chemlib/Kinetics/SensitivityControl.lean#L65) | `N`, `e`, `s`, `φ`, `dφ`, `enzyme_pos`, `concentration_pos`, `flux_ne`, `specificRate_deriv`, `steady`, `stable` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/SensitivityControl.lean#L616) |
| [`Chemlib.Kinetics.TransitionStateTheory.ModelAssumptions`](../../Chemlib/Kinetics/TransitionStateTheory.lean#L81) | `mass`, `planck`, `trans`, `surface`, `reactant`, `qSurface`, `qReactant`, `mass_pos`, `planck_pos`, `trans_nonneg`, `trans_le_one`, `reactant_pos`, `qSurface_pos`, `qReactant_pos`, `quasiEquilibrium` | `ThermalState`, `BoltzmannConstant` | 6 | [`modelAssumptions_nonempty`](../../Chemlib/Kinetics/TransitionStateTheory.lean#L305) |

### `MaterialsAndSolidState`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.MaterialsAndSolidState.AvramiKinetics.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/AvramiKinetics.lean#L70) | `nucleation_pos`, `shape_pos`, `speed_pos`, `initial`, `impingement` | — | 0 | [`spherical_growth_modelAssumptions_witness`](../../Chemlib/MaterialsAndSolidState/AvramiKinetics.lean#L270) |
| [`Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L59) | `atoms_pos`, `planck_pos`, `frequency_pos`, `boltzmann_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L297) |
| [`Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.Solid`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L48) | `atoms`, `planck`, `frequency`, `boltzmann` | — | 0 | [`solid_witness`](../../Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean#L300) |
| [`Chemlib.MaterialsAndSolidState.SolidStateDiffusion.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean#L93) | `concentration_diff`, `diffusivity_diff`, `gradient_diff`, `conservation` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean#L310) |
| [`Chemlib.MaterialsAndSolidState.SommerfeldGas.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/SommerfeldGasCore.lean#L58) | `volume`, `mass`, `hbar`, `density`, `volume_pos`, `mass_pos`, `hbar_pos`, `density_pos` | `BoltzmannConstant` | 2 | [`model_exists`](../../Chemlib/MaterialsAndSolidState/SommerfeldGasCore.lean#L254) |
| [`Chemlib.MaterialsAndSolidState.WulffConstruction.ModelAssumptions`](../../Chemlib/MaterialsAndSolidState/WulffConstruction.lean#L62) | `innerRadius`, `outerRadius`, `positive`, `lower`, `upper` | — | 0 | [`model_exists`](../../Chemlib/MaterialsAndSolidState/WulffConstruction.lean#L461) |

### `NuclearAndRadiochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.NuclearAndRadiochemistry.AlphaDecayGamowTheory.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean#L74) | `attempt_pos`, `coupling_pos`, `mass_pos`, `hbar_pos`, `radius_pos`, `energy_pos`, `below_barrier` | — | 0 | [`model_exists`](../../Chemlib/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean#L367) |
| [`Chemlib.NuclearAndRadiochemistry.ComptonScatteringKinematics.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean#L45) | `incident_pos`, `rest_pos`, `energy`, `momentum_x`, `momentum_y`, `mass_shell` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean#L177) |
| [`Chemlib.NuclearAndRadiochemistry.DecayChains.SerialChain`](../../Chemlib/NuclearAndRadiochemistry/DecayChains.lean#L69) | `lam`, `lam_pos`, `N`, `S`, `ode` | — | 0 | [`batemanChain`](../../Chemlib/NuclearAndRadiochemistry/DecayChains.lean#L518) |
| [`Chemlib.NuclearAndRadiochemistry.DeuteronBoundState.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/DeuteronBoundState.lean#L516) | `radius_pos`, `mass_pos`, `hbar_pos`, `above_first`, `through_second` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/DeuteronBoundState.lean#L576) |
| [`Chemlib.NuclearAndRadiochemistry.IsotopeAndStability.ModelAssumptions`](../../Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean#L57) | `A`, `aC`, `aA`, `mH`, `mn`, `R0`, `α`, `f`, `c`, `T`, `k`, `μH`, `μD`, `ωH`, `ωD`, `drop`, `masses`, `reservoir`, `thermal`, `isotopes`, `modes` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean#L102) |

### `OrganicAndInorganic`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.OrganicAndInorganic.FrontierOrbitalPerturbation.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/FrontierOrbitalPerturbation.lean#L54) | `homo`, `lumo`, `coupling`, `penalty`, `occupiedOverlap`, `donorCharge`, `acceptorCharge`, `dielectric`, `distance`, `energy_order`, `penalty_nonneg`, `dielectric_pos`, `distance_pos` | — | 0 | [`model_exists`](../../Chemlib/OrganicAndInorganic/FrontierOrbitalPerturbation.lean#L232) |
| [`Chemlib.OrganicAndInorganic.WadeMingosClusterRules.ModelAssumptions`](../../Chemlib/OrganicAndInorganic/WadeMingosClusterRules.lean#L62) | `sites`, `holes`, `parentSize`, `removedFromParent`, `sitesRemain`, `edges`, `faces`, `euler`, `incidence`, `singlet`, `singlet_mem`, `radial`, `tangent`, `radialGround`, `paired` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/OrganicAndInorganic/WadeMingosClusterRules.lean#L117) |

### `PolymerAndSoftMatter`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.PolymerAndSoftMatter.FloryExponent.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/FloryExponent.lean#L46) | `thermalEnergy`, `b`, `v`, `thermalEnergy_pos`, `b_pos`, `v_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/FloryExponent.lean#L57) |
| [`Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean#L329) | `segments`, `segments_pos`, `length`, `length_pos` | — | 0 | [`unitChain`](../../Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean#L338) |
| [`Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean#L74) | `internalEnergy` | `Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions`, `Chemlib.Foundations.Premises.BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean#L79) |
| [`Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean#L63) | `Mn`, `V1`, `vBar`, `χ`, `Mn_pos`, `V1_pos`, `vBar_pos` | `ThermalState` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean#L235) |
| [`Chemlib.PolymerAndSoftMatter.RouseDynamics.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/RouseDynamics.lean#L673) | `beads`, `beads_pos`, `friction`, `friction_pos`, `length`, `length_pos`, `springConstant`, `springConstant_pos`, `gaussian_spring` | `PositiveTemperature`, `BoltzmannConstant` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/RouseDynamics.lean#L689) |
| [`Chemlib.PolymerAndSoftMatter.StepGrowth.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/StepGrowth.lean#L121) | `conversion`, `equalReactivity`, `noCyclization` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/StepGrowth.lean#L673) |
| [`Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions`](../../Chemlib/PolymerAndSoftMatter/StokesEinstein.lean#L57) | `k`, `k_pos`, `eta`, `eta_pos`, `a`, `a_pos`, `kappa`, `kappa_pos` | `PositiveTemperature` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/PolymerAndSoftMatter/StokesEinstein.lean#L317) |

### `QuantumChemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.QuantumChemistry.AngularMomentum.Cartesian`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L52) | `xy`, `yz`, `zx` | — | 0 | [`spinHalf_cartesian`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L67) |
| [`Chemlib.QuantumChemistry.AngularMomentum.LadderBasis`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L230) | `highest`, `weight`, `top_killed`, `bottom_killed`, `basis`, `basis_eq` | — | 0 | [`spinHalf_ladderBasis`](../../Chemlib/QuantumChemistry/AngularMomentum.lean#L330) |
| [`Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions`](../../Chemlib/QuantumChemistry/BrillouinTheorem.lean#L127) | `H`, `symmetric`, `h`, `g`, `rule`, `hermitian`, `stationary` | — | 0 | [`nontrivial_hf_modelAssumptions_witness`](../../Chemlib/QuantumChemistry/BrillouinTheorem.lean#L224) |
| [`Chemlib.QuantumChemistry.GaussianIntegrals.ModelAssumptions`](../../Chemlib/QuantumChemistry/GaussianIntegrals.lean#L460) | `exponent`, `exponent_pos`, `position`, `angular` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/GaussianIntegrals.lean#L495) |
| [`Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp.IsRelativelyBounded`](../../Chemlib/QuantumChemistry/Operators/KatoRellich.lean#L39) | `dom`, `nonneg`, `small`, `intercept`, `bound` | — | 0 | [`zero_relative_bound`](../../Chemlib/QuantumChemistry/Operators/KatoRellich.lean#L53) |
| [`Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions`](../../Chemlib/QuantumChemistry/PerturbationSeries.lean#L74) | `base`, `level`, `simple`, `diagonal`, `coupling`, `block`, `hermitian` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/QuantumChemistry/PerturbationSeries.lean#L599) |

### `SpectroscopyAndPhotochemistry`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L121) | `lower_pos`, `boltzmann`, `balance` | — | 0 | [`planckEquilibrium_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L335) |
| [`Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L72) | `nu`, `c`, `g1`, `g2`, `nu_pos`, `c_pos`, `g1_pos`, `g2_pos` | `PlanckConstant`, `BoltzmannConstant` | 4 | [`modelAssumptions_nonempty`](../../Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean#L86) |
| [`Chemlib.SpectroscopyAndPhotochemistry.KoopmansIonization.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean#L330) | `h`, `J`, `K`, `J_symm`, `K_symm`, `JK_self`, `S`, `homo`, `homo_mem`, `homo_max`, `virtual`, `virtual_not_mem` | — | 0 | [`interacting_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean#L384) |
| [`Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum.IsRigidRotorMultiplet`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L123) | `B_pos`, `relations`, `ladder`, `hamiltonian_eq` | — | 0 | [`isRigidRotorMultiplet_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean#L177) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.EnergyJet`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L91) | `u`, `v`, `firstCentre`, `firstSide`, `secondCentre`, `secondSide` | — | 0 | [`groundRotor_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L321) |
| [`Chemlib.SpectroscopyAndPhotochemistry.StarkEffect.Sector`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L50) | `gap`, `diagonal`, `coupling`, `block` | — | 0 | [`groundRotor_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean#L321) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsEuclideanInvariantEquilibrium`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L503) | `hasGrad`, `equilibrium`, `hasHessian`, `trans_invariant`, `rot_invariant` | — | 0 | [`isEuclideanInvariantEquilibrium_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L714) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.IsolatedMoleculeAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L334) | `rigid_zero` | `ModelAssumptions N` | 0 | [`diatomic_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L433) |
| [`Chemlib.SpectroscopyAndPhotochemistry.VibrationalNormalModes.ModelAssumptions`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L324) | `position`, `mass`, `mass_pos`, `force`, `force_psd` | — | 0 | [`diatomic_modelAssumptions_witness`](../../Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean#L433) |

### `StatisticalMechanics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions`](../../Chemlib/StatisticalMechanics/BrownianLangevin.lean#L55) | `k`, `m`, `γ`, `Γ`, `k_pos`, `m_pos`, `γ_pos`, `moment`, `moment_ode`, `equilibrium` | `PositiveTemperature` | 2 | [`model_nonempty`](../../Chemlib/StatisticalMechanics/BrownianLangevin.lean#L72) |
| [`Chemlib.StatisticalMechanics.DebyeModel.ModelAssumptions`](../../Chemlib/StatisticalMechanics/DebyeModel.lean#L51) | `N`, `V`, `soundSpeed`, `hbar`, `sites_pos`, `volume_pos`, `speed_pos`, `hbar_pos` | `BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/DebyeModel.lean#L65) |
| [`Chemlib.StatisticalMechanics.EinsteinSolid.ModelAssumptions`](../../Chemlib/StatisticalMechanics/EinsteinSolid.lean#L49) | `N`, `hbar`, `omega`, `sites_pos`, `hbar_pos`, `omega_pos` | `BoltzmannConstant` | 2 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/EinsteinSolid.lean#L60) |
| [`Chemlib.StatisticalMechanics.EnsembleCore.SummableEnsemble`](../../Chemlib/StatisticalMechanics/EnsembleCore.lean#L62) | `nonempty`, `summable_weight`, `summable_energy`, `summable_sq` | `DiscreteEnsemble ι` | 0 | [`summableEnsemble_nonempty`](../../Chemlib/StatisticalMechanics/EnsembleCore.lean#L447) |
| [`Chemlib.StatisticalMechanics.GrandCanonical.IsGrandEnsemble`](../../Chemlib/StatisticalMechanics/GrandCanonical.lean#L47) | `nonneg`, `supported` | — | 0 | [`isGrandEnsemble_witness`](../../Chemlib/StatisticalMechanics/GrandCanonical.lean#L211) |
| [`Chemlib.StatisticalMechanics.IsingChain.ModelAssumptions`](../../Chemlib/StatisticalMechanics/IsingChain.lean#L44) | `β`, `J`, `h`, `positive` | — | 0 | [`model_nonempty`](../../Chemlib/StatisticalMechanics/IsingChain.lean#L53) |
| [`Chemlib.StatisticalMechanics.MeanFieldMagnetization.ModelAssumptions`](../../Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean#L704) | `exchange_pos`, `coordination_pos`, `boltzmann_pos`, `temperature_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean#L795) |
| [`Chemlib.StatisticalMechanics.MicrocanonicalEnsemble.ModelAssumptions`](../../Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean#L223) | `State`, `shells`, `energy`, `level`, `occupied`, `k`, `k_pos`, `count`, `interpolates`, `slope`, `count_deriv`, `growth`, `caloric`, `caloric_regular`, `caloric_inverse` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean#L249) |
| [`Chemlib.StatisticalMechanics.TwoLevelSystem.ModelAssumptions`](../../Chemlib/StatisticalMechanics/TwoLevelSystem.lean#L51) | `N`, `gap`, `k`, `N_pos`, `gap_pos`, `k_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/StatisticalMechanics/TwoLevelSystem.lean#L62) |

### `Structure`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Structure.ChemicalGraph.LabeledMolecularGraph`](../../Chemlib/Structure/ChemicalGraph.lean#L42) | `graph`, `elem`, `bondOrder`, `formalCharge`, `bondOrder_eq_zero_of_not_mem`, `bondOrder_pos_of_mem` | — | 0 | [`waterGraph`](../../Chemlib/Structure/ChemicalGraph.lean#L278) |
| [`Chemlib.Structure.CoulsonFormula.ModelAssumptions`](../../Chemlib/Structure/CoulsonFormula.lean#L187) | `siteEnergy`, `hopping`, `hopping_neg`, `level`, `level_eq`, `symmetricSpectrum` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Structure/CoulsonFormula.lean#L574) |

### `SurfaceAndCatalysis`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean#L72) | `ka`, `ka_pos`, `kd`, `kd_pos`, `nMax`, `nMax_pos`, `p`, `p_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean#L429) |
| [`Chemlib.SurfaceAndCatalysis.MarsVanKrevelen.ModelAssumptions`](../../Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean#L80) | `kRed`, `kOx`, `pR`, `pO`, `kRed_pos`, `kOx_pos`, `pR_pos`, `pO_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean#L94) |
| [`Chemlib.SurfaceAndCatalysis.Occupancy.IsSiteEquilibrium`](../../Chemlib/SurfaceAndCatalysis/Occupancy.lean#L54) | `ka_pos`, `kd_pos`, `p_pos`, `simplex`, `balance` | — | 0 | [`isSiteEquilibrium_witness`](../../Chemlib/SurfaceAndCatalysis/Occupancy.lean#L128) |

### `Thermodynamics`

| 结构 | 本地字段 | 父结构 | 继承自 Premises | 见证 |
|---|---|---|---:|---|
| [`Chemlib.Thermodynamics.ActivityCoefficients.ModelAssumptions`](../../Chemlib/Thermodynamics/ActivityCoefficients.lean#L154) | `open_domain`, `homogeneous`, `differentiable`, `thermal_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/ActivityCoefficients.lean#L307) |
| [`Chemlib.Thermodynamics.ActivityKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L147) | `kForward`, `kReverse`, `kForward_pos`, `kReverse_pos`, `activity`, `activity_pos`, `ratio` | — | 0 | [`exchangeActivity`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L276) |
| [`Chemlib.Thermodynamics.ClapeyronEquation.IdealVapourAt`](../../Chemlib/Thermodynamics/ClapeyronEquation.lean#L116) | `temperature_pos`, `pressure_pos`, `gasConstant_pos`, `idealGas`, `condensedVolume` | `CoexistenceAt ph p T` | 0 | [`idealVapourAt_witness`](../../Chemlib/Thermodynamics/ClapeyronEquation.lean#L345) |
| [`Chemlib.Thermodynamics.ClausiusInequality.ModelAssumptions`](../../Chemlib/Thermodynamics/ClausiusInequality.lean#L110) | `reference`, `origin`, `possible`, `compose`, `kelvinPlanck`, `carnot`, `access` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/ClausiusInequality.lean#L314) |
| [`Chemlib.Thermodynamics.DeDonderAffinity.ModelAssumptions`](../../Chemlib/Thermodynamics/DeDonderAffinity.lean#L155) | `gas_pos`, `temp_pos`, `forward_pos`, `backward_pos`, `detailed_balance` | — | 0 | [`reversible_isomerization`](../../Chemlib/Thermodynamics/DeDonderAffinity.lean#L232) |
| [`Chemlib.Thermodynamics.EquilibriumReservoirs`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L210) | `referencePotential`, `exactAffinity` | — | 0 | [`exchangeReservoirs`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L312) |
| [`Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions`](../../Chemlib/Thermodynamics/FirstLawCycle.lean#L85) | `accessible`, `heat_append`, `workBy_append`, `cycle_balance` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/FirstLawCycle.lean#L104) |
| [`Chemlib.Thermodynamics.FreeEnergyPotential`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L204) | `energy`, `gradient` | — | 0 | [`exchangeFreeEnergy`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L299) |
| [`Chemlib.Thermodynamics.GibbsDuhem.ExtensiveOn`](../../Chemlib/Thermodynamics/GibbsDuhem.lean#L40) | `isOpen`, `smul_mem`, `map_smul` | — | 0 | [`extensiveOn_witness`](../../Chemlib/Thermodynamics/GibbsDuhem.lean#L181) |
| [`Chemlib.Thermodynamics.GibbsHelmholtz.GibbsAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L52) | `energy`, `state`, `temp_eq`, `pressure_eq` | — | 0 | [`quadratic_gibbsAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L207) |
| [`Chemlib.Thermodynamics.GibbsHelmholtz.HelmholtzAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L59) | `energy`, `entropy`, `temp_eq` | — | 0 | [`quadratic_helmholtzAt`](../../Chemlib/Thermodynamics/GibbsHelmholtz.lean#L196) |
| [`Chemlib.Thermodynamics.LocalDetailedBalance`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L126) | `muX`, `muY`, `muElectron`, `balance` | — | 0 | [`exchangeBalance`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L288) |
| [`Chemlib.Thermodynamics.MaxwellRelations.ChartAt`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L174) | `through`, `smooth`, `solves` | — | 0 | [`chartAt_witness`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L354) |
| [`Chemlib.Thermodynamics.MaxwellRelations.ModelAssumptions`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L307) | `energySmooth`, `temperatureVolume`, `entropyPressure`, `temperaturePressure` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/MaxwellRelations.lean#L314) |
| [`Chemlib.Thermodynamics.PhaseCoexistence.CoexistenceAt`](../../Chemlib/Thermodynamics/PhaseCoexistence.lean#L69) | `first_diff`, `second_diff`, `pressure_diff`, `equilibrium` | — | 0 | [`coexistenceAt_witness`](../../Chemlib/Thermodynamics/PhaseCoexistence.lean#L185) |
| [`Chemlib.Thermodynamics.PositiveKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L57) | `domain`, `forward`, `reverse`, `forward_pos`, `reverse_pos` | — | 0 | [`exchangeKinetics`](../../Chemlib/Thermodynamics/OpenThermodynamics.lean#L268) |
| [`Chemlib.Thermodynamics.Thermochemistry.ModelAssumptions`](../../Chemlib/Thermodynamics/Thermochemistry.lean#L166) | `ordered`, `enthalpyContinuous`, `molarDerivative`, `capacityIntegrable` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/Thermochemistry.lean#L176) |
| [`Chemlib.Thermodynamics.ThermodynamicManifold.Equilibrium`](../../Chemlib/Thermodynamics/ThermodynamicManifold.lean#L50) | `U`, `S`, `V`, `T`, `P`, `energy`, `entropy`, `volume`, `temperature`, `pressure`, `contact` | — | 0 | [`idealGas`](../../Chemlib/Thermodynamics/ThermodynamicManifold.lean#L101) |
| [`Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions`](../../Chemlib/Thermodynamics/VanDerWaals.lean#L83) | `attraction_pos`, `excludedVolume_pos`, `gasConstant_pos` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/VanDerWaals.lean#L92) |
| [`Chemlib.Thermodynamics.VanTHoffEquation.ModelAssumptions`](../../Chemlib/Thermodynamics/VanTHoffEquation.lean#L50) | `gas_pos`, `interval`, `temp_pos`, `products`, `reactants` | — | 0 | [`modelAssumptions_nonempty`](../../Chemlib/Thermodynamics/VanTHoffEquation.lean#L326) |
