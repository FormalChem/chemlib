# Chemlib API 地图与领域导航指南

本指南是在 Lean 中使用 `chemlib` 的入口。它列出全部导入入口、核心化学类型类、SI 单位层、
证明自动化属性与策略、完整领域目录，以及已编译的教程。下文所有模块名、导入路径、声明名与
策略名均直接取自源码树。

本指南的英文版本见 [docs/API_MAP.md](../API_MAP.md)。

## 1. 快速导入指南

### 一次导入全部内容

```lean
import Chemlib
```

根入口重新导出全部领域汇总模块，以及跨领域的量纲定律层
（`Chemlib.Bridges.DimensionalLaws`）。

### 按领域导入

每个领域提供一个 `All` 汇总模块，按需导入即可：

```lean
import Chemlib.Thermodynamics.All
import Chemlib.Kinetics.All
import Chemlib.Meta.All
```

二十二个汇总模块如下：

| 导入路径 | 范围 |
| --- | --- |
| `Chemlib.AnalyticalChemistry.All` | 分析化学 |
| `Chemlib.Biochemistry.All` | 生物化学 |
| `Chemlib.Bridges.All` | 跨领域桥接 |
| `Chemlib.ChemicalEngineering.All` | 化学工程 |
| `Chemlib.Composition.All` | 反应网络的组合结构 |
| `Chemlib.ComputationalChemistry.All` | 计算化学 |
| `Chemlib.Dynamics.All` | 动力系统 |
| `Chemlib.Electrochemistry.All` | 电化学 |
| `Chemlib.EnvironmentalAndGeochemistry.All` | 环境与地球化学 |
| `Chemlib.Foundations.All` | 数学基础与 SI 单位 |
| `Chemlib.Kinetics.All` | 化学动力学 |
| `Chemlib.MaterialsAndSolidState.All` | 材料与固体化学 |
| `Chemlib.NuclearAndRadiochemistry.All` | 核化学与放射化学 |
| `Chemlib.OrganicAndInorganic.All` | 有机与无机化学 |
| `Chemlib.PolymerAndSoftMatter.All` | 高分子与软物质 |
| `Chemlib.QuantumChemistry.All` | 量子化学 |
| `Chemlib.SpectroscopyAndPhotochemistry.All` | 光谱与光化学 |
| `Chemlib.StatisticalMechanics.All` | 统计力学 |
| `Chemlib.Structure.All` | 分子结构与图论 |
| `Chemlib.SurfaceAndCatalysis.All` | 表面与催化 |
| `Chemlib.Thermodynamics.All` | 热力学 |
| `Chemlib.Meta.All` | 证明自动化 |

`Chemlib.Foundations.All` 有意不包含任何化学领域依赖；跨领域模块
`Chemlib.Bridges.DimensionalLaws`（在 `v0.32.0` 中移出 `Foundations`）不属于
`Foundations` 汇总模块。需要标量定律的量纲形式时请显式导入该模块（或导入根模块
`Chemlib`，它会一并引入）。

### 导入单个模块

需要最轻量的依赖时，直接导入单个模块：

```lean
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.Foundations.Units
```

## 2. 核心化学类型类

十一个以载体参数化的类型类把各自的模型族统一到同一接口之下。每个类型类固定一个模型的
最小数据，一次性证明通用定理，再由若干具名载体实例化，从而继承全部通用结论。对于四个
早期类型类（`AdsorptionIsotherm`、`ActivatedRateLaw`、`EquationOfState`、
`CanonicalEnsemble`），类型类声明在与具体载体解耦的纯 `*Interface` 模块中；载体实例与
派生观测量位于对应的 `Class` 或 `System` 模块，该模块导入接口模块。对于 `v0.27.0` 新增的
三个类型类（`StoichiometricSystem`、`LinearTransportLaw`、`ReversibleInterface`），纯类型类
及其通用定理位于 `*Class` 模块，载体实例位于导入该类型类的对应 `*Interface` 模块。对于
`v0.28.0` 新增的四个零环类型类（`ChemicalMixture`、`ThermodynamicPhase`、
`ReactionNetworkSystem`、`QuantumHamiltonianSystem`），类型类及其通用定理位于 `*Class`
模块，具名载体直接位于各领域模块。`v0.32.0` 将 `DynamicalFlowSystem`、
`MolecularStructureSystem` 与 `LinearFluxLaw` 降级为普通结构体（`DynamicalFlow` 位于
`Chemlib.Dynamics.FlowClass`，`MolecularStructure` 位于 `Chemlib.Structure.StructureClass`，
`LinearFluxLaw` 位于 `Chemlib.Foundations.LinearTransportClass`），并移除了原转发式
`*Instances` 兼容模块。下表十一个类型类即内核准入的核心类型类，均经由 Lean 内核
`Expr.getUsedConstants` 依赖图核验：每个类至少有三个不同的非平凡数据载体与至少两个外部
证明项消费模块。

| 类型类 | 模块 | 载体数据 | 实例 |
| --- | --- | --- | --- |
| `AdsorptionIsotherm` | `Chemlib.SurfaceAndCatalysis.IsothermInterface`（载体位于 `Chemlib.SurfaceAndCatalysis.IsothermClass`） | `coverage : α → ℝ → ℝ`，以及非负性、单位上界、单调性与零压定律 | `LangmuirSite`、`TemkinSurface`、`CompetitiveSlice` |
| `ActivatedRateLaw` | `Chemlib.Kinetics.ActivatedRateInterface`（载体位于 `Chemlib.Kinetics.ActivatedRateClass`） | `prefactor`、`barrier`、`rate`，以及正前因子与 Boltzmann 因子定律 `rate_eq` | `ArrheniusProcess`、`InterfacialProcess`、`ButlerVolmerAnodic` |
| `EquationOfState` | `Chemlib.Thermodynamics.EquationOfStateInterface`（载体位于 `Chemlib.Thermodynamics.EquationOfStateClass`） | `minVolume`、`gasConstant`、`pressure`，以及非负排除体积与正气相常数 | `IdealGasEOS`、`VanDerWaalsEOS` |
| `CanonicalEnsemble` | `Chemlib.StatisticalMechanics.CanonicalInterface`（载体位于 `Chemlib.StatisticalMechanics.CanonicalSystem`） | `invTemp`、`partitionZ`、`meanEnergy`、`energyVariance`、`freeEnergy`、`heatCapacity`，以及 `partitionZ_pos`、`energyVariance_nonneg`、`heatCapacity_eq`、`freeEnergy_eq` | `BoltzmannCanonical`、`FinsetCanonical` |
| `StoichiometricSystem` | `Chemlib.Foundations.StoichiometricSystemClass`（载体位于 `Chemlib.Bridges.StoichiometricSystemInterface`） | `ν : M → Matrix S R ℤ` 每条反应的带符号物种变化、`change : M → (R → ℝ) → S → ℝ`，以及 `balance : change m v = (castReal (ν m)).mulVec v` | `KineticStoich`、`PetriStoich`、`InternalOpenStoich`、`ReactorStoich` |
| `LinearTransportLaw` | `Chemlib.Foundations.LinearTransportClass`（载体位于 `Chemlib.Bridges.LinearTransportInterface`） | 电导 `L : M → ℝ` 与通量 `J : M → ℝ → ℝ`，满足 `0 ≤ L m` 与 `J m x = L m * x`；配套的 `LinearFluxLaw`（普通结构体）以 `response : M → E →L[ℝ] E →L[ℝ] ℝ` 配对检验力与驱动力 | `FickSlab`、`DarcyColumn`、`ViscousPipe`、`DiffusionFilm`、`ElectrolyteMigration` |
| `ReversibleInterface` | `Chemlib.Kinetics.ReversibleClass`（载体位于 `Chemlib.Kinetics.ReversibleInterface`） | `domain`、正分支 `fwd` 与 `rev`、无量纲 `affinity`，满足 `fwd / rev = exp affinity` | `ButlerVolmer`、`CurrentPair`、`MarcusPair`、`Donnan`、`Haldane`、`CycleEdge` |
| `ChemicalMixture` | `Chemlib.Foundations.ChemicalSystemClass`（载体位于 `ChemicalSystemModels`、`FluidPhases`、`SolutionMixtures` 及其他领域模块） | `moles`、`chemPot`、`stdChemPot`、`activity` 与 `thermalState`，满足物质的量非负、总物质的量正与活度正 | `ActivityMixtureState`、`IdealMixtureState`、`StablePhase`、`MargulesBinaryMixture`、`OpenReservoirMixture`、`FugacityActivityMixture`、`IdealGasMixState`、`RedoxNernstMixture`、`DebyeHuckelElectrolyteMixture`、`HenryDiluteSolutionMixture`、`RaoultVLEMixture`、`AcidBaseBufferMixture`、`FloryHugginsPolymerMixture`、`OsmoticDiluteMixture`、`IdealGasPhaseState`、`NobleAbelPhaseState`、`VanDerWaalsStablePhase`、`SecondVirialStablePhase`、`RedlichKwongStablePhase`、`BerthelotStablePhase`、`IdealVaporPhaseState`、`CanonicalIdealGasPhase`、`GrandCanonicalIdealGasPhase`、`FloryHugginsSolutionPhase`、`OsmoticVirialSolutionPhase`、`SommerfeldColdFermiPhase` |
| `ThermodynamicPhase` | `Chemlib.Thermodynamics.PhaseClass`（载体位于 `FluidPhases` 及其他领域模块） | 摩尔量 `temperature`、`pressure`、`molarVolume`、`molarInternalEnergy`、`molarEntropy`、`molarHelmholtz`、`molarEnthalpy`、`molarGibbs`、`isothermalCompressibility`、`heatCapacityP`、`heatCapacityV`，满足 Legendre 恒等式与 `Cp ≥ Cv` | `StablePhase`、`IdealGasPhaseState`、`NobleAbelPhaseState`、`VanDerWaalsStablePhase`、`SecondVirialStablePhase`、`RedlichKwongStablePhase`、`BerthelotStablePhase`、`IdealVaporPhaseState`、`CanonicalIdealGasPhase`、`GrandCanonicalIdealGasPhase`、`FloryHugginsSolutionPhase`、`OsmoticVirialSolutionPhase`、`SommerfeldColdFermiPhase` |
| `ReactionNetworkSystem` | `Chemlib.Kinetics.ReactionNetworkClass`（载体位于 `ReactionNetworkClass` 的消费模块） | 带 `Fintype`/`DecidableEq` 实例的有限复合物与反应标签类型、具体 `ReactionNetwork` 与正 `rateConst` | `ratedSystem`、`exchangeSystem`、`FirstOrderDecayNetwork`、`ParallelBranchingNetwork`、`LindemannMechanismNetwork`、`AutocatalyticNetwork`、`PairedReversibleNetwork`、`ConsecutiveSeriesNetwork`、`BrusselatorNetwork`、`LotkaVolterraNetwork`、`LangmuirHinshelwoodNetwork`、`EleyRidealNetwork` |
| `QuantumHamiltonianSystem` | `Chemlib.QuantumChemistry.Operators.HamiltonianClass`（载体位于 `HamiltonianModels`、`SelfAdjoint` 及其他领域模块） | `op : Q → DenselyDefinedSymmetricOp H`、`energyLowerBound` 与二次型 `lowerBound` | `SemiboundedObservable`、`MatrixSystem`、`Hydrogen.Atom`、`HarmonicOscillatorHamiltonian`、`PauliZeemanHamiltonian`、`ProjectedTrialHamiltonian`、`DegeneratePerturbedHamiltonian`、`PerturbedHamiltonian`、`RigidRotorHamiltonian`、`TwoLevelRabiHamiltonian`、`SymmetryBlockHamiltonian` |

### `AdsorptionIsotherm`

通用结论包括 `vacancy_nonneg`、`vacancy_le_one`、`vacancy_antiOn`、
`coverage_add_vacancy`、`coverage_mem_Icc` 与 `coverage_le_of_le`。

```lean
import Chemlib.SurfaceAndCatalysis.IsothermClass
open Chemlib.SurfaceAndCatalysis.IsothermClass AdsorptionIsotherm

-- 在任意载体上，占据分数与空位分数之和为 1。
example (m : TemkinSurface) (p : ℝ) : coverage m p + vacancy m p = 1 :=
  coverage_add_vacancy m p
```

### `ActivatedRateLaw`

通用结论包括 `rate_pos`、`log_rate_eq`、`rate_eq_prefactor_of_barrier_zero`、
`rate_le_prefactor_of_barrier_nonneg`、`rate_strictMonoOn_of_barrier_pos`、
`rate_strictAntiOn_of_barrier_neg` 与 `rate_ratio_eq_exp`。

```lean
import Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Kinetics.ActivatedRateClass ActivatedRateLaw

-- 在正热能下，每个活化过程的速率均为正。
example (m : ArrheniusProcess) {rt : ℝ} (hrt : 0 < rt) : 0 < rate m rt :=
  rate_pos m hrt
```

### `EquationOfState`

派生观测量为 `compressibilityFactor`、`isothermalSlope`、`isochoricSlope` 与
`internalPressure`。通用结论包括 `compressibilityFactor_eq_one_iff`、
`pressure_eq_ideal_of_compressibility_eq_one`、`internalPressure_eq_of_hasDerivAt`、
`internalPressure_eq_zero_of_linear_in_temp`，以及载体定理
`idealGas_internalPressure_eq_zero`、`vdw_internalPressure_eq` 与
`vdw_critical_compressibility`（普适值 `3 / 8`）。

```lean
import Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Thermodynamics.EquationOfStateClass

-- van der Waals 内压等于引力项 a / V²。
example (m : VanDerWaalsEOS) {T V : ℝ} (hT : 0 < T) (hV : m.b < V) :
    internalPressure m T V = m.a / V ^ 2 :=
  vdw_internalPressure_eq m hT hV
```

### `CanonicalEnsemble`

派生观测量为 `heatCapacityPerParticle` 与 `heatCapacityMolar`。通用结论包括
`heatCapacity_nonneg`、`freeEnergy_physical`、`log_partitionZ_eq`、
`heatCapacityPerParticle_nonneg`、`heatCapacityMolar_nonneg`、
`heatCapacityMolar_eq_mul_perParticle` 与 `heatCapacityPerParticle_eq_div_sq`。

```lean
import Chemlib.StatisticalMechanics.CanonicalSystem
open Chemlib.StatisticalMechanics.CanonicalSystem CanonicalEnsemble

-- 涨落耗散关系给出非负热容。
example {ι : Type*} [Fintype ι] (m : BoltzmannCanonical ι) : 0 ≤ heatCapacity m :=
  heatCapacity_nonneg m
```

### `StoichiometricSystem`

通用结论包括 `change_add`、`change_smul`、`change_zero`、
`change_mem_stoichSubspace`、`change_relabel`、`conserved`、
`conservation_on_trajectory` 与循环恒等式 `cycle_enthalpy_zero`。

```lean
import Chemlib.Foundations.StoichiometricSystemClass
open Chemlib.Foundations StoichiometricSystem

-- 对任意化学计量模型，独立变化量可加。
example {M S R : Type*} [Fintype R] [StoichiometricSystem M S R]
    (m : M) (v u : R → ℝ) :
    change m (v + u) = change m v + change m u :=
  change_add m v u
```

### `LinearTransportLaw`

标量通用结论包括 `flux_zero`、`flux_neg`、`flux_add`、`flux_smul`、
`dissipation_nonneg`、`flux_mono`、`strictMono_of_pos`、`series_resistance` 与
`parallel_conductance`。配套的 `LinearFluxLaw` 提供耦合 `response` 配对、
`dissipation`、`symmPart`、`dissipation_nonneg_of_posSemidef`、`reciprocity_of_symm`
与 `dissipation_eq_symm_part`。

```lean
import Chemlib.Foundations.LinearTransportClass
open Chemlib.Foundations LinearTransportLaw

-- 被动标量输运的耗散非负。
example {M : Type*} [LinearTransportLaw M] (m : M) (x : ℝ) : 0 ≤ x * J m x :=
  dissipation_nonneg m x
```

### `ReversibleInterface`

派生观测量为 `netFlux`，通用结论包括 `affinity_eq_log_ratio`、`netFlux_eq`、
`netFlux_eq_zero_iff`、`netFlux_pos_iff`、`netFlux_neg_iff`、`dissipation_nonneg`、
`dissipation_eq_zero_iff`、`relativeNetFlux_eq`，以及线性响应导数
`hasDerivAt_netFlux_at_eq`。

```lean
import Chemlib.Kinetics.ReversibleClass
open Chemlib.Kinetics ReversibleInterface

-- 细致平衡使通量与亲和力之积非负。
example {M X : Type*} [ReversibleInterface M X] (m : M) (x : X)
    (hx : x ∈ domain m) : 0 ≤ netFlux m x * affinity m x :=
  dissipation_nonneg m x hx
```

### 架构模块（`v0.23.0`）

`v0.23.0` 架构补全新增 22 个模块：四个纯类型类接口、六个拆分的核心模块（现位于 `<Module>/Basic`），以及十二个领域
量纲化模块（其中八个在 `v0.33.0` 中迁移至 `<Domain>/Units`）。纯接口与具体载体解耦，已在 65 个模块中采用并覆盖 140 条通用定理。

| 纯接口 | 范围 |
| --- | --- |
| `Chemlib.SurfaceAndCatalysis.IsothermInterface` | `AdsorptionIsotherm` 类型类与通用覆盖度定律 |
| `Chemlib.Kinetics.ActivatedRateInterface` | `ActivatedRateLaw` 类型类与通用选择性定律 |
| `Chemlib.Thermodynamics.EquationOfStateInterface` | `EquationOfState` 类型类与通用流体定律 |
| `Chemlib.StatisticalMechanics.CanonicalInterface` | `CanonicalEnsemble` 类型类与通用涨落定律 |

| 拆分核心模块 | 范围 |
| --- | --- |
| `Chemlib.Structure.SachsTheorem.Basic` | Sachs 系数定理与分子图中的匹配 |
| `Chemlib.MaterialsAndSolidState.SommerfeldGas.Basic` | 三维 Sommerfeld 费米气体 |
| `Chemlib.Composition.SignalFlowGraphs.Basic` | 信号流图的线性关系与实现 |
| `Chemlib.MaterialsAndSolidState.DulongPetit.Basic` | 经典能量均分与量子谐振模式 |
| `Chemlib.Thermodynamics.ChemicalEquilibrium.Basic` | 质量作用定律与 van 't Hoff 方程 |
| `Chemlib.Composition.SymmetricMonoidalNetworks.Basic` | 开放反应网络的对称幺半范畴 |

| 领域量纲化模块 | 范围 |
| --- | --- |
| `Chemlib.Thermodynamics.Units` | 理想气体压强、等温功、Gibbs 能、Mayer 关系、van 't Hoff 比 |
| `Chemlib.Kinetics.DimensionalKinetics` | 一级半衰期、二级速率、Eyring 前因子、热运动速率、Arrhenius 比 |
| `Chemlib.Electrochemistry.DimensionalElectrochemistry` | 热电压、Nernst 斜率、欧姆压降、电功率、双电层电荷 |
| `Chemlib.SpectroscopyAndPhotochemistry.DimensionalSpectroscopy` | 光子能量、光谱频率、转动能、零点能、热光子比 |
| `Chemlib.ChemicalEngineering.DimensionalTransport` | Fick 通量、Péclet 数、Poiseuille 标度、停留时间、Sherwood 数 |
| `Chemlib.Biochemistry.Units` | 质子动力势、催化效率、渗透压、折叠能、周转时间 |
| `Chemlib.NuclearAndRadiochemistry.Units` | 放射性活度、平均寿命、半衰期、静止能量、光学厚度 |
| `Chemlib.PolymerAndSoftMatter.Units` | 弹簧常数、渗透压、毛细压强、Rouse 时间、黏性应力 |
| `Chemlib.SurfaceAndCatalysis.Units` | 周转频率、Langmuir 暴露量、表面能、BET 容量、碰撞通量 |
| `Chemlib.MaterialsAndSolidState.Units` | Dulong–Petit、晶格能、临界半径、Fermi 能、热波长 |
| `Chemlib.EnvironmentalAndGeochemistry.Units` | Darcy 通量、渗流速度、阻滞到达时间、光学厚度、气压标高 |
| `Chemlib.AnalyticalChemistry.Units` | 摩尔吸光度、保留时间、塔板高度、库仑电荷、指示剂热电压 |

每个领域 `Units` 或量纲化模块为其五条 `Quantity` 类型化定律提供 `_pos`、`_toUnits` 与 `_si`
引理，并配合 `UnitScale` 换算与显式正性守卫。`CORE-FOUND-02`（`Chemlib.Bridges.DimensionalLaws`）
在 `v0.33.0` 中为 `verified_with_caveats`。

### 数学基础模块（`v0.27.0`）

六个模块为化学领域提供更高层的数学基础：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.QuantumChemistry.Operators.Unbounded` | 稠密复定义域上的 `DenselyDefinedSymmetricOp`：实期望与实特征值、正交特征向量、由单位球能量下界给出的 Rayleigh 下界、图范数、算子闭性，以及固定定义域上的 Hellmann–Feynman 导数 |
| `Chemlib.QuantumChemistry.Operators.SpectralBridge` | 具有显式不变 `GeneratorDomain` 的强连续 `OneParamUnitaryGroup` 动力学：范数与振幅保持、能量守恒、有界观测量的 Ehrenfest 恒等式、本征态相位与振子演化导数 |
| `Chemlib.Thermodynamics.ThermodynamicManifold` | 流形上拉回接触形式 `dU - T dS + P dV` 处处为零的光滑 `Equilibrium` 场：满足 `dF = -S dT - P dV` 的 `helmholtz_differential`、`Plane` 上的理想气体定律，以及在正坐标图上交换熵与温度的 Legendre 微分同胚 |
| `Chemlib.Structure.ConfigurationManifold` | 构型流形上的光滑势能面 `PES`：微分同胚下坐标无关的 `Critical` 集、二面角覆盖坐标上的周期扭转势，以及三重临界点见证 |
| `Chemlib.StatisticalMechanics.ThermodynamicLimit` | 带线性稳定性界的次可加 `StableSequence`：密度极限、比较界、单调性与凸性，以及给出压强恒等式的二聚体格气示例 |
| `Chemlib.Kinetics.ReactionDiffusionMeasure` | 测度空间上带弱无通量积分规则的反应–扩散 `Flow`：质量与能量平衡、`energy_antitone`、相对熵 `entropy_antitone` 与弛豫见证 |

### 核心对象与理论化学模块（`v0.28.0`）

四个零环核心对象类型类及其实例模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Foundations.ChemicalSystemClass` | `ChemicalMixture` 类型类：物质的量、化学势与标准化学势、正活度与共享 `ThermalState`；Gibbs–Duhem 关系由显式微分恒等式推出 |
| `Chemlib.Foundations.ChemicalSystemModels` | `ActivityMixtureState` 与 `IdealMixtureState` 载体及混合物、活度定律 |
| `Chemlib.Thermodynamics.PhaseClass` | 扩展 `ChemicalMixture` 的 `ThermodynamicPhase` 类型类：摩尔体积、能量、熵、Helmholtz/焓/Gibbs 势、压缩率与 `Cp ≥ Cv` |
| `Chemlib.Thermodynamics.FluidPhases` | `StablePhase` 载体、潜热与共存定律 |
| `Chemlib.Kinetics.ReactionNetworkClass` | `ReactionNetworkSystem` 类型类：有限复合物与反应标签类型、具体 `ReactionNetwork` 与正速率常数 |
| `Chemlib.Kinetics.Network` | `ratedSystem` 与 `exchangeSystem` 载体及亏格零与平衡定律 |
| `Chemlib.QuantumChemistry.Operators.HamiltonianClass` | `QuantumHamiltonianSystem` 类型类：稠密定义对称算子、`energyLowerBound` 与二次型下界 |
| `Chemlib.QuantumChemistry.Operators.HamiltonianModels` | `SemiboundedObservable` 与有限 `MatrixSystem` 载体及变分与谱定律 |

深层理论化学模块（均无 `sorry`、零自定义公理）：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.QuantumChemistry.Operators.KatoRellich` | 相对有界扰动、闭性保持与 Kato–Rellich 平移满射性 |
| `Chemlib.QuantumChemistry.LaguerrePoly` | 缔合拉盖尔多项式、三项递推、拉盖尔方程、加权 `L²` 正交性与范数 |
| `Chemlib.QuantumChemistry.HydrogenSpectrum` | 含精确核电荷 `Z` 的氢原子径向算子、Bohr–Balmer 能谱、维里定理、`n²` 简并度与 `Quantity` 量纲化 Rydberg–Balmer 跃迁 |
| `Chemlib.StatisticalMechanics.LatticeThermodynamicLimit` | 一维有限程格气：Ruelle 稳定性、Fekete 极限、凸压强与凹巨势 |
| `Chemlib.StatisticalMechanics.IsingPhaseTransition` | 一维解析性、Curie–Weiss 磁化不连续性与有限盒 Peierls 轮廓与级数界 |
| `Chemlib.Kinetics.DeficiencyZeroTheorem` | 亏格零平衡、严格 Horn–Jackson 凸性、复合物平衡唯一性与 Lyapunov 耗散 |
| `Chemlib.Kinetics.ChemicalMasterEquation` | 计数空间化学主方程生成元、有限盒守恒与 Anderson–Craciun–Kurtz 乘积泊松平稳分布 |
| `Chemlib.Kinetics.ChemicalMasterLargeDeviations` | 等于 Horn–Jackson Lyapunov 函数的 Stirling 大偏差率，附 `Quantity Volume` 缩放 |
| `Chemlib.Dynamics.ReactionDiffusionPDE` | 多物种反应–扩散衡算、自由能耗散、Poincaré 衰减与全局指数收敛 |
| `Chemlib.Dynamics.TuringInstability` | 双物种 Turing 失稳判据、临界扩散比下界与离散 Neumann 特征值命中 |
| `Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection` | SALC 投影幂等与正交性、Hamiltonian 块对角化与 Laporte 宇称选律 |

十一个跨模块综合模块组合上述层次：`AnalyticalProcessSynthesis`、
`MetabolicThermodynamicsSynthesis`、`ComputationalStructureSynthesis`、
`ReactionDynamicsSynthesis`、`MaterialsGeoNuclearSynthesis`、`PhysicalOrganicSynthesis`、
`SoftMatterTransportSynthesis`、`QuantumSpectroscopySynthesis`、
`PhaseAndEnsembleSynthesis`、`CatalyticInterfaceSynthesis` 与
`ThermodynamicFoundationsSynthesis`（原 `ElectrochemicalSystemsSynthesis` 转发模块已在
`v0.32.0` 中移除）。六个伴生 `Units.lean` 卫星模块
（`ClebschGordan/Units`、`AdditionTheorem/Units`、`MeanFieldMagnetization/Units`、
`Autocatalysis/Units`、`ThermalDesorption/Units`、`MatchingPolynomial/Units`；原为
`*Quantity.lean` 卫星模块）使对应模块保持在 800 行限制以内；
`Chemlib.MaterialsAndSolidState.SommerfeldGas.Units` 为 Sommerfeld 气体补充量纲化定律。

### 核心对象实例与理论化学模块（`v0.29.0`）

四个零环类型类的具体实例直接位于各领域模块（`FluidPhases`、`SolutionMixtures`、
`ChemicalSystemModels`、`HamiltonianModels`、`Network` 以及各领域载体模块）；`v0.29.0`
的转发式 `*Instances` 兼容模块已在 `v0.32.0` 中移除，公共 FQN 保持不变：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Thermodynamics.FluidPhases` | 稳定 EOS 分支上的单组分 `ChemicalMixture` / `ThermodynamicPhase` 载体：理想气体、Noble–Abel、van der Waals、第二维里、Redlich–Kwong、Berthelot 与 Clapeyron 理想蒸气 |
| `Chemlib.Thermodynamics.SolutionMixtures` | `ChemicalMixture` 载体：二元 Margules 溶液、开放储库混合物、逸度–活度混合物与理想气体混合物（Dalton 加和性） |
| `Chemlib.Thermodynamics.ActivityCoefficients`、`Chemlib.Thermodynamics.NonidealOpenThermodynamics` | `ChemicalMixture` 载体：Nernst 氧化还原、质量摩尔浓度 Debye–Hückel 电解质、Henry 稀溶液、Raoult 汽液平衡、酸碱缓冲、Flory–Huggins 高分子晶格与稀渗透高分子 |
| `Chemlib.StatisticalMechanics.IdealGasAndEnsembles`、`Chemlib.StatisticalMechanics.GrandCanonical` | `ChemicalMixture` / `ThermodynamicPhase` 载体：正则与巨正则理想气体、Flory–Huggins 与渗透维里溶液相，以及 Sommerfeld 冷曲线费米相 |
| `Chemlib.Dynamics.Brusselator`、`Chemlib.Dynamics.LotkaVolterra`、`Chemlib.SurfaceAndCatalysis.LangmuirHinshelwood`、`Chemlib.SurfaceAndCatalysis.EleyRideal`、`Chemlib.ChemicalEngineering.ConsecutiveReactions` | `ReactionNetworkSystem` 载体：连续串联反应、Brusselator（进料/出料储库）、Lotka–Volterra、Langmuir–Hinshelwood 与 Eley–Rideal 网络 |
| `Chemlib.Kinetics.FirstOrderRateLaws`、`Chemlib.Kinetics.ParallelReactions`、`Chemlib.Kinetics.LindemannFalloff`、`Chemlib.Kinetics.DetailedBalance`、`Chemlib.Kinetics.Autocatalysis.Units` | `ReactionNetworkSystem` 载体：一级衰变、平行分支、Lindemann 降阶、封闭自催化与成对可逆网络 |
| `Chemlib.QuantumChemistry.Operators.HamiltonianModels`、`Chemlib.QuantumChemistry.Operators.SelfAdjoint`、`Chemlib.QuantumChemistry.HydrogenSpectrum`、`Chemlib.QuantumChemistry.SpinHalf` | `QuantumHamiltonianSystem` 载体：氢原子壳层、谐振子、Pauli–Zeeman 二能级自旋、Fock 算子、投影 Ritz 试验与简并微扰系统 |
| `Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi`、`Chemlib.StatisticalMechanics.RigidRotor`、`Chemlib.Bridges.HamiltonianSymmetryBridge` | `QuantumHamiltonianSystem` 载体：刚性转子、旋转坐标系二能级 Rabi 与有限对称块哈密顿量及其谱线 |

深层理论化学模块（均无 `sorry`、零自定义公理）：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.StatisticalMechanics.IsingPeierlsGrid` | 有限方格上的填充–减团几何，`Option (Site L)` 外部顶点、模 2 向东射线奇偶性、最小割、Euler 性与对偶连通结果及左向占据的角点平衡 |
| `Chemlib.StatisticalMechanics.IsingPeierlsContours` | 有根非回溯边界游走、保持 `A` 在左侧的路径编码到 `Fin ℓ × (Fin ℓ → Fin 3)`，以及在零 `Ensemble` 假设下对任意有限盒 `L` 的 `peierls_long_range_order` |
| `Chemlib.Kinetics.DeficiencyZeroKernel` | 有向生成入树权重、Laplacian 核的保标签边交换双射（处理自环与平行标签）、亏格零对数提升与复平衡状态存在性 |
| `Chemlib.Kinetics.DeficiencyZeroExistence` | Birch 紧性与对数边界障碍、化学计量正交性；无条件的 `deficiency_zero_theorem` 在每个正兼容类中给出正复平衡平衡点的存在唯一性 |
| `Chemlib.QuantumChemistry.Operators.SelfAdjoint` | 基于 `LinearPMap.adjoint` 的 `IsSelfAdjointOp`、von Neumann 平移满射判据、带精确伴随域识别的 Kato–Rellich 自伴性、`CFC.sqrt`/Reid 二次型下界与 `PerturbedHamiltonian` 实例 |
| `Chemlib.Dynamics.NeumannPoincare` | 有限余弦展开的尖锐一维 Neumann Wirtinger/Poincaré 不等式及其等号判据、正交性与第一模态恒等式 |
| `Chemlib.Dynamics.NeumannPoincareRD` | `t ≥ 0` 上的前向 `ForwardMultiFlow` 与显式空间非均匀（`ε ≠ 0`）双物种可逆 `A ⇌ B` 解，给出 Neumann Green 规则、无条件的 `ForwardSpatialGap ((π/L)^2)` 与指数收敛 |

回归测试：`ChemlibTest/ChemTactics.lean`（98 条断言，覆盖 `chemlib_units` 目标守卫与
`chemlib_simp_all` 的标量求解）与 `ChemlibTest/FoundationsBridgesAPIs.lean`（v0.29.0 新增公共 API 检查）。

### 核心对象实例与理论化学模块（`v0.30.0`）

新增已证明模块（均无 `sorry`、零自定义公理）：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.ComputationalChemistry.CoupledClusterField` | 特征零域上的幂零 BCH 相似变换与簇能量 |
| `Chemlib.ComputationalChemistry.EquivarianceD` | 任意维力、梯度与坐标平面力矩，以及 `d = 3` 封装 |
| `Chemlib.Dynamics.BoxNeumannPoincare` | 矩形盒上的尖锐 Neumann 隙与有限余弦乘积展开 |
| `Chemlib.Dynamics.CaratheodoryFlow` | 时变反应系统的 Carathéodory 积分轨线与化学计量守恒 |
| `Chemlib.Dynamics.PositiveInvariance` | 非负与正质量作用轨线、内向/相切条件与指数下界 |
| `Chemlib.Electrochemistry.TafelIdentifiability.UnconstrainedObserver` | EC、VH、VT 机理在无约束传递系数下的局部动力学响应与多变量 Tafel 观测器 |
| `Chemlib.Foundations.DirectedMatrixTree` | 有向 Kirchhoff 树权、有向 Laplacian 核与不可约链的唯一平稳律 |
| `Chemlib.Kinetics.DirectedKernelBridge` | 按连接类计算 Kirchhoff 权重 |
| `Chemlib.Kinetics.MassActionJacobian` | 正象限上质量作用场的 Fréchet 导数与弹性 |
| `Chemlib.Kinetics.PetriCRNComposition` | 反应网络复合下的位置/T 不变量与稳态通量 |
| `Chemlib.Kinetics.RealReactionNetwork` | 含实指数与负指数复体的 `ReactionNetworkR` 及整数网络嵌入 |
| `Chemlib.Kinetics.SiphonClosure` | 有限物种集上的最大虹吸与浓度持续性 |
| `Chemlib.Meta.CRNTactics` | `chemlib_crn` 策略与有限反应网络的亏格/秩证书 |
| `Chemlib.Meta.MaxwellTactics` | `chemlib_maxwell` 策略、`chemlib_maxwell_simp` 属性与混合偏导对称证书 |
| `Chemlib.Meta.UnitConvertTactics` | `chemlib_convert` 与 `chemlib_bound` 策略及相干单位标度（eV、bar、atm、Å、kJ/mol、kcal/mol、Bohr、Hartree、波数） |
| `Chemlib.QuantumChemistry.HartreeFockExistence` | 紧 Stiefel 流形上的有限基 Hartree–Fock 极小元 |
| `Chemlib.QuantumChemistry.MolecularSymmetryAction` | 分子波函数的正交对称作用与多重态简并 |
| `Chemlib.QuantumChemistry.Operators.CoulombHardy` | 径向 Hardy 不等式、Coulomb 相对界与自伴下界 |
| `Chemlib.QuantumChemistry.Operators.HamiltonianClass` | 扇区索引族的 `QuantumHamiltonianSystem` 类型类、`MatrixSystem` 与电离隙界（`v0.32.0` 吸收 `HamiltonianFamily`） |
| `Chemlib.StatisticalMechanics.IsingCenteredBox` | 中心化方格 Ising 体积与有限盒 DLR 态 |
| `Chemlib.StatisticalMechanics.IsingGibbsCoexistence` | 方格晶格上的两个 DLR 态与场分裂 |
| `Chemlib.StatisticalMechanics.MultiDimLatticeLimit` | 立方剖分热力学极限、压强凸性与巨正则密度界 |
| `Chemlib.SurfaceAndCatalysis.UnicyclicCatalyticCycle` | m 步单环催化循环的 Christiansen 周转、Campbell 和与 BEP 速率 |
| `Chemlib.Thermodynamics.ExcessGibbsPhaseEq` | NRTL/Wilson/Margules 过量 Gibbs 模型、切平面距离与包络相界 |

回归测试：`ChemlibTest/PolymerBioMaterialsAPIs.lean`（v0.30.0 新增公共 API 检查）与
`ChemlibTest/TacticsCore.lean`（`chemlib_convert`、`chemlib_bound`、`chemlib_maxwell` 与
`chemlib_crn` 检查）。

### 连续分析与结构模块（`v0.31.0`）

新增已证明模块（均无 `sorry`、零自定义公理）：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Dynamics.FlowClass` | 前向半流与非增能量的 `DynamicalFlow` 普通结构体、不变集与子水平界（`v0.32.0` 由核心类型类降级） |
| `Chemlib.Dynamics.PicardPositiveFlow` | 局部/整体正不变 Picard–Lindelöf 质量作用流与前向半流 LaSalle 不变性 |
| `Chemlib.Dynamics.SobolevWeakPDE` | 加权实 `H¹(ℝ^d)` Lax–Milgram 弱反应–扩散估计与隐式 Euler 耗散 |
| `Chemlib.QuantumChemistry.MolecularPointGroupL2` | 三维分子点群与费米子 `L²(ℝ^{3N})` 对称不变性 |
| `Chemlib.QuantumChemistry.Operators.CoulombSelfAdjointL2` | `H²(ℝ³)` 上 `−Δ − Z/|x|` 的 Kato（1951）无条件自伴性 |
| `Chemlib.QuantumChemistry.Operators.FreeLaplacianL2` | `H²(ℝ^d)` 上自由 Laplacian 的自伴性 |
| `Chemlib.QuantumChemistry.Operators.Symmetric` | 对称可观测量核心（实期望、特征向量正交性与 `@[chemlib_simp]` 引理）；`v0.32.0` 吸收 `SymmetricCore` |
| `Chemlib.Structure.StructureClass` | 有限分子位点与模型相关对称作用的 `MolecularStructure` 普通结构体（`v0.32.0` 由核心类型类降级） |
| `Chemlib.Thermodynamics.GibbsConvexHull` | Carathéodory `≤ n` 相 Gibbs 下凸包与约化空间 Hahn–Banach 公切超平面 |

迁移与扩展模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Meta.CRNTactics` | `chemlib_crn` `elab`/`TacticM`/`MetaM` 判定过程：反应网络核、秩、虹吸与平衡证书 |
| `Chemlib.Meta.MaxwellTactics` | `chemlib_maxwell` `elab`/`MetaM` 判定过程：混合偏导、Legendre、斜率、循环与 Jacobian 恒等式 |
| `Chemlib.Meta.UnitConvertTactics` | `chemlib_convert` 与 `chemlib_interval` `elab`/`TacticM` 判定过程：相干单位读数与有理区间界 |
| `Chemlib.QuantumChemistry.Operators.HamiltonianModels` | 具体 `QuantumHamiltonianSystem` 载体 `SemiboundedObservable`、`MatrixSystem` 与对角振子模型 |
| `Chemlib.Thermodynamics.FluidPhases` | 稳定 EOS 分支上的单组分 `ChemicalMixture` / `ThermodynamicPhase` 载体 |
| `Chemlib.Thermodynamics.SolutionMixtures` | 二元 Margules 溶液、储库、逸度–活度与理想气体混合物的 `ChemicalMixture` 载体 |

回归测试：`ChemlibTest/TacticsCRN.lean`、`ChemlibTest/TacticsMaxwell.lean` 与
`ChemlibTest/TacticsUnits.lean`（`chemlib_crn`、`chemlib_maxwell`、`chemlib_convert` 与
`chemlib_interval` 的正面与负面守卫检查）。

### 抽象与自动化模块（`v0.37.0`）

九个低层 `Chemlib.Foundations` 抽象模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Foundations.LegendreDuality` | 对偶配对的 Fenchel 共轭、`fenchel_young`、`fenchel_biconjugate`、共轭可达与次梯度结果，以及逆导数刻画 |
| `Chemlib.Foundations.ConjugatePotential` | 由势梯度给出的共轭变量、`maxwell_hessian_symm` 与标量半正定响应 |
| `Chemlib.Foundations.ExtensiveHomogeneity` | 开锥齐次性、Euler 齐次定理、有限坐标求和形式与 Gibbs–Duhem 残差 |
| `Chemlib.Foundations.OnsagerResponse` | 时间反演宇称矩阵、含 Onsager–Casimir 字段的响应算子、耗散对称性与电导见证 |
| `Chemlib.Foundations.ReversibleGenerator` | 具正不变权重的细致平衡生成元、加权自伴性、谱隙、轨线弛豫与平移 Perron 根 |
| `Chemlib.Foundations.RitzVariational` | Rayleigh 商、最小特征值界、试验子空间单调性、驻点刻画与二态矩阵见证 |
| `Chemlib.Foundations.EntropyVariational` | 有限相对熵、Gibbs 恒等式、自由能变分界与 Bogoliubov 上界 |
| `Chemlib.Foundations.DissipativeChannel` | 单调标量通道与 De Donder 通道的耗散与熵产生非负性 |
| `Chemlib.Foundations.FluxContinuity` | 控制体衡算、稳态通量连续性与化学计量左零空间守恒量 |

六个实质性的 `Chemlib.Bridges` 实例化模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Bridges.LegendreMaxwellBridge` | 领域势上的 Legendre 稳定性变换与 Maxwell 关系，以及条件 van der Waals 响应界 |
| `Chemlib.Bridges.EulerGibbsDuhemBridge` | Gibbs–Duhem 势、理想溶液与催化速率分布上的 Euler 恒等式 |
| `Chemlib.Bridges.ResponseSpectrumBridge` | 线性输运、Fick 扩散、熵产生、De Donder 亲和势与细致平衡上的响应与可逆谱实例化 |
| `Chemlib.Bridges.VariationalBridge` | 试验框架、投影哈密顿量、Boltzmann 分布与微扰 API 上的 Rayleigh–Ritz 与熵变分实例化 |
| `Chemlib.Bridges.DissipativeChannelBridge` | Butler–Volmer、线性输运、Fick 平板与 De Donder 到单调耗散通道的桥接 |
| `Chemlib.Bridges.FluxContinuityBridge` | 化学计量、CSTR 与稳态 Fick 平板到通量连续性定理的桥接 |

可选启用的 `Chemlib.Meta` 自动化模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Meta.PositivityPremises` | 15 个低层 `@[positivity]` 扩展（十个前提投影与 `Quantity.value`/`exp`/`abs`/`qpow`/`rpow`），由 `Chemlib.Meta.Basic` 导入，传递覆盖 431 个模块 |
| `Chemlib.Meta.PositivityClasses` | 10 个经认证类型类投影 `@[positivity]` 扩展 |
| `Chemlib.Meta.GcongrClasses` | 20 条 `@[gcongr]` 单调性规则 |
| `Chemlib.Meta.FunPropClasses` | 11 条 `@[fun_prop]` 连续性与可微性规则 |
| `Chemlib.Meta.PotentialSimpSets` | `chemlib_legendre_simp` 与 `chemlib_euler_simp` 属性 |
| `Chemlib.Meta.BalanceSimpSets` | `chemlib_balance_simp` 属性 |
| `Chemlib.Meta.VariationalSimpSets` | `chemlib_variational_simp` 属性 |
| `Chemlib.Meta.PotentialTactics` | `chemlib_legendre` 与 `chemlib_euler` 策略 |
| `Chemlib.Meta.ResponseTactics` | `chemlib_dissip` 策略 |
| `Chemlib.Meta.BalanceTactics` | `chemlib_balance` 策略 |
| `Chemlib.Meta.AbstractionSimpSets` | `chemlib_abstraction_simp` 策略与变分注册 |

回归套件：`ChemlibTest/AbstractionsPotential.lean`、
`ChemlibTest/AbstractionsResponse.lean`、`ChemlibTest/AbstractionsVariational.lean`、
`ChemlibTest/AbstractionsBalance.lean` 与 `ChemlibTest/AutomationDensity.lean`。

### 连续统量子化学与动力学模块（`v0.39.0`）

十七个纯 Mathlib `v4.37.1` 的 `Chemlib.QuantumChemistry.Continuum` 模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.QuantumChemistry.Continuum.ClosedSemiboundedForm` | 闭合半有界 Hermite 二次型、Friedrichs 伴随自伴算子、定义域刻画、平移无关性与变分极小元 |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyConfig` | 多体构型空间按单个粒子索引的保测度分解与坐标边缘化 |
| `Chemlib.QuantumChemistry.Continuum.ManyBodySobolevH1` | 对光滑紧支测试函数的弱坐标偏导、唯一性与闭图一阶 Sobolev 空间及其光滑稠密性 |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyAntisymmetric` | 范数为 1 的带符号置换平均、反对称 Sobolev 子空间在反对称 L² 子空间中的稠密性，以及单体边缘密度恒等式 |
| `Chemlib.QuantumChemistry.Continuum.ManyBodySobolevL6` | 单体边缘振幅的逐坐标 L⁶ 嵌入、其平方的 L³ 界与势能二次型估计 |
| `Chemlib.QuantumChemistry.Continuum.CoulombHardy3D` | 单粒子与双粒子项的三维 Coulomb Hardy 不等式，常数为尖锐值四 |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticForm` | 单体、对、动能、排斥与总多体二次型，Hermite 对称性、相对界与尖锐四分之一界 Coulomb 势 |
| `Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian` | 由闭合半有界二次型接口构造的自伴、闭、稠密定义、半有界多体 Coulomb 哈密顿量 |
| `Chemlib.QuantumChemistry.Continuum.EssentialSpectrumWeyl` | 由预解方程刻画的算子谱、由奇异 Weyl 序列刻画的本质谱、弱紧扰动不变性与显式 ℓ²(ℕ) 对角见证 |
| `Chemlib.QuantumChemistry.Continuum.InfiniteMinMax` | 二次型 Rayleigh 商、基态能量与 Courant–Fischer 试验子空间极小极大层级及零层恒等式 |
| `Chemlib.QuantumChemistry.Continuum.OperatorSpectralBridge` | Friedrichs 算子与多体 Coulomb 哈密顿量的二次型到算子谱桥接 |
| `Chemlib.QuantumChemistry.Continuum.AbstractTwoStateHK` | 抽象双态势半范数、平行四边形与 Cauchy–Schwarz 定律及定量稳定性估计 |
| `Chemlib.QuantumChemistry.Continuum.HohenbergKohnContinuum` | 全集一体势空间上的连续统双态 Hohenberg–Kohn 稳定性、商空间下降与 UCP-conditional 正定性 |
| `Chemlib.QuantumChemistry.Continuum.DualPairingFenchel` | 对偶配对 Fenchel 共轭与双共轭、Fenchel–Young 不等式、下半连续性与标量 Legendre 见证 |
| `Chemlib.QuantumChemistry.Continuum.LevyLiebFunctional` | 约束搜索 Levy–Lieb 泛函、基态能量下确界恒等式、有效定义域上的 Lieb 凸性与弱下半连续性，以及 Lieb 泛函的控制与共轭刻画 |
| `Chemlib.QuantumChemistry.Continuum.FermionicRepresentability` | 有限轨道池上的 Coleman 系综可表示性与区间上显式 Harriman 轨道族 |
| `Chemlib.QuantumChemistry.Continuum.HellmannFeynmanVirial` | 仿射 Hermite 族上的 Hellmann–Feynman 恒等式、伸缩标度律、维里关系与二态和类氢见证 |

四个纯 Mathlib `v4.37.1` 的 `Chemlib.Dynamics.Continuum` 模块：

| 模块 | 范围 |
| --- | --- |
| `Chemlib.Dynamics.Continuum.C0Semigroup` | 强连续压缩半群、生成元值唯一性、耗散性、Lumer–Phillips 预解界、预解恒等式与 Trotter 幂误差估计 |
| `Chemlib.Dynamics.Continuum.HeatKernelSemigroup` | 归一化一维高斯热核、正性、对称性、单位质量、卷积复合与 L² 压缩 |
| `Chemlib.Dynamics.Continuum.SpectralGapConvergence` | 由耗散不等式得到的指数范数与平方范数衰减，以及半群、可逆生成元与二态特化 |
| `Chemlib.Dynamics.Continuum.SmoluchowskiEntropy` | 区间相对熵与 Fisher 信息、逐点 Gibbs 界、分部积分耗散恒等式与条件对数 Sobolev 衰减 |

21 条连续统目录条目共覆盖 **24** 个 `.lean` 文件：**20** 个位于
`Chemlib/QuantumChemistry/Continuum`（上述 17 个模块加辅助拆分模块
`ManyBodyQuadraticFormCore`、`HohenbergKohnContinuumHelpers` 与 `HohenbergKohnPairing`），
**4** 个位于 `Chemlib/Dynamics/Continuum`。

回归测试：`ChemlibTest/ContinuumManyBody.lean`、`ChemlibTest/ContinuumSpectrum.lean`、`ChemlibTest/ContinuumDFT.lean` 与 `ChemlibTest/ContinuumSemigroups.lean`。

## 3. SI 单位与量纲定律

### `Chemlib.Foundations.Units`

`Quantity d` 把实数量值与量纲 `d : Dimension` 配对，其中 `Dimension := BaseDimension → ℚ`
为七个 SI 基本量纲（`length`、`mass`、`time`、`current`、`temperature`、`amount`、
`luminousIntensity`）各赋一个有理指数。`BaseDimension` 具备 `DecidableEq` 与 `Fintype` 实例，
并有 `card_baseDimension : Fintype.card BaseDimension = 7`。乘法相加指数（`HMul` 得到
`Quantity (d + e)`），除法相减指数（`HDiv` 得到 `Quantity (d - e)`），加法要求量纲相同。
每个固定量纲上，`Quantity d` 具备 `AddCommGroup`、`Module ℝ`、`LinearOrder`、
`NormedAddCommGroup` 与 `NormedSpace ℝ` 实例（赋范实例经 `valueLinearEquiv` 诱导）。

`Quantity.qpow (x : Quantity d) (q : ℚ) : Quantity (q • d)` 把带量纲的量提升到有理幂并按 `q`
缩放其量纲，而 `Quantity.rpow (x : Quantity Dimensionless) (r : ℝ) : Quantity Dimensionless`
把实幂限制在无量纲量上。两族运算均带数值引理（`qpow_value`、`rpow_value`）、单位律
（`qpow_zero`、`qpow_one`、`rpow_zero`、`rpow_one`）、带守卫的代数律（`qpow_add`、
`rpow_add`、`qpow_pos`、`rpow_pos` 要求 `0 < x.value`；`qpow_mul`、`qpow_neg`、`rpow_mul`
要求 `0 ≤ x.value`）以及 `qpow_dimensionless_cast : q • Dimensionless = Dimensionless`。
`Quantity.exp` 与 `Quantity.log` 作用于 `Quantity Dimensionless`，并带 `exp_*` 与 `log_*`
定律（`exp_value`、`log_value`、`exp_pos`、`exp_add`、`log_mul`、`log_div`、`log_qpow`、
`log_rpow`、`exp_log`、`log_exp`）。

具名量纲缩写（均带 `@[chemlib_dim]` 标签）包括 `Volume`、`Dimensionless`、`Pressure`、
`Frequency`、`InversePressure`、`AdsorptionRateConst`、`MolarVolume`、`Concentration`、
`ReactionRate`、`ElectricPotential`、`MolarEnergy`、`Charge`、`Energy`、`Entropy`、
`MolarEntropy`、`Action`、`MolarCharge`、`ReciprocalAmount`、`Force`、`Area`、`Velocity`、
`Power`、`MolarMass` 与 `Density`。

精确的 2019 SI 常数以带量纲的量给出：`avogadroConstant`、`boltzmannConstant`、
`elementaryCharge`、`planckConstant`、`gasConstant`（由阿伏伽德罗常数与 Boltzmann 常数
构造）与 `faradayConstant`（由阿伏伽德罗常数与元电荷构造），各自附有正性定理。诸如
`pressure_add_volume : Pressure + Volume = Energy` 与
`molarEntropy_add_temperature : MolarEntropy + base .temperature = MolarEnergy` 的指数恒等式
由 `dim_eq` 策略直接证明。该模块还提供 SI 单位到符号前提的桥接：
`gasConstantOfUnits_R`、`boltzmannConstantOfUnits_kB`、`faradayConstantOfUnits_F`、
`planckConstantOfUnits_h`、`thermalStateOf`、`thermalStateOfQuantity_value`、
`gasConstantOfUnits_eq_avogadro_mul_boltzmann`、
`faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge`、
`molarEnergy_eq_avogadro_mul_molecularEnergy` 与 `gasConstant_dimension_sub_boltzmann`。

### `Chemlib.Foundations.UnitSystems`

`UnitScale` 记录每个基本单位的正 SI 量值，`siScale` 为相干 SI 制。`dimScale u d` 给出量纲
`d` 的一个相干单位在 SI 中的量值，`toUnits`/`ofUnits` 在 `Quantity` 与选定单位制下的数值
读数之间转换。单位换算保序（`toUnits_strictMono`、`@[gcongr] toUnits_le_toUnits`），并对
乘积、商、和与数乘分配。具体单位包括 `electronVolt`、`kilojoulePerMole`、
`thermochemicalCalorie`、`kilocaloriePerMole`、`barPressure`、`standardAtmosphere`，以及
参数化的 `atomicUnitScale`。该模块还提供双向 `Premises`–`Quantity` 适配器
（`temperatureQuantity`、`gasConstantQuantity`、`boltzmannQuantity`、`faradayQuantity`、
`planckQuantity`、`molarThermalEnergyQuantity`、`molecularThermalEnergyQuantity`、
`toUnits_pos`、`ofUnits_pos`）、无量纲比值的单位标度不变性，以及
`thermochemScale_kilocaloriePerMole` 与 `thermal_ratio_298_15` 换算。

`HasQuantityDerivAt {dx df : Dimension} (f : Quantity dx → Quantity df)
(f' : Quantity (df - dx)) (x : Quantity dx)` 定义为
`HasDerivAt (fun t : ℝ => (f ⟨t⟩).value) f'.value x.value`。该模块证明微积分规则
`hasQuantityDerivAt_const`、`hasQuantityDerivAt_add`、`hasQuantityDerivAt_smul`、
`hasQuantityDerivAt_mul`、`hasQuantityDerivAt_exp`、`hasQuantityDerivAt_log`、
`hasQuantityDerivAt_comp` 以及单位标度协变定理 `hasQuantityDerivAt_scale_covariant`。该模块还
定义 `reactionQuotient`，并给出 `reactionQuotient_value`、`reactionQuotient_pos`（要求活度为正）
与 `reactionQuotient_unit_invariant`。

### `Chemlib.Foundations.QuantityBridge`

`Reading u d` 把单位制 `u` 下的原始数值与量纲 `d` 配对，并提供 `Reading.si`、
`Reading.toUnits_si`、`Reading.si_value` 与 `Reading.si_pos_iff`。`sameDimRatio`、
`sameDimRatio_ne_zero`、`posRatio`、`posRatio_value` 与 `posRatio_pos` 提供无量纲比值；
`dimScale_exp`、`dimScale_log`、`dimScale_rpow`、`dimScale_sameDimRatio` 与
`dimScale_reactionQuotient` 记录无量纲读数在单位标度下的不变性。

该模块在 `Chemlib.Foundations.Premises.*` 命名空间下定义十个基本前提到量的投影，每个投影
均配有一条正性定理：

| 投影 | 类型 |
| --- | --- |
| `PositiveTemperature.toQuantity` | `Quantity (base .temperature)` |
| `GasConstant.toQuantity` | `Quantity MolarEntropy` |
| `BoltzmannConstant.toQuantity` | `Quantity Entropy` |
| `FaradayConstant.toQuantity` | `Quantity MolarCharge` |
| `PlanckConstant.toQuantity` | `Quantity Action` |
| `PositiveVolume.toQuantity` | `Quantity Volume` |
| `PositivePressure.toQuantity` | `Quantity Pressure` |
| `PositiveAmount.toQuantity` | `Quantity (base .amount)` |
| `PositiveConcentration.toQuantity` | `Quantity Concentration` |
| `PositiveActivity.toQuantity` | `Quantity Dimensionless` |

每个前提还带有对应的 `toQuantity_pos` 定理。`pressure_add_molarVolume`、
`molarEnergy_sub_molarVolume` 与 `pressure_mul_molarVolume_eq_molarEnergy` 记录压力–摩尔体积–摩尔能量
的量纲恒等式。

### `Chemlib.Bridges.DimensionalLaws`

核心标量定律的量纲形式，每个都配有 `..._value` 引理把量值与其底层标量定律对应起来：
`IdealGas` 与 `idealGas_iff_molar`、`henryPressure`、`halfLife`、`molarThermalEnergy`、
`thermalEnergy`、`molarActivationRatio`、`particleActivationRatio`、`langmuirCoverage`、
`langmuirAdsorbed`、`henryConstantQ`、`arrheniusRate`、`thermalPotential` 与
`nernstPotential`。

同一模块还提供流体、电极、输运与平衡定律的量纲形式：van der Waals 压力 `vdwPressureQ` 及其临界尺度
（`vdwCriticalTempQ`、`vdwCriticalVolumeQ`、`vdwCriticalPressureQ`，以及压缩因子恒等式
`vdwCriticalCompressibility_eq_three_eighths`）；Butler–Volmer 电流密度 `bvForwardQ`、
`bvReverseQ`、`bvCurrentQ`；Fick 平板通量 `slabFluxQ`；扩散极限电流 `limitingCurrentQ`；
Eyring 频率 `eyringGibbsRateQ`；以及 van 't Hoff 斜率 `vantHoffSlopeQ`。

`Chemlib.Bridges.DimensionalLaws` 位于 `Bridges`（`v0.32.0` 中移出 `Foundations`）；
请直接导入，或经由根模块 `Chemlib` 导入。`Chemlib.Bridges.DimensionalLawsV36` 命名空间新增
类型化 `Quantity` 陈述与实导数定理，包括 `chemicalPotentialQ`、`equilibriumFreeEnergyQ`、
`vantHoffSlopeQuantity`、`gibbsHelmholtz_quantity_derivative`、`meanField_quantity_closure` 与
`sommerfeldGas_quantity_closure`；覆盖账目与精确 Lean FQN 见
[`DIMENSIONAL_COVERAGE.md`](DIMENSIONAL_COVERAGE.md)。

### `Chemlib.Foundations.DimensionalChemistry`

七个化学定律的量纲化表述，具有相干单位标度与显式正性守卫：光子能量 `photonEnergy`、
de Broglie 波长 `deBroglieWavelength`、十进制吸光度 `beerLambert`、Michaelis–Menten 初始速率
`michaelisMenten`、电解电荷 `faradayCharge` 与电解物质的量 `faradayAmount`、Nernst–Einstein
扩散系数 `nernstEinstein` 与 Stokes–Einstein 扩散系数 `stokesEinstein`。每个定律均带 `_pos`、
`_toUnits` 与 `_si` 引理，并包含 `michaelisMenten_lt_max`、`michaelisMenten_strictMono`、
`michaelisMenten_half_max`、`faradayAmount_charge`，以及黏度与半径单调性定理
`stokesEinstein_strictAnti_viscosity` 与 `stokesEinstein_strictAnti_radius`。类型化伴随定理
`michaelisMentenQuantity`、`michaelisMenten_hasQuantityDerivAt` 与
`michaelisMenten_initialRate_slope` 在 `Quantity` 值上陈述 Michaelis–Menten 定律。

完整七维量纲代数、语义覆盖账目与 `chemlib-physlib-bridge` 互操作架构见
[`DIMENSIONAL_COVERAGE.md`](DIMENSIONAL_COVERAGE.md)。

```lean
import Chemlib.Foundations.Units
open Chemlib.Foundations.Units

-- 压力乘以体积具有能量的量纲。
example : Pressure + Volume = Energy := by dim_eq
```

## 4. 证明自动化与策略属性

`Chemlib.Meta` 目录提供全库使用的化简集合、策略与求解器扩展。

### 化简属性

`Chemlib.Meta.SimpSets` 注册两个属性：

- `@[chemlib_dim]` —— 把 SI 量纲缩写展开为指数映射。
- `@[chemlib_simp]` —— 化学领域的规范化引理，包括 `Quantity` 的数值投影与 `..._value` 桥接
  引理。
- `@[chemlib_stoich_simp]` 与 `@[chemlib_thermo_simp]` —— 供 `chemlib_stoich` 与 `chemlib_thermo`
  使用的化学计量与热力学代数引理。
- `@[chemlib_maxwell_simp]`（`Chemlib.Meta.MaxwellTactics`）—— 供 `chemlib_maxwell` 使用的
  Jacobian、Legendre 变换与带符号偏导数化简引理。
- `@[chemlib_legendre_simp]` 与 `@[chemlib_euler_simp]`（`Chemlib.Meta.PotentialSimpSets`）——
  供 `chemlib_legendre` 与 `chemlib_euler` 使用的 Fenchel/Legendre 对偶与 Euler/Gibbs–Duhem
  恒等式可选化简规则。
- `@[chemlib_balance_simp]`（`Chemlib.Meta.BalanceSimpSets`）—— 供 `chemlib_balance` 使用的
  平衡与耗散恒等式可选化简规则。
- `@[chemlib_variational_simp]`（`Chemlib.Meta.VariationalSimpSets`，由
  `Chemlib.Meta.AbstractionSimpSets` 填充）—— 供 `chemlib_abstraction_simp` 使用的变分恒等式
  可选化简规则。

### 策略

- `dim_eq`（`Chemlib.Meta.DimEq`）通过展开 `@[chemlib_dim]`、化简逐点运算并用 `ring` 收尾，
  证明有理量纲指数映射之间的等式。
- `chemlib_dim`（`Chemlib.Meta.Tactics`）规范化量纲指数，或化简量表达式
  （`first | dim_eq | simp only [chemlib_simp]`）。
- `chemlib_auto`（`Chemlib.Meta.Automation`）按顺序尝试 `dim_eq`、`positivity`、`fun_prop`
  与 `simp only [chemlib_simp]`。
- `chemlib_pos`（`Chemlib.Meta.Basic`）把 `Premises` 结构体继承的正性字段暴露给
  `positivity`，在 `UnitScale.scale` 换算下保持正性，并在需要时对量的实坐标重试，以证明
  严格正、非负或非零目标。
- `chemlib_units`（`Chemlib.Meta.Basic`）先用 `isUnitEquality` / `containsReading`
  检查目标，拒绝非等式（含 `≠`）以及不带量、读数或标度因子的纯标量等式；随后证明量纲
  恒等式，或把量及其读数的等式化归为标量算术，并用 `chemlib_pos` 消去可证非零的因子。
- `chemlib_simp_all`（`Chemlib.Meta.Basic`）先用化学化简集合化简并以 `chemlib_pos`
  消除附带条件，再用 `chemlib_pos` 或共享的单位求解器关闭剩余目标，在化简抹去单位信息后
  仍保留标量求解。
- `chemlib_stoich`（`Chemlib.Meta.StoichTactics`）使用 `@[chemlib_stoich_simp]` 规则关闭化学计量守恒、
  正交性与反应进度目标。
- `chemlib_thermo`（`Chemlib.Meta.ThermoTactics`）使用 `@[chemlib_thermo_simp]` 规则化简 Legendre
  变换、Gibbs–Helmholtz 与 Maxwell 代数目标。零环四层结构为 `DomainSimpSets`（L0）、
  `Basic`（L1）、`StoichTactics` 与 `ThermoTactics`（L1）以及 `ChemTactics` 门面；
  `chemlib_stoich_simp` 与 `chemlib_thermo_simp` 属性头在 `Chemlib.Meta.DomainSimpSets` 中注册。
- `chemlib_convert`（`Chemlib.Meta.UnitConvertTactics`）在标定单位标度（eV、bar、atm、Å、kJ/mol、
  kcal/mol、Bohr、Hartree、波数）下展开化学读数的相干因子而不展开实幂，再用 `norm_num`、
  `chemlib_pos`、`ring1` 或 `chemlib_units` 收尾。
- `chemlib_interval`（`Chemlib.Meta.UnitConvertTactics`）通过 `norm_num`、`chemlib_pos`、
  `linarith` 或 `nlinarith` 求解标定读数不等式，证明严格或弱界、合取以及开/闭化学区间。
  `chemlib_crn`、`chemlib_maxwell`、`chemlib_convert` 与 `chemlib_interval` 是
  `elab`/`TacticM`/`MetaM` 判定过程；`chemlib_bound`、`dim_check` 与 `unit_convert` 仍是
  `macro_rules` 封装。
- `chemlib_bound`（`Chemlib.Meta.UnitConvertTactics`）用 `norm_num`、`chemlib_pos` 与 `nlinarith`
  关闭数值界，包括区间端点对与符号目标。
- `dim_check`（`Chemlib.Meta.UnitConvertTactics`）是 `macro_rules` 封装，用
  `solve | dim_eq | chemlib_units` 关闭量纲等式与齐次量类型约束。
- `unit_convert`（`Chemlib.Meta.UnitConvertTactics`）是 `macro_rules` 封装，用
  `solve | chemlib_convert | chemlib_units` 规范化相干单位换算（含具名化学标度）；其外层
  `chemlib_units` 回退与 `chemlib_convert` 的内部回退重复。
- `chemlib_maxwell`（`Chemlib.Meta.MaxwellTactics`）使用 `@[chemlib_maxwell_simp]`、混合偏导对称
  见证与 Jacobian 恒等式规范化 `G(T,p,n)`、`F(T,V,n)`、`H(S,p,n)` 与 `U(S,V,n)` 中的共轭符号。
- `chemlib_crn`（`Chemlib.Meta.CRNTactics`）关闭有限反应网络证书：按秩或单射性判亏格、相反通道、
  自环、平衡、虹吸与稳态通量谓词。
- `chemlib_legendre`（`Chemlib.Meta.PotentialTactics`）是 `macro_rules` 封装，用
  `@[chemlib_legendre_simp]`、`chemlib_simp`、`ring1`、`linarith` 或 `field_simp` 加 `ring1`
  关闭 Fenchel/Legendre 恒等式。
- `chemlib_euler`（`Chemlib.Meta.PotentialTactics`）是 `macro_rules` 封装，用
  `@[chemlib_euler_simp]`、`chemlib_simp`、`ring1`、`linarith` 或 `linear_combination` 关闭
  齐次 Euler 与 Gibbs–Duhem 残差。
- `chemlib_dissip`（`Chemlib.Meta.ResponseTactics`）用 `linear_transport_dissip`、
  `response_dissip`、`flux_force_nonneg` 或 `positivity` 回退关闭标量通量–力与二次响应不等式。
- `chemlib_balance`（`Chemlib.Meta.BalanceTactics`）是 `macro_rules` 封装，用
  `chemlib_balance_simp`、`chemlib_simp`、`ring1`、`linarith`、`field_simp` 或
  `linear_combination` 关闭平衡与耗散目标。
- `chemlib_abstraction_simp`（`Chemlib.Meta.AbstractionSimpSets`）是可选启用的化简器，组合
  legendre、euler、balance、variational、Maxwell 与化学化简集合。

### `positivity` 扩展

化学函数的符号推断以 `@[positivity ...]` 扩展注册：`Chemlib.Meta.Positivity` 中共有 35 条
规则，涵盖 `Quantity.value`、`Quantity.exp`、`arrhenius`、`LangmuirIsotherm.coverage`、
`HenryLaw.henryConstant`、`bvForward`、`bvReverse`、`BoltzmannGibbs.Z`、`dimScale`，以及量纲量
`molarThermalEnergy`、`arrheniusRate`、`henryConstantQ`、`bvForwardQ`、`limitingCurrentQ`、
`eyringGibbsRateQ`，类型类投影 `ActivatedRateLaw.rate` 与 `CanonicalEnsemble.partitionZ`，
以及有限系综的 `partition` 与 `weight`。`Chemlib.Meta.PositivityPremises` 注册 15 个低层扩展，
覆盖十个基础 `Premises` 投影（`T`、`R`、`kB`、`F`、`h`、`V`、`P`、`n`、`c`、`a`）、
`Quantity.value`、`Quantity.exp`、`Quantity.abs`、`Quantity.qpow` 与 `Quantity.rpow`；该模块由
`Chemlib.Meta.Basic` 导入，因此低层规则适用于每个下游模块（431 个传递导入方）。
`Chemlib.Meta.PositivityClasses` 添加 10 个经认证类型类投影扩展，覆盖
`CanonicalEnsemble.partitionZ`、`CanonicalEnsemble.energyVariance`、
`CanonicalEnsemble.heatCapacity`、`ThermodynamicPhase.molarVolume`、
`ActivatedRateLaw.rate`、`AdsorptionIsotherm.coverage`、`EquationOfState.minVolume`、
`EquationOfState.gasConstant`、`ChemicalMixture.activity` 与 `ChemicalMixture.moles`。
`Chemlib.Meta.ChemTactics` 为 `chemlib_pos` 添加
`UnitScale.scale` 正性保持扩展。

### `fun_prop` 规则

`Chemlib.Meta.FunPropContinuity` 注册 78 条连续性 `@[fun_prop]` 规则，
`Chemlib.Meta.FunPropDifferentiability` 注册 52 条可微性 `@[fun_prop]` 规则，共 130 条，
在十三个核心化学函数上传播连续性与可微性：`arrhenius`、`henryConstant`、`chemicalPotential`、
`partitionConstant`、`coverage`、`activatedRate`、`bvForward`、`bvReverse`、`bvCurrent`、
`limitingCurrent`、`boltzmannWeight`、`boltz` 与 van der Waals `pressure`。
`Chemlib.Meta.FunProp` 门面重新导出两套规则并补充三条组合示例定理。
`Chemlib.Meta.FunPropClasses` 添加 11 条 `@[fun_prop]` 规则，覆盖 `Quantity` 构造子、数值、
单位换算、`exp`、标量乘法与加法、`partitionFn`、`boltzmannDist` 与线性通道通量。

### `gcongr`

各领域模块中的单调性引理带有 Mathlib 的 `@[gcongr]` 标签，因此关于速率、覆盖度、Henry 常数
与单位换算的序关系目标可由 `gcongr` 策略直接关闭。`Chemlib.Meta.GcongrClasses` 添加 20 条
`@[gcongr]` 规则，覆盖量、单位标度、单调通道与线性输运通道、活化速率、吸附覆盖度与配分函数。

```lean
import Chemlib.Meta.Automation
open Chemlib.Foundations.Units

-- 正的绝对温度推出正的热能。
example {T : Quantity (base .temperature)} (hT : 0 < T) :
    0 < Chemlib.Bridges.DimensionalLaws.thermalEnergy T := by chemlib_auto
```

## 5. 领域目录地图

二十一个领域目录（二十个化学领域加 `Bridges`）与 `Meta` 自动化目录各自提供一个 `All`
汇总模块。模块数不计 `All.lean` 本身。

| 领域 | 汇总模块导入路径 | 模块数 | 代表性理论 |
| --- | --- | --- | --- |
| 分析化学 | `Chemlib.AnalyticalChemistry.All` | 13 | 酸碱平衡、色谱保留、溶剂萃取分配、量纲化分析化学定律 |
| 生物化学 | `Chemlib.Biochemistry.All` | 20 | Adair 蛋白质–配体结合、Wyman 偶联关系、动力学证明保真、代谢控制分析、通量平衡与通量锥分析、还原度平衡、酶温度最适点、量纲化生物化学定律 |
| 跨领域桥接 | `Chemlib.Bridges.All` | 14 | 跨领域量纲定律、由表面周转率得到的表观活化能、平衡测度与混合物衡算、哈密顿量对称桥接、化学计量系统与线性输运接口、格闭包迭代、Legendre–Maxwell 与 Euler–Gibbs–Duhem 势桥接、响应–谱桥接、变分桥接、耗散通道桥接与通量连续性桥接 |
| 化学工程 | `Chemlib.ChemicalEngineering.All` | 13 | Fick 扩散、Henry 定律、反应器衡算、Hagen–Poiseuille 流、LMTD 换热、闪蒸与泡露点、量纲化输运定律 |
| 组合结构 | `Chemlib.Composition.All` | 10 | Petri 网、位置与 T 不变量、开放网络、对称幺半网络、连线图、信号流图与对称幺半网络核心模块 |
| 计算化学 | `Chemlib.ComputationalChemistry.All` | 14 | 微动弹性带、QM/MM 能量划分、隐式溶剂连续介质、等变性、耦合簇域 BCH、任意维等变性 |
| 动力系统 | `Chemlib.Dynamics.All` | 25 | LaSalle 不变性、Bendixson–Dulac、细致平衡、Logistic 增长、Nagumo 相切、Brusselator、Lotka–Volterra、反应–扩散 PDE、Turing 失稳、尖锐 Neumann Poincaré 不等式、前向 Neumann 反应–扩散、盒 Neumann 隙、Carathéodory 积分轨线、正不变性、前向流、正 Picard 轨线、全空间弱反应–扩散、强连续压缩半群、一维热核卷积估计、谱隙衰减与 Smoluchowski 熵耗散 |
| 电化学 | `Chemlib.Electrochemistry.All` | 26 | Butler–Volmer、Nernst 方程、Marcus 理论、Gouy–Chapman、Debye–Hückel、Nernst–Planck、电池热力学、Tafel 可辨识性模块组、无约束 Tafel 观测器、量纲化电化学定律 |
| 环境与地球化学 | `Chemlib.EnvironmentalAndGeochemistry.All` | 11 | 污染物输运、Darcy 流、相边界 Clapeyron、辐射强迫、量纲化环境定律 |
| 数学基础 | `Chemlib.Foundations.All` | 27 | Perron–Frobenius、Farkas、Motzkin 转置、Courant–Fischer、Jensen 凸性、矩阵树定理、有向 Kirchhoff 树权、化学计量、反应配平、SI 单位与单位制、量纲化学定律、化学混合物类型类、Legendre 对偶与 Fenchel 界、共轭势、广延齐次性与 Euler 恒等式、Onsager 响应算子、可逆生成元、Rayleigh–Ritz 与熵变分原理、单调耗散通道与通量连续性 |
| 化学动力学 | `Chemlib.Kinetics.All` | 40 | 质量作用定律、Arrhenius 定律、过渡态理论、碰撞理论、Lindemann 降阶、反应网络、自催化、平行反应、灵敏度控制、反应–扩散测度、亏格零定理、亏格零核与存在性、化学主方程与大偏差、活化速率与可逆接口、反应网络类型类、质量作用网络实例、有向核桥接、质量作用 Jacobian、Petri 复合、实指数网络、虹吸闭包、量纲化动力学定律 |
| 材料与固体化学 | `Chemlib.MaterialsAndSolidState.All` | 15 | Born–Landé 晶格能、Dulong–Petit、Einstein 固体与热容、Avrami 动力学、固态扩散、Sommerfeld 与 Dulong–Petit 核心模块、量纲化材料定律 |
| 核化学与放射化学 | `Chemlib.NuclearAndRadiochemistry.All` | 8 | 衰变链、放射性碳定年、辐射衰减、同位素稳定性、量纲化核化学定律 |
| 有机与无机化学 | `Chemlib.OrganicAndInorganic.All` | 11 | Hammett 方程、动力学同位素效应、碳正离子超共轭稳定性 |
| 高分子与软物质 | `Chemlib.PolymerAndSoftMatter.All` | 13 | Flory–Huggins、自由连接链、高斯链弹簧、Rouse 动力学、Stokes–Einstein、渗透维里、润湿毛细、量纲化高分子定律 |
| 量子化学 | `Chemlib.QuantumChemistry.All` | 54 | 变分原理、Brillouin 定理、Slater 行列式、微扰级数、角动量、高斯积分、Löwdin 正交化、无界对称算子、谱桥接、Kato–Rellich 微扰、自伴性与二次型界、Laguerre 多项式、氢原子能谱、哈密顿量类型类与模型、Hartree–Fock 存在性、分子对称作用、Coulomb Hardy 界、离散谱与轨道矩阵、自由 Laplacian、三维 Coulomb 自伴性、分子点群 L² 对称性、对称可观测量核心、闭合半有界二次型与 Friedrichs 算子、多体 Sobolev 嵌入、Coulomb Hardy 界、奇异 Weyl 序列本质谱、极小极大层级、连续统 Hohenberg–Kohn 稳定性、Levy–Lieb 密度泛函、Coleman/Harriman 可表示性与 Hellmann–Feynman/维里恒等式 |
| 光谱与光化学 | `Chemlib.SpectroscopyAndPhotochemistry.All` | 16 | Einstein 系数、偶极选择定则、转动光谱、项符号、Stark 效应、Koopmans 电离、SALC 分子轨道选择、量纲化光谱定律 |
| 统计力学 | `Chemlib.StatisticalMechanics.All` | 36 | Boltzmann–Gibbs、正则/巨正则/微正则系综、Ising 链、平均场磁化、能量均分、Brownian–Langevin、正则系综接口、热力学极限、晶格热力学极限、Ising 相变、二维 Peierls 网格与轮廓、中心化方格 Ising、方格 DLR 共存、立方剖分极限 |
| 分子结构 | `Chemlib.Structure.All` | 20 | 化学图与分子图、Pólya 计数、Burnside 轨道、Cayley–Prüfer、Wiener 指数、匹配多项式、Sachs 定理与 Sachs 定理核心模块、邻接谱、点群作用、构型流形、四面体手性、分子结构类型类 |
| 表面与催化 | `Chemlib.SurfaceAndCatalysis.All` | 23 | Langmuir/Temkin/竞争/Fowler–Guggenheim 等温线、Langmuir–Hinshelwood、位点阻塞、Eyring 过渡态理论、Mars–van Krevelen、Eley–Rideal、催化循环、单环催化循环、等温线接口、量纲化催化定律 |
| 热力学 | `Chemlib.Thermodynamics.All` | 41 | van der Waals、van der Waals 反例、Maxwell 关系、化学势、Clausius 不等式、Gibbs 相律、Gibbs–Duhem、van 't Hoff、相共存、热力学流形、状态方程接口、化学平衡核心模块、热力学相类型类、流体相、溶液混合物、过量 Gibbs 相平衡、Gibbs 下凸包、量纲化热力学定律 |
| 证明自动化（`Meta`） | `Chemlib.Meta.All` | 29 | 化简集合、`dim_eq`/`chemlib_dim`/`chemlib_auto` 策略、`chemlib_pos`/`chemlib_units`/`chemlib_simp_all`/`chemlib_stoich`/`chemlib_thermo`/`chemlib_convert`/`chemlib_interval`/`chemlib_bound`/`chemlib_maxwell`/`chemlib_crn` 化学策略、`positivity` 与拆分后的 `fun_prop` 扩展、低层前提与类型类 `positivity` 扩展、类型类 `gcongr` 与 `fun_prop` 规则、可选启用的 potential/balance/variational 化简集合、`chemlib_legendre`/`chemlib_euler`/`chemlib_dissip`/`chemlib_balance`/`chemlib_abstraction_simp` 策略、形式化状态元数据 |

电化学的模块数包含十一个模块的 `TafelIdentifiability` 模块组：包括
`Chemlib.Electrochemistry.TafelIdentifiability.Main` 及其导入的九个模块，另加
`UnconstrainedObserver`（经由 `Chemlib.Electrochemistry.All` 导入）。`DimensionalLaws` 现位于
`Bridges`（`Chemlib.Bridges.DimensionalLaws`），`DimensionalChemistry` 仍位于 `Foundations`
并由 `Foundations.All` 导入。领域模块数包含纯 `*Interface` 与 `*Class` 模块、拆分的 `*Core`
模块与领域 `Units`/量纲化模块；全库 `Chemlib/` 下共 **504** 个 Lean 4 文件（**482** 个非
聚合模块、22 个领域 `All.lean` 聚合入口）加 `Chemlib.lean`，共 **505** 个已编译模块，且没有
任何文件超过 800 行。

## 6. 已编译教程

`Examples/` 目录包含十四个自包含教程。每个教程都能针对本库编译，并端到端地演示一种使用方式。

| 教程 | 主题 |
| --- | --- |
| `Examples/StoichiometryConservation.lean` | 开放反应网络兼容类上的元素守恒，以一氧化碳氧化为例 |
| `Examples/DimensionalConversion.lean` | 在 SI、热化学与原子单位之间换算摩尔活化能垒并构造 Arrhenius 指数 |
| `Examples/CanonicalEnsembleThermo.lean` | 三能级系统的配分函数与摩尔/单粒子热容 |
| `Examples/ElectronicStructureBridge.lean` | CHBrClF 模型的四面体手性与电子结构桥接 |
| `Examples/TypeclassUnification.lean` | 每个类型类一条引理，统一作用于全部四类载体 |
| `Examples/ElectrochemistryOverpotential.lean` | Butler–Volmer 电流在 Nernst 电势处为零，以及低于输运极限的浓差极化 |
| `Examples/SurfaceCatalysisIsotherms.lean` | Langmuir、Temkin 与竞争覆盖度共享的单调性与界 |
| `Examples/KineticsActivatedRates.lean` | 通过 `ActivatedRateLaw` 接口比较 Arrhenius、界面与 Butler–Volmer 速率 |
| `Examples/ThermodynamicsPhaseAndEOS.lean` | 临界压缩因子、Clausius–Clapeyron 斜率与相平衡活度 |
| `Examples/IntegratedChemistryPipeline.lean` | 等温气馈电极上的氢氧化周转速率，串联状态方程、等温吸附、Butler–Volmer、Marcus 与正则系综载体 |
| `Examples/CatalyticSelectivityWorkflow.lean` | 平行催化通道的覆盖度与系综权重 |
| `Examples/ElectrochemicalCellWorkflow.lean` | 从开路电压经 Nernst 方程到阳极 Tafel 区间 |
| `Examples/NonIdealPolymerWorkflow.lean` | 良溶剂中的渗透压与链团溶胀 |
| `Examples/SpectroscopyQuantumWorkflow.lean` | 受激态的共振激发与吸光度 |

## 7. 定理检索命令行工具

`scripts/search_theorems.py` 无需构建 Lean 即可检索已索引目录（`catalog/ai_index.json`）
与纯 AST 声明类型索引（`catalog/type_index.json.gz`，**24,434** 条内核声明）。
它匹配定理名、签名、条目标题与条目 ID，并可按领域、类型类绑定、前提结构体或
Loogle 风格 `--type` 模式（任意位置常量，或 `假设 |- 结论头`）过滤：

```bash
python3 -B scripts/search_theorems.py --query compressibilityFactor --class EquationOfState
python3 -B scripts/search_theorems.py --domain Kinetics --premise PositiveConcentration --limit 10
python3 -B scripts/search_theorems.py --query "bvCurrent_(eq_forward|ratio)" --regex --json
python3 -B scripts/search_theorems.py --type "IsSelfAdjointOp |- _ = _" --limit 5
```

选项：`--query`（普通文本，配合 `--regex` 时为正则表达式）、`--type`（任意位置常量，或
`假设 |- 结论头`）、`--domain`、`--class`、`--premise`、`--limit`（默认 20）与 `--json`
（输出机器可读的匹配数组，含签名、节变量、导入模块与前提结构体）。
