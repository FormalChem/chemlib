# chemlib

**经严格审计、机器可核验的 Lean 4 化学核心库。**

`chemlib` 是 FormalChem 项目稳定、向下封闭的基础层：一组精简、可复用的定义与定理，覆盖
理论化学、物理化学、计算化学与数学化学。全部 263 条目录条目（5,300 条登记定理）及共享基础设施模块
`Chemlib.Foundations.Premises`（12 条已审声明）均经 Lean 内核核验，并覆盖独立双盲语义忠实性审查。
它构建于 `mathlib` 之上，向下不依赖任何其他库。其定位对标 Lean 生态中的 `mathlib4`，
与 `CSLib`、`Physlib` 并列：一个下游可直接 `import` 并信赖的精选层。

构建在 `chemlib` 之上、面向开放高吞吐的研究与孵化平台位于另一个仓库
[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)，详见下文
[两仓架构](#两仓架构)。

---

## 本次发布内容（`v0.24.0`）

`v0.24.0` 向核心库晋升 30 个已核验模块，为 5 个既有模块补充推导，将 `EquationOfState` 接口推广到另外
十个模块，并在另外十二个模块中采用共享 `Premises` 结构体。下列每项数据均可在干净检出上按
[构建与验证](#构建与验证) 的命令复现，均非预测值。

- **晋升与深化（`v0.24.0`）**：新增 30 个模块，涵盖高分子、环境、统计力学、材料、热力学、量子化学、
  光谱、动力学、化学工程、电化学、生物化学与有机化学，每个模块均经独立双盲审查为 `verified_faithful`。
  5 个既有模块补充推导并重新审计：`MassAction`、`Chromatography`、`MetalDispersion` 与 `HammettEquation`
  升至 `L2_reduced_derivation`，`PointGroupOperations` 升至 `L0_mathematical_foundation`
  （`cartesianAction_sites` 是把点群成员关系展开为 `cartesianAction` 的桥接引理）。`EquationOfState`
  现有 **11** 个实例模块与 **12** 个领域使用模块，`Chemlib.Foundations.Premises` 结构体出现在 **128**
  个模块的公开签名中，超过 800 行的文件仍为 **0** 个。六个 `EquationOfState` 载体记录了审查指出的物理适用
  范围说明。全库现有 **296 个 Lean 4 模块**（位于 `Chemlib/` 下，275 个非聚合模块加 21 个 `All.lean` 聚合入口）、
  **263 条 active proved 目录条目**（**5,300 条登记定理**）、**125 个前提结构体**，以及共 **5,312 条已审声明**
  （5,300 条目录定理 + 12 条共享基础前提声明）。推导深度分布为 `L0` **55** 条、`L1` **20** 条、`L2` **63** 条、
  `L3` **125** 条。
- **架构补全（`v0.23.0`）**：六个单体模块拆分为 `*Core` 模块与门面（`SachsTheoremCore`、
  `SommerfeldGasCore`、`SignalFlowGraphsCore`、`DulongPetitCore`、`ChemicalEquilibriumCore`、
  `SymmetricMonoidalNetworksCore`），全库 **0** 个文件超过 800 行；四个核心类型类
  （`AdsorptionIsotherm`、`ActivatedRateLaw`、`EquationOfState`、`CanonicalEnsemble`）位于与具体载体解耦的纯
  `*Interface` 模块，已在 **55** 个模块中采用并覆盖 **86** 条通用定理；`Chemlib.Foundations.Premises`
  扩展了 `PositiveVolume`、`PositivePressure`、`PositiveAmount`、`PositiveConcentration`、
  `PositiveActivity`、`FluidState` 与 `SolutionState`，并在 **110** 个签名级模块中采用；十二个领域新增
  `Quantity` 量纲化模块（共 **27** 个领域 `Quantity` 模块，覆盖 **12** 个领域），`CORE-FOUND-02`
  （`Chemlib.Foundations.DimensionalLaws`）升级为 `verified_faithful`。该版本共有 **266 个 Lean 4 模块**
  （位于 `Chemlib/` 下，覆盖 **21 个科学域**）、**233 条 active proved 目录条目**（**4,599 条登记定理**）、
  **116 个前提结构体**（55 个 `ModelAssumptions` 与 61 个领域命名结构体），以及共 **4,611 条已审声明**
  （4,599 条目录定理 + 12 条共享基础前提声明）。
- **正性守卫收紧、FunProp 拆分与量纲化学（`v0.22.1`）**：在 11 个模块中收紧物理正性守卫，
  将 `verified_faithful` 由 136 条提升至 **146** 条（另有 **65** 条 `verified_with_caveats`、
  **0** 条 `stale`）；`Chemlib.Meta.FunProp` 拆分为 `Chemlib.Meta.FunPropContinuity` 与
  `Chemlib.Meta.FunPropDifferentiability`，经 `Chemlib.Meta.FunProp` 门面导出并保留全部
  133 条声明；纯 `Foundations` 模块 `Chemlib.Foundations.DimensionalChemistry` 新增 7 条量纲类型化
  定律（30 条定理）；并在 29 个模块中增量补充 `Premises` 桥接、`@[chemlib_simp]` 引理与 9 个
  类型类载体实例。该版本共 **244 个 Lean 4 模块**、**211 条 active proved 目录条目**
  （**4,171 条登记定理**）与 **107 个前提结构体**（共 **4,183 条已审声明**）。
- **轻装历史归档重置（`v0.20.0`）**：活动工作树只保留单一审计台账
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 与轻量中文概览
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)。v0.20 之前拆分维护的名称映射与接口指纹、
  迁移说明、旧版重放台账及重放工作流均归档于提交
  `52b808304b6b91afc595dc761e84673a64ac48ac`（标签 `v0.19.0`）。压缩基线
  `SA-BASELINE-COMPACT-v1` 仍锚定于该提交，常规校验保持完全独立运行。
- **对齐 Mathlib/Physlib 的易用性**：`import Chemlib` 重新导出全部 21 个领域 `All.lean` 聚合入口与两个
  量纲定律模块；双语 API Map（[英文](docs/API_MAP.md) / [中文](docs/zh-CN/API_MAP.md)）覆盖导入面、
  核心类型类、SI 单位层、证明自动化、领域目录与教程；[`Examples/`](Examples/) 下提供 10 个可编译教程；
  `lake exe chemlib-cache get` 与 `lake exe chemlib-cache verify` 封装预编译缓存的下载、校验与安装流程。
- **核心化学类型类**：`AdsorptionIsotherm`、`ActivatedRateLaw`、`EquationOfState` 与
  `CanonicalEnsemble` 各自固定一类模型的最小载体数据，一次性证明通用定理，并由具名实例继承全部通用结果；
  `Chemlib.Foundations.DimensionalLaws` 将 `Quantity` 量纲定律扩展至 van der Waals 压力、
  Butler–Volmer 电流、平板通量、极限电流、Eyring 速率与 van 't Hoff 斜率。
- **下游证明自动化**：`Chemlib.Meta.FunPropContinuity` 与 `Chemlib.Meta.FunPropDifferentiability`
  共注册 130 条 `@[fun_prop]` 规则（78 条连续性规则、52 条可微性规则），经 `Chemlib.Meta.FunProp`
  门面重新导出，在 13 个核心化学函数上传播连续性与可微性；`Chemlib.Meta.Positivity` 共提供 35 条 `@[positivity]` 扩展，其中包含 15 条
  下游量纲定律与系综规则；`chemlib_auto` 依次尝试 `dim_eq`、`positivity`、`fun_prop` 与
  `chemlib_simp`。
- **物理域守卫**：`LimitingCurrent`、`ContaminantTransport`、`FinsetEnsemble`、`TemkinIsotherm`、
  `HeatCapacityRelations` 与 `VanDerWaals` 六个核心模块新增显式物理域守卫，消除此前的全函数化边界情形，
  同时保留全部既有声明。
- **压缩审计基线**：常规本地与 PR 校验运行 `python3 -B scripts/check_repo.py`
  完全独立，无需 `FormalChem/FormalChem` 检出，也不做跨仓历史重放。当前有效的
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 台账以 `SA-BASELINE-COMPACT-v1` 锚定压缩前
  提交 `52b808304b6b91afc595dc761e84673a64ac48ac`（标签 `v0.19.0`）；每条结转记录均与归档台账
  逐字段校验，基线之后新增或更新的记录必须提供完整 provenance 与独立双盲审查。历史
  `v0.5`–`v0.19` 元数据永久保存在该提交与标签中。两个稳定面（Audited Scientific Catalog 与
  Full Lean Public API）及语义化版本规则详见
  [`DECISION_MAKING.md`](DECISION_MAKING.md#3-api-stability-and-semantic-versioning)。
- **296 个 Lean 4 模块**（位于 `Chemlib/` 下），覆盖 **21 个科学域**，**0** 个文件超过 800 行：
  272 个目录条目 `.lean` 文件（262 个单文件条目与 10 个模块的 `TafelIdentifiability` 目录）、
  21 个领域聚合入口 `Chemlib/<Domain>/All.lean`、共享基础设施模块 `Chemlib.Foundations.Premises`，
  以及 2 个未入目录的 `Chemlib/Meta/` 支撑模块（`DimEq` 与 `SimpSets`）；根门面 `Chemlib.lean`
  重新导出全部 21 个领域聚合入口与 `Chemlib.Foundations.DimensionalLaws`（`Foundations.All` 唯一排除的模块）。
  架构指标由 `scripts/architecture_metrics.py --check-v023` 度量。
- **263 条 active proved 目录条目**，登记于 [`formalization.yaml`](formalization.yaml)
  （**5,300 条登记定理**），另加共享基础设施模块 `Chemlib.Foundations.Premises`（12 条已审声明），
  共 **5,312 条已审声明**。
- **零 `sorry`、零额外公理**：除 Lean/`mathlib` 的三条标准公理
  `[propext, Classical.choice, Quot.sound]` 外无任何公理，由
  [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh) 逐声明核验，并由 `scripts/check_repo.py`
  在 `standard_only` 配置下执行全库审计。
- 在 `weak.linter.mathlibStandardSet = true` 与 `warningAsError = true` 下构建 **零警告**。
- 在 `lake lint`（`batteries/runLinter`，经单入口 `Chemlib.LintAll` 驱动）下 **零诊断**。
- **无消费样板 `ModelAssumptions` 外壳彻底退场（`v0.19.0`）**：退场全部 27 个无消费样板
  `ModelAssumptions` 外壳（40 条样板声明，前提结构体在 `v0.19.0` 由 124 精简至 97 个），零科学定理损失。
  当前代码树共有 **125 个前提结构体**，其中 **64** 个为 `ModelAssumptions` 结构体，
  **61** 个为领域命名结构体，全部带非空见证，**0** 个无消费样板壳残留。登记定理由 3,378 条
  降至 **3,338 条**（连同 12 条 `Chemlib.Foundations.Premises` 声明共 **3,350 条已审声明**）；
  `v0.19.0` 全模块独立双盲重审（最新审计锁定提交 `179303b` / `478690f`）记录 **115** 条
  `verified_faithful`、**60** 条 `verified_with_caveats`。
- **Butler–Volmer 的 Eyring-TST 第一性原理推导与历史样板前提壳清理（`v0.17.0`）**：将
  `Chemlib.Electrochemistry.ButlerVolmer` 由 `L1_constitutive` 升级至 `L3_first_principles`
  （新增 9 条公开定理，直接从 `Chemlib.Kinetics.TransitionStateTheory.eyringRate` 推导一般与对称
  Butler–Volmer 方程、平衡零电流判据、极化电阻 `RT/(n F j0)` 及阳极/阴极 Tafel 对数斜率）；
  同步退场 36 个未被定理消费的样板 `ModelAssumptions` 壳（移除 41 条包装声明，前提结构体由 160
  精简至 124 个），零科学定理损失。
- **分子对称性双模块链整模块晋升（`v0.16.0`）**：将结构对称性双模块链
  （`Chemlib.Structure.AutomorphismActions` 与 `Chemlib.Structure.PointGroupOperations`，共 42 条
  登记定理）自 `FormalChem` 1:1 整模块晋升，支持下游直接退役并由 4 个分子对称性研究模块统一复用。
- **新增 5 个高扇入基础模块整模块晋升（`v0.15.0`）**：将剩余 3 个无下游本地依赖且 `fanin = 2` 的基础模块
  （`Chemlib.Composition.SignalFlowGraphs`、`Chemlib.StatisticalMechanics.MeanFieldMagnetization`、
  `Chemlib.PolymerAndSoftMatter.RouseDynamics`）与双模块环境输运链
  （`Chemlib.EnvironmentalAndGeochemistry.DarcyFlow`、`Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport`，
  共 142 条登记定理）自 `FormalChem` 1:1 整模块晋升，支持下游直接退役并由 10 个研究模块统一复用。
- **新增 6 个高扇入基础模块整模块晋升（`v0.14.0`）**：将 6 个无下游本地依赖且 `fanin = 2` 的基础模块
  （`Chemlib.ComputationalChemistry.Equivariance`、`Chemlib.ChemicalEngineering.HagenPoiseuille`、
  `Chemlib.Structure.PolyaEnumeration`、`Chemlib.Electrochemistry.LimitingCurrent`、
  `Chemlib.Electrochemistry.GouyChapman`、`Chemlib.Thermodynamics.EntropyProduction`，共 118 条
  登记定理）自 `FormalChem` 1:1 整模块晋升，支持下游直接退役并由 12 个研究模块统一复用。
- **第二批高扇入基础模块整模块晋升（`v0.13.0`）**：将 5 个无下游本地依赖且 `fanin = 2` 的基础模块
  （`Chemlib.StatisticalMechanics.BrownianLangevin`、`Chemlib.Electrochemistry.NernstPlanck`、
  `Chemlib.Thermodynamics.ClausiusInequality`、`Chemlib.Dynamics.BendixsonDulac`、
  `Chemlib.Kinetics.LindemannFalloff`，共 101 条登记定理）自 `FormalChem` 1:1 整模块晋升，
  支持下游直接退役并由 10 个研究模块统一复用。
- **面向下游去重的共享原语与高扇入晋升（`v0.12.0`）**：新增
  `Chemlib.StatisticalMechanics.FinsetEnsemble`（28 条定理，覆盖有限集合正则系综、Zwanzig 与
  Gibbs–Bogoliubov 变分界、逆温累积量导数及 `kT` 参数化有限构象平均）；将 3 个 `fanin = 3`
  的基础模块（`Chemlib.Dynamics.LaSalle`、`Chemlib.Thermodynamics.HeatCapacityRelations`、
  `Chemlib.Thermodynamics.VanDerWaals`，共 57 条登记定理）自 `FormalChem` 1:1 整模块晋升。
- **化学计量与开放反应网络统一桥梁**：`Chemlib.Kinetics.StoichiometryBridge` 与
  `Chemlib.Thermodynamics.StoichiometryBridge` 自 `FormalChem` 晋升；
  `Chemlib.Kinetics.OpenStoichiometryBridge` 统一开放储库化学计量、Petri 网与单子视角。
- **纯基础层的量纲与前提桥**：`Chemlib.Foundations.Units` 连接 SI 单位与符号前提；
  `Chemlib.Foundations.UnitSystems` 提供双向 `Premises`–`Quantity` 适配器与单位标度不变性。
- **统计力学系综统一与物理补强**：`Chemlib.StatisticalMechanics.EnsembleCore` 明确区分单粒子与摩尔热容；
  `Chemlib.PolymerAndSoftMatter.GaussianChainSpring` 以显式正参考体积 $V_0$ 陈述不变性；新增的
  `Chemlib.StatisticalMechanics.EnsembleBridge` 统一系综、热导数与化学平衡桥。
- **分子、有限基组电子结构、光谱与电化学核心**：`Chemlib.Structure.MolecularCore`
  （分子图、不饱和度与四面体手性）、`Chemlib.QuantumChemistry.ElectronicStructureCore`
  （衔接 Slater、Brillouin、Gaussian 与微扰模块）、
  `Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection`（转动偶极选择定则与 Stark 微扰收敛）与
  `Chemlib.Electrochemistry.NernstEquation`（包含正参数守卫的 Nernst 代数与热力学导数定律）。
- **独立包与 AI 证明器易用性**：无域依赖的纯策略库 `Chemlib.Meta.Tactics`；21 个领域聚合入口
  （如 `import Chemlib.Kinetics.All`）；[`Examples/`](Examples/) 下 10 个可运行端到端证明示例，
  由 CI 中的 [`scripts/check_examples.sh`](scripts/check_examples.sh) 核验；
  [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) 为全部 263 条条目记录 L0–L3
  推导深度、主定理与文献出处；面向 AI 证明器的机器可读索引
  [`catalog/ai_index.json`](catalog/ai_index.json) 由
  [`scripts/export_ai_index.py`](scripts/export_ai_index.py) 导出。
- **单位换算与量纲核验**：`Chemlib.Foundations.UnitSystems` 提供 `UnitScale`、`dimScale`、
  `toUnits`/`ofUnits`、一维导数与区间积分换算、2019 SI 化学常数及原子单位 `atomicUnitScale`，
  并配合 `Units` 与 `DimensionalLaws` 的扩展。
- **分子图、手性与统计系综核心**：`Chemlib.Structure.ChemicalGraph` 形式化元素标注多重图、
  键级握手与形式电荷守恒；`Chemlib.Structure.TetrahedralChirality` 证明四面体立体化学的
  奇偶不变性与排列反演；`Chemlib.StatisticalMechanics.EnsembleCore` 建立有限态正则系综，
  涵盖配分函数、平均能量、能量方差、自由能与热容；`BoltzmannGibbs` 与 `HarmonicOscillatorEnsemble` 同步增强。
- **按需自动化与规范化引理**：`Chemlib.Meta.Automation` 需显式导入，提供 `chemlib_auto`
  战术；下游可按需导入单个模块或领域聚合入口，根模块 `Chemlib.lean` 重新导出全部 21 个领域聚合入口
  与 `Chemlib.Foundations.DimensionalLaws`；`Chemlib.Meta.Positivity` 扩展至 **35** 条
  `@[positivity]` 规则；`DimensionalLaws`、`ChemicalPotential`、`ArrheniusLaw`、
  `LangmuirIsotherm`、`IdealSolutionMixing`、`InterfaceKinetics`、`HenryLaw`、`ButlerVolmer`
  与 `NernstEquation` 导出 `@[simp]`、`@[chemlib_simp]` 与 `@[gcongr]` 引理。
- **来自 `FormalChem` 的整模块晋升**：`Chemlib.PolymerAndSoftMatter.GaussianChainSpring`
  是首个自 `FormalChem/FormalChem` 以整模块形式晋升进入 `chemlib` 的模块（18 条定理）。
  该模块形式化有限链高斯高分子模型：归一化末端距径向分布、均方末端距及其与自由连接链的
  一致性、构象熵与拉伸功、熵自由能，以及线性力–伸长定律及其温度依赖。
- **跨模块规范化引理与桥接引理**：`ChemicalEngineering.FickDiffusion` 与
  `Electrochemistry.ElectrochemicalPotential` 导出 `@[chemlib_simp]` 与 `@[gcongr]` 引理；
  `FickDiffusion`、`ElectrochemicalPotential` 与 `BubbleDewPoint` 新增
  `Foundations.Premises` 适配器（`toGasConstant`、`toThermalState`）；另新增 4 项面向下游
  化学模型的通用上游桥接引理：`Foundations.MotzkinTransposition`
  （`exists_strict_negative_iff_cycleFree`）、`Kinetics.DetailedBalance`
  （`logCycle_iff_potential_matrix`、`channelDetailedBalance_logRatio_sum`、
  `channelDetailedBalance_cycle_product`）、`NuclearAndRadiochemistry.RadiationAttenuation`
  （`AttenuatesWithin`、`intensity_eq_exponential_of_within`）与
  `Biochemistry.ProteinLigandBindingAdair`（`bindingPolynomial_scale`、
  `fractionalOccupancy_scale`、`bindingPolynomial_hasDerivAt_firstMoment`）。
- **工具链迁移审计协议与兼容性探测**：`SA-MIGRATION-TOOLCHAIN` 审计记录类型用于在
  [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 中记录工具链迁移；非阻断的
  [`Toolchain compatibility`](.github/workflows/toolchain-compat.yml) 工作流按月与手动
  触发，探测新版 Lean/`mathlib`（`lake update && lake exe cache get && lake build &&
  lake lint`）；当前生产基线保持 Lean `v4.36.0` / `mathlib4 v4.36.0`。
- **预构建缓存与 API 文档**：[`scripts/get_cache.py`](scripts/get_cache.py) 拉取并校验 `Chemlib`
  发布版预编译 `.olean` 缓存的 SHA-256（发版打包使用 [`scripts/cache_release.py`](scripts/cache_release.py)）；
  独立 [`docs/build`](docs/build/README.md) `doc-gen4` 工程为全部 296 个模块构建 API 文档。
- **大规模 caveats 消减与数学推广（`v0.10.0` 引入）**：升级 31 个核心模块（净增 76 条已登记定理，
  30 条条目由 `verified_with_caveats` 升格为 `verified_faithful`）：
  - *数学推广*：任意有限链长 $n$ Bateman 解析解与全局 ODE 唯一性（`DecayChains`）、
    精确闭式系数 $12\pi^4 R / 5$ 的 Debye 低温 $T^3$ 定律（`DulongPetit`）、任意阶 Boys
    幂级数与 $F_0(T)$ 高斯积分求值（`GaussianIntegrals`）、非对称价态 Born–Landé 固定间距与
    固定排斥重平衡标度（`BornLandeLattice`）、三维球坐标径向拉普拉斯双向约化（`Transport`）、
    三维球面弯液面法向场主曲率推导 Jurin 高度（`WettingCapillarity`）、多反应 Fréchet 平衡与
    非理想严格凸性（`ChemicalEquilibrium`）、两热源循环导出 Carnot 上界（`IdealGasAndEnsembles`）、
    显式微扰级数共同收敛半径下界 $\delta/(8B)$（`PerturbationSeries`）、开邻域局部 $SE(3)$ 振动平衡
    （`VibrationalNormalModes`）、逻辑斯蒂 Lyapunov 稳定性与全局唯一性（`LogisticGrowth`）、
    任意 $\beta$-C–H 供体数与抛物交叉几何推导（`CarbocationHyperconjugationStability`）。
  - *物理域守卫与非平凡见证*：在 `GrandCanonical`、`EyringTST`、`ChemicalPotential`、
    `DebyeHuckelActivity`、`HarmonicOscillatorEnsemble` 与 `EnsembleCore` 中消除空集/除零退化；
    新增非理想 `HenryLaw` 与对称 Margules `ActivityCoefficients` 见证、自旋 $1/2$ 梯算符与双轨道
    Fock 见证，以及非平凡 `PetriNet` / `PlaceInvariants` / `OpenNetworks` / `WiringDiagrams` 见证和
    `stateEquation_not_sufficient_for_reachability` 形式化反例定理。
- **100% 双盲语义审计覆盖**：全部 263 条目录条目（5,300 条登记定理）加上 `Foundations.Premises`
  基础设施模块（12 条已审声明），共 5,312 条已审声明，均在
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)
  （英文版 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）中持有当前、独立异构的双盲审查记录：
  **195** 条 `verified_faithful`、**68** 条 `verified_with_caveats`、**0** 条 `needs_revision`、
  **0** 条 `stale`、**5** 条 retired。全部 68 条 `verified_with_caveats` 均具结构化 Schema v2 `caveats`，
  7 条历史占位边界已全部升级为精确的 Schema v2 物理适用范围说明。按监听文件增量新鲜度规则，
  监听文件未变动的条目沿用既有有效锚点，新增、整合与新鲜度重审条目锚定至 `e811b2c`；更早记录均保留原有锚点并直接链接至固定版本上游完整评审正文与适用边界说明
  （[`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/zh-CN/SEMANTIC_AUDIT.md)）。

物理理想化从不隐藏于散文：每个承载前提的结构体（当前代码树共 125 个前提结构体：64 个
`ModelAssumptions` 结构体与 61 个领域命名结构体，全部带非空见证，0 个无消费样板壳残留）都附同文件非空见证与
五点 `## ModelAssumptions` 文档串，汇编于
[`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md)
（英文版 [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)）。

工具链：Lean `v4.36.0`，`mathlib` 锁定于标签 `v4.36.0`。全部依赖版本锁定在
[`lake-manifest.json`](lake-manifest.json)。工具链迁移遵循 `SA-MIGRATION-TOOLCHAIN`
审计协议。

---

## 两仓架构

FormalChem 拆分为两个信任模型与合并节奏各异的仓库，精准镜像 Lean 生态中的
`mathlib ↔ Tau Ceti` 分工。

| | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)（本仓库） | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) |
|---|---|---|
| **定位** | 经严格审计、`mathlib` 级的稳定核心库 | 开放式人类 + AI Agent 研究与孵化平台，构建于 `chemlib` 之上 |
| **命名空间** | `Chemlib.*` | `FormalChem.*`（另含 `Papers.*`、`Conjectures.*`、`ComparatorChallenges.*`） |
| **依赖** | 仅依赖 `mathlib`，向下无外部依赖 | `chemlib`（锁定版本）+ `mathlib` |
| **准入门槛** | 七项硬性晋升标准 + 双盲语义审计 + 人工维护者复核 | CI + 对抗式 rubric 审查；快速并行贡献 |
| **合并节奏** | 缓慢、审慎、人工把关 | 高吞吐、面向所有人开放 |
| **许可证** | Apache-2.0 | Apache-2.0 |

由于 `chemlib` 是独立仓库且不依赖 `FormalChem/FormalChem`，从核心库反向依赖开放平台在拓扑上
不可能成立。新成果先在 `FormalChem/FormalChem` 孵化，待满足 [`GOVERNANCE.md`](GOVERNANCE.md)
的全部晋升标准后方可上游反哺进入 `chemlib`。

---

## 安装与映射

将 `chemlib` 加入你的 Lake 工程。在 Reservoir 收录前，按 Git URL 与标签固定依赖。

| | |
|---|---|
| **GitHub** | `https://github.com/FormalChem/chemlib.git` |
| **Lake 包名** | `chemlib` |
| **Lean import 前缀** | `Chemlib.<Domain>.<Module>` |
| **锁定版本** | `rev = "v0.24.0"` |
| **Reservoir scope（未来）** | 一旦 `@FormalChem/chemlib` 被收录，`scope = "FormalChem"` 亦可解析 |

> Reservoir 每日爬虫会收录满足以下条件的仓库：公开、非 fork、OSI 许可、根目录含
> `lakefile.toml` 与 `lake-manifest.json`、且 GitHub stars ≥ 2。标签发布与下游使用不等待收录
> ——在 [`@FormalChem/chemlib`](https://reservoir.lean-lang.org/packages/@FormalChem/chemlib)
> 页面上线前，统一按 Git URL 与标签固定。当前可直接使用 Git URL 加 `rev = "v0.24.0"` 固定依赖，
并通过 [`scripts/get_cache.py`](scripts/get_cache.py) 复用预编译产物而无需从源码重建；
`@FormalChem/chemlib` 仍待 Reservoir 爬虫收录。

### 最小 `lakefile.toml`

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.24.0"

[[lean_lib]]
name = "MyProject"
```

待 `@FormalChem/chemlib` 被 Reservoir 收录后，依赖可改写为：

```toml
[[require]]
name = "chemlib"
scope = "FormalChem"
version = "0.24.0"
```

### 用法示例

```lean
import Chemlib.Foundations.Units
import Chemlib.Thermodynamics.OpenThermodynamics

open Chemlib.Foundations.Units

-- 带量纲的物理常数，附机器核验的正定性。
#check (gasConstant : Quantity MolarEntropy)
#check (faradayConstant : Quantity MolarCharge)
#check gasConstant_pos      -- 0 < gasConstant.value
#check faradayConstant_pos  -- 0 < faradayConstant.value

-- 开放化学反应网络的第二定律：熵产在动力学定义域上非负。
#check @Chemlib.Thermodynamics.entropyProduction_nonneg
```

`entropyProduction_nonneg` 声明于 `namespace Chemlib.Thermodynamics`（位于模块
`Chemlib.Thermodynamics.OpenThermodynamics` 内），因此其全限定名省略了模块名段。
历史 `v0.5`–`v0.19` 名称映射归档于提交 `52b808304b6b91afc595dc761e84673a64ac48ac`
（标签 `v0.19.0`），参见 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) 的历史归档表。

按领域导入聚合入口即可引入该域全部模块，例如：

```lean
import Chemlib.Kinetics.All
```

### 端到端示例

[`Examples/`](Examples/) 下提供 10 个可运行、零警告的证明示例：

- [`Examples/StoichiometryConservation.lean`](Examples/StoichiometryConservation.lean) —— 开放反应网络
  相容类上的元素守恒。
- [`Examples/DimensionalConversion.lean`](Examples/DimensionalConversion.lean) —— 摩尔活化能在 SI、
  热化学与原子单位之间的换算。
- [`Examples/CanonicalEnsembleThermo.lean`](Examples/CanonicalEnsembleThermo.lean) —— 三能级正则系综的
  配分函数与热容。
- [`Examples/ElectronicStructureBridge.lean`](Examples/ElectronicStructureBridge.lean) —— 四面体手性与
  有限基组电子结构桥。
- [`Examples/TypeclassUnification.lean`](Examples/TypeclassUnification.lean) —— 四个核心类型类在全部载体族上
  的统一应用。
- [`Examples/ElectrochemistryOverpotential.lean`](Examples/ElectrochemistryOverpotential.lean) ——
  Butler–Volmer 电流在 Nernst 电位处归零与浓差极化。
- [`Examples/SurfaceCatalysisIsotherms.lean`](Examples/SurfaceCatalysisIsotherms.lean) —— Langmuir、
  Temkin 与竞争吸附覆盖度共享的单调性与界。
- [`Examples/KineticsActivatedRates.lean`](Examples/KineticsActivatedRates.lean) —— 经
  `ActivatedRateLaw` 比较 Arrhenius、界面与 Butler–Volmer 速率。
- [`Examples/ThermodynamicsPhaseAndEOS.lean`](Examples/ThermodynamicsPhaseAndEOS.lean) —— 临界压缩因子、
  Clausius–Clapeyron 斜率与相平衡活度。
- [`Examples/IntegratedChemistryPipeline.lean`](Examples/IntegratedChemistryPipeline.lean) —— 等温气馈电极上
  的氢氧化周转速率，串联状态方程、等温吸附、Butler–Volmer、Marcus 与正则系综载体。

每个示例均由 [`scripts/check_examples.sh`](scripts/check_examples.sh) 以
`lake env lean -DwarningAsError=true` 类型检查，该脚本已接入 CI。

### 面向 AI 证明器的机器可读元数据

[`catalog/ai_index.json`](catalog/ai_index.json)（由
[`scripts/export_ai_index.py`](scripts/export_ai_index.py) 重新生成）逐条列出全部 proved 目录条目的
导入模块、主定理、登记声明、前提结构体、推导深度与语义审计裁决。
[`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) 为全部 263 条条目记录 L0–L3
推导深度、主定理与文献出处。

---

## 构建与验证

```bash
git clone https://github.com/FormalChem/chemlib.git
cd chemlib
lake exe cache get                 # 拉取 mathlib 预构建 oleans
lake build                         # 构建 296 个 Chemlib 模块，零警告
bash scripts/check_examples.sh    # 类型检查 10 个端到端 Examples/ 证明
lake lint                          # 经 Chemlib.LintAll 驱动 batteries/runLinter，零诊断

# 可选：从对应版本 GitHub Release 拉取并校验 Chemlib 预编译 olean 缓存
lake exe chemlib-cache get          # 与 scripts/get_cache.py 相同的校验与安装流程
lake exe chemlib-cache verify --from-dir <dir>   # 仅校验本地归档，不安装
python3 -B scripts/get_cache.py     # 底层校验脚本，支持 --from-dir 与 --verify-only

# 本地生成 doc-gen4 API HTML 文档：
cd docs/build && lake exe cache get && lake build chemlib/ChemlibLint:docs

# 完整仓库、公理、前提台账与 CI 故障注入自检（独立运行，无需克隆 FormalChem）：
python3 -B -m pip install pyyaml
python3 -B scripts/check_repo.py   # 压缩基线、导入闭包、公理画像、目录与 0-stale 审计校验
python3 -B scripts/docs_build.py --check
python3 -B scripts/export_ai_index.py --check
python3 -B scripts/self_test_ci.py
```

`check_repo.py` 独立运行：校验以 `52b808304b6b91afc595dc761e84673a64ac48ac`（标签 `v0.19.0`）
锚定的压缩审计基线 `SA-BASELINE-COMPACT-v1`、每条结转记录与归档台账的一致性、`lakefile.toml`
结构契约、根模块与领域聚合入口完整性、源码策略、导入闭包、内核公理画像与公共文件规范。
无需 `FormalChem/FormalChem` 检出，但仍依赖本仓完整的本地 Git 历史。
`lake build` 仅编译默认目标 `Chemlib`（含 `Chemlib.lean` 与全部 21 个领域 `All.lean` 聚合入口）。
`lake lint` 驱动经单入口 `Chemlib.LintAll`（`scripts/Chemlib/LintAll.lean`）运行
`batteries/runLinter`，该入口对全部 296 个模块恰好各导入一次；`check_repo.py` 强校验该入口
精确覆盖每个模块，零遗漏、零多余、零跨层导入。辅助库 `ChemlibLint` 不在 `defaultTargets` 中，
故 `chemlib` 的下游消费者零额外构建开销。

---

## 治理与透明度

- [`GOVERNANCE.md`](GOVERNANCE.md) —— 角色、所有权与进入核心库的七项晋升标准。
- [`DECISION_MAKING.md`](DECISION_MAKING.md) —— 决策分层、Audited Scientific Catalog 与 Full Lean Public API 两个稳定面、语义化版本（含 v1.0 前 MINOR/PATCH 规则与弃用别名）、验证模式与公理注册表政策。
- [`CONTRIBUTING.md`](CONTRIBUTING.md) —— 如何直接贡献或从开放平台晋升。
- [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)（英文版 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）—— 机器校验的双盲审计台账（覆盖 263 条目录 / 5,300 条登记定理 + 12 条 `Foundations.Premises` 声明，共 5,312 条已审声明），附完整适用边界说明、监听文件增量新鲜度锚点，并逐条链接至上游评审（[`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/zh-CN/SEMANTIC_AUDIT.md)）。
- [`docs/zh-CN/API_MAP.md`](docs/zh-CN/API_MAP.md)（英文版 [`docs/API_MAP.md`](docs/API_MAP.md)）—— API Map 与领域导航指南：导入面、核心化学类型类、SI 单位层、证明自动化属性与战术、领域目录与可编译教程。
- [`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md)（英文版 [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)）—— 含非空见证的物理前提台账（125 个前提结构体）。
- [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) 与 [`catalog/ai_index.json`](catalog/ai_index.json) —— 推导深度与文献出处的结构化元数据，以及面向 AI 证明器的机器可读索引。

## 许可证

Apache-2.0，见 [`LICENSE`](LICENSE)。若在研究中使用 `chemlib`，请按
[`CITATION.cff`](CITATION.cff) 的元数据引用。

English: [`README.md`](README.md)。
