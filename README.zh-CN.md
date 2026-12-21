# chemlib

**经严格审计、机器可核验的 Lean 4 化学核心库。**

`chemlib` 是 FormalChem 项目稳定、向下封闭的基础层：一组精简、可复用的定义与定理，覆盖
理论化学、物理化学、计算化学与数学化学。全部 175 条目录条目（3,338 条登记定理）及共享基础设施模块
`Chemlib.Foundations.Premises`（12 条声明）均经 Lean 内核核验，并覆盖独立双盲语义忠实性审查。
它构建于 `mathlib` 之上，向下不依赖任何其他库。其定位对标 Lean 生态中的 `mathlib4`，
与 `CSLib`、`Physlib` 并列：一个下游可直接 `import` 并信赖的精选层。

构建在 `chemlib` 之上、面向开放高吞吐的研究与孵化平台位于另一个仓库
[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)，详见下文
[两仓架构](#两仓架构)。

---

## 本次发布内容（`v0.19.0`）

下列每项数据均可在干净检出上按 [构建与验证](#构建与验证) 的命令复现，均非预测值。

- **独立验证基线（`v0.19.0`）**：常规本地与 PR 校验运行 `python3 -B scripts/check_repo.py`
  完全独立于 `FormalChem/FormalChem`，校验固定不可变快照
  [`catalog/v05_origin_snapshot.json`](catalog/v05_origin_snapshot.json)（含受保护摘要锚点）及
  全部当前审计记录，但仍依赖本仓完整的本地 Git 历史。完整跨仓历史重放（`--with-origin`，经
  [`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml) 调用）由
  `workflow_call`、触及 `catalog/v05_*`、`scripts/{audit,kernel,check_repo}.py` 或
  `.github/workflows/{origin-replay,docs-and-release}.yml` 的 `pull_request`、月度 `schedule`
  与 `workflow_dispatch` 触发；在 `v*` 标签推送时，
  [`docs-and-release.yml`](.github/workflows/docs-and-release.yml) 调用该工作流并在重放成功前
  阻断 `release-cache` 任务（GitHub Release 与 `.olean` 缓存发布，不阻断 Pages 文档构建）。
  两个稳定面（Audited Scientific Catalog 与 Full Lean Public API）及语义化版本规则详见
  [`DECISION_MAKING.md`](DECISION_MAKING.md#3-api-stability-and-semantic-versioning)。
- **193 个 Lean 4 模块**，覆盖 **21 个科学域**：184 个目录条目文件、6 个领域聚合入口
  `Chemlib/{Foundations,Thermodynamics,Kinetics,StatisticalMechanics,QuantumChemistry,Structure}/All.lean`、
  共享基础设施模块 `Chemlib.Foundations.Premises`，以及 2 个 `Chemlib/Meta/` 拆分支撑模块
  （`SimpSets.lean`、`DimEq.lean`）；根模块 `Chemlib.lean` 保持为空，下游零额外导入开销。
- **175 条 proved 目录条目**，登记于 [`formalization.yaml`](formalization.yaml)
  （**3,338 条登记定理**），另加共享基础设施模块 `Chemlib.Foundations.Premises`（12 条声明），
  共 **3,350 条已审声明**。
- **零 `sorry`、零额外公理**：除 Lean/`mathlib` 的三条标准公理
  `[propext, Classical.choice, Quot.sound]` 外无任何公理，由
  [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh) 逐声明核验；全库审计在 `standard_only`
  配置下报告 `all_chemlib: 11,232` 条声明。
- 在 `weak.linter.mathlibStandardSet = true` 与 `warningAsError = true` 下构建 **零警告**。
- 在 `lake lint`（`batteries/runLinter`，经单入口 `Chemlib.LintAll` 驱动）下 **零诊断**。
- **无消费样板 `ModelAssumptions` 外壳彻底退场（`v0.19.0`）**：退场全部 27 个无消费样板
  `ModelAssumptions` 外壳（40 条样板声明，前提结构体由 124 精简至 97 个），零科学定理损失。
  剩余 **97 个前提结构体**中，**42** 个为本地或跨仓真实消费的 `ModelAssumptions` 结构体，
  **55** 个为领域命名结构体，全部带非空见证，**0** 个无消费样板壳残留。登记定理由 3,378 条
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
- **纯基础层的量纲与前提桥**：晋升的 `Chemlib.Foundations.UnitsBridge` 连接 SI 单位与符号前提；
  `Chemlib.Foundations.UnitsAdapters` 提供双向 `Premises`–`Quantity` 适配器与单位标度不变性。
- **统计力学系综统一与物理补强**：`Chemlib.StatisticalMechanics.EnsembleCore` 明确区分单粒子与摩尔热容；
  `Chemlib.PolymerAndSoftMatter.GaussianChainSpring` 以显式正参考体积 $V_0$ 陈述不变性；新增的
  `Chemlib.StatisticalMechanics.EnsembleBridge` 统一系综、热导数与化学平衡桥。
- **分子、有限基组电子结构、光谱与电化学核心**：`Chemlib.Structure.MolecularCore`
  （分子图、不饱和度与四面体手性）、`Chemlib.QuantumChemistry.ElectronicStructureCore`
  （衔接 Slater、Brillouin、Gaussian 与微扰模块）、
  `Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection`（转动偶极选择定则与 Stark 微扰收敛）与
  `Chemlib.Electrochemistry.NernstGuards`（正参数守卫的 Nernst 代数与热力学导数定律）。
- **独立包与 AI 证明器易用性**：无域依赖的纯策略库 `Chemlib.Meta.Tactics`；6 个领域聚合入口
  （如 `import Chemlib.Kinetics.All`）；[`Examples/`](Examples/) 下 4 个可运行端到端证明示例，
  由 CI 中的 [`scripts/check_examples.sh`](scripts/check_examples.sh) 核验；
  [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) 为全部 175 条条目记录 L0–L3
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
  战术，同时根模块 `Chemlib.lean` 保持为空，确保下游零额外构建开销；`Chemlib.Meta.Positivity`
  扩展至 **20** 条 `@[positivity]` 规则；`DimensionalLaws`、`ChemicalPotential`、`ArrheniusLaw`、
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
  独立 [`docs/build`](docs/build/README.md) `doc-gen4` 工程为全部 193 个模块构建 API 文档。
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
- **100% 双盲语义审计覆盖**：全部 175 条目录条目（3,338 条登记定理）加上 `Foundations.Premises`
  基础设施模块（12 条声明），共 3,350 条已审声明，均在
  [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)
  （英文版 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）中持有当前、独立异构的双盲审查记录：
  **115** 条 `verified_faithful`、**60** 条 `verified_with_caveats`、**0** 条 `needs_revision`、
  **0** 条 `stale`。全部 60 条 `verified_with_caveats` 均具结构化 Schema v2 `caveats`，
  7 条历史占位边界已全部升级为精确的 Schema v2 物理适用范围说明。按监听文件增量新鲜度规则，
  监听文件未变动的条目沿用既有有效锚点，新增与受影响条目锚定至 `ab006f8` 与 `179303b` / `478690f`
  （`v0.19.0` 两批退场提交；7 条历史适用边界的 Schema v2 细化锚定至 `7f8ee8e2`）；更早记录均直接链接至固定版本上游完整评审正文与适用边界说明
  （[`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/zh-CN/SEMANTIC_AUDIT.md)）。

物理理想化从不隐藏于散文：每个承载前提的结构体（`v0.19.0` 共 97 个前提结构体：42 个真实消费的
`ModelAssumptions` 结构体与 55 个领域命名结构体，全部带非空见证，0 个无消费样板壳残留）都附同文件非空见证与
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
| **锁定版本** | `rev = "v0.19.0"` |
| **Reservoir scope（未来）** | 一旦 `@FormalChem/chemlib` 被收录，`scope = "FormalChem"` 亦可解析 |

> Reservoir 每日爬虫会收录满足以下条件的仓库：公开、非 fork、OSI 许可、根目录含
> `lakefile.toml` 与 `lake-manifest.json`、且 GitHub stars ≥ 2。标签发布与下游使用不等待收录
> ——在 [`@FormalChem/chemlib`](https://reservoir.lean-lang.org/packages/@FormalChem/chemlib)
> 页面上线前，统一按 Git URL 与标签固定。当前可直接使用 Git URL 加 `rev = "v0.19.0"` 固定依赖，
并通过 [`scripts/get_cache.py`](scripts/get_cache.py) 复用预编译产物而无需从源码重建；
`@FormalChem/chemlib` 仍待 Reservoir 爬虫收录。

### 最小 `lakefile.toml`

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.19.0"

[[lean_lib]]
name = "MyProject"
```

待 `@FormalChem/chemlib` 被 Reservoir 收录后，依赖可改写为：

```toml
[[require]]
name = "chemlib"
scope = "FormalChem"
version = "0.19.0"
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
完整名称映射见 [`docs/MIGRATION_v05.md`](docs/MIGRATION_v05.md)。

按领域导入聚合入口即可引入该域全部模块，例如：

```lean
import Chemlib.Kinetics.All
```

### 端到端示例

[`Examples/`](Examples/) 下提供 4 个可运行、零警告的证明示例：

- [`Examples/DimensionalConversion.lean`](Examples/DimensionalConversion.lean) —— `Chemlib.Foundations`
  中的 SI 单位换算与前提桥。
- [`Examples/StoichiometryConservation.lean`](Examples/StoichiometryConservation.lean) —— 经
  `Chemlib.Kinetics.All` 使用开放反应网络化学计量与守恒桥。
- [`Examples/CanonicalEnsembleThermo.lean`](Examples/CanonicalEnsembleThermo.lean) —— 经
  `Chemlib.StatisticalMechanics.All` 使用正则系综热力学与高斯链弹性。
- [`Examples/ElectronicStructureBridge.lean`](Examples/ElectronicStructureBridge.lean) —— 分子与有限基组
  电子结构桥，以及偶极选择定则与 Nernst 守卫。

每个示例均由 [`scripts/check_examples.sh`](scripts/check_examples.sh) 以
`lake env lean -DwarningAsError=true` 类型检查，该脚本已接入 CI。

### 面向 AI 证明器的机器可读元数据

[`catalog/ai_index.json`](catalog/ai_index.json)（由
[`scripts/export_ai_index.py`](scripts/export_ai_index.py) 重新生成）逐条列出全部 proved 目录条目的
导入模块、主定理、登记声明、前提结构体、推导深度与语义审计裁决。
[`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) 为全部 175 条条目记录 L0–L3
推导深度、主定理与文献出处。

---

## 构建与验证

```bash
git clone https://github.com/FormalChem/chemlib.git
cd chemlib
lake exe cache get                 # 拉取 mathlib 预构建 oleans
lake build                         # 构建 193 个 Chemlib 模块，零警告
bash scripts/check_examples.sh    # 类型检查 4 个端到端 Examples/ 证明
lake lint                          # 经 Chemlib.LintAll 驱动 batteries/runLinter，零诊断

# 可选：从对应版本 GitHub Release 拉取并校验 Chemlib 预编译 olean 缓存
python3 -B scripts/get_cache.py     # 支持 --from-dir 与 --verify-only

# 本地生成 doc-gen4 API HTML 文档：
cd docs/build && lake exe cache get && lake build chemlib/ChemlibLint:docs

# 完整仓库、公理、快照、前提台账与 CI 故障注入自检（默认独立运行，无需克隆 FormalChem）：
python3 -B -m pip install pyyaml
python3 -B scripts/check_repo.py   # 固定快照、导入闭包、公理画像、目录与 0-stale 审计校验
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py

# 完整跨仓历史重放（本地可选；触及相关路径的 PR、月度定时与 v* 发布标签在 release-cache 前阻断式执行）：
git clone https://github.com/FormalChem/FormalChem.git .lake/origin   # 或设置 FORMALCHEM_ORIGIN
python3 -B scripts/check_repo.py --with-origin
```

`check_repo.py` 默认独立运行：校验固定不可变快照
[`catalog/v05_origin_snapshot.json`](catalog/v05_origin_snapshot.json)（含受保护摘要锚点）及
全部当前审计记录，无需 `FormalChem/FormalChem` 检出，但仍依赖本仓完整的本地 Git 历史。
完整跨仓历史重放需基于完整 Git 历史的 `FormalChem/FormalChem` 检出（自动读取 `.lake/origin`、
相邻目录 `../FormalChem` 或环境变量 `FORMALCHEM_ORIGIN`），仅通过 `--with-origin` 运行。
[`.github/workflows/origin-replay.yml`](.github/workflows/origin-replay.yml) 通过 `workflow_call`、
触及 `catalog/v05_*`、`scripts/{audit,kernel,check_repo}.py` 或
`.github/workflows/{origin-replay,docs-and-release}.yml` 的 `pull_request`、月度 `schedule` 与
`workflow_dispatch` 触发；在 `v*` 标签推送时，
[`docs-and-release.yml`](.github/workflows/docs-and-release.yml) 调用该工作流并在重放成功前阻断
`release-cache` 任务（GitHub Release 与 `.olean` 缓存发布，不阻断 Pages 文档构建）。
`lake build` 仅编译默认目标 `Chemlib`。`lake lint` 驱动经单入口 `Chemlib.LintAll`
（`scripts/Chemlib/LintAll.lean`）运行 `batteries/runLinter`，该入口对全部 193 个模块恰好
各导入一次；`check_repo.py` 强校验该入口精确覆盖每个模块，零遗漏、零多余、零跨层导入。
辅助库 `ChemlibLint` 不在 `defaultTargets` 中，故 `chemlib` 的下游消费者零额外构建开销。

---

## 治理与透明度

- [`GOVERNANCE.md`](GOVERNANCE.md) —— 角色、所有权与进入核心库的七项晋升标准。
- [`DECISION_MAKING.md`](DECISION_MAKING.md) —— 决策分层、Audited Scientific Catalog 与 Full Lean Public API 两个稳定面、语义化版本（含 v1.0 前 MINOR/PATCH 规则与弃用别名）、验证模式与公理注册表政策。
- [`CONTRIBUTING.md`](CONTRIBUTING.md) —— 如何直接贡献或从开放平台晋升。
- [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)（英文版 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）—— 机器校验的双盲审计台账（覆盖 175 条目录 / 3,338 条登记定理 + 12 条 `Foundations.Premises` 声明），附完整适用边界说明、监听文件增量新鲜度锚点，并逐条链接至上游评审（[`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/zh-CN/SEMANTIC_AUDIT.md)）。
- [`docs/zh-CN/ASSUMPTION_LEDGER.md`](docs/zh-CN/ASSUMPTION_LEDGER.md)（英文版 [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)）—— 含非空见证的物理前提台账（97 个前提结构体）。
- [`catalog/semantic_metadata.yaml`](catalog/semantic_metadata.yaml) 与 [`catalog/ai_index.json`](catalog/ai_index.json) —— 推导深度与文献出处的结构化元数据，以及面向 AI 证明器的机器可读索引。

## 许可证

Apache-2.0，见 [`LICENSE`](LICENSE)。若在研究中使用 `chemlib`，请按
[`CITATION.cff`](CITATION.cff) 的元数据引用。

English: [`README.md`](README.md)。
