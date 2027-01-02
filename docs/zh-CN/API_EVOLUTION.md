# API 演进与兼容契约

本文档规定 `chemlib` 公共 API 的演进方式：pre-1.0 锁步破坏性变更与审计政策、发布验证契约，
以及新声明、新模块、新策略与新核心类型类晋升进入本库的规则。它与
[`../../DECISION_MAKING.md`](../../DECISION_MAKING.md)（语义化版本与决策层级）和
[`../../GOVERNANCE.md`](../../GOVERNANCE.md)（七项晋升标准）互为补充。

英文版本见 [docs/API_EVOLUTION.md](../API_EVOLUTION.md)。

## 1. 兼容面

与 [`DECISION_MAKING.md`](../../DECISION_MAKING.md) 的定义一致，本库对两个兼容面进行版本管理：

- **受审计科学目录。** 登记在 [`formalization.yaml`](../../formalization.yaml) 中的全部条目：
  每条登记定理都在 `standard_only` 公理剖面（`propext`、`Classical.choice`、`Quot.sound`）
  下证明，在 [`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 中具有当前有效的独立异构双盲
  语义审计记录，并在 [`catalog/semantic_metadata.yaml`](../../catalog/semantic_metadata.yaml)
  中评定 `L0`–`L3` 推导深度。
- **完整 Lean 公共 API。** 下游 Lean 项目可以导入或依赖的全部公共元素：公开的 `def`、
  `abbrev`、`structure`、字段与构造子名、`class`、`instance`、公共属性集合
  `@[chemlib_simp]`、`@[chemlib_dim]`、`@[chemlib_stoich_simp]`、`@[chemlib_thermo_simp]`、
  `@[chemlib_maxwell_simp]`、`@[chemlib_legendre_simp]`、`@[chemlib_euler_simp]`、
  `@[chemlib_balance_simp]` 与 `@[chemlib_variational_simp]`、策略名与语法，以及模块导入路径
  （含各领域 `All` 汇总模块与根入口 `Chemlib`）。导入 `Chemlib.Meta.PositivityPremises`、
  `Chemlib.Meta.PositivityClasses`、`Chemlib.Meta.GcongrClasses` 或
  `Chemlib.Meta.FunPropClasses` 会注册相应的 `positivity`、`gcongr` 与 `fun_prop` 策略扩展。

**命题与定义的稳定性。** 定理与引理的陈述是首要稳定性面：修改任何公共定理类型均属破坏性
变更。定义仅通过模块公开方式成为公共 API 的一部分：使用 `@[expose] public section` 的文件会
向导入方暴露其声明体，因此被暴露定义的声明体同样属于完整 Lean 公共 API；而带有
`@[no_expose]`（或位于 `@[expose] public section` 之外）的声明保持陈述与类型稳定，其声明体
属于实现细节。

**全局 `@[simp]` 政策。** 全局 `@[simp]` 声明属于公共化简面（`v0.34.0` 基线记录了 **143** 处
全局 `@[simp]` 位置，`v0.39.0` 树中共有从 `simpExtension.getState` 提取的 **146** 个公共全局
`@[simp]` FQN；此前正则计数的 **147** 包含
`Chemlib/Structure/SachsTheorem/Basic.lean:159` 的一条 `private` 定理）。`scripts/api_compat.py`
在 `global_simp_declarations` 中记录精确 FQN 列表，并在基线缺失、`global_simp_declarations`
缺失或基线记录的公共全局 `@[simp]` 条目被删除时于 `--mode semver-minor` 下失效关闭。
新增、删除或修改全局 `@[simp]` 声明的陈述属于公共 API 变更，须按同一语义化版本规则审查；
`local`/`scoped` simp 属性属于实现细节，不属于公共面。公共属性集合（`chemlib_simp`、
`chemlib_dim`、`chemlib_stoich_simp`、`chemlib_thermo_simp`、`chemlib_maxwell_simp`、
`chemlib_legendre_simp`、`chemlib_euler_simp`、`chemlib_balance_simp`、
`chemlib_variational_simp`）同样是受版本管理的面。

## 2. Pre-1.0 锁步破坏性变更政策

在 `v1.0.0` 之前，`chemlib` 是 pre-1.0 库，**不**承诺仅向后兼容的增量发布、兼容垫片、转发别名
或 `@[deprecated]` 保留周期。当删除真实架构包袱需要时，发布可以改名、迁移、改型或删除公共
声明；`v1.0.0` 之前的任何完整 Lean 公共 API 破坏性变更至少升 MINOR。破坏性变更是允许的，
但绝不静默发生：它们必须与以下义务锁步交付。

1. **同版本库内同步。** Lean 改动与 `formalization.yaml` 登记、`catalog/semantic_metadata.yaml`
   元数据、API 地图、blueprint 源文件及生成的索引产物在同一提交中一并落地，使仓库在打标提交处
   内部一致。
2. **带 Lean 等价证明的下游锁步迁移。** 固定于上一版本的下游消费者在同一发布窗口内迁移。
   每条受保护的下游声明都必须有去向：未变声明保持既有身份，变更声明则附带内核核验的 Lean
   等价证明（`OldStatement ↔ NewStatement`，仅使用 `standard_only` 公理），而不是盲刷指纹基线。
3. **重新独立双盲审计。** 每条受影响的目录条目都在新提交处获得新的独立异构双盲审计，两位
   审计员来自与生成模型族不相交的两个模型族。发布门禁为 `needs_revision` 与 `stale` 均为 0。
4. **显式退役审计。** 从 `formalization.yaml` 移除的目录条目获得最后一条 `retired_entry` 审计
   记录，携带：
   - `retired_into`，指向有效目标条目；
   - `declaration_map`，将退役条目此前已审的每条声明映射到 `{target_entry, target_fqn}`
     （支持多目标拆分）；
   - `removed_declarations`，列出确实删除的声明及其理由。

   划分 `removed_declarations ∪ keys(declaration_map)` 必须恰好等于退役条目此前的已审声明集；
   每个目标条目必须是退役提交之后重新审计过的有效目录条目；每条映射声明必须存在于目标的已审
   声明集中（`scripts/audit.py` 强制校验这三项条件）。退役条目仍然有效的 caveats 必须转移到
   接收条目，而非丢弃。
5. **caveats 同步。** `catalog/semantic_metadata.yaml` 镜像每条有效记录的 `record_id` 与
   `caveats_en`；`scripts/check_repo.py` 强制 `caveats_en == caveats`，因此过期或失实的 caveats
   必须在台账与元数据中一并修正。

`v1.0.0` 之后适用标准语义化版本：移除、改名、迁移或改型任何完整 Lean 公共 API 元素升 MAJOR，
向后兼容的新增升 MINOR，证明、文档与缺陷修复升 PATCH。计划移除的声明先标记
`@[deprecated]`，并至少保留一个 MINOR 版本后才在 MAJOR 版本中移除；弃用消息须注明替代声明。
`scripts/api_compat.py --mode semver-minor` 在 CI 中强制已标记版本的公共声明基线。

在 pre-`v1.0.0` 系列中，三个带 `@[deprecated]`（`since := "2026-12-31"`）的 `NernstPlanck`
兼容别名——`NernstPlanckSystem.gas_pos`、`NernstPlanckSystem.temperature_pos` 与
`NernstPlanckSystem.faraday_pos`——保留至 `v1.0.0` 冻结时，并计划在该版本移除。
`FormalChem-PDE` 独立跟踪其自身工具链（Lean `v4.36.0` + `TauCeti`），不跟随核心库锁步；
仅 `Chemlib.QuantumChemistry.Continuum` 与 `Chemlib.Dynamics.Continuum` 下零 `TauCeti` 的移植
模块跟随 `chemlib` 工具链（`v4.37.1`）。

## 3. 发布验证契约

每个发布都必须证明交付状态内核洁净、已审计且内部同步：

- **声明与审计覆盖。** `python3 -B scripts/check_repo.py` 强制校验：每个目录条目都有最新审计
  记录；已审声明集与登记声明集完全一致；受监视文件闭包完整；全部登记声明只使用标准公理。
- **目录与元数据同步。** `formalization.yaml`、`catalog/semantic_metadata.yaml`、
  `catalog/ai_index.json`、blueprint 源文件，以及中英文两个版本的
  [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 与 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md)
  均检查是否过期（`scripts/docs_build.py --check`、`scripts/export_ai_index.py --check`、
  `scripts/build_blueprint.py --check`）。`catalog/type_index.json.gz` 与实时内核声明索引逐字节
  比对。
- **内核驱动的架构指标。** `scripts/architecture_metrics.py --check` 依据 Lean 内核
  `Expr.getUsedConstants` 构建依赖图，并强制全部常设闸门：**11** 个内核准入核心类型类，每个类
  至少有三个不同的非平凡数据载体与至少两个不同的外部证明项消费模块；空字段载体为 0；转发桩
  为 0；`Foundations -> 领域` 反向导入为 0；`Foundations` 核心（**28/28**）、`Composition`
  （**11/11**）与 `Structure` 核心（**19/19**，显式例外为 `Chemlib.Structure.CoulsonFormula`
  与 `Chemlib.Structure.All` 的 barrel/积分模块）对 `Mathlib.MeasureTheory` /
  `Mathlib.Analysis.Fourier` 的传递导入为 0；新增 `*Core` / `*Quantity` / `*Dimensional*`
  叠加层为 0（G10）；内核类型索引与源码/目录中零 `ModelAssumptions` 记号（G1、G2）；零
  未获豁免的 `*Core`（G4）、`*Quantity`（G5）与 `*Instances`（G6）模块；量纲模块白名单（G7）；同文件
  命名空间重开为零（G8）；以及每个非聚合模块恰有一个 `## Physical Scope` 标题（G11，
  **482 / 482**）。独立的 `*_nonempty` 见证单独报告，不计入头条定理数；同时报告中位证明长度
  与 `<= 2` 行证明占比。该检查接入 `.github/workflows/ci.yml`。

  **G9 退役说明。** 一次性的 `v0.32 -> v0.33` 只缩不增棘轮 G9（相对 `b692c1ae` 的固定文件与
  非空 LOC 差值）已在 `v0.34.0` 退役。G9 是零包袱清理的迁移守卫而非永久不变式，且会阻止合法
  的增量增长；常设闸门 G1、G2、G4–G8、G10 与 G11（含单模块非空 LOC `<= 800` 与行宽
  `<= 100` 限制）继续约束包袱与模块规模，而无需冻结全库总规模。
- **分层守卫与反刷分测试。** Lean 4.37 的 `assert_not_exists` 与 `assert_not_imported` 守卫
  置于代表性核心模块，CI 以独立 `#check_assertions!` 步骤在 `warningAsError = true` 下校验。
  `scripts/self_test_ci.py` 包含一套确定性负向 fixture，覆盖证明消费、短名遮蔽、虚假成功、
  实例合成、载体增殖、见证膨胀、转发桩、反向导入、`MeasureTheory` 泄漏、过期类型索引、gzip
  卫生、非法退役处置、G11 `## Physical Scope` 闸门、版本一致性、linter 绕过模式、归档分片摘要
  篡改、未授权 manifest 包变更、API 基线删除/变更、`SA-INFRA-Premises` 收缩与模块模式公理故障。
- **纯元数据变更属于 PATCH。** 在不改变任何 Lean 声明签名的前提下，重新评估语义审计、更新
  `L0`–`L3` 推导深度或修改 caveats 属于 PATCH 级变更；增量模块、声明、属性、策略或导入路径在
  `v1.0.0` 之前属于 MINOR 级变更。
- **`v0.39.0` 实测状态。** `Chemlib/` 下 **504** 个 Lean 文件（**482** 个非聚合模块加 **22** 个
  领域 `All.lean` 聚合入口）与根模块 `Chemlib.lean`（共 **505** 个已编译模块）；**462** 条
  proved 目录条目（**462 / 462** 均携带唯一增量 `canonical_id` 并保留既有不可变 `id`）与
  **9,376** 条登记定理；**27** 条 `Chemlib/Foundations/Premises.lean` 已审共享声明；**121** 个
  前提结构体；**482 / 482** 个非聚合模块恰有一个 `## Physical Scope` 标题；`v0.39.0` 树共
  **18,110** 条公共 API 声明（内核类型索引 **24,434** 条声明）与 **146** 个公共全局 `@[simp]`
  FQN，`catalog/api_baseline.json.gz` 已标记为 `v0.39.0`（**18,110** 条声明、**146** 个全局
  `@[simp]` FQN；相对 `v0.34.0` 基线 **16,838** 条声明与 **143** 处全局 `@[simp]` 位置
  `removed=0, changed=0, added=1,272`）；**11,857** 条内核定理与 **108** 条独立 `*_nonempty`
  见证（中位证明长度 **4** 行，`<= 2` 行占比 **29.08%**）；**11** 个内核准入核心类型类；
  **58/58** 个 `Foundations` / `Composition` / `Structure` 核心模块 `MeasureTheory` = 0 且
  `Analysis.Fourier` = 0；`formalization.yaml` 中 **4** 条 `retired_entries`，审计台账保留
  **13** 条历史退役记录；**272** 条 `verified_faithful` / **190** 条 `verified_with_caveats` /
  **0** 条 `stale` 目录记录，且 **0 / 462** 条有效条目依赖结转基线记录，被取代的记录保存在
  `docs/audit_archive/` 下 **8** 个按时间顺序排列的归档分片中（每个小于 2 MB）；**21** 条
  连续统目录条目共覆盖 **24** 个 `.lean` 文件（**20** 个位于
  `Chemlib/QuantumChemistry/Continuum`，包括三个辅助拆分模块 `ManyBodyQuadraticFormCore`、
  `HohenbergKohnContinuumHelpers` 与 `HohenbergKohnPairing`，另加 **4** 个位于
  `Chemlib/Dynamics/Continuum`）；`scripts/get_cache.py` 的 `.olean` 缓存上限为总计 **1024 MiB**、
  单成员 **128 MiB**，并强制 `MAX_MEMBERS = 16384`。这是 pre-`v1.0.0` 候选基础层；`v1.0.0`
  冻结前仍需领域化学家的人工审查，尚未宣称全面对标 Mathlib。

### 3.1 规范标识符（`v0.35.0`）

自 `v0.35.0` 起，[`formalization.yaml`](../../formalization.yaml) 与
[`catalog/ai_index.json`](../../catalog/ai_index.json) 中的全部 **419** 条有效目录条目均携带
增量字段 `canonical_id`（形如 `<Domain>.<Module>`），由 `path` 去掉前缀 `Chemlib/` 与后缀
`.lean` 并将 `/` 替换为 `.` 确定性生成。**419** 个 `canonical_id` 互不重复且与既有 `id`
零冲突；历史 `id` 键保持不变，确保既有链接、审计记录与下游引用完全向后兼容。目录型条目
`Electrochemistry-TafelIdentifiability`（`Chemlib/Electrochemistry/TafelIdentifiability`）
映射为 `canonical_id: Electrochemistry.TafelIdentifiability`，同时在 `catalog/ai_index.json`
中保留 `import_module: Chemlib.Electrochemistry.TafelIdentifiability.Main`。`scripts/check_repo.py`
强制校验存在性、路径一致性、唯一性与对 `id` 的无冲突性，`scripts/self_test_ci.py` 包含失效关闭
负向测试，`scripts/new_module.py` 在新建条目脚手架时自动生成 `canonical_id`。

### 3.2 `v1.0.0` 前的结构保留决策

两类模块在 `v1.0.0` 之前有意保持原状、不作拆分：

- **9 个接近 800 行的模块（`780–798` 物理行）。** 全部 9 个模块
  （`QuantumChemistry/ClebschGordan.lean`、`QuantumChemistry/AdditionTheorem.lean`、
  `MaterialsAndSolidState/SommerfeldGas.lean`、
  `SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean`、
  `StatisticalMechanics/MeanFieldMagnetization.lean`、`Dynamics/LotkaVolterra.lean`、
  `Meta/Positivity.lean`、`Meta/FunPropContinuity.lean` 与 `Kinetics/Autocatalysis.lean`）
  均已通过 `<= 800` 行硬门槛。仅为留出行数余量而拆分会在 Lean 4 的 `module` 体系下迫使私有
  辅助声明跨越模块边界变为 `public`（无谓扩大 `v1.0.0` 前的公共 API），同时改变
  `catalog/type_index.json.gz` 中的所属模块归属。
- **6 个白名单 `Dimensional*.lean` 叠加模块（`OVERLAYS`）。** `scripts/architecture_metrics.py`
  门禁 G7 白名单中的全部 6 个真实量纲分析模块（`Foundations.DimensionalChemistry`、
  `Bridges.DimensionalLaws`、`ChemicalEngineering.DimensionalTransport`、
  `Electrochemistry.DimensionalElectrochemistry`、`Kinetics.DimensionalKinetics` 与
  `SpectroscopyAndPhotochemistry.DimensionalSpectroscopy`）在 `v1.0.0` 之前继续保持独立，
  不作拆分或迁移，以避免在 Lean 4 `module` 体系下扩大公共 API 并维持
  `catalog/type_index.json.gz` 的模块归属稳定。

### 3.3 Lean Reservoir 就绪状态

`FormalChem/chemlib` 已全部满足 **4 / 4** 项官方
[Lean Reservoir 收录标准](https://reservoir.lean-lang.org/inclusion-criteria)：

1. 公开、非 fork 的 GitHub 仓库（`FormalChem/chemlib`）；
2. 仓库根目录存在 [`lake-manifest.json`](../../lake-manifest.json)；
3. 采用 OSI 认可的开源许可证（[`Apache-2.0`](../../LICENSE)）；
4. 至少 2 颗 GitHub Star（`>= 2`）。

上述为静态收录清单标准；Lean Reservoir 的实时爬取与索引属于外部流程，不因满足清单标准而
由仓库保证，因此在被收录之前，规范安装方式仍为显式的 `git` + `rev` 固定（见 README）。
与 Reservoir 收录状态独立的是，`v0.39.0` 仍属 `v1.0.0` 前的候选版本，在冻结 `v1.0.0` 前
尚待外部领域化学家专家评审。

### 3.4 量纲单位互操作（`v0.36.0`）

`v0.36.0` 是增量 MINOR 发布，补全量纲单位互操作面，相对 `v0.34.0` 基线 **0** 条删除、
**0** 条变更（新增 **160** 条公共声明；**146** 个公共全局 `@[simp]` FQN）。该版本新增
`Quantity.qpow`/`rpow`、`HasQuantityDerivAt`、十个 `Premises.*.toQuantity` 投影、
`dim_check` 与 `unit_convert` 策略封装，以及化学、电化学、动力学与输运定律的类型化量陈述与
导数定理。11 条受影响的目录条目已在 `73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8` 处重新完成
双盲审计；覆盖账目、精确 Lean FQN 与独立配套包 `chemlib-physlib-bridge` 的互操作架构见
[`DIMENSIONAL_COVERAGE.md`](DIMENSIONAL_COVERAGE.md)。`formalization.yaml` 中记录 **4** 条
`retired_entries`，而审计台账保留 **13** 条历史退役记录。

### 3.5 抽象层与策略密度（`v0.37.0`）

`v0.37.0` 是增量 MINOR 发布，相对 `v0.34.0` 基线 **0** 条删除、**0** 条变更（新增 **478**
条公共声明；**146** 个公共全局 `@[simp]` FQN，与 `v0.36.0` 相同）。该版本新增九个
`Chemlib.Foundations` 抽象（Fenchel/Legendre 对偶、共轭势、广延齐次性、Onsager 响应、
可逆生成元、Rayleigh–Ritz 与熵变分原理、单调耗散通道与通量连续性）、六个实质性的
`Chemlib.Bridges` 实例化，以及可选启用的 `Chemlib.Meta` 自动化：`Chemlib.Meta.PositivityPremises`
中十五个低层 `@[positivity]` 扩展（由 `Chemlib.Meta.Basic` 导入，传递覆盖 **431** 个模块）、
十个类型类投影 `@[positivity]` 扩展、二十条 `@[gcongr]` 规则、十一条 `@[fun_prop]` 规则、四个
可选启用化简属性（`chemlib_legendre_simp`、`chemlib_euler_simp`、`chemlib_balance_simp` 与
`chemlib_variational_simp`）以及五个 `macro_rules` 策略（`chemlib_legendre`、`chemlib_euler`、
`chemlib_dissip`、`chemlib_balance` 与 `chemlib_abstraction_simp`）。
`Chemlib/Electrochemistry/NernstPlanck.lean` 为三个兼容别名添加 `@[deprecated]`，且
`NernstPlanck.lean`、`TransitionStateTheory.lean` 与 `SommerfeldGas.lean` 仅作证明级清理，不改变
任何定理陈述。`scripts/api_compat.py` 现在在基线记录的全局 `@[simp]` 位置被删除时失效关闭。
二十二条新增目录条目在 `64ddbc94c44fd4bf22560809104e6a245adfe9eb` 处完成双盲审计；审计台账在
同提交处记录 392 条受监视闭包锚点刷新，全部 **441** 条条目为 **269** 条 `verified_faithful` /
**172** 条 `verified_with_caveats` / **0** 条 `stale`。

### 3.6 连续统量子化学与动力学（`v0.38.0`）

`v0.38.0` 是增量 MINOR 发布，相对 `v0.34.0` 基线 **0** 条删除、**0** 条变更（新增 **1,262**
条公共声明；**146** 个公共全局 `@[simp]` FQN，与 `v0.37.0` 相同）。该版本新增 21 个纯 Mathlib
`v4.37.1` 连续统模块，零额外依赖且零 `TauCeti` 导入：17 个
`Chemlib.QuantumChemistry.Continuum` 模块（`ClosedSemiboundedForm`、`ManyBodyConfig`、
`ManyBodySobolevH1`、`ManyBodyAntisymmetric`、`ManyBodySobolevL6`、`CoulombHardy3D`、
`ManyBodyQuadraticForm`、`ManyBodyHamiltonian`、`EssentialSpectrumWeyl`、`InfiniteMinMax`、
`OperatorSpectralBridge`、`AbstractTwoStateHK`、`HohenbergKohnContinuum`、
`DualPairingFenchel`、`LevyLiebFunctional`、`FermionicRepresentability` 与
`HellmannFeynmanVirial`），包含 47 条零 `TauCeti` 的 `FormalChem-PDE` 契约、带弱紧扰动不变性与
显式 `ℓ²(ℕ)` 见证的 Weyl 奇异序列本质谱、无穷维极小极大层级、对偶配对 Fenchel 对偶、
Levy–Lieb 泛函、构造性 Coleman 系综可表示性与显式 Harriman 轨道，以及 Hellmann–Feynman 与
维里恒等式；以及 4 个 `Chemlib.Dynamics.Continuum` 模块（`C0Semigroup`、
`HeatKernelSemigroup`、`SpectralGapConvergence` 与 `SmoluchowskiEntropy`）。连续统
Hohenberg–Kohn 唯一性陈述明确以显式 `HasUniqueContinuation` 假设为条件（UCP-conditional）并已
披露。21 条新增目录条目在 `80a51fa9b5ffd2d7d7fe990b909ccec98859c5e9` 处完成双盲审计；审计台账
记录新增条目 **3** 条 `verified_faithful` / **18** 条 `verified_with_caveats` / **0** 条
`stale`、零锚点刷新，以及全部 **462** 条条目的 **272** 条 `verified_faithful` / **190** 条
`verified_with_caveats` / **0** 条 `stale`。闭合半有界二次型条目登记为 `CORE-QUANT-38`，因为
`CORE-QUANT-21` 是已退役入 `CORE-QUANT-12` 的历史退役标识。

### 3.7 Pre-`v1.0.0` 加固与 API 清理（`v0.39.0`）

`v0.39.0` 是 pre-`v1.0.0` 加固发布。`catalog/api_baseline.json.gz` 已标记为 `v0.39.0`，
包含 **18,110** 条公共声明与 **146** 个公共全局 `@[simp]` FQN（相对已标记基线 **0** 条删除、
**0** 条变更、**0** 条新增；相对 `v0.34.0` 基线新增 **1,272** 条）。

- **有效定义域上的 Lieb 凸性与弱下半连续性。** `LevyLiebFunctional` 在凸有效定义域
  `liebEffectiveDomain n q` 上证明 `liebFunctional_convex` 与 `liebFunctional_weak_lsc`，
  其中 `liebEffectiveDomain_convex` 证明定义域凸性，非空见证
  `densityPairingFunctional_mem_liebEffectiveDomain` 对任意可表示密度给出成员资格，替代此前
  不可满足的全局有界性假设。`groundEnergy_eq_inf_levyLieb` 仍要求
  `hunit : ∃ ψ : H1As (n + 1) q, ‖H1As.toL2As ψ‖ = 1` 且不宣称取到极值；`CORE-QUANT-35`
  仍为 `verified_with_caveats`。
- **`L2As` / `H1As` 包装重构。** `L2As` 与 `H1As` 由 `abbrev` 改为继承 Mathlib
  `NormedAddCommGroup` / `InnerProductSpace` 的 `def` 包装，消除了全部 8 行
  `attribute [-instance]`、priority-2000 的 `CoeFun` / `Norm` 局部实例以及 3 个 `_impl` 辅助
  定理（`seminorm_eq_of_mk_eq_impl`、`seminorm_eq_of_quotient_eq_impl`、
  `theorem_4E1_stability_impl`）。`ChemlibTest/ContinuumManyBody.lean` 新增下游 defeq 回归
  测试；`scripts/check_repo.py` 现在禁止 `Chemlib/` 中的裸 `attribute [-instance]` /
  `[-simp]`。
- **pre-`v1.0.0` 有意 API 清理披露。** 以下 7 个内部/菱形实例相关的 Continuum 符号在
  `v0.38.0`（`e9b7882a`）与 `v0.39.0`（`bd4f3cc6`）之间被有意移除，属于 `v1.0.0` 冻结前的
  pre-`v1.0.0` API 清理：
  - `Chemlib.QuantumChemistry.Continuum.instH1AsDualAddCommGroup`
  - `Chemlib.QuantumChemistry.Continuum.instH1AsDualContinuousAdd`
  - `Chemlib.QuantumChemistry.Continuum.instInnerProductSpaceH1As`
  - `Chemlib.QuantumChemistry.Continuum.instInnerProductSpaceL2As`
  - `Chemlib.QuantumChemistry.Continuum.seminorm_eq_of_mk_eq_impl`
  - `Chemlib.QuantumChemistry.Continuum.seminorm_eq_of_quotient_eq_impl`
  - `Chemlib.QuantumChemistry.Continuum.theorem_4E1_stability_impl`

  本次清理未移除或改动任何已登记目录定理，也未移除或改动任何下游 `FormalChem` 声明。
- **归一化内核类型与精确全局 simp 基线。** `catalog/api_baseline.json.gz` 记录每条公共声明的
  归一化内核 `type_sha256` 与精确 FQN 的 `global_simp_declarations` 列表（来自
  `simpExtension.getState` 的 **146** 个公共全局 `@[simp]` 声明；此前正则计数的 **147** 包含
  `Chemlib/Structure/SachsTheorem/Basic.lean:159` 的一条 `private` 定理）。
  `scripts/api_compat.py --mode semver-minor` 在基线缺失或 `global_simp_declarations` 缺失时
  失效关闭。
- **来源署名恢复。** 恢复根 `NOTICE`（已列入 `lakefile.toml` 的 `licenseFiles`）以及全部 13 个
  移植 Continuum 文件的 `FormalChem-PDE Contributors and FormalChem Contributors` 版权头；
  `NOTICE` 同时记录 `openai/math` 与 `lieb-oxford-lean-archive` 的归属。
- **发布与缓存工具加固。** `.github/workflows/docs-and-release.yml` 移除 `--pre-audit`，并运行
  `python3 -B scripts/check_repo.py`、`scripts/api_compat.py --mode semver-minor` 与
  `lake exe module-system`；`toolchain-compat.yml` 与当前发布版本检查分离。
  `tools/ChemlibCache/CacheMain.lean` 修复 Python 解释器解析与根目录检测；
  `scripts/cache_release.py` 严格过滤至活跃的 `Chemlib/**` 模块；`scripts/get_cache.py`
  强制 `MAX_MEMBERS = 16384`。
- **语义审计重新锚定。** 在 `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` 处重新锚定 17 条条目
  （14 条 Continuum 条目与 3 条 Onsager 响应条目）并刷新 `watched_files`；`CORE-QUANT-33`
  将 UCP-conditional caveat 修正为“在相差一个几乎处处常数的意义下外势唯一”，`CORE-QUANT-35`
  记录有效定义域上的 Lieb 更新。审计台账保持 **462** 条条目、**272** 条 `verified_faithful`、
  **190** 条 `verified_with_caveats`、**0** 条 `stale`。
- **pre-`v1.0.0` 状态。** `v0.39.0` 仍属 pre-`v1.0.0` 发布，在冻结 `v1.0.0` 前尚待外部领域
  化学家的人工审查。

## 4. 晋升规则

### 4.1 目录条目与模块

模块只有在同时满足 [`GOVERNANCE.md`](../../GOVERNANCE.md#4-promotion-criteria-into-chemlib)
七项标准时才进入核心库：当前有效的独立双盲语义审计且无 `needs_revision`、无 `stale`；
零禁用构造与 `standard_only` 公理；向下封闭的导入；显式类型化前提、非空见证与五点
`## Physical Scope` 文档；物理忠实性与真实消费链；Mathlib 标准 linter 零警告；以及完整
CI 通过并同步目录。

晋升还必须完成：

- 在 `formalization.yaml` 中登记精确的 `verified_declarations` 列表；
- 在 `catalog/semantic_metadata.yaml` 中补齐元数据（`derivation_depth`、`primary_theorem`、
  `reference`、`rationale`、`caveats_en`）；
- 在 `docs/SEMANTIC_AUDIT.md` 中追加锚定于不可变提交的审计记录，两位独立审计员来自与作者
  模型族不相交的两个不同模型族，且 `record_id` 与 caveats 同步镜像到
  `catalog/semantic_metadata.yaml`（审计员模型身份为自陈；`v1.0.0` 前需领域化学家人工审查）；
- 重新生成 `catalog/ai_index.json` 与 blueprint 源文件，并更新领域汇总模块
  （`Chemlib/<Domain>/All.lean`）与 `scripts/Chemlib/LintAll.lean`。

### 4.2 核心类型类

新的以载体参数化的类型类只有在满足以下条件时才能晋升：

- 在独立的 `*Class` 或接口模块中声明类型类及其通用定理，并提供至少三个不同的非平凡数据载体
  实例；
- 至少有两个不同的外部证明项消费模块，并经由 Lean 内核 `Expr.getUsedConstants` 依赖图验证，
  且在 `catalog/carriers.yaml` 中给出显式载体裁定；
- 在 `scripts/architecture_metrics.py` 中登记该类并通过常设阈值检查（`--check`）；
- 在 [`API_MAP.md`](API_MAP.md) 与 [`API_MAP.md`](API_MAP.md) 中记录该类型类、
  其载体数据与实例；
- 在 `ChemlibTest/` 中增加回归检查，通过至少一个实例与一条通用定理使用该类型类。

`v0.32.0` 中 **11** 个内核准入核心类型类为 `ChemicalMixture`、`ThermodynamicPhase`、
`ReactionNetworkSystem`、`QuantumHamiltonianSystem`、`EquationOfState`、`CanonicalEnsemble`、
`ActivatedRateLaw`、`AdsorptionIsotherm`、`StoichiometricSystem`、`LinearTransportLaw` 与
`ReversibleInterface`。原 `DynamicalFlowSystem`、`MolecularStructureSystem` 与
`LinearFluxLaw` 接口因未达到载体与消费者准入线，已降级为普通结构体（`DynamicalFlow`、
`MolecularStructure`、`LinearFluxLaw`）。

### 4.3 策略与属性

新的策略或化简属性只有在满足以下条件时才能晋升：

- 以稳定的语法名注册，并在 `ChemlibTest/` 中具备独立的正面与负面守卫（`fail_if_success`）
  测试，适用时另含库内证明（`v0.32.0` 中 `chemlib_crn`、`chemlib_maxwell`、`chemlib_convert`
  与 `chemlib_interval` 是部署在真实 `Chemlib/` 定理中的 `elab`/`TacticM`/`MetaM` 判定过程，
  并在 `ChemlibTest/TacticsCRN.lean`、`ChemlibTest/TacticsMaxwell.lean` 与
  `ChemlibTest/TacticsUnits.lean` 中具备独立测试）；
- 列在 [`API_MAP.md`](API_MAP.md) 及其中文镜像的策略章节中；
- 由 `ChemlibTest/` 中专门的回归套件覆盖；
- 计入架构指标的化学策略模块数与化学化简规则数。

`chemlib_maxwell` 消费显式的 `SliceC2` 见证（切片上的 `ContDiffAt ℝ 2`），并通过
`MaxwellRelations.mixedPartials_commute` 推导混合偏导对称性；它不会自动合成
`ContDiffAt ℝ 2`。

### 4.4 目录条目退役

退役是一项显式且受审计的操作：退役条目获得最后一条 `retired_entry` 审计记录，其
`retired_into` 目标必须是退役提交之后重新审计过的有效目录条目。该记录携带精确的
`declaration_map`（此前已审的每条声明映射到 `{target_entry, target_fqn}`）与
`removed_declarations`（确实删除的声明及理由）；两者之并必须恰好等于退役条目此前的已审
声明集。退役记录携带空声明集与空受监视文件集；其历史仍保留在仅追加的审计台账中，仍然有效的
caveats 转移到接收条目。

## 5. 发布检查清单

每次改变公共接口的发布均以 `LEAN_NUM_THREADS=1` 运行：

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

CI 另行运行独立的导入断言检查：

```bash
printf 'import Chemlib.LintAll\nimport Mathlib.Analysis.Calculus.Conformal.NormedSpace\nimport Mathlib.Topology.Compactification.StoneCech\n#check_assertions!\n' | lake env lean -j1 -DwarningAsError=true --stdin
```

发布必须报告 **100%** 审计覆盖且无 `stale` 条目，满足第 3 节的发布验证契约，更新
[`CHANGELOG.md`](../../CHANGELOG.md)，并保持中英文文档镜像一致。
