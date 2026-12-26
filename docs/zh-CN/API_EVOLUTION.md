# API 演进与兼容契约

本文档规定 `chemlib` 公共 API 的演进方式：`@[deprecated]` 生命周期、发布版本之间的零回归
兼容契约，以及新声明、新模块、新策略与新核心类型类晋升进入本库的规则。它与
[`../DECISION_MAKING.md`](../DECISION_MAKING.md)（语义化版本与决策层级）和
[`../GOVERNANCE.md`](../GOVERNANCE.md)（七项晋升标准）互为补充。

英文版本见 [docs/API_EVOLUTION.md](../API_EVOLUTION.md)。

## 1. 兼容面

与 [`DECISION_MAKING.md`](../DECISION_MAKING.md) 的定义一致，本库对两个兼容面进行版本管理：

- **受审计科学目录。** 登记在 [`formalization.yaml`](../formalization.yaml) 中的全部条目：
  每条登记定理都在 `standard_only` 公理剖面（`propext`、`Classical.choice`、`Quot.sound`）
  下证明，在 [`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 中具有当前有效的独立异构双盲
  语义审计记录，并在 [`catalog/semantic_metadata.yaml`](../catalog/semantic_metadata.yaml)
  中评定 `L0`–`L3` 推导深度。
- **完整 Lean 公共 API。** 下游 Lean 项目可以导入或依赖的全部公共元素：公开的 `def`、
  `abbrev`、`structure`、字段与构造子名、`class`、`instance`、`@[chemlib_simp]`、
  `@[chemlib_dim]`、`@[chemlib_stoich_simp]`、`@[chemlib_thermo_simp]` 与
  `@[chemlib_maxwell_simp]` 属性、策略名与语法，以及模块导入路径（含各领域 `All` 汇总模块与
  根入口 `Chemlib`）。

## 2. `@[deprecated]` API 生命周期

在 `v1.0.0` 之前，每个发布版本都保持向后兼容与增量添加。当某个公共声明必须改名、迁移、
改型或被替代时，按以下生命周期处理：

1. **引入替代实现。** 先添加新的公共声明（或模块），完成目录登记、语义审计与文档更新。
   替代实现必须先通过证明，再弃用旧实现。
2. **标记旧声明为弃用。** 为旧声明附加 Lean 的
   `@[deprecated "请改用 <替代声明>。<迁移说明>" (since := "<版本号>")]` 属性。被弃用声明
   保留完全相同的名称、类型与证明，下游既有代码无需修改即可继续编译与核验；该属性会给出
   指向替代声明的警告。
3. **保留别名或转发定义。** 若旧声明是 `def`、`abbrev`、`structure`、`class`、`instance`
   或策略，保留具有原签名的转发别名并解析到新定义。属性注册（`@[chemlib_simp]` 等化学
   属性）随替代引理保留，使既有化简集合维持相同的规范形。
4. **至少保留一个 MINOR 发布周期。** 被弃用声明不得与替代实现同一版本移除。在移除版本之前，
   它继续参与内核核验、继续被审计台账覆盖，并继续列在 API 地图中。
5. **仅在记录迁移后移除。** 移除完整 Lean 公共 API 元素在 `v1.0.0` 之前至少升 MINOR，
   在 `v1.0.0` 之后升 MAJOR。移除版本须在 [`CHANGELOG.md`](../CHANGELOG.md) 中记录迁移，
   必要时另写 `docs/MIGRATION_*.md` 迁移说明。受影响的目录条目记为 `retired_entry`，并给出
   显式的 `retired_into` 目标，且目标的已审声明集必须包含按命名空间映射后的旧声明
   （`scripts/audit.py` 会校验该映射，并要求目标在退役之后重新审计）。

被弃用声明不享有验证豁免：它们仍须在 `warningAsError = true` 下编译、通过 Mathlib 标准
linter，并通过内核公理检查。弃用绝不削弱 `standard_only` 公理剖面。

## 3. 零回归兼容契约

每个发布版本都必须证明此前登记的全部声明没有回归：

- **既有声明的内核一致性。** 上一版本登记的全部声明在固定的 Lean 4.36 内核中仍以相同名称、
  类型与 `standard_only` 公理剖面存在。`v0.31.0` 中 **8,825/8,825** 条 `v0.30.0` 登记声明
  在 `standard_only` 公理剖面下保持存在；目录以增量方式扩展到 **424** 条 proved 条目、
  **9,310** 条登记定理。
- **声明与审计覆盖。** `python3 -B scripts/check_repo.py` 强制校验：每个目录条目都有最新
  审计记录；已审声明集与登记声明集完全一致；受监视文件闭包完整；全部登记声明只使用标准
  公理。
- **目录与元数据同步。** `formalization.yaml`、`catalog/semantic_metadata.yaml`、
  `catalog/ai_index.json`、blueprint 源文件，以及中英文两个版本的
  [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) 与 [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md)
  均检查是否过期（`scripts/docs_build.py --check`、`scripts/export_ai_index.py --check`、
  `scripts/build_blueprint.py --check`）。
- **架构阈值。** `scripts/architecture_metrics.py` 强制校验累积的结构不变量：超过 800 行的
  文件为 0、裸 `import Mathlib.Tactic` 行为 0、无 `Premises` 签名的领域裸常量模块为 0、
  无 `Quantity` 覆盖的领域模块为 0、非终端孤岛为 0，以及核心类型类、通用定理、策略与
  跨领域采用数的最低要求（`v0.31.0` 使用 `--check-v031`）。
- **纯元数据变更属于 PATCH。** 在不改变任何 Lean 声明签名的前提下，重新评估语义审计、
  更新 `L0`–`L3` 推导深度或修改 caveats 属于 PATCH 级变更；增量模块、声明、属性、策略或
  导入路径在 `v1.0.0` 之前属于 MINOR 级变更。

## 4. 晋升规则

### 4.1 目录条目与模块

模块只有在同时满足 [`GOVERNANCE.md`](../GOVERNANCE.md#4-promotion-criteria-into-chemlib)
七项标准时才进入核心库：当前有效的独立双盲语义审计且无 `needs_revision`、无 `stale`；
零禁用构造与 `standard_only` 公理；向下封闭的导入；显式类型化前提、非空见证与五点
`## ModelAssumptions` 文档；物理忠实性与真实消费链；Mathlib 标准 linter 零警告；以及完整
CI 通过并同步目录。

晋升还必须完成：

- 在 `formalization.yaml` 中登记精确的 `verified_declarations` 列表；
- 在 `catalog/semantic_metadata.yaml` 中补齐元数据（`derivation_depth`、`primary_theorem`、
  `reference`、`rationale`、`caveats_en`）；
- 在 `docs/SEMANTIC_AUDIT.md` 中追加锚定于不可变提交的审计记录，两位独立审计员来自与作者
  模型族不相交的两个不同模型族，且 `record_id` 与 caveats 同步镜像到
  `catalog/semantic_metadata.yaml`；
- 重新生成 `catalog/ai_index.json` 与 blueprint 源文件，并更新领域汇总模块
  （`Chemlib/<Domain>/All.lean`）与 `scripts/Chemlib/LintAll.lean`。

### 4.2 核心类型类

新的以载体参数化的类型类（例如 `v0.31.0` 中作为第十三、十四个核心类型类的
`DynamicalFlowSystem` 与 `MolecularStructureSystem`）只有在满足以下条件时才能晋升：

- 在独立的 `*Class` 或接口模块中声明类型类及其通用定理，并提供至少一个具名载体实例；
- 在 `scripts/architecture_metrics.py` 的 `CLASSES` 中登记该类及其实例数与通用定理数，
  并提升版本化阈值检查（`--check-v031` 及其后续版本）；
- 在 [`API_MAP.md`](API_MAP.md) 与 [`zh-CN/API_MAP.md`](zh-CN/API_MAP.md) 中记录该类型类、
  其载体数据与实例；
- 在 `ChemlibTest/` 中增加回归检查，通过至少一个实例与一条通用定理使用该类型类。

### 4.3 策略与属性

新的策略或化简属性（例如 `v0.31.0` 中作为 `elab`/`TacticM` 判定过程的 `chemlib_crn`、
`chemlib_maxwell`、`chemlib_convert` 与 `chemlib_interval`）只有在满足以下条件时才能晋升：

- 以稳定的语法名注册，并在 `ChemlibTest/` 中具备独立的正面与负面守卫（`fail_if_success`）
  测试，适用时另含库内证明（`v0.31.0` 中四种策略均部署在真实 `Chemlib/` 定理中，并在
  `ChemlibTest/V31TacticsCRN.lean`、`ChemlibTest/V31TacticsMaxwell.lean` 与
  `ChemlibTest/V31TacticsUnits.lean` 中具备独立测试）；
- 列在 [`API_MAP.md`](API_MAP.md) 及其中文镜像的策略章节中；
- 由 `ChemlibTest/` 中专门的回归套件覆盖（`v0.31.0` 对应
  `ChemlibTest/V31TacticsCRN.lean`、`ChemlibTest/V31TacticsMaxwell.lean` 与
  `ChemlibTest/V31TacticsUnits.lean`）；
- 计入架构指标的化学策略模块数与化学化简规则数。

### 4.4 目录条目退役

退役是一项显式且受审计的操作：退役条目获得最后一条 `retired_entry` 审计记录，其
`retired_into` 目标必须是退役之后重新审计过的有效目录条目，且退役条目的每条声明按命名空间
替换后都映射到目标条目的某条声明。退役记录携带空声明集与空受监视文件集；其历史仍保留在
仅追加的审计台账中。

## 5. 发布检查清单

每次改变公共接口的发布均以 `LEAN_NUM_THREADS=1` 运行：

```bash
lake build
lake lint
lake exe module-system
python3 -B scripts/check_repo.py
python3 -B scripts/docs_build.py --check
python3 -B scripts/build_blueprint.py --check
python3 -B scripts/export_ai_index.py --check
python3 -B scripts/architecture_metrics.py --check-v031
python3 -B scripts/self_test_ci.py
bash scripts/check_examples.sh
```

发布必须报告 **100%** 审计覆盖且无 `stale` 条目，保持第 3 节的零回归契约，更新
[`CHANGELOG.md`](../CHANGELOG.md)，并保持中英文文档镜像一致。
