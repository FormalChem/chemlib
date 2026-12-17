# chemlib

**经严格审计、机器可核验的 Lean 4 化学核心库。**

`chemlib` 是 FormalChem 项目稳定、向下封闭的基础层：一组精简、可复用的定义与定理，覆盖
理论化学、物理化学、计算化学与数学化学。全部 136 条目录条目（2,540 条登记定理）及共享基础设施模块
`Chemlib.Foundations.Premises`（12 条声明）均经 Lean 内核核验，并覆盖独立双盲语义忠实性审查。
它构建于 `mathlib` 之上，向下不依赖任何其他库。其定位对标 Lean 生态中的 `mathlib4`，
与 `CSLib`、`Physlib` 并列：一个下游可直接 `import` 并信赖的精选层。

构建在 `chemlib` 之上、面向开放高吞吐的研究与孵化平台位于另一个仓库
[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)，详见下文
[两仓架构](#两仓架构)。

---

## 本次发布内容（`v0.7.0`）

下列每项数据均可在干净检出上按 [构建与验证](#构建与验证) 的命令复现，均非预测值。

- **146 个经严格审计的 Lean 4 模块**，覆盖 **21 个科学域**。
- **136 条 proved 目录条目**，登记于 [`formalization.yaml`](formalization.yaml)，
  另加共享基础设施模块 `Chemlib.Foundations.Premises`。
- **零 `sorry`、零额外公理**：除 Lean/`mathlib` 的三条标准公理
  `[propext, Classical.choice, Quot.sound]` 外无任何公理，由
  [`scripts/verify_axioms.sh`](scripts/verify_axioms.sh) 逐声明核验。
- 在 `weak.linter.mathlibStandardSet = true` 与 `warningAsError = true` 下构建 **零警告**。
- 在 `lake lint`（`batteries/runLinter`，经单入口 `Chemlib.LintAll` 驱动）下 **零诊断**。
- **带量纲的量与自动化**：`Quantity d` 具备 `AddCommGroup`、`Module ℝ`、`LinearOrder` 与
  `IsOrderedAddMonoid` 实例；`Chemlib.Meta.Attributes` 提供 `@[chemlib_dim]`、`@[chemlib_simp]`
  属性与有理量纲等式的 `dim_eq` 战术；`Chemlib.Meta.Positivity` 将 Mathlib 的 `@[positivity]`
  扩展至核心化学常数与表达式；`HenryLaw`、`ButlerVolmer` 与 `NernstEquation` 导出
  `@[simp]` 与 `@[gcongr]` 引理。
- **100% 双盲语义审计覆盖**：全部 136 条目录条目（2,540 条登记定理）加上 `Foundations.Premises`
  基础设施模块（12 条声明），均在 [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)
  （英文版 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）中持有当前、独立异构的双盲审查记录，
  零未决 `needs_revision`、零 `stale` 漂移；每条记录均直接链接至固定版本上游完整评审正文与适用边界说明
  （[`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/zh-CN/SEMANTIC_AUDIT.md)）。

物理理想化从不隐藏于散文：每个承载前提的结构体都附同文件非空见证与五点 `## ModelAssumptions`
文档串，汇编于 [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)。

工具链：Lean `v4.36.0`，`mathlib` 锁定于标签 `v4.36.0`。全部依赖版本锁定在
[`lake-manifest.json`](lake-manifest.json)。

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
| **锁定版本** | `rev = "v0.7.0"` |
| **Reservoir scope（未来）** | 一旦 `@FormalChem/chemlib` 被收录，`scope = "FormalChem"` 亦可解析 |

> Reservoir 每日爬虫会收录满足以下条件的仓库：公开、非 fork、OSI 许可、根目录含
> `lakefile.toml` 与 `lake-manifest.json`、且 GitHub stars ≥ 2。标签发布与下游使用不等待收录
> ——在 [`@FormalChem/chemlib`](https://reservoir.lean-lang.org/packages/@FormalChem/chemlib)
> 页面上线前，统一按 Git URL 与标签固定。

### 最小 `lakefile.toml`

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.7.0"

[[lean_lib]]
name = "MyProject"
```

待 `@FormalChem/chemlib` 被 Reservoir 收录后，依赖可改写为：

```toml
[[require]]
name = "chemlib"
scope = "FormalChem"
version = "0.7.0"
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

---

## 构建与验证

```bash
git clone https://github.com/FormalChem/chemlib.git
cd chemlib
lake exe cache get                 # 拉取 mathlib 预构建 oleans
lake build                         # 构建 146 个 Chemlib 模块，零警告
lake lint                          # 经 Chemlib.LintAll 驱动 batteries/runLinter，零诊断

# 完整仓库校验、公理画像、迁移回放、前提台账与 CI 故障注入自检：
python3 -B -m pip install pyyaml
git clone https://github.com/FormalChem/FormalChem.git .lake/origin
python3 -B scripts/check_repo.py   # 导入闭包、公理画像、目录与 0-stale 审计回放校验
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py
```

`check_repo.py` 需要基于完整 Git 历史的 `FormalChem/FormalChem` 检出回放 `v0.5.0` 迁移记录
（自动读取 `.lake/origin`、相邻目录 `../FormalChem` 或环境变量 `FORMALCHEM_ORIGIN`）。
`lake build` 仅编译默认目标 `Chemlib`。`lake lint` 驱动经单入口 `Chemlib.LintAll`
（`scripts/Chemlib/LintAll.lean`）运行 `batteries/runLinter`，该入口对全部 146 个模块恰好
各导入一次；`check_repo.py` 强校验该入口精确覆盖每个模块，零遗漏、零多余、零跨层导入。
辅助库 `ChemlibLint` 不在 `defaultTargets` 中，故 `chemlib` 的下游消费者零额外构建开销。

---

## 治理与透明度

- [`GOVERNANCE.md`](GOVERNANCE.md) —— 角色、所有权与进入核心库的七项晋升标准。
- [`DECISION_MAKING.md`](DECISION_MAKING.md) —— 决策分层、API 稳定性、语义化版本与公理注册表政策。
- [`CONTRIBUTING.md`](CONTRIBUTING.md) —— 如何直接贡献或从开放平台晋升。
- [`docs/zh-CN/SEMANTIC_AUDIT.md`](docs/zh-CN/SEMANTIC_AUDIT.md)（英文版 [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)）—— 机器校验的双盲审计台账（覆盖 136 条目录 / 2,540 条登记定理 + 12 条 `Foundations.Premises` 声明），并逐条链接至上游固定版本完整适用边界说明（[`FormalChem/FormalChem@2bba3ddb`](https://github.com/FormalChem/FormalChem/blob/2bba3ddb9f57c41160c17241b1bb4ba2137c9399/docs/zh-CN/SEMANTIC_AUDIT.md)）。
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) —— 含非空见证的物理前提台账。

## 许可证

Apache-2.0，见 [`LICENSE`](LICENSE)。若在研究中使用 `chemlib`，请按
[`CITATION.cff`](CITATION.cff) 的元数据引用。

English: [`README.md`](README.md)。
