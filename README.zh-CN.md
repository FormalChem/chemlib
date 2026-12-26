# chemlib

**经严格审计、机器可核验的 Lean 4 化学核心库。**

`chemlib` 是 FormalChem 项目稳定、向下封闭的基础层：一组覆盖理论化学、物理化学、计算化学与
数学化学的精选定义与定理。全部声明均经 Lean 内核核验，不含 `sorry` 与额外公理，并经过独立
双盲语义审查。它构建于 `mathlib` 之上，向下不依赖任何其他库，在 Lean 生态中与 `mathlib4`、
`batteries`、`physlib` 处于同一层次：一个下游可直接 `import` 并信赖的基础库。

[API 文档](https://formalchem.github.io/chemlib/) · [Blueprint 与依赖图](blueprint/README.md) · [在线 Blueprint](https://formalchem.github.io/chemlib/blueprint/) · [FormalChem 门户](https://formalchem.github.io/) · [更新日志](CHANGELOG.md) · [English](README.md) · Apache-2.0 · Lean 4.36.0

## 安装与快速开始

在 `lakefile.toml` 中加入 `chemlib`：

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.29.0"
```

先用 `lake exe cache get` 获取预编译的 `mathlib` oleans。预编译的 `chemlib` 产物可通过
`lake exe chemlib-cache get` 安装；[`scripts/get_cache.py`](scripts/get_cache.py)
支持从本地归档离线校验与安装。

```lean
import Chemlib.Thermodynamics.EquationOfStateInterface
import Chemlib.SurfaceAndCatalysis.IsothermInterface
import Chemlib.Foundations.Premises
import Chemlib.Foundations.Units

open Chemlib.Foundations.Units
open Chemlib.Foundations.Premises
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass

-- 带量纲的 SI 常量具有机器核验的正性。
example : 0 < gasConstant.value := gasConstant_pos

-- 每个状态方程都继承通用压缩因子定律。
example {α : Type*} [EquationOfState α] (m : α) (t : PositiveTemperature)
    (v : PositiveVolume) (hv : EquationOfState.minVolume m < v.V)
    (hp : 0 < EquationOfState.pressure m t.T v.V) :
    0 < compressibilityFactor m t.T v.V :=
  compressibilityFactor_pos_of_positivePressure m t v hv hp

-- 每个吸附等温线都继承通用覆盖度界。
example {α : Type*} [AdsorptionIsotherm α] (m : α) (q : PositivePressure) :
    AdsorptionIsotherm.coverage m q.P ∈ Set.Icc (0 : ℝ) 1 :=
  coverage_mem_Icc_of_positivePressure m q
```

## 库概览

| 指标 | 数值 |
|---|---:|
| Lean 4 模块 | `Chemlib/` 下 **436** 个（**414** 个非聚合模块 + **22** 个领域 `All.lean` 聚合入口）加根模块 `Chemlib.lean`，共 **437** 个已编译模块 |
| 目录条目 | **401** 条 proved（**8,123** 条登记定理；另有 **5** 条已退役条目） |
| 已审声明 | **8,135** 条（8,123 条目录定理 + 12 条共享 `Foundations.Premises` 声明） |
| 语义审计结论 | **278** 条 `verified_faithful`（69.3%）、**123** 条 `verified_with_caveats`（30.7%）、**0** 条 `stale` |
| 带见证的前提结构体 | **143** 个 |
| `sorry`、额外公理、超过 800 行的文件 | **0**、**0**、**0** |
| 裸 `import Mathlib.Tactic` 行、无 `Premises` 的领域裸常量模块 | **0**、**0** |

- **核心接口**：十一个以载体参数化的类型类统一化学模型族：`ChemicalMixture`、`ThermodynamicPhase`、
  `ReactionNetworkSystem`、`QuantumHamiltonianSystem`、`EquationOfState`、`CanonicalEnsemble`、
  `ActivatedRateLaw`、`AdsorptionIsotherm`、`StoichiometricSystem`、`LinearTransportLaw`
  （含 `LinearFluxLaw`）与 `ReversibleInterface`。每个类固定一类模型的最小载体数据，一次性证明通用
  定理，并由具名载体实例继承全部通用结果。十一个接口分组覆盖 **169** 个严格类模块，共提供
  **447** 条通用定理，每个接口有 **10–131** 个领域消费模块。
- **共享前提**：[`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  记录物理状态假设（正温度、压力、体积、物质的量、浓度与活度，以及流体态与溶液态），
  出现在 **184** 个模块的公开签名中。
- **量纲化量**：`Chemlib.Foundations.Units` 定义以有理 SI 量纲为索引的 `Quantity d`、
  精确基本常量与单位标度；`dim_eq` 在 **298** 个模块中使用，**309** 个模块声明 **736** 条
  `chemlib_simp` 规则（化学化简规则合计 **799** 条）。**20/20** 个领域的 **355** 个领域模块
  在公开定理签名中使用 `Quantity`——占 **378** 个领域模块的 **93.9%**（`Quantity` 模块合计
  **366** 个）。
- **领域**：全部 **22** 个领域目录均提供 `All` 聚合入口；`import Chemlib` 重新导出全部 22 个
  汇总模块以及 `Chemlib.Foundations.DimensionalLaws`。证明自动化包括 `dim_eq`、`chemlib_simp`、
  `positivity` 与 `fun_prop` 扩展、`chemlib_auto`，以及零环四层化学策略栈
  （`Chemlib.Meta.DomainSimpSets`、`ChemTacticsCore`、`StoichTactics`、`ThermoTactics`）提供的
  `chemlib_pos`、`chemlib_units`、`chemlib_simp_all`、`chemlib_stoich` 与 `chemlib_thermo`，
  已覆盖 **268** 个非 `Meta` 模块。
- **理论化学结果**：库中证明了无界自伴哈密顿量及其完整的 Kato–Rellich 相对有界扰动界、含精确
  核电荷 `Z` 的氢原子径向能谱与 `Quantity` 量纲化的里德伯–巴尔末跃迁、一维有限程晶格热力学
  极限、居里–魏斯与任意有限盒二维 Peierls 轮廓及长程序界、亏格零定理及每个正化学计量兼容类中
  正复平衡平衡点的无条件存在唯一性、Anderson–Craciun–Kurtz 乘积泊松平稳分布及其 Horn–Jackson
  大偏差率、反应–扩散耗散、Turing 判据与前向非均匀 Neumann 衰减、尖锐一维 Neumann Poincaré
  不等式，以及 SALC 投影正交性与 Laporte 宇称选律。

## 文档与验证

- **在线 API 文档**：[https://formalchem.github.io/chemlib/](https://formalchem.github.io/chemlib/)。
- [`docs/API_MAP.md`](docs/API_MAP.md)（[中文](docs/zh-CN/API_MAP.md)）——导入入口、核心类型类、
  SI 单位、策略、领域目录与教程。
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)
  （[中文](docs/zh-CN/ASSUMPTION_LEDGER.md)）——每个前提结构体及其非空见证。
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
  （[中文](docs/zh-CN/SEMANTIC_AUDIT.md)）——独立双盲审计台账，含结论、注意事项与受监视文件。
- [`Examples/`](Examples/)——14 个可编译的端到端教程；[`ChemlibTest/`](ChemlibTest/)——公共 API 回归检查（含 `ChemTactics`、`V28NewAPIs` 与 `V29NewAPIs`）；[在线 Blueprint 门户](https://formalchem.github.io/chemlib/blueprint/)；[`CHANGELOG.md`](CHANGELOG.md)——发布历史。

在本地验证检出：

```bash
lake build                         # 以警告即错误模式编译全库
lake lint                          # 经 Chemlib.LintAll 运行 batteries/runLinter
lake exe module-system             # 校验全部 437 个已编译模块的 Lean 4.36 module 数据
python3 -B scripts/check_repo.py   # 目录、审计锚点、源码规范、公理与公共规范检查
```

`check_repo.py` 依托本地 Git 历史独立运行。其他检查：
`python3 -B scripts/docs_build.py --check`、`python3 -B scripts/export_ai_index.py --check`、
`python3 -B scripts/build_blueprint.py --check`、`python3 -B scripts/architecture_metrics.py --check-v029`、
`python3 -B scripts/self_test_ci.py` 与 `bash scripts/check_examples.sh`。

## 生态、贡献与引用

| 仓库 | 定位 |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 经严格审计的 `mathlib` 级核心库（本仓库） |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 构建于 `chemlib` 之上的开放研究与孵化平台 |
| [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | 研究产物与实验记录 |

贡献规则、晋升标准与审查要求见 [`CONTRIBUTING.md`](CONTRIBUTING.md)、
[`GOVERNANCE.md`](GOVERNANCE.md) 与 [`DECISION_MAKING.md`](DECISION_MAKING.md)。

若在研究中使用了 `chemlib`，请参照 [`CITATION.cff`](CITATION.cff) 引用：

```bibtex
@software{chemlib,
  title = {chemlib: A Strictly Audited, Machine-Checked Core Library of Chemistry in Lean 4},
  author = {Hu, Keqin and {FormalChem Contributors}},
  version = {0.29.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

本项目采用 Apache-2.0 许可，详见 [`LICENSE`](LICENSE)。
