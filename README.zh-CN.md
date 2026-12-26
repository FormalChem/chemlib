# chemlib

[![Release](https://img.shields.io/badge/release-v0.31.0-blue)](CHANGELOG.md)
[![Lean](https://img.shields.io/badge/Lean-4.36.0-purple)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache--2.0-green)](LICENSE)
[![Audit](https://img.shields.io/badge/audit-424%2F424%20fresh-brightgreen)](docs/SEMANTIC_AUDIT.md)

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
rev = "v0.31.0"
```

先用 `lake exe cache get` 获取预编译的 `mathlib` oleans。预编译的 `chemlib` 产物可通过
`lake exe chemlib-cache get` 安装；[`scripts/get_cache.py`](scripts/get_cache.py)
支持从本地归档离线校验与安装。

无需构建 Lean 即可从命令行检索已索引的目录：

```bash
python3 -B scripts/search_theorems.py --query compressibilityFactor --class EquationOfState
python3 -B scripts/search_theorems.py --domain Kinetics --premise PositiveConcentration --limit 10
python3 -B scripts/search_theorems.py --type "IsSelfAdjointOp |- _ = _" --limit 5
```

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
| Lean 4 模块 | `Chemlib/` 下 **472** 个（**450** 个非聚合模块 + **22** 个领域 `All.lean` 聚合入口）加根模块 `Chemlib.lean`，共 **473** 个已编译模块 |
| 目录条目 | **424** 条 proved（**9,310** 条登记定理；另有 **5** 条已退役条目） |
| 已审声明 | **9,322** 条（9,310 条目录定理 + 12 条共享 `Foundations.Premises` 声明） |
| 语义审计结论 | **270** 条 `verified_faithful`（63.7%）、**154** 条 `verified_with_caveats`（36.3%）、**0** 条 `stale` |
| 带见证的前提结构体 | **143** 个 |
| `sorry`、额外公理、超过 800 行的文件 | **0**、**0**、**0** |
| 裸 `import Mathlib.Tactic` 行、无 `Premises` 的领域裸常量模块 | **0**、**0** |

- **核心接口**：十四个以载体参数化的类型类统一化学模型族：`ChemicalMixture`、`ThermodynamicPhase`、
  `ReactionNetworkSystem`、`QuantumHamiltonianSystem`、`QuantumHamiltonianSystemFamily`、
  `EquationOfState`、`CanonicalEnsemble`、`ActivatedRateLaw`、`AdsorptionIsotherm`、
  `StoichiometricSystem`、`LinearTransportLaw`（含 `LinearFluxLaw`）、`ReversibleInterface`、
  `DynamicalFlowSystem` 与 `MolecularStructureSystem`。每个类固定一类模型的最小载体数据，
  一次性证明通用定理，并由具名载体实例继承全部通用结果。十四个接口分组覆盖 **397** 个严格类模块，
  共提供 **687** 条通用定理，含 **263** 个实例（其中 **249** 个位于纯领域模块，另有 **13** 个
  基础底座实例、**0** 个外部适配器实例与 **0** 个空泛实例），纯领域核心类采用率 **100.00%**、
  直接消费者覆盖率 **99.20%**（**371/374** 个纯领域模块具有真实正文消费者；**0** 个非终端未消费
  模块与 **6** 个已审终端叶节点），每个接口有 **1–196** 个领域消费模块。
- **共享前提**：[`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  通过 **13** 个前提结构体记录物理状态假设（正温度、压力、体积、物质的量、浓度与活度，以及
  流体态与溶液态），出现在 **202** 个模块的公开签名中。
- **量纲化量**：`Chemlib.Foundations.Units` 定义以有理 SI 量纲为索引的 `Quantity d`、
  精确基本常量与单位标度；`dim_eq` 在 **343** 个模块中使用，**353** 个模块声明 **940** 条
  `chemlib_simp` 规则（`domain_simp_rules_total` 统计的 `chemlib_simp`、`chemlib_stoich_simp`
  与 `chemlib_thermo_simp` 规则合计 **1,003** 条，另加 `Chemlib/Meta/ChemTactics.lean` 中注册的
  **10** 条 `chemlib_maxwell_simp` 规则，四类合计 **1,013** 条）。**20/20** 个领域的 **390** 个领域模块
  在公开定理签名中使用 `Quantity`——占 **410** 个领域模块的 **95.1%**（`Quantity` 模块合计
  **403** 个），领域 `Quantity` 覆盖率达到 **100%**。
- **领域**：全部 **22** 个领域目录均提供 `All` 聚合入口；`import Chemlib` 重新导出全部 22 个
  汇总模块以及 `Chemlib.Foundations.DimensionalLaws`。证明自动化包括 `dim_eq`、`chemlib_simp`、
  `positivity` 与 `fun_prop` 扩展、`chemlib_auto`，以及化学策略栈
  （`Chemlib.Meta.DomainSimpSets`、`ChemTacticsCore`、`StoichTactics`、`ThermoTactics`、
  `UnitConvertTactics`、`MaxwellTactics`、`CRNTactics`）提供的 `chemlib_pos`、`chemlib_units`、
  `chemlib_simp_all`、`chemlib_stoich`、`chemlib_thermo`、`chemlib_convert`、`chemlib_bound`、
  `chemlib_maxwell`、`chemlib_crn` 与 `chemlib_interval`，已覆盖 **334** 个非 `Meta` 模块。
  其中 `chemlib_crn`（**22** 条定理 / **11** 个模块）、`chemlib_maxwell`（**22** / **10**）、
  `chemlib_convert`（**23** / **11**）与 `chemlib_interval`（**21** / **10**）是部署在真实
  `Chemlib/` 定理中的 `TacticM`/`MetaM` 判定过程。
- **理论化学结果**：库中证明了无界自伴哈密顿量及其完整的 Kato–Rellich 相对有界扰动界、
  按扇区变化的 `QuantumHamiltonianSystemFamily` 电离隙、径向 Coulomb Hardy 与相对界、
  有限基 Hartree–Fock 存在性、分子波函数的正交对称作用、含精确核电荷 `Z` 的氢原子径向能谱、
  一维与多维有限程晶格热力学极限与立方剖分、二维 Peierls 轮廓与方格 Ising DLR 共存、
  亏格零定理与有向 Kirchhoff 矩阵树平稳律、实指数与负指数 `ReactionNetworkR` 动力学、
  Carathéodory 积分轨线与正不变性、反应–扩散耗散与 Turing 判据、尖锐一维与矩形盒 Neumann
  Poincaré 不等式、m 步单环催化周转、NRTL/Wilson/TPD 过量 Gibbs 相平衡、无约束 EC/VH/VT
  Tafel 观测器、任意维力与力矩等变性，以及特征零域上的幂零耦合簇 BCH 相似变换，欧氏空间
  `H²(ℝ^d)` 上自由 Laplacian 的自伴性、三维 Coulomb 哈密顿量 `−Δ − Z/|x|` 在 `H²(ℝ³)` 上的
  Kato（1951）无条件自伴性、三维分子点群与费米子 `L²(ℝ^{3N})` 不变性、Picard–Lindelöf
  局部/整体正不变质量作用流与前向半流 LaSalle 不变性、加权实 `H¹(ℝ^d)` Lax–Milgram 弱反应–扩散
  估计与隐式 Euler 耗散，以及 Carathéodory `≤ n` 相 Gibbs 下凸包与约化空间 Hahn–Banach 公切超平面。

## 文档与验证

- **在线 API 文档**：[https://formalchem.github.io/chemlib/](https://formalchem.github.io/chemlib/)。
- [`docs/API_MAP.md`](docs/API_MAP.md)（[中文](docs/zh-CN/API_MAP.md)）——导入入口、核心类型类、
  SI 单位、策略、领域目录与教程。
- [`docs/API_EVOLUTION.md`](docs/API_EVOLUTION.md)
  （[中文](docs/zh-CN/API_EVOLUTION.md)）——`@[deprecated]` API 生命周期、零回归兼容契约与晋升规则。
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)
  （[中文](docs/zh-CN/ASSUMPTION_LEDGER.md)）——每个前提结构体及其非空见证。
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
  （[中文](docs/zh-CN/SEMANTIC_AUDIT.md)）——独立双盲审计台账，含结论、注意事项与受监视文件。
- [`Examples/`](Examples/)——14 个可编译的端到端教程；[`ChemlibTest/`](ChemlibTest/)——公共 API 回归检查（含 `ChemTactics`、`V28NewAPIs`、`V29NewAPIs`、`V30NewAPIs`、`V30Tactics`、`V31TacticsCRN`、`V31TacticsMaxwell` 与 `V31TacticsUnits`）；[在线 Blueprint 门户](https://formalchem.github.io/chemlib/blueprint/)；[`CHANGELOG.md`](CHANGELOG.md)——发布历史。

在本地验证检出：

```bash
lake build                         # 以警告即错误模式编译全库
lake lint                          # 经 Chemlib.LintAll 运行 batteries/runLinter
lake exe module-system             # 校验全部 473 个已编译模块的 Lean 4.36 module 数据
python3 -B scripts/check_repo.py   # 目录、审计锚点、源码规范、公理与公共规范检查
```

`check_repo.py` 依托本地 Git 历史独立运行。其他检查：
`python3 -B scripts/docs_build.py --check`、`python3 -B scripts/export_ai_index.py --check`、
`python3 -B scripts/build_blueprint.py --check`、`python3 -B scripts/architecture_metrics.py --check-v031`、
`python3 -B scripts/self_test_ci.py` 与 `bash scripts/check_examples.sh`。
`python3 -B scripts/search_theorems.py --query <text>` 与 `--type <pattern>` 可在不构建 Lean
的情况下从命令行检索已索引目录与纯 AST 声明类型索引。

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
  version = {0.31.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

本项目采用 Apache-2.0 许可，详见 [`LICENSE`](LICENSE)。
