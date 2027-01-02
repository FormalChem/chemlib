# chemlib

[![Release](https://img.shields.io/badge/release-v0.39.0-blue)](CHANGELOG.md)
[![Lean](https://img.shields.io/badge/Lean-4.37.1-purple)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache--2.0-green)](LICENSE)
[![Audit](https://img.shields.io/badge/audit-462%2F462%20fresh-brightgreen)](docs/zh-CN/SEMANTIC_AUDIT.md)

**经严格审计、机器可核验的 Lean 4 化学核心库。**

`chemlib` 是 FormalChem 项目稳定、向下封闭的基础层：一组覆盖理论化学、物理化学、计算化学与
数学化学的精选定义与定理。全部声明均经 Lean 内核核验，不含 `sorry` 与额外公理，并经过独立
双盲语义审查。它构建于 `mathlib` 之上，向下不依赖任何其他库，在 Lean 生态中与 `mathlib4`、
`batteries`、`physlib` 处于同一层次：一个下游可直接 `import` 并信赖的基础库。

[API 文档](https://formalchem.github.io/chemlib/) · [Blueprint 与依赖图](blueprint/README.md) · [在线 Blueprint](https://formalchem.github.io/chemlib/blueprint/) · [FormalChem 门户](https://formalchem.github.io/) · [更新日志](CHANGELOG.md) · [English](README.md) · Apache-2.0 · Lean 4.37.1

## 安装与快速开始

在 `lakefile.toml` 中加入 `chemlib`：

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.39.0"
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
| Lean 4 文件 | `Chemlib/` 下 **504** 个（**482** 个非聚合模块 + **22** 个领域 `All.lean` 聚合入口）加根模块 `Chemlib.lean`，共 **505** 个已编译模块 |
| 目录条目 | **462** 条 proved（**9,376** 条登记定理；`formalization.yaml` 中 **4** 条 `retired_entries`，审计台账累计 **13** 条历史退役记录） |
| 已审声明 | **9,403** 条（9,376 条目录定理 + 27 条共享 `Foundations.Premises` 声明） |
| 语义审计结论 | **272** 条 `verified_faithful`（58.9%）、**190** 条 `verified_with_caveats`（41.1%）、**0** 条 `stale` |
| 内核定理 / 见证 | **11,857** 条内核定理加 **108** 条独立 `*_nonempty` 见证（中位证明长度 **4** 行，`<= 2` 行占比 **29.08%**） |
| 带见证的前提结构体 | **121** 个 |
| `sorry`、额外公理、超过 800 行的文件 | **0**、**0**、**0** |
| 裸 `import Mathlib.Tactic` 行、无 `Premises` 的领域裸常量模块 | **0**、**0** |

- **核心接口**：十一个内核准入的以载体参数化的类型类统一化学模型族：`ChemicalMixture`、
  `ThermodynamicPhase`、`ReactionNetworkSystem`、`QuantumHamiltonianSystem`、`EquationOfState`、
  `CanonicalEnsemble`、`ActivatedRateLaw`、`AdsorptionIsotherm`、`StoichiometricSystem`、
  `LinearTransportLaw` 与 `ReversibleInterface`。每个类固定一类模型的最小载体数据，一次性证明
  通用定理，并由具名载体实例继承全部通用结果。准入经由 Lean 内核 `Expr.getUsedConstants`
  依赖图核验：每个类至少有三个不同的非平凡数据载体（实测 7–22 个）与至少两个外部证明项消费
  模块（实测 9–44 个）。原 `DynamicalFlowSystem`、`MolecularStructureSystem` 与
  `LinearFluxLaw` 接口现为普通结构体（`DynamicalFlow`、`MolecularStructure`、`LinearFluxLaw`）。
- **共享前提**：[`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  通过 **13** 个前提结构体（**27** 条已审共享声明）记录物理状态假设（正温度、压力、体积、
  物质的量、浓度与活度，以及流体态与溶液态）；全库共声明 **121** 个带见证的前提结构体。
- **量纲化量**：`Chemlib.Foundations.Units` 定义以七元 `Fintype BaseDimension` 上有理 SI 量纲为
  索引的 `Quantity d`、精确基本常量、单位标度、有理 `qpow` 与无量纲 `rpow` 幂，以及无量纲量的
  `exp`/`log`；`Chemlib.Foundations.UnitSystems` 提供 `UnitScale`、`dimScale`、`toUnits`/`ofUnits`、
  `reactionQuotient` 与 `HasQuantityDerivAt`；`Chemlib.Foundations.QuantityBridge` 提供十个
  `Premises.*.toQuantity` 投影与无量纲读数不变性引理。`Chemlib.Meta` 提供 `dim_eq`、`dim_check`、
  `unit_convert`、`chemlib_simp`、`positivity` 与 `fun_prop` 扩展。完整量纲代数、语义覆盖账目与
  `chemlib-physlib-bridge` 互操作架构见 [`docs/DIMENSIONAL_COVERAGE.md`](docs/DIMENSIONAL_COVERAGE.md)。
- **跨领域抽象与自动化**：`Chemlib.Foundations` 新增九个低层抽象模块（`LegendreDuality`、
  `ConjugatePotential`、`ExtensiveHomogeneity`、`OnsagerResponse`、`ReversibleGenerator`、
  `RitzVariational`、`EntropyVariational`、`DissipativeChannel`、`FluxContinuity`），
  `Chemlib.Bridges` 新增六个实质性实例化模块（`LegendreMaxwellBridge`、`EulerGibbsDuhemBridge`、
  `ResponseSpectrumBridge`、`VariationalBridge`、`DissipativeChannelBridge`、
  `FluxContinuityBridge`）。可选启用的 `Chemlib.Meta` 自动化新增 `PositivityPremises` 中十五个
  低层 `@[positivity]` 扩展（经 `Chemlib.Meta.Basic` 导入，传递覆盖 **431** 个模块）、
  `PositivityClasses` 中十个类型类投影 `@[positivity]` 扩展、`GcongrClasses` 中二十条 `@[gcongr]`
  规则、`FunPropClasses` 中十一条 `@[fun_prop]` 规则，以及 `chemlib_legendre_simp`、
  `chemlib_euler_simp`、`chemlib_balance_simp` 与 `chemlib_variational_simp` 属性集合和
  `chemlib_legendre`、`chemlib_euler`、`chemlib_dissip`、`chemlib_balance`、
  `chemlib_abstraction_simp` 策略，且不改变全局 `@[simp]` 集合。
- **连续统量子化学与动力学**：17 个纯 Mathlib `v4.37.1` 的 `Chemlib.QuantumChemistry/Continuum`
  模块移植了 47 条零 `TauCeti` 的 `FormalChem-PDE` 契约：`ClosedSemiboundedForm`（闭合半有界
  二次型与 Friedrichs 伴随自伴算子）、`ManyBodyConfig`、`ManyBodySobolevH1`、
  `ManyBodyAntisymmetric`、`ManyBodySobolevL6`、`CoulombHardy3D`、`ManyBodyQuadraticForm`、
  `ManyBodyHamiltonian`、`EssentialSpectrumWeyl`（Weyl 奇异序列本质谱、弱紧扰动不变性与显式
  `ℓ²(ℕ)` 见证）、`InfiniteMinMax`、`OperatorSpectralBridge`、`AbstractTwoStateHK`、
  `HohenbergKohnContinuum`（在显式 `HasUniqueContinuation` 假设下 UCP-conditional 的唯一性）、
  `DualPairingFenchel`、`LevyLiebFunctional`、`FermionicRepresentability`（构造性 Coleman 系综
  与显式 Harriman 轨道）与 `HellmannFeynmanVirial`。4 个 `Chemlib.Dynamics/Continuum` 模块新增
  `C0Semigroup`、`HeatKernelSemigroup`、`SpectralGapConvergence` 与 `SmoluchowskiEntropy`。全部
  21 个模块仅导入 Mathlib 与既有 `Chemlib` 模块，零额外依赖且零 `TauCeti` 导入。21 条连续统
  目录条目共覆盖 **24** 个 `.lean` 文件：**20** 个位于 `Chemlib/QuantumChemistry/Continuum`
  （上述 17 个模块加三个辅助拆分模块 `ManyBodyQuadraticFormCore`、
  `HohenbergKohnContinuumHelpers` 与 `HohenbergKohnPairing`），**4** 个位于
  `Chemlib/Dynamics/Continuum`。在 `v0.39.0` 中，`LevyLiebFunctional` 在凸有效定义域
  `liebEffectiveDomain` 上证明 `liebFunctional_convex` 与 `liebFunctional_weak_lsc`，
  `L2As`/`H1As` 改为继承 Mathlib Hilbert 结构的 `def` 包装。
- **领域**：全部 **22** 个领域目录均提供 `All` 聚合入口；`import Chemlib` 重新导出全部 22 个
  汇总模块（其中经 `Bridges` 汇总模块包含 `Chemlib.Bridges.DimensionalLaws`）。证明自动化包括 `dim_eq`、`chemlib_simp`、
  `positivity` 与 `fun_prop` 扩展、`chemlib_auto`，以及化学策略栈
  （`Chemlib.Meta.DomainSimpSets`、`Chemlib.Meta.Basic`、`StoichTactics`、`ThermoTactics`、
  `UnitConvertTactics`、`MaxwellTactics`、`CRNTactics`、`PotentialTactics`、`ResponseTactics`、
  `BalanceTactics`、`AbstractionSimpSets`）提供的 `chemlib_pos`、`chemlib_units`、
  `chemlib_simp_all`、`chemlib_stoich`、`chemlib_thermo`、`chemlib_convert`、`chemlib_bound`、
  `dim_check`、`unit_convert`、`chemlib_maxwell`、`chemlib_crn`、`chemlib_interval`、
  `chemlib_legendre`、`chemlib_euler`、`chemlib_dissip`、`chemlib_balance` 与
  `chemlib_abstraction_simp`。其中
  `chemlib_crn`、`chemlib_maxwell`、
  `chemlib_convert` 与 `chemlib_interval` 是部署在真实 `Chemlib/` 定理中的 `TacticM`/`MetaM`
  判定过程；`v0.37.0` 的抽象策略是 `macro_rules` 封装，`chemlib_maxwell` 消费显式的
  `ContDiffAt ℝ 2` `SliceC2` 见证，并通过 `MaxwellRelations.mixedPartials_commute` 推导混合偏导对称性。
- **架构与审计**：`Foundations` 反向领域导入为 0，传递 `MeasureTheory`/`Analysis.Fourier` 导入
  为 0；全部 **58/58** 个核心模块（**28** 个 `Foundations`、**11** 个 `Composition`、**19** 个
  `Structure`）均不依赖 `MeasureTheory` 与 `Fourier`（`CoulsonFormula` 与 `Structure.All` 为
  显式 barrel/积分例外）。`scripts/architecture_metrics.py --check` 强制全部常设闸门：基于
  Lean 内核依赖图的 **11** 个准入核心类型类、空字段载体为 0、转发桩为 0、反向导入为 0、
  叠加层为 0 与分层泄漏为 0（G10）；内核类型索引与源码/目录中零 `ModelAssumptions`（G1、G2）；
  零未获豁免的 `*Core`（G4）、`*Quantity`（G5）与 `*Instances`（G6）模块；量纲模块白名单（G7）；
  同文件命名空间重开为零（G8）；以及每个非聚合模块恰有一个 `## Physical Scope` 标题
  （G11，**482/482**）。`scripts/self_test_ci.py` 为这些闸门、版本一致性、linter 绕过模式、
  分片摘要与 API 基线检查运行确定性负向 fixture。全部 **462** 条目录条目均具备
  `v4.37.1` 之后的最新独立双盲审计（**272** 条 `verified_faithful`、**190** 条
  `verified_with_caveats`、**0** 条 `stale`），且 **0 / 462** 条有效条目依赖结转基线记录；
  17 条条目（14 条连续统条目与 3 条 Onsager 响应条目）已在
  `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` 处为 `v0.39.0` 重新锚定，21 条新增连续统量子
  化学与动力学条目已为 `v0.38.0` 完成双盲审计，22 条新增抽象与自动化条目已在
  `64ddbc94c44fd4bf22560809104e6a245adfe9eb` 处为 `v0.37.0` 完成双盲审计（392 条条目在
  同提交处刷新锚点），11 条量纲单位互操作条目已在
  `73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8` 处为 `v0.36.0` 重新完成双盲审计；被取代的
  台账记录按时间顺序保存在 `docs/audit_archive/` 下的八个归档分片中（每个小于 2 MB）。
  `scripts/api_compat.py` 强制公共 API 基线（`catalog/api_baseline.json.gz`，已标记为
  `v0.39.0`：**18,110** 条公共声明与 **146** 个公共全局 `@[simp]` FQN），并在基线缺失、
  `global_simp_declarations` 缺失或基线记录的全局 `@[simp]` 条目被删除时失效关闭；
  `v0.39.0` 树共暴露 **18,110** 条公共声明（内核类型索引 **24,434** 条声明）与 **146**
  个公共全局 `@[simp]` FQN（相对 `v0.34.0` 基线 **16,838** 条声明 **0** 条删除、**0** 条
  变更、**1,272** 条新增；此前正则计数的 **147** 包含
  `Chemlib/Structure/SachsTheorem/Basic.lean:159` 的一条 `private` 定理）。`v0.34.0`
  将工具链升级至 Lean `v4.37.1`（Mathlib `v4.37.1`），移除遗留的 `Chemlib/Megatheorems/`
  层，并在全部 **482** 个非聚合模块中统一 `## Physical Scope` 标题。这是 pre-`v1.0.0`
  候选版本：`v1.0.0` 冻结前仍需领域化学家的人工审查。
- **理论化学结果**：库中证明了无界自伴哈密顿量及其完整的 Kato–Rellich 相对有界扰动界、
  按扇区索引的 `QuantumHamiltonianSystem` 电离隙、径向 Coulomb Hardy 与相对界、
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
  连续统模块新增闭合半有界二次型与 Friedrichs 算子、多体 Sobolev 与 Coulomb Hardy 界、奇异
  Weyl 序列本质谱、连续统 Hohenberg–Kohn 稳定性（UCP-conditional）、Levy–Lieb 与 Lieb 密度
  泛函、Coleman/Harriman 可表示性、Hellmann–Feynman/维里恒等式、压缩半群、热核估计、谱隙
  衰减与 Smoluchowski 熵耗散。

## 文档与验证

- **在线 API 文档**：[https://formalchem.github.io/chemlib/](https://formalchem.github.io/chemlib/)。
- [`docs/API_MAP.md`](docs/API_MAP.md)（[中文](docs/zh-CN/API_MAP.md)）——导入入口、核心类型类、
  SI 单位、策略、领域目录与教程。
- [`docs/API_EVOLUTION.md`](docs/API_EVOLUTION.md)
  （[中文](docs/zh-CN/API_EVOLUTION.md)）——pre-1.0 锁步破坏性变更与审计政策、发布验证契约与
  晋升规则。
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)
  （[中文](docs/zh-CN/ASSUMPTION_LEDGER.md)）——每个前提结构体及其非空见证。
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
  （[中文](docs/zh-CN/SEMANTIC_AUDIT.md)）——独立双盲审计台账，含结论、注意事项与受监视文件。
- [`docs/DIMENSIONAL_COVERAGE.md`](docs/DIMENSIONAL_COVERAGE.md) —— 七维 SI/ISQ 量纲代数、
  语义覆盖账目与 `chemlib-physlib-bridge` 互操作架构。
- [`Examples/`](Examples/)——14 个可编译的端到端教程；[`ChemlibTest/`](ChemlibTest/)——公共 API 回归检查（含 `Automation`、`ChemTactics`、`CoreAPIRegression`、`ElectroSurfaceAPIs`、`FoundationsBridgesAPIs`、`PolymerBioMaterialsAPIs`、`QuantumStatMechAPIs`、`TacticsCRN`、`TacticsCore`、`TacticsMaxwell`、`TacticsUnits`、`ThermoKineticsAPIs`、`Typeclasses`、`UnitsAndPremises`、`UnitsInteropV36`、`AbstractionsBalance`、`AbstractionsPotential`、`AbstractionsResponse`、`AbstractionsVariational`、`AutomationDensity`、`ContinuumDFT`、`ContinuumManyBody`、`ContinuumSemigroups` 与 `ContinuumSpectrum`）；[在线 Blueprint 门户](https://formalchem.github.io/chemlib/blueprint/)；[`CHANGELOG.md`](CHANGELOG.md)——发布历史。

在本地验证检出：

```bash
lake build                         # 编译全库（严格警告在 CI 中强制）
lake lint                          # 经 Chemlib.LintAll 运行 batteries/runLinter
lake test                          # 运行 ChemlibTest 可执行测试驱动
lake exe module-system             # 校验全部 505 个已编译模块的 Lean 4.37 module 数据
python3 -B scripts/check_repo.py   # 目录、审计锚点、源码规范、公理与公共规范检查
```

`check_repo.py` 依托本地 Git 历史独立运行。其他检查：
`python3 -B scripts/docs_build.py --check`、`python3 -B scripts/export_ai_index.py --check`、
`python3 -B scripts/build_blueprint.py --check`、`python3 -B scripts/architecture_metrics.py --check`、
`python3 -B scripts/self_test_ci.py`、`python3 -B scripts/api_compat.py --mode report`、
`bash scripts/check_examples.sh` 与 `bash scripts/check_tests.sh`。
`python3 -B scripts/search_theorems.py --query <text>` 与 `--type <pattern>` 可在不构建 Lean
的情况下从命令行检索已索引目录与纯 AST 声明类型索引。

## 生态、贡献与引用

| 仓库 | 定位 |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 经严格审计的 `mathlib` 级核心库（本仓库） |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 构建于 `chemlib` 之上的开放研究与孵化平台 |
| [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | 研究产物与实验记录 |

贡献规则、晋升标准与审查要求见 [`CONTRIBUTING.md`](CONTRIBUTING.md)、
[`GOVERNANCE.md`](GOVERNANCE.md)、[`DECISION_MAKING.md`](DECISION_MAKING.md) 与 [`SECURITY.md`](SECURITY.md)。

若在研究中使用了 `chemlib`，请参照 [`CITATION.cff`](CITATION.cff) 引用：

```bibtex
@software{chemlib,
  title = {chemlib: A Strictly Audited, Machine-Checked Core Library of Chemistry in Lean 4},
  author = {Hu, Keqin and {FormalChem Contributors}},
  version = {0.39.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

本项目采用 Apache-2.0 许可，详见 [`LICENSE`](LICENSE)。
