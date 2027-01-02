# 语义审计总览（`FormalChem/chemlib`）

> 英文台账：[`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)

<!-- generated:coverage:begin -->
本台账记录 `FormalChem/chemlib` 全部 **462 条 proved 目录条目**（9,376 条登记定理）及 **`Chemlib.Foundations.Premises`** 基础设施模块（27 条共享声明）的独立双盲语义审计进度。

## 覆盖摘要

- **已审目录条目**：**462 / 462（100%）**——**272** 条 `verified_faithful`、**190** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`
- **已审基础设施模块**：**1 / 1**（`Chemlib/Foundations/Premises.lean`，27 条声明，`verified_faithful`）
- **已审声明总数**：**9,403**（9,376 条目录定理 + 27 条共享基础前提声明）
<!-- generated:coverage:end -->

## 历史归档

本页是英文审计台账 [`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md) 的中文概览，不复制逐条审计记录。压缩前的完整历史与原始台账永久保存在 Git 中：

- **压缩基线**：`52b808304b6b91afc595dc761e84673a64ac48ac`（压缩前 `main`，在旧版完整审计引擎下全部通过）
- **发布标签**：`v0.19.0`（提交 `edecf69b5b6e9dc0d804b58326deafbba0a2fb1d`）
- **归档台账**：`docs/SEMANTIC_AUDIT.md` 在 `52b80830...` 处的 SHA-256 为 `90035699f3071055240b80c9bca788a104f01c7339f755c2ab3c54fa8fe64a39`
- **已移除的历史元数据**：`catalog/v05_fqn_map.json`、`catalog/v05_module_map.json`、`catalog/v05_origin_snapshot.json`、`catalog/interface_fingerprints.json`、`docs/MIGRATION_v05.md`、`.github/workflows/origin-replay.yml`，均可在 `52b80830...` 或标签 `v0.19.0` 查看
- **归档分片**：被取代的 **3,515** 条基线后台账记录按时间顺序原样保存在 `docs/audit_archive/SEMANTIC_AUDIT_001.md` 至 `SEMANTIC_AUDIT_008.md`（每个小于 2 MB，最大 1,799,862 字节），其 SHA-256 清单见英文台账末尾的 Shard Manifest。

## 审计方法

英文台账以 `SA-BASELINE-COMPACT-v1` 锚定上述压缩基线。自 `v0.34.0` 起，全部 **462** 条活动目录条目、`SA-INFRA-Premises-v8`（**27** 条共享声明）与 `SA-MIGRATION-TOOLCHAIN-v1` 均为新审计记录，**0 / 462** 条活动条目依赖结转基线记录：其中 17 条条目（14 条 Continuum 条目与 3 条 Onsager 响应条目）已在 `v0.39.0` 于 `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` 处重新锚定，`v0.38.0` 新增的其余 7 条连续统量子化学与动力学条目在受监视闭包未变时保持锚定于 `80a51fa9b5ffd2d7d7fe990b909ccec98859c5e9`（4 条：`CORE-QUANT-29/34/36/37`）与 `6eefc11c4a4f3170f64de58751e38576bb169221`（3 条：`CORE-DYN-10/11/12`，共 14 + 4 + 3 = 21 条连续统条目），7 条来自 `Foundations`/`Bridges`/`Meta` 的 `v0.37.0` 抽象与自动化条目（`M7-W14..W18`、`M7-W21..W22`）保持锚定于 `2974cfe8f72911730fc960e2d2bd5c0960ad9373`，其余条目锚定于 `64ddbc94c44fd4bf22560809104e6a245adfe9eb`（404 条）、`73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8`（16 条）与 `27760afdb75f6fd333931c757fd8c47c60dc285f`（11 条）；`v0.37.0` 的 22 条新增与 392 条锚点刷新以及 `v0.36.0` 的 11 条重新审计记录均保存在下文各节。被取代的历史工作台账记录按时间顺序保存在 `docs/audit_archive/` 分片中，其 SHA-256 由 `scripts/audit.py:load_ledger_text()` 逐分片校验，未列出的分片文件会被拒绝。每条新记录提供完整 provenance、两位来自不同模型族的独立审计员以及独立审查提交。

`scripts/audit.py` 逐条对照归档台账校验结转记录的字段与摘要，并强制校验目录覆盖、声明清单、watched_files 完整性、归档分片摘要及前向工具链迁移记录。`scripts/check_repo.py` 另行校验 `lakefile.toml` 结构契约、根模块与全部领域聚合模块的导入完整性、版本一致性以及公共文件规范。

## 信任模型与溯源披露

- **不依赖结转基线记录**：**0 / 462** 条活动目录条目与基础设施记录依赖结转基线记录；每条有效结论均来自 `v4.37.1` 后的双盲复审（17 条条目在 `v0.39.0` 于 `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` 处重新锚定，21 条连续统条目为 `v0.38.0` 完成审计，受监视闭包在 `v0.37.0` 发生变化的条目于 `64ddbc94c44fd4bf22560809104e6a245adfe9eb`、在 `v0.36.0` 发生变化的条目于 `73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8` 处刷新锚点），带有完整 provenance，且 `watched_files` 按当前传递导入图重新计算。
- **AI 审计员身份为自陈**：两位独立审计员族（`claude_sonnet_5_5` 与 `minimax_m4`）与生成模型族（`openai`）不同，并在洁净会话中审查；但审计员模型身份由各审查代理自陈，而非密码学认证。
- **`v1.0.0` 前需领域化学家人工审查**：本台账记录的是机器辅助的独立语义审查；在打标 `v1.0.0` 之前，仍需对目录进行领域化学家的人工审查。

## v0.39.0 Pre-`v1.0.0` 加固重新锚定（2027-01-02）

代码锚点：`bd4f3cc62ddffa2c32a24c86da4bfc1465716f76`（2027-01-02）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| 因 `L2As`/`H1As` 重构、有效定义域 Lieb 更新与 `NOTICE`/版权头恢复而重新锚定的连续统条目（13 条 `Chemlib.QuantumChemistry.Continuum` 条目加 `CORE-DYN-13`） | 14 | `claude_sonnet_5_5` 与 `minimax_m4` |
| 因 `ParityMatrix.E` 文档澄清而重新锚定的 Onsager 响应条目（`M7-W7-OnsagerResponse`、`M7-W9-ResponseSpectrumBridge`、`M7-W10-ResponseTactics`） | 3 | `claude_sonnet_5_5` 与 `minimax_m4` |

全部 **17** 条活动目录条目均在 `bd4f3cc62ddffa2c32a24c86da4bfc1465716f76` 处重新锚定，刷新
`watched_files` 且 `audited_declarations` 不变；结论沿用既有双盲审计，6 条条目的 caveats 作了
事实与位置更新：`CORE-QUANT-33`（UCP-conditional 唯一性陈述修正为在相差一个几乎处处常数的意义下
外势唯一，测试行号刷新为 `:147`）、`CORE-QUANT-35`（`liebFunctional_convex` 与
`liebFunctional_weak_lsc` 现证明在凸有效定义域 `liebEffectiveDomain n q` 上，由
`liebEffectiveDomain_convex` 证明定义域凸性，并由 `densityPairingFunctional_mem_liebEffectiveDomain`
对任意可表示密度给出非空见证，替代此前不可满足的全局有界性假设；`set_option` 行号引用修正为
`:384`）、`CORE-QUANT-27`（模块拆分后移除过期的未使用导入 caveat 并将行数更新为 341），以及
`CORE-QUANT-23`、`CORE-QUANT-28`、`CORE-QUANT-38`（在 `ChemlibTest/ContinuumManyBody.lean`
新增下游 defeq 测试后刷新测试行号引用，并将 `CORE-QUANT-38` 修正为第 105 行的
`coulombHamiltonianOfFixedBound_isSelfAdjoint`）。连续统记录注明 `L2As`/`H1As` 由 `abbrev` 改为
`def` 包装的重构（移除全部 8 行 `attribute [-instance]` 与 3 个 `_impl` 定理；下游 defeq 已验证）
以及 Apache-2.0 `NOTICE` 与逐文件版权头恢复，由 Claude Opus 5.5（`R-CL-V0390-CODE`）独立审查。
响应记录与 `CORE-DYN-13` 注明 `OnsagerResponse.lean` 与 `SmoluchowskiEntropy.lean` 的文档范围澄清。
总数保持 **462** 条活动条目：**272** 条 `verified_faithful`、**190** 条 `verified_with_caveats`、**0** 条 `stale`。

## v0.34.0 双盲语义审计（2026-12-29）

代码锚点：`27760afdb75f6fd333931c757fd8c47c60dc285f`（2026-12-29）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| 活动目录条目（Track A 受监视文件变更条目与 Track B 闭包条目） | 419 | `claude_sonnet_5_5` 与 `minimax_m4` |
| `SA-INFRA-Premises-v8`（27 条共享声明） | 1 条基础设施记录 | `claude_sonnet_5_5` 与 `minimax_m4` |
| `SA-MIGRATION-TOOLCHAIN-v1`（Lean `v4.36.0` → `v4.37.1`） | 1 条工具链迁移记录 | 独立核对工具链与 Mathlib 固定点 |

全部 **419** 条活动目录条目均在 `27760afdb75f6fd333931c757fd8c47c60dc285f` 处完成 `v4.37.1` 升级与零包袱清理后的双盲复审，作者模型族为 `openai`，两位独立审计员来自两个不同模型族且与作者模型族不相交；**0 / 419** 条活动条目依赖结转基线记录。台账同时清理 `catalog/semantic_metadata.yaml`：移除纯重构/迁移日志类 caveats（**56** 条条目转为 `verified_faithful`），去重堆叠 caveats，修正过期的行号与计数引用，并为全部条目补全教材/文献 reference 与 rationale（0 条 `pending`、0 条自路径、0 条空 rationale）。最终结论为 **268** 条 `verified_faithful`、**151** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`；台账覆盖 **9,116** 条登记目录定理与 **27** 条共享 `Chemlib.Foundations.Premises` 声明（共 **9,143** 条已审声明），保留 **13** 条退役记录，主台账约 1.89 MB，另有 **8** 个归档分片。

## v0.36.0 双盲语义审计（2026-12-31）

代码锚点：`73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8`（2026-12-31）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| 量纲单位互操作条目（`CORE-FOUND-01`、`CORE-FOUND-02`、`CORE-FOUND-03`、`CORE-FOUND-05`、`CORE-FOUND-06`、`CORE-FOUND-07`、`CORE-FOUND-09`、`CORE-KIN-03`、`CORE-ECHEM-01`、`CORE-CHEMENG-01`、`CORE-META-15`） | 11 | `claude_sonnet_5_5` 与 `minimax_m4` |
| 受监视闭包含被修改 Lean 模块的锚点刷新条目 | 397 | 沿用原双盲结论与 caveats |

11 条量纲单位互操作条目在 `73b9a40b54d2129a31b4c7e4b1d6570c3c373bf8` 处完成双盲复审，作者模型族为 `openai`，两位独立审计员来自两个不同模型族且与作者模型族不相交；合并结论为 **0** 条 `verified_faithful`、**11** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`，caveats 仅保留合并后的物理 caveats。其余 397 条受监视闭包含被修改 Lean 模块的条目在同提交处刷新锚点，逐字保留既有双盲结论与 caveats，并按当前传递导入图重算 `watched_files`。全部 **419** 条目录条目最终为 **261** 条 `verified_faithful`、**158** 条 `verified_with_caveats`、**0** 条 `stale`。

## v0.38.0 双盲语义审计（2027-01-01）

代码锚点：`80a51fa9b5ffd2d7d7fe990b909ccec98859c5e9`（2027-01-01）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| 新增连续统量子化学与动力学条目（`CORE-QUANT-22` 至 `CORE-QUANT-38` 与 `CORE-DYN-10` 至 `CORE-DYN-13`） | 21 | `claude_sonnet_5_5` 与 `minimax_m4` |
| 未受 `v0.38.0` 源码变更影响的条目 | 441 | 沿用原双盲结论与 caveats |

21 条新增连续统量子化学与动力学条目在 `80a51fa9b5ffd2d7d7fe990b909ccec98859c5e9` 处完成双盲审计，作者模型族为 `openai`，两位独立审计员来自两个不同模型族且与作者模型族不相交；合并规则从保守：仅当两位审计员均给出 `verified_faithful` 且无 caveats 时记为 `verified_faithful`，否则记为 `verified_with_caveats` 并对 caveats 去重合并。合并结论为 **3** 条 `verified_faithful`、**18** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。其中 `CORE-QUANT-33` 的连续统 Hohenberg–Kohn 唯一性陈述明确以 `HasUniqueContinuation` 为显式假设（UCP-conditional）。闭合半有界二次型条目登记为 `CORE-QUANT-38`；`CORE-QUANT-21` 保持为已退役入 `CORE-QUANT-12` 的历史退役条目标识。新增 21 条为纯增量变更，既有 441 条条目的受监视闭包均未变化，因此无需刷新锚点，441 条全部保持原锚点。全部 **462** 条目录条目最终为 **272** 条 `verified_faithful`、**190** 条 `verified_with_caveats`、**0** 条 `stale`。

## v0.37.0 双盲语义审计（2027-01-01）

代码锚点：`64ddbc94c44fd4bf22560809104e6a245adfe9eb`（2027-01-01）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| 新增抽象与自动化条目（`M7-W1-LegendreDuality` 至 `M7-W22-FunPropClasses`） | 22 | `claude_sonnet_5_5` 与 `minimax_m4` |
| 受监视闭包含被修改 Lean 模块的锚点刷新条目 | 392 | 沿用原双盲结论与 caveats |

22 条新增抽象与自动化条目在 `64ddbc94c44fd4bf22560809104e6a245adfe9eb` 处完成双盲审计，作者模型族为 `openai`，两位独立审计员来自两个不同模型族且与作者模型族不相交；合并规则从保守：仅当两位审计员均给出 `verified_faithful` 且无 caveats 时记为 `verified_faithful`，否则记为 `verified_with_caveats` 并对 caveats 去重合并。合并结论为 **8** 条 `verified_faithful`、**14** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。其余 392 条受监视闭包含被修改 Lean 模块的条目在同提交处刷新锚点，逐字保留既有双盲结论与 caveats，并按当前传递导入图重算 `watched_files`；27 条未受 `v0.37.0` 源码变更影响的条目保持原锚点。全部 **441** 条目录条目最终为 **269** 条 `verified_faithful`、**172** 条 `verified_with_caveats`、**0** 条 `stale`。

## v0.28.0 双盲语义审计（2026-12-25）

代码锚点：`958ffbd5c9c00b26c292a41d0bd400ac43404430`（2026-12-25）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| v0.28.0 新增模块 | 43 | `claude_opus_5_6` 与 `kimi_k3_1_pro` |
| 增量修改的既有条目 | 239 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 既有审计条目的受监视闭包刷新 | 61 | 沿用原双盲结论 |
| 原样保留的既有审计条目 | 43 | 原双盲结论保持不变 |

R1 共提出 1 项 `needs_revision`（`CORE-QUANT-15` 中 `transitionPower` 文档未写明带符号能量差与跃迁方向假设）与 7 项 P2 文档范围澄清、2 处行宽换行；修订仅涉及文档字符串与换行，不改变任何定理陈述或证明。两位审计员在 R2/R3 复核八个修订模块后均给出 `verified_faithful`。

全部 **386** 条目录条目在 `958ffbd5c9c00b26c292a41d0bd400ac43404430` 处均为最新：**274** 条 `verified_faithful`、**112** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。其中 43 条新增条目为 14/29，239 条增量修改条目为 187/52，61 条受监视闭包刷新条目为 36/25（模块文件与登记声明与上次审计版本逐字节一致，仅因上游增量导入扩大了受监视闭包，沿用原双盲结论与 caveats），43 条原样保留条目为 37/6。台账覆盖 **7,900** 条登记目录定理与 **12** 条共享 `Chemlib.Foundations.Premises` 声明（共 **7,912** 条已审声明）。

## v0.29.0 双盲语义审计（2026-12-26）

代码锚点：`37177d2948d268a13d1828de9b4d11bafa83c4d7`（2026-12-26）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| v0.29.0 新增模块 | 15 | `claude_opus_5_6` 与 `kimi_k3_1_pro` |
| 修改的既有 synthesis 条目与 `CORE-META-10` | 10 | `claude_opus_5_6` 与 `kimi_k3_1_pro` |
| `ChemTacticsCore` 目标守卫变更后复审的未改动模块 | 325 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 原样保留的既有审计条目 | 51 | 沿用原双盲结论 |

Track A 的 25 个条目（15 个新增模块与 10 个既有条目）均对照完整源码差异、公理剖面与量纲语义独立复核；`claude_opus_5_6` 与 `kimi_k3_1_pro` 对全部 25 个条目均给出 `acceptable`，无 P0/P1 问题，亦无 `needs_revision` 结论。Track B 的 325 个条目的模块文件与登记声明与上次审计版本逐字节一致，唯一变更的受监视文件为 `Chemlib/Meta/ChemTacticsCore.lean`：其 `chemlib_units` 目标守卫被收紧，而全部 258 处既有 `chemlib_units` 调用保持不变；`claude_sonnet_5_6` 与 `minimax_m4` 对全部 325 个条目均给出 `acceptable`，无 P0/P1 问题，亦无 `needs_revision` 结论。每对审计员均来自两个不同的模型族，且与作者模型族（`google`、`openai`）不相交。

合并规则从保守：仅当两位独立审计员均给出 `verified_faithful`，且对 `main` 上已存在的条目其原 `main` 结论不是 `verified_with_caveats` 时，才记为 `verified_faithful`；其余条目均记为 `verified_with_caveats`，caveats 取两位审计员科学/范围 caveats 的去重并集并保留 `main` 原有 caveats。Track A 中有 3 个条目出现审计员分歧（`CORE-DYN-05`、`CORE-KIN-20`、`CORE-STATMECH-11`），均记为 `verified_with_caveats`。

全部 **401** 条目录条目在 `37177d2948d268a13d1828de9b4d11bafa83c4d7` 处均为最新：**278** 条 `verified_faithful`、**123** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。其中 15 条新增条目为 4/11，10 条修改的既有条目为 1/9，325 条未改动复审条目为 232/93，51 条原样保留条目为 41/10。台账覆盖 **8,123** 条登记目录定理与 **12** 条共享 `Chemlib.Foundations.Premises` 声明（共 **8,135** 条已审声明）。

## v0.30.0 双盲语义审计（2026-12-26）

代码锚点：`3b6a8c73d5c16b8ffac2cf47862ea26b808b390c`（2026-12-26）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| v0.30.0 新增模块 | 24 | `claude_opus_5_6` 与 `minimax_m4` |
| 修改的既有条目 | 125 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 仅依赖闭包变化的既有条目 | 174 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 原样保留的既有审计条目 | 102 | 沿用原双盲结论 |

24 个新增条目均对照完整源码、公理剖面与量纲语义独立复核；125 个修改条目对照源码差异、声明扩展、既有声明保留、公理剖面与量纲语义复核；174 个仅依赖闭包变化的条目其模块文件与登记声明与上次审计版本逐字节一致，仅传递导入闭包发生变化，两位审计员重新核验了新鲜度、声明一致性与公理剖面。全部条目均给出 `verified_faithful` 或 `verified_with_caveats`，无 `needs_revision` 结论。每对审计员均来自两个不同的模型族，且与作者模型族（`openai`）不相交。

合并规则从保守：仅当两位独立审计员均给出 `verified_faithful`，且对 `main` 上已存在的条目其原 `main` 结论不是 `verified_with_caveats` 时，才记为 `verified_faithful`；其余条目均记为 `verified_with_caveats`，caveats 取两位审计员科学/范围 caveats 的去重并集，并逐字保留 `main` 原有 caveats。没有条目出现审计员结论分歧且 caveats 并集为空的情况。

全部 **425** 条目录条目在 `3b6a8c73d5c16b8ffac2cf47862ea26b808b390c` 处均为最新：**275** 条 `verified_faithful`、**150** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。其中 24 条新增条目为 2/22，125 条修改的既有条目为 79/46，174 条仅依赖闭包变化的条目为 115/59，102 条原样保留条目为 79/23。台账覆盖 **8,825** 条登记目录定理与 **12** 条共享 `Chemlib.Foundations.Premises` 声明（共 **8,837** 条已审声明）。

## v0.31.0 双盲语义审计（2026-12-27）

代码锚点：`ea902b2f543e3d5af183ccfe04a2a6ebbd940c44`（2026-12-27）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| v0.31.0 新增模块 | 9 | `claude_opus_5_6` 与 `minimax_m4` |
| 修改的既有核心条目 | 6 | `claude_opus_5_6` 与 `minimax_m4` |
| 修改的既有条目 | 177 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 仅依赖闭包变化的既有条目 | 155 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 声明清单刷新条目 | 8 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 原样保留的既有审计条目 | 69 | 沿用原双盲结论 |

9 个新增条目与 6 个修改的既有核心条目由 `claude_opus_5_6` 与 `minimax_m4` 对照完整源码、公理剖面与量纲语义独立复核；177 个修改的既有条目由 `claude_sonnet_5_6` 与 `minimax_m4` 对照源码差异、声明扩展、既有声明保留、公理剖面与量纲语义复核；155 个仅依赖闭包变化的条目与 8 个声明清单刷新条目的模块文件与上次审计版本逐字节一致，前者仅传递导入闭包发生变化，后者仅在 `formalization.yaml` 中追加了登记声明，两位审计员重新核验了新鲜度、声明一致性与公理剖面。全部条目均给出 `verified_faithful` 或 `verified_with_caveats`，无 `needs_revision` 结论。每对审计员均来自两个不同的模型族，且与作者模型族（`openai`）不相交。

合并规则从保守：仅当两位独立审计员均给出 `verified_faithful`、没有任何审计员记录范围 caveat，且对 `main` 上已存在的条目其原 `main` 结论不是 `verified_with_caveats` 时，才记为 `verified_faithful`；其余条目均记为 `verified_with_caveats`，caveats 取两位审计员科学/范围 caveats 的去重并集，并逐字保留 `main` 原有 caveats，未删除任何原有 caveat。5 个原记为 `verified_faithful` 的条目因审计员记录了新的范围 caveat 而改记为 `verified_with_caveats`（`M1-MassAction`、`M4-W12-BatteryThermodynamics`、`CORE-QUANT-03`、`CORE-QUANT-10`、`CORE-META-13`）。

本版本从 `formalization.yaml` 移除的 10 个适配器目录条目（`CORE-STATMECH-04`、`CORE-ECHEM-03`、`CORE-KIN-17`、`CORE-QUANT-13`、`CORE-THERMO-12`、`CORE-BRIDGE-06`、`CORE-BRIDGE-07`、`CORE-BRIDGE-08`、`CORE-BRIDGE-09`、`CORE-KIN-20`）的声明已并入既有目录条目；其历史记录仍保存在 `3b6a8c73d5c16b8ffac2cf47862ea26b808b390c` 及更早提交的 Git 历史中，不再作为活动台账条目。

全部 **424** 条目录条目在 `ea902b2f543e3d5af183ccfe04a2a6ebbd940c44` 处均为最新：**270** 条 `verified_faithful`、**154** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。其中 9 条新增条目为 0/9，6 条修改的既有核心条目为 0/6，177 条修改的既有条目为 118/59，155 条仅依赖闭包变化的条目为 99/56，8 条声明清单刷新条目为 1/7，69 条原样保留条目为 52/17。台账覆盖 **9,310** 条登记目录定理与 **12** 条共享 `Chemlib.Foundations.Premises` 声明（共 **9,322** 条已审声明）。

## v0.31.0 审计后锚点刷新（2026-12-27）

受 `Chemlib/ComputationalChemistry/MetropolisMonteCarlo.lean` 或 `Chemlib/QuantumChemistry/MolecularPointGroupL2.lean` 影响的 22 条目录条目在定义重命名与未用势垒假设移除后重新锚定至 `69e355f633bfc618c0ba19f1d2d022823024d0c0`（2026-12-27）；原双盲结论与 caveats 逐字保留，仅将 `V_mol` 标识更新为 `molecularPotential`。其余 402 条仍锚定于 `ea902b2f543e3d5af183ccfe04a2a6ebbd940c44`。

## v0.32.0 双盲语义审计（2026-12-27）

代码锚点：`c8a7d925fc63fca7fa175884c36a8e847162bf21`（2026-12-27）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| 结构、语义与退役条目（Track A） | 42 条活动条目 + 4 条退役条目 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 修改条目的差异审计（Track B1） | 203 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 轻量差异与闭包审计（Track B2） | 169 | `claude_sonnet_5_6` 与 `minimax_m4` |
| 原样保留的既有审计条目 | 7 | 沿用原双盲结论 |

414 条活动条目（42 + 203 + 169）与 4 条退役条目均记录于英文台账，作者模型族为 `openai`，两位独立审计员 `claude_sonnet_5_6` 与 `minimax_m4` 来自两个不同的模型族且与作者模型族不相交。审计针对 `v0.32.0` 的破立式清理复核源码差异、公理剖面、声明清单、caveats 与退役映射。

- 4 条退役条目（`M4-W9-EinsteinHeatCapacity`、`CORE-BRIDGE-01`、`CORE-QUANT-21`、`QuantumChemistry-SymmetricCore`）共完成 **61/61** 条声明映射；其中 `CORE-QUANT-21` 的 `MatrixSystemFamily.minimum` 映射到 `MatrixSystem.sectorEnergy_eq`，`M4-W9-EinsteinHeatCapacity.modelAssumptions_nonempty` 映射到 `EinsteinSolid.unitFrequency_witness`（θ = 1）。
- 退役条目仍然有效的 7 条 caveats 已转移到接收条目（`CORE-QUANT-12`、`CORE-QUANT-03`、`CORE-FOUND-02`），并以 `verified_with_caveats` 记录。
- 已修正全部过期或失实的 caveats（`CORE-META-14`、`CORE-META-04`、`CORE-THERMO-15`、`CORE-QUANT-01`、`CORE-QUANT-02`、`CORE-QUANT-16`、`CORE-THERMO-14`、`Dynamics-FlowClass`、`M3-IdealGasAndEnsembles`、`M4-W17-SommerfeldGas`、`CORE-DYN-09`、`CORE-QUANT-18`、`Electrochemistry-TafelIdentifiability`、`CORE-ECHEM-04`、`CORE-COMPUT-03`），并同步 `catalog/semantic_metadata.yaml`（`caveats_en == caveats`）。
- 审计发现的所有 `needs_revision` 均为元数据/caveats 问题，已在本次发布中修正；全部活动条目的最终结论为 `verified_faithful` 或 `verified_with_caveats`，无 `needs_revision`。

全部 **420** 条目录条目在 `c8a7d925fc63fca7fa175884c36a8e847162bf21` 处均为最新：**212** 条 `verified_faithful`、**208** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`；其中 414 条刷新条目为 **206/208**，7 条原样保留条目为 **7/0**。台账覆盖 **9,116** 条登记目录定理与 **12** 条共享 `Chemlib.Foundations.Premises` 声明（共 **9,128** 条已审声明），并保留 **9** 条退役记录（本版本新增 4 条）。

## v0.33.0 双盲语义审计（2026-12-27）

代码锚点：`f219ef3f6edf4d14861e6d558389d3a153829fdd`（2026-12-27）。

| 范围 | 条目数 | 独立审计员 |
|---|---:|---|
| Track A：活动目录条目、`SA-INFRA-Premises` 与 `CORE-THERMO-06` 退役 | 88 条活动条目 + `SA-INFRA-Premises` + `CORE-THERMO-06` | `claude_sonnet_5_5` 与 `minimax_m4` |
| Track B+C：活动目录条目 | 331 | `claude_sonnet_5_5` 与 `minimax_m4` |
| 条目 ID 退役（`M6-W2-StoichCore`、`M6-W4-ElectronicStructureCore`、`M6-W4-MolecularCore`） | 3 条退役条目 | `claude_sonnet_5_5` 与 `minimax_m4` |

全部 **419** 条活动目录条目与 **`Chemlib.Foundations.Premises`** 基础设施模块均在 `f219ef3f6edf4d14861e6d558389d3a153829fdd` 处完成 v0.33.0 零包袱重构的双盲复审，复核完整源码差异、Lean 内核公理探针、声明清单、受监视闭包与语义 caveats；两位独立审计员来自两个不同模型族，且与作者模型族（`openai`）不相交。Track A 中 `minimax_m4` 的 10 项 `needs_revision` 仅涉及非 Lean 的目录或台账缺陷，均已在此前提交 `6a502c416415925e613bb3c78f22de375cf897a2` 或本次发布中修正，其 Lean 侧均明确核验为忠实。

已同步修正过期 API 引用与偏移的行号定位，并保持 `catalog/semantic_metadata.yaml` 中全部 419 条活动条目的 `caveats_en == caveats` 不变式：`M3-IsotopeAndStability`（含 rationale）、`M4-W5-HenryLaw`、`M4-W7-SolubilityProduct`、`M4-W8-Thermochemistry`、`M4-W9-MetalSpeciation`、`M4-W9-PerronFrobenius`、`M4-W10-AvramiKinetics`、`M4-W13-ComptonScatteringKinematics`、`M4-W13-PhaseBoundaryClapeyron`、`M4-W17-FrontierOrbitalPerturbation`、`M4-W17-SommerfeldGas`、`M4-W18-AlphaDecayGamowTheory`、`M4-W18-DeuteronBoundState`、`M5-W19-BrillouinTheorem`、`M5-W20-EinsteinSolid`、`CORE-DYN-08`、`CORE-ECHEM-04`、`CORE-META-15`、`CORE-QUANT-18`、`CORE-QUANT-20`、`CORE-SURF-08` 与 `M5-W22-EntropyProduction`。

4 条退役记录完成 **47/47** 条声明映射（`removed_declarations` 均为空）：`CORE-THERMO-06` → `CORE-THERMO-03`（10 条）；`M6-W2-StoichCore` → `M6-W2-Stoich`（13 条）；`M6-W4-ElectronicStructureCore` → `M6-W4-ElectronicStructure`（13 条）；`M6-W4-MolecularCore` → `M6-W4-Molecular`（11 条）。

全部 **419** 条目录条目在 `f219ef3f6edf4d14861e6d558389d3a153829fdd` 处均为最新：**212** 条 `verified_faithful`、**207** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`。台账覆盖 **9,114** 条登记目录定理与 **12** 条共享 `Chemlib.Foundations.Premises` 声明（共 **9,126** 条已审声明），累计保留 **13** 条退役记录（本版本新增 4 条）。
