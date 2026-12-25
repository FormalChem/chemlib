# 语义审计总览（`FormalChem/chemlib`）

> 英文台账：[`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)

<!-- generated:coverage:begin -->
本台账记录 `FormalChem/chemlib` 全部 **386 条 proved 目录条目**（7,900 条登记定理）及 **`Chemlib.Foundations.Premises`** 基础设施模块（12 条共享声明）的独立双盲语义审计进度。

## 覆盖摘要

- **已审目录条目**：**386 / 386（100%）**——**274** 条 `verified_faithful`、**112** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`
- **已审基础设施模块**：**1 / 1**（`Chemlib/Foundations/Premises.lean`，12 条声明，`verified_faithful`）
- **已审声明总数**：**7,912**（7,900 条目录定理 + 12 条共享基础前提声明）
<!-- generated:coverage:end -->

## 历史归档

本页是英文审计台账 [`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md) 的中文概览，不复制逐条审计记录。压缩前的完整历史与原始台账永久保存在 Git 中：

- **压缩基线**：`52b808304b6b91afc595dc761e84673a64ac48ac`（压缩前 `main`，在旧版完整审计引擎下全部通过）
- **发布标签**：`v0.19.0`（提交 `edecf69b5b6e9dc0d804b58326deafbba0a2fb1d`）
- **归档台账**：`docs/SEMANTIC_AUDIT.md` 在 `52b80830...` 处的 SHA-256 为 `90035699f3071055240b80c9bca788a104f01c7339f755c2ab3c54fa8fe64a39`
- **已移除的历史元数据**：`catalog/v05_fqn_map.json`、`catalog/v05_module_map.json`、`catalog/v05_origin_snapshot.json`、`catalog/interface_fingerprints.json`、`docs/MIGRATION_v05.md`、`.github/workflows/origin-replay.yml`，均可在 `52b80830...` 或标签 `v0.19.0` 查看

## 审计方法

英文台账以 `SA-BASELINE-COMPACT-v1` 锚定上述压缩基线，并结转 176 条历史有效审计记录（175 条 proved 目录条目与 `Chemlib.Foundations.Premises` 基础设施模块）；基线之后新增与复审记录按版本链顺序追加于其后。每条结转记录保留原始标识、审计提交、结论、审计员、声明清单以及已有的 caveats 与 provenance，不补造缺失字段；其 `watched_files` 按当前传递导入图重新计算。基线之后新增或更新的记录必须提供完整 provenance、两位来自不同模型族的独立审计员以及独立审查提交。

`scripts/audit.py` 逐条对照归档台账校验结转记录的字段与摘要，并强制校验目录覆盖、声明清单、watched_files 完整性及前向工具链迁移记录。`scripts/check_repo.py` 另行校验 `lakefile.toml` 结构契约、根模块与全部领域聚合模块的导入完整性以及公共文件规范。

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
