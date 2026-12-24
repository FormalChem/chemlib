# 语义审计总览（`FormalChem/chemlib`）

> 英文台账：[`../SEMANTIC_AUDIT.md`](../SEMANTIC_AUDIT.md)

<!-- generated:coverage:begin -->
本台账记录 `FormalChem/chemlib` 全部 **343 条 proved 目录条目**（6,736 条登记定理）及 **`Chemlib.Foundations.Premises`** 基础设施模块（12 条共享声明）的独立双盲语义审计结果。

## 覆盖摘要

- **已审目录条目**：**343 / 343（100%）**——**262** 条 `verified_faithful`、**81** 条 `verified_with_caveats`、**0** 条 `needs_revision`、**0** 条 `stale`
- **已审基础设施模块**：**1 / 1**（`Chemlib/Foundations/Premises.lean`，12 条声明，`verified_faithful`）
- **已审声明总数**：**6,748**（6,736 条目录定理 + 12 条共享基础前提声明）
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
