# POET 两项核心形式化：最终验收

2026-11-11 09:07（Asia/Shanghai）。这是本轮最终自审与机器复验记录，不冒充新一轮独立外部评审。

## 结论

**已完成所选两项论文核心结论级的 Lean 形式化。** 第一项是 POET Theorem 3.3 的实际随机因子数下因子/载荷统一恢复及 Corollary 3.1；第二项是经 Theorem 3.1 得到 Theorem 3.2 的完整协方差和精度矩阵保证。二者来自同一篇 Fan–Liao–Mincheva 论文（2011 年 12 月初稿、2013 年 1 月修订、JRSSB 2013 年 9 月），不是两篇新论文或我们发现的新统计定理。

此前 A/B 的观测误差传递和决策风险界不足以单独满足这一目标；本次不再用它们充当两个里程碑。实质新增对象是不可观测因子、实际数据选择维数、实际残差、自适应阈值和稠密总体逆估计。

## 可检查的范围差异

完整随机源取一个共同因子、所有载荷为 1、残差协方差 I，p=T=n+2，真实 K=1，候选为 0/1/2。实际协方差对角为 2、非对角为 1。所有源条件和增长条件已证明，不是只写一个条件式例子。

- `TernaryPOETInstance.full_precision`：对两种实际 IC 选择器，固定足够大阈值下，估计矩阵奇异概率趋零，真实完整逆误差为 O_P(sqrt(log p/p)+1/sqrt(p)) 并依概率趋零。
- `DenseBaselineSeparation.directSparseRate_diverges`：任何覆盖同一稠密总体行 q 次幂和的预算 m，均使旧直接稀疏误差尺度至少为 log p，趋向无穷。该声明覆盖旧近似稀疏定理的 0<q<1；证明的是旧消失率条件无法满足，不是所有直接阈值估计器的不一致性。

因此，“新结果只是旧定理增加常数或已知误差预算”不符合实际最终声明。独立性只用于构造这个非平凡实例，一般主定理保留时间 alpha 混合；最终恢复和选择一致性由源条件推出。

## 验证证据

执行 `.\Verify.ps1 -IncludeStats`，退出码 0；随后独立解析所有审计日志，并逐项比对数量与许可公理。

| 项目 | 结果 |
|---|---|
| 完整根构建 | 3665 jobs 成功；job 不是定理数量 |
| 公理审计 | 55 组、1562 次声明检查，1553 个不同声明名；含实例和重复接口，不等于独立新定理数 |
| 许可依赖 | 仅 `propext`、`Classical.choice`、`Quot.sound`；无 `sorryAx` |
| 完整源实例与范围分离 | 95 项检查通过，含两个真实协方差数值例子；该批无警告 |
| 证明源码扫描 | 298 个 Lean 文件，无 `sorry`、`admit`、`sorryAx` 或自定义 `axiom` 声明 |
| 依赖 | Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`、StatsMLlib `edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f`；锁定提交与上游已跟踪源码检查通过 |
| 工具链 | Lean 4.35.0，Windows |

机器记录：[最终验证及源码哈希](evidence/poet-final-verification.json)、[全量输出](evidence/final-integration-run.txt)、[汇总](evidence/verification-summary.json)、[完整源审计](evidence/ternary-source-axioms.txt)。根构建仍回放两个旧模块的已有 linter 警告，不影响内核验证；没有将警告隐藏或称为零警告工程。

## 源文与首次性边界

逐条核对见 [POET-SOURCE-FIDELITY.md](POET-SOURCE-FIDELITY.md)：明确因子零均值到实际协方差的桥、矩形对齐、零残差选择边界、普通概率所需可测性、相对 Frobenius 定义、一次固定阈值和完整稀疏率趋零条件。没有把二阶矩、外概率、普通范数或选对事件截断误差偷换为原文目标。

查新见 [POET-NOVELTY-AUDIT.md](POET-NOVELTY-AUDIT.md)。已发现并比较 AxiomMath 的高维因子主方向误差形式化、lean-CKSD 的因子识别/MLE 一致性，以及既有协方差和谱扰动工作。本次范围内未找到同一完整 POET 链；**全球首次尚未确证**。这个限制不影响已核验的数学声明，但限制成果命名与投稿中的首次性断言。

## 入口与恢复

- 一般恢复：`PoetFormal/SelectedRecovery.lean`、`SelectedCommonComponent.lean`。
- 一般全矩阵主定理：`PoetFormal/POETTheorem32.lean`，具体精度端点在 `POETPrecision.lean`。
- 完整源模型：`PoetFormal/TernaryFactorSource.lean`、`TernaryPOETInstance.lean`。
- 新旧保证的分离：`PoetFormal/DenseBaselineSeparation.lean`。

本批之前的完整精度证明提交为 `807421b`，之前各检查点仍在 Git 历史；本批保存为后续提交。没有推送或修改共享远程。
