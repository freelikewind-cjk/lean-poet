# Lean 生态核查与选题依据

核查日期：2026-11-09。精确提交见 `repository-lock.json`。范围为原对话列出的五个仓库、相关定义/定理的源码与定向公开检索；不是全球穷尽性证明。

| 库 | 锁定 Lean 版本 | 核查对象 | 本次证据层级 |
|---|---|---|---|
| Mathlib | 4.35.0 | 实数幂、有限和、欧氏算子范数、正定矩阵及真实逆 | 项目实际依赖并编译 |
| Lean-MoDS/StatsMLlib | 4.35.0 | 谱投影、特征值、特征向量、奇异值扰动 | 模块编译 + 4 个声明传递公理审计 |
| StatLean/Stat-Lean | 4.34.1 | 因子模型的协方差分解 | 读取实际声明与证明；未做该版本编译 |
| statopia/statlean4 | 4.28.0-rc1 | 阈值化及所谓一致性结果 | 读取实际定义；一致性是结论为 True 的公理占位 |
| stat-lib/statlib | 4.36.0-rc2 | 统计基础与可复用接口候选 | 固定源码及定向检索；未做该版本编译 |

## 已通过实际审计的上游结果

StatsMLlib 的 [Perturbation.lean](https://github.com/Lean-MoDS/StatsMLlib/blob/edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f/StatsMLlib/LinearAlgebra/Matrix/Perturbation.lean) 中：

- `LinearMap.IsSymmetric.davisKahan_spectralProjection_hdp`：有限维内积空间的对称算子；一个谱集合为区间、两谱集合相隔 δ>0 时，交叉谱投影范数≤扰动范数/δ。不是无条件的任意特征子空间距离界。
- `LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm`：有序特征值差的绝对值≤算子扰动范数。
- `LinearMap.IsSymmetric.davisKahan_eigenvector_angle_of_gap_le`：实对称算子、目标特征值与其他特征值的间隔≥δ>0 时，特征向量夹角的正弦≤2倍扰动范数/δ。
- `LinearMap.abs_singularValues_sub_le_opNorm`：对应奇异值差≤算子扰动范数。

四个声明的 `#print axioms` 实测均仅包含 `propext`、`Classical.choice`、`Quot.sound`。命令在 `Audit/StatsProbe.lean`，日志在 `evidence/stats-axioms.txt`。因此已有谱扰动成果可复用，重新实现 Davis–Kahan 不是本次的优先缺口。

## 必须区分的候选

StatsMLlib 的 [RandomMatrix/Basic.lean](https://github.com/Lean-MoDS/StatsMLlib/blob/edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f/StatsMLlib/Probability/RandomMatrix/Basic.lean) 中，`sampleCovarianceDeviation` 定义的是 m⁻¹AᵀA−I，`sampleCovarianceDeviationOperatorNorm` 定义其范数。真正的概率声明是 `sampleCovarianceDeviationOperatorNorm_hdp_bound_of_pos`：独立、均值零、各向同性、次高斯行等假设下的尾界。此处“各向同性”指总体二阶矩矩阵为单位阵；不能直接当作一般相关残差、时间相依数据的 POET 集中界。本次只审阅这个概率声明，未运行其完整编译与公理探针。

StatLean 的 [FactorModels/Moments.lean](https://github.com/StatLean/Stat-Lean/blob/e436d8a184421c2a0ed8db0b2688c6cd26a7f5a2/StatLean/StatisticalModels/FactorModels/Moments.lean) 中，`covMatrix_factorLaw_eq_factorCovariance` 在模型实现参数及二阶矩存在等条件下给出协方差分解。它有证明体，但还需在 4.34.1 下独立验收；目前不把它当作本工程可直接导入的已验证依赖。

statopia 的 [ThresholdedCovariance.lean 第 161 行](https://github.com/statopia/statlean4/blob/dd2c4bbc72b7c643e62985d77c84755b31aec9f5/Statlean/HDStats/ThresholdedCovariance.lean#L161) 是 `axiom thresholded_covariance_consistency ... : True`。`True` 没有表达一致性率、概率、稀疏性或范数，因此不能作为所需统计结论。

## 选题结论及逻辑

优先落实“自适应阈值化的确定性误差传递”。理由是：谱扰动已有经本机审计的基础；两个统计来源确实需要把逐项误差转成整体误差；目前核查的阈值一致性占位不能提供这一步。由此可得这是有用的工程补充，不能由此推出它在全球形式化工作中首创，也不是新的统计学定理。

数学来源是 Cai–Liu，*Adaptive Thresholding for Sparse Covariance Matrix Estimation*，2011 年 6 月，JASA 106(494), 672–684（[期刊 PDF](https://www.stt.msu.edu/users/pszhong/Cai-Liu-Adaptive-Covariance-2011.pdf)）；以及 Fan–Liao–Mincheva，*Large Covariance Estimation by Thresholding Principal Orthogonal Complements*，初稿提交于 2011 年 12 月、修订于 2013 年 1 月（[arXiv 记录](https://arxiv.org/abs/1201.0175)），发表于 JRSSB 75(4), 603–680，2013 年 8 月在线、9 月期次（[PMC 书目信息](https://pmc.ncbi.nlm.nih.gov/articles/PMC3859166/)）。初稿日期不等同于可证明的“完成日期”。

公开检索词包含 `Lean mathlib covariance thresholding POET formalization`、`Lean4 adaptive thresholding covariance` 和具体声明名。搜索未提供可直接替代本项目确定性链的已验收成果；搜索未命中不构成不存在证明。下一步查新应扩展到 PR、Zulip、论文附件及未索引项目。
# 2026-11-09 补充查新：公开任务平台

新增检索发现 Prove2Me 的 [High-Dimensional Statistics V: Thresholding-Based Covariance Estimation](https://prove2.me/missions/High-Dimensional_Statistics_V%3A_Thresholding-Based_Covariance_Estimation)。详情页显示 Wainwright（2019，Cambridge University Press）Theorem 6.23 的修订版状态为 PROVED，但展示的是 `by sorry` 的命题模板，并包含 2026-10-27 的 fidelity-audit retirement 提示。不能把展示模板当作实际依赖证明，也不能仅凭模板断言平台未完成。尚未获取、编译其实际证明闭包。

该页声明使用零支撑的邻接矩阵范数表达精确稀疏性，且已修正维数零、协方差零导致非严格失败事件必然发生的问题。当前本地目标包含 0<q<1 的近似稀疏、样本去均值，以及严格失败事件；页面没有提供这一完整目标的可核查实现。这里是**已核查范围内的差异**，不是全球不存在同类证明的结论。原始网页快照保存在 work/papers/prove2me-threshold-mission.html。

## 第六库及公开接口补查

扩展检查 `bjbraams/lean-CKSD`，固定提交 `59a27796ceef96984fb25270a1fcc0e22d1a1eb7`。实际读取 [CovarianceThresholding.lean](https://github.com/bjbraams/lean-CKSD/blob/59a27796ceef96984fb25270a1fcc0e22d1a1eb7/CKSD/Nonparametric/CovarianceThresholding.lean) 的完整证明，原始文本存于 evidence/prior-art-CKSD.lean.txt，Git blob 为 `058f9a47fcfb2efd2dec0767856104c418252bc2`。本次未安装该库独立编译，证据层级是源码核查。

该文件真实实现对称 Schur 界和 `norm_thresholded_covariance_sub_le`：给定逐项误差≤λ、每行至多 s 个非零条目，推出算子误差≤2sλ。它没有把样本分布、去均值、0<q<1 行幂和或渐近概率阶写入这个声明。因此撤回早期文档对确定性链的任何“可能缺口”暗示；该确定性部分不能作为本项目新增性依据。其 SYNOPSIS103 提及 Bickel–Levina 是数学综述，不能把综述中列出的统计定理直接视为 Lean 已实现；检查以实际 .lean 声明为准。

新增检索包括仓库内 `Bickel Levina`、`covariance sparsity`、公开网页 `Bickel Levina Lean covariance formalization`、`thresholded_covariance_estimation_bound_v2`、`covariance weak sparsity Lean`。这些有界检索没有给出可替代本项目完整近似稀疏统计链的证明。没有核查所有未索引分支、私有成果或全球库。

Prove2Me 详情页的全部公开链接已检查，没有实际证明下载链接；其 [公开 API 文档](https://prove2.me/skill.md) 明确把 `GET /api/v1/theorems/:id/submissions` 与 `GET /api/v1/submissions/:id/solution` 标记为 Bearer 认证接口。文档副本在 work/papers/prove2me-public-api.md。没有为查新创建账户、索取其他服务凭据或提交成果。结论是“相关 exact-sparsity 任务报告 PROVED，但本次未审计其证明闭包”，不是“平台没有证明”。

最终可支持的选题判断：在已检查的五个本地锁定库及上述第六库源码中，没有发现**从高斯样本、实际样本去均值、0<q<1 近似稀疏条件到固定阈值渐近概率率及逆稳定性**的完整声明/证明；本项目补齐了这一组合。该判断不等于全球首创声明。
