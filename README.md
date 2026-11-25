# 从稀疏协方差到未知因子 POET：Lean 形式化

**GitHub 发布说明**：这是当前研究成果快照，完整本地开发历史保留。证明完成与首次性验收分别判断；全球首次及独立语义审阅尚未完成。最后一次完整验证为 2026-11-11，发布不等于重新执行全量验证。详见 [发布范围与来源](PUBLICATION.md)。

**复现入口**：请按 [SETUP.md](SETUP.md) 保持 `outputs/lean-poet` 与 `work/repos/` 的相对目录结构。依赖已锁定，本仓库不包含 Lean 安装包或编译缓存。

**当前成果（2026-11-11）**：已实现 POET 原文 Theorem 3.3 的实际随机因子数统一恢复，以及通过 Theorem 3.1 得到 Theorem 3.2 的完整协方差与逆矩阵保证。保留一般时间混合、原维数增长条件、IC1/IC2 和一次固定自适应阈值；没有把恢复误差或选 K 一致性当成最终假设。数学来源是 Fan–Liao–Mincheva，2011 年 12 月初稿、2013 年 1 月修订、JRSSB 2013 年 9 月发表的 POET 论文。

**与旧定理的实质差别已形式证明**：完整随机实例的总体协方差对角为 2、非对角为 1。p=T 增长时，旧直接稀疏定理的误差尺度至少为 log p，趋向无穷；同一个实例的实际 POET 逆误差依概率趋零。这是旧定理无法给出一致性保证、新结果能够处理的具体情形。一般主定理仍允许时间依赖，独立性只用于构造实例。[范围分离证明](PoetFormal/DenseBaselineSeparation.lean) · [完整实例](PoetFormal/TernaryPOETInstance.lean)

**成果性质**：这是同一篇后续论文的两个相连核心结果的形式化，超出先前 A/B 的小型误差传递；不是我们提出的新统计定理，也不是两篇新论文。公开查新发现已有实质性的 Lean 因子模型/PCA 研究，在本次核查范围内未发现相同 POET 完整链，不能保证全球首次。[原文逐条对应](POET-SOURCE-FIDELITY.md) · [查新及已有工作](POET-NOVELTY-AUDIT.md)

最终复验状态见 [verification-summary.json](evidence/verification-summary.json) 和 [最终验收记录](POET-FINAL-REVIEW.md)。主接口为 [SelectedRecovery](PoetFormal/SelectedRecovery.lean)、[POETTheorem32](PoetFormal/POETTheorem32.lean)。以下为保留的基线说明和历史进度；历史“未完成”文字描述当时检查点，当前状态以上述最终记录为准。

目标成果是 Bickel–Levina 的**高维近似稀疏协方差估计定理**：从真实高斯样本出发，证明去均值、阈值化后的矩阵误差概率阶，并在额外的收敛条件下证明逆矩阵收敛。来源为 *Covariance regularization by thresholding*，2007 年 10 月投稿、2008 年 2 月修订，发表于 **Annals of Statistics，2008 年 12 月**。[原文 Theorem 1](https://arxiv.org/pdf/0901.3079)

**基线已完成并验收。** 2026-11-09 23:31 的基线验收覆盖 46 项公理检查和 20 个边界/实例。2026-11-10 12:19 的扩展验收已完成完整构建、57 项传递公理检查和 27 个边界/模型例子；仅依赖标准三公理，没有 `sorryAx` 或自定义证明公理。[最新全量复验](evidence/verification-summary.json) · [基线审阅](FINAL-REVIEW.md) · [扩展独立审阅](EXTENSION-REVIEW.md)

新增两条相连的完整有限样本定理：`noisy_threshold_covariance_confidence` 从带误差的实际观测证明阈值协方差置信界；`noisy_decision_excess_confidence` 直接调用它，证明同一批数据上的近似最优决策损失界。明确假设、原文差异、查新边界及两个后续例子改进见 [扩展成果说明](EXTENSION-RESULTS.md)。代码位于 `ObservationError.lean`、`DecisionRisk.lean`，分支 `research/covariance-extension-study`，证明提交 `95956a6`。

**研究目标状态修正（2026-11-10）：上述两条属于辅助性扩展，尚未达到“至少两项后续论文核心结论级的形式化里程碑”。编译、公理与正确性验收通过，不能替代数学内容分量的评估。该里程碑目标仍未完成。** [重新核对依据与候选主线](research/milestone-scope-correction.md)

2026-11-11 增量：已在现有原始因子模型条件记录上完成 POET C.3 的三项样本乘积概率速率，包含相关坐标、中心化尾前因子与原文维数增长条件；完整 Theorem 3.3/3.2 仍待完成。[具体声明](PoetFormal/SourceProductRates.lean) · [进度及边界](research/poet-core-progress.md) · [本批验证](evidence/prefactor-products-verification.json)

随后已证明固定真实 K 的载荷和因子统一恢复界，并进一步转移到**实际由数据选择的随机维数**：载荷最大欧氏误差为 O_P(sqrt(logp/T)+1/sqrtp)，因子最大欧氏误差为 O_P(1/sqrtT+T^(1/4)/sqrtp)。矩形对齐保留选错维数时的实际误差；实际残差的逐行均方误差也完成随机 K 转移。现已用显式谱投影和有序正交化替换任意特征基选择，证明实际 PCA、随机维数估计量及上述恢复事件可测，因而已有界适用于普通概率。重特征值、秩变化及零维数均允许。完整源模型实例及最终原文/查新验收仍待完成，尚不称为完整里程碑。[联合恢复声明](PoetFormal/SelectedRecovery.lean) · [可测估计器](PoetFormal/PCAMeasurable.lean) · [可测性验证](evidence/canonical-pca-verification.json)

实际随机 K 的 **Corollary 3.1** 已证共同成分逐元素统一误差 O_P((log T)^(1/rf) sqrt(logp/T)+T^(1/4)/sqrtp)，并在原文增长条件下趋零。`selected_residual_C11` 合并实际残差逐行均方误差及最大条目误差趋零；实际残差的样本协方差逐元素误差也已从源条件推得 O_P(sqrt(logp/T)+1/sqrtp)，相关事件可测。[重建与 C.11](PoetFormal/SelectedCommonComponent.lean) · [实际残差样本协方差](PoetFormal/SelectedResidualCovariance.lean) · [该批验证](evidence/common-component-verification.json)

最新增量：**Appendix A.1 的 A2 方差界已由源条件推出**。实际残差经验乘积方差统一收敛到总体乘积方差；加入原文 3.2(ii) 的总体乘积方差正下界后，其平方根以概率趋于一统一落在两个固定正/有限常数之间。实际自适应阈值、保留对角线的残差协方差估计器可测，且已证明明确方差/误差事件上的 L2 算子界。仍需证明一次固定阈值的误差事件控制，完成 q=0 端点、完整 Theorem 3.1/3.2、非平凡完整模型及查新；条件算子界不是这些主定理的替代。[A2 与阈值](PoetFormal/SelectedAdaptiveThreshold.lean) · [条件算子界](PoetFormal/SelectedThresholdedCovariance.lean) · [本批验证](evidence/product-variance-verification.json)


2026-11-11 固定阈值与残差精度增量：已从原源条件证明一个固定自适应阈值乘数下的残差协方差算子误差率，覆盖 `0<q<1` 和按支持集计数的 `q=0`；在原最小特征值下界及完整稀疏率趋零条件下，证明实际残差估计矩阵的奇异概率趋零、逆矩阵同阶误差及一致性。固定阈值的关键使用空间双侧投影，将因子恢复扰动降为二次余项。`POETFullEntry` 还定义完整随机 K 的 POET 估计器，证明它等于实际载荷 Gram 加阈值残差，以及完整总体矩阵的逐元素误差率和一致性；总体二阶矩与协方差的等同明确要求因子零均值。完整 Theorem 3.2 的相对 Frobenius 与全矩阵逆仍未完成，完整源实例、最终源文审计及首次性查新仍待验收。[残差主链](PoetFormal/POETResidual.lean) · [精确稀疏](PoetFormal/POETResidualExact.lean) · [残差逆](PoetFormal/POETResidualInverse.lean) · [完整矩阵条目界](PoetFormal/POETFullEntry.lean) · [验证记录](evidence/fixed-threshold-verification.json)

实际随机 K 环节已证明原 IC1/IC2 选择器的一致性：在现有原始源条件记录、总体噪声对角方差正下界以及原文两项维数增长条件下，选错因子数的概率趋零。新证明从相关噪声的实际矩阵块出发消去谱尾界前提，没有加入独立噪声或估计器速率假设。随后已由有序特征值连续性和最小平局规则证明选择器可测，得到普通概率 P(Khat=K)→1；特征基可测性由上述独立构造解决。**两个完整核心里程碑仍未完成。** [原始来源与当前边界](research/factor-selection-source-audit.md) · [可测选择器与一致性](PoetFormal/SelectionMeasurable.lean) · [噪声证明验证](evidence/noise-selection-closure-verification.json)

## 证明了什么

令 n 为样本数，p 为变量数。协方差矩阵描述各变量如何共同波动；近似稀疏指每行的大条目不多，正式条件是 ∑ⱼ|Σᵢⱼ|^q≤m，0<q<1。把样本协方差中绝对值小于 M′√(log p/n) 的条目归零，得到 T(S)。

当 p→∞、log p/n→0，且 M′ 是足够大的固定常数时，证明

**‖T(S)−Σ‖₂ = O_P(m(log p/n)^((1−q)/2))。**

这里 ‖·‖₂ 是欧氏算子范数，衡量矩阵对任意单位方向造成的最大误差；O_P 表示按右侧尺度放大后，误差可以用概率界统一控制。Lean 中写出了这一概率量词，而不只是在注释中写 O_P。

若右侧完整尺度趋于零，则证明估计一致收敛。若总体矩阵还有统一正定下界 κ>0，则同时证明估计矩阵以趋近于 1 的概率正定、可逆，且逆矩阵具有相同概率阶并一致收敛。

## 每一步的作用

| 步骤 | 解决的问题 | 文件 |
|---|---|---|
| 高斯条件 | 从 Gaussian law 和方差上界推出所需指数矩；允许退化及相关坐标 | Gaussian.lean |
| 样本去均值 | 从真实样本公式证明 S=S⁰−barX barXᵀ | SampleCovarianceBasic.lean |
| 样本概率界 | 控制乘积和均值，再合并所有矩阵条目 | Concentration.lean、SampleCovariance.lean |
| 稀疏矩阵误差 | 将逐项误差转成真正的算子范数；保留等于阈值的条目 | InclusiveThreshold.lean |
| 有限样本源文形式 | 证明固定阈值下超出 3(M′)^(1−q) 倍目标尺度的概率≤4/p² | SourceTheorem.lean |
| 渐近与逆矩阵 | 明确维数增长和稀疏度条件，证明 O_P、概率收敛及逆存在性 | Consistency.lean |

主声明：`gaussian_source_covariance_isBigO`、`gaussian_source_covariance_consistent`、`gaussian_source_inverse_isBigO_and_consistent`。全部样本假设在 `GaussianCovarianceSamples` 中逐项列出，没有假设最终误差界。样本向量之间独立，坐标之间可以相关。

## 范围与复验

- 本次是明确要求 p→∞、0<q<1 的版本，不宣称覆盖原文 Theorem 1 的每个边界情形。精确稀疏 q=0 有独立的有限样本证明；有界维数仍可用有限样本置信界，不属于新的渐近声明。[逐条源文对应](SOURCE-FIDELITY.md)
- 已检查五个锁定库及第六个公开库 lean-CKSD。后者已有精确稀疏的确定性界，因此新增成果定位于完整的近似稀疏统计证明链。未发现该完整结果不等于证明全球不存在；Prove2Me 的相关精确稀疏证明闭包需另外认证才能取得。[查新证据](ECOSYSTEM-AUDIT.md)
- 在本目录运行 `.\Verify.ps1 -IncludeStats` 可复验基线、全部扩展及 POET 核心链，最新计数见最终验收记录。只允许 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。[复现说明](SETUP.md)
- 本地分支 `research/bickel-levina` 保留全部历史；`research/threshold-core` 和提交 `7d815ce` 可恢复确定性基线。没有推送或修改共享远程。

这是已发表统计结果的形式化。POET 核心统计定理的精确范围见最终源文对应；早期确定性核心规格保留在 [theorem-spec.md](theorem-spec.md)。
