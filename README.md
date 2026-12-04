# 从稀疏协方差到未知因子 POET：Lean 形式化

概率论中，方差告诉我们一个变量波动多大，协方差告诉我们两个变量怎样一起波动。如果很多变量都受同一个冲击影响，协方差矩阵可能几乎处处非零。POET 先从数据中找出共同波动，再估计扣掉共同波动后的剩余联动。这样，即使整个矩阵稠密，也可以利用剩余部分的稀疏结构。

**项目主定理是 Fan–Liao–Mincheva 的 POET Theorem 3.2。** 项目在 Lean 中证明了从样本选择因子数、恢复共同因素、阈值化剩余矩阵到三种误差保证的完整链。三种保证分别控制协方差的最大条目误差、总体相对误差，以及在相应收敛条件下逆协方差的最坏方向误差。原论文于 2011 年 12 月提交初稿、2013 年 1 月修订、2013 年 9 月刊于 *JRSS Series B*。Theorem 3.3 给出恢复未知共同因素的误差率，Theorem 3.1 控制剩余协方差。[原文 §2–3](https://arxiv.org/pdf/1201.0175) · [原文与 Lean 逐条对应](POET-SOURCE-FIDELITY.md) · [主定理代码](PoetFormal/POETTheorem32.lean)

**从概率论一开始读。** [定理知识库](THEOREM-KNOWLEDGE-BASE.md) 从期望、方差、协方差出发，用同一个例子接到高维样本估计、共同因子、主定理和组合风险。每个证明环节都链接到对应的 Lean 模块，末尾有 3–5 分钟的汇报顺序。

**形式化成果与实例。** 当资产数和观测期数一起增长时，项目构造的稠密随机模型超出了旧直接稀疏定理的一致性适用范围，而实际 POET 的逆估计误差在同一模型中依概率趋零。定理保留论文的时间依赖、维数增长条件和实际因子数选择。公开查新与验收材料记录了已有工作的范围和项目的机器复验证据。[范围分离证明](PoetFormal/DenseBaselineSeparation.lean) · [完整实例](PoetFormal/TernaryPOETInstance.lean) · [查新记录](POET-NOVELTY-AUDIT.md) · [核心证明验收](POET-FINAL-REVIEW.md)

## 2026 年 12 月 4 日成果简报

**这段时间，两个论文作者明确写下的猜想有了反例。** Goldberg 等猜想校正后的组合优化偏差有有限的平均平方上界。一个满足全部假设的六天收益模型中，从七只股票起这个期望就是无穷大，完整反例已通过 Lean。Yu 等对两种动态估计器的排序猜想也在强信号模型的一个参数方向上反转，已于 12 月 1 日公开。[三分钟成果简报](RESULTS.md) · [Goldberg 原文与证明](docs/goldberg-conjecture-25.md) · [Yu 反例](research/dynamic-matrix-factor-counterexample/反例与修正.md)

**日内 POET 的市场分类。** 固定一个共同市场因子及文中两种成交规则，让所有股票使用同一个有界光滑的报价偏移函数。偏移只随时间变，原估计器四项误差全部达标。若在某个时点随价格变，四项全部失守。两类穷尽这个模型族。若允许只给一只股票加入价格反馈，在给定调参下就会出现三项失败、整体相对误差仍趋零的情形。[适用条件、书面证明和 Lean 覆盖范围](research/endogenous-spot-poet/README.md#market-split)

**日内风险识别和筛股。** 成交可以随行情变化、报价噪声幅度未知且可剧烈变化时，两套完全相同的逐笔记录可以对应相差 $9/16$ 的日中组合方差。另在股票名单嵌套且共享同一估计矩阵块等条件下，POET 误差界足以保证筛股后平方夏普比率的相对误差趋零。[日内市场的具体条件](research/endogenous-spot-poet/README.md) · [筛股条件与证明](SCREENED-SHARPE.md) · [本次验证记录](evidence/2026-12-04-publication-checks.json)

## 2026 年 12 月 1 日公开的研究结果

- **静态最小方差组合直接使用 POET 的误差界。** 设 $p$ 是资产数，$r$ 是 POET 逆协方差估计的误差率。在原定理条件和预算分母有统一正下界时，估计权重的误差为 $O_P(r/\sqrt p)$，同一组权重在真实协方差下的绝对超额方差为 $O_P(r^2)$。固定真实因子敞口还可控制相对风险。[预算约束证明](PORTFOLIO-RESULTS.md) · [固定敞口证明](FIXED-EXPOSURE-RESULTS.md)
- **动态矩阵因子模型有一个效率排序反例。** Yu 等在 2024 年 7 月的 arXiv 预印本备注 8 中猜想，强信号下一阶滞后估计在每个参数方向上的渐近方差都不超过二阶估计。构造的模型中，同一方向的两个方差为 $11/4$ 与 $650/289$，一阶更大。证明使用两种动态估计量各自的样本目标。[原文备注 8](https://arxiv.org/html/2407.05624v1#Thmremark8) · [推导与精确复算](research/dynamic-matrix-factor-counterexample/反例与修正.md) · [Lean 定理](PoetFormal/DynamicMatrixFactorTIPUPMinimizer.lean#L364)
- **动态协方差预测已证明两项特殊结论。** Dai、Matsuda 在 2026 年 5 月东北大学 DSSR 工作论文 §3.5 提出 DCC-ePOET 的一般误差率问题。对可直接观测残差、仅一个未知参数的平稳子模型，$N$ 个资产、$T$ 期数据的一步预测最优最坏情形误差为 $\Theta(N/\sqrt T)$，误差用未归一化的矩阵谱范数衡量。另一个含可观测和隐藏因子的具体模型中，若正阈值目标以趋于一的概率正定，则实际拟合的下一期总协方差误差以至少固定正概率超过一个正常数。一般联合收敛率仍待解决。[原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17) · [子模型上下界](PoetFormal/DCCForecastLowerBound.lean#L306) · [实际估计器反例](PoetFormal/DCCFixedTerminalQmlExample.lean#L105)
- **动态投资组合的条件风险界。** 若因子、载荷和残差误差合成的上界至多为真实协方差最小特征值下界的 10%，则在同一凸约束集合内，估计组合的真实超额方差至多为最优方差的 $1/99$。10% 是使用该定理的条件。[Lean 定理及假设](PoetFormal/DCCEpoetPortfolioRisk.lean#L14)

[模型、假设与证明索引](DYNAMIC-THEOREMS-AUDIT.md) · [发布记录](PUBLICATION.md) · [复验方法](SETUP.md)

## 基线与历史记录

以下记录写于 2026 年 11 月。各段中的待办指当日状态。项目目前已完成的部分见[成果简报](RESULTS.md)和[主定理验收](POET-FINAL-REVIEW.md)。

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
