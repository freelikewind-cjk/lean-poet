# 项目成果简报

2026 年 12 月 4 日。项目沿日内 POET 得到了一个市场分类定理，并在相邻的组合风险与动态因子研究中给出了两个针对原文猜想的反例。

## 日内 POET 什么时候能估准风险

Li、Linton、Zhang 在 2024 年 3 月的 arXiv 稿中提出研究随行情变化的成交时刻。我们固定原估计器，定义市场族 $S$，其中各股票受一个共同冲击，并共用同一个光滑的报价偏移规则。这个偏移是按成交前等待时长为报价误差加权得到的。在文中两种成交规则及各自的调参下，若偏移只随时间变化，四项原误差界全部成立。若在某个时刻偏移随股价变化，四项分别失败。这两种情形互斥，合起来覆盖整个 $S$。理由是后一种偏移会随价格冲击一起变化，进而改变估计到的瞬时方差。[原文注 3.1(iii)](https://arxiv.org/html/2403.06246v1#S3.SS1) · [市场定义与 A、B 判据](research/endogenous-spot-poet/README.md#market-split)

超出 $S$ 后可以出现混合结果。在指定的成对成交模型中，只让一只股票的偏移随价格变化，四项中的三项会失败，整张矩阵的相对误差却仍能趋零。四项分类有书面证明，Lean 已核验偏移保持方差的充要条件及部分矩阵推导。作者将一般的内生成交留为研究方向，未给出统一的市场全集。[成对成交](research/endogenous-spot-poet/sign-duration-boundary.md) · [随机等待](research/endogenous-spot-poet/poisson-mark-boundary.md) · [混合情形](research/endogenous-spot-poet/breadth-boundary.md)

## 两个有明确答案的原文猜想

**1. 用六天收益估计共同风险，校正后的平均平方偏差可以是无穷大。** Goldberg、Papanicolaou、Shkolnik 在 2022 年 5 月发表于 *SIAM Journal on Financial Mathematics* 的论文中研究如何校正样本估出的共同风险方向。这一方向影响最小方差组合的配置。作者在第 534 页式（25）猜测，股票数乘以校正后优化偏差的平方，其期望有统一的有限上界。[期刊原文第 534 页](https://cdar.econ.berkeley.edu/sites/default/files/publications/the_dispersion_bias_1.2022.pdf#page=14)

我们取六个观测日，让各股票对同一市场冲击的敏感度交替为 1/2 和 3/2，市场冲击与个股噪声都取独立标准正态变量。这个市场满足论文假设。从七只股票起，每个股票数下，优化偏差平方的期望都是正无穷。校正公式的分母几乎肯定非零，但它靠近零时产生的偏差足以使平均平方发散。Lean 从原始收益模型一直验证到式（25）的反例。[原文与证明逐项对照](docs/goldberg-conjecture-25.md) · [Lean 结论](PoetFormal/GoldbergCounterexample.lean)

**2. 一阶滞后估计的波动有时大于二阶滞后估计。** Yu、Chen、Xiao、Han 在 2024 年 7 月的 arXiv 预印本备注 8 中猜测，信号足够强时，将因子冲击的协方差放宽到一般正定矩阵，一阶滞后估计的渐近方差在每个参数方向都不大于二阶估计。我们在同一个符合条件的模型、同一个参数方向算得两者分别为 $11/4$ 和 $650/289$。前者更大，一个方向就足以推翻全方向排序。两种估计的样本目标、形式证明和精确分数复算均已公开。[原文备注 8](https://arxiv.org/html/2407.05624v1#Thmremark8) · [完整推导](research/dynamic-matrix-factor-counterexample/反例与修正.md) · [Lean 定理](PoetFormal/DynamicMatrixFactorTIPUPMinimizer.lean#L364)

## 逐笔行情能够识别多少真实风险

**成交记录完全相同，真实组合方差却可以不同。** Li、Linton、Zhang 在 2024 年 3 月的 arXiv 预印本注 3.1(iii) 中提出研究随行情变化的成交时刻。我们构造了两个市场，成交时钟能读到当下的共同市场状态和开盘前已有的噪声标记，报价噪声幅度未知、有界、严格为正，可以随时间剧烈变化。即使成交近乎等距，两市场在所有采样频率下的每笔成交时间和报价也能完全一样。若有 $p$ 只股票，等权组合在日中的真实瞬时方差在一边是 $1+1/p$，另一边是 $25/16+1/p$。相差 $9/16$，所以仅凭这些数据，任何方法在至少一个市场里都有至少一半概率把方差估错超过 $1/4$。[原文开放方向](https://arxiv.org/html/2403.06246v1#S3.SS1) · [市场范围与证明](research/endogenous-spot-poet/README.md)

Lean 验证了成交时刻构造、两套报价相同，以及给定上述两个真值后任何估计方法的误差下界。具体价格过程的存在性和两个真实方差的计算另有书面证明。原文没有规定所有允许的内生成交机制，这项结果给出了其中一类的识别下界。[书面证明](research/endogenous-spot-poet/common-factor-identification.md) · [Lean 核验范围](PoetFormal/EndogenousSpotIdentification.lean#L56)

## 从经典 POET 到投资组合

Fan、Liao、Mincheva 的 POET 先估很多股票的共同波动，再估扣除共同波动后剩余的关联。原论文于 2011 年 12 月提交预印本，2013 年 9 月发表于 *JRSS Series B*。项目将原定理 3.2 的估计与误差证明写进 Lean。直接用这条误差界，我们证明，若逆协方差估计误差为 $O_P(r)$、归一化预算分母有正下界，则由估计权重造成的真实超额方差为 $O_P(r^2)$。这里的超额方差指与知道真实协方差时所能达到的最小方差之差。[原文](https://arxiv.org/abs/1201.0175) · [形式化范围](POET-SOURCE-FIDELITY.md) · [组合定理](PORTFOLIO-RESULTS.md)

另一个直接推论回应 Caner 等于 2026 年 3 月提交、8 月修订的 arXiv 预印本。夏普比率衡量每单位波动带来的预期收益。当筛选前后的股票名单嵌套、共用部分的对称逆协方差估计块完全相同，并满足文中其余误差与分母条件时，POET 的精度足以使估计的平方夏普比率与真值之比趋于 1。[论文附录 A](https://arxiv.org/html/2603.23300v2#A1.p8.1) · [条件及 Lean 证明](SCREENED-SHARPE.md)

**仍开放的问题。** Dai、Matsuda 在 2026 年 5 月东北大学 DSSR 工作论文中问，可观测因子、隐藏因子和残差同时估计时，下一期整张协方差矩阵的误差按什么速度缩小。我们在一个单参数子模型中得到最佳误差量级，在另一个具体模型中证明预测可以持续偏离真值。整个方法的一般联合误差率仍待解决。[原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17) · [已证范围](DYNAMIC-THEOREMS-AUDIT.md)

本次三组新增审计覆盖 278 条 Lean 声明。逐组记录列明了实际检查的文件、声明数与公理依赖。[验证记录](evidence/2026-12-04-publication-checks.json) · [复验命令](SETUP.md)
