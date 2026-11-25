# POET 核心结果：最终源文对应

核对日期：2026-11-11。原文为 Fan–Liao–Mincheva, *Large Covariance Estimation by Thresholding Principal Orthogonal Complements*，初稿 2011-12-30、修订 2013-01-14，JRSS Series B 75(4)，2013 年 9 月，603–680。[原文及版本记录](https://arxiv.org/abs/1201.0175)。实际阅读本地原文 `../../work/papers/poet.pdf` / `poet.txt`，以下页码为 PDF 页码。

## 验收范围

这里形式化的是固定真实因子数 K、维数和样本数共同增长时，实际 IC1/IC2 选择器和实际 PCA/POET 估计器的核心统计结论。不是全篇论文；不包含增长 K 的工作论文版本、交叉验证选择阈值常数或应用部分。既有数学的形式化与数学原创、全球首次形式化分别判断。

| 原文对象 | 实现与对应 |
|---|---|
| 模型、零均值与标准化，§2.1–2.3，尤其 PDF 11 页 | `FixedFactorSource` 的实际观测为 BFᵀ+U；`factor_moment` 是 E(ffᵀ)=I。源记录有噪声零均值，因子零均值通过 `observed_population_covariance` 的明确 `hf0` 前提把 BBᵀ+Σu 识别为真正协方差。原文 PDF 11 页明确采用 Ey=Ef=0。没有把原始二阶矩偷偷称为协方差。 |
| Assumption 3.1，PDF 13 页 | `strong_factor` 对 BᵀB 的全部 K 个有序特征值给出 4dp 下界；上界由固定 K 和有界载荷推出。统一常数、有限前缀及严格/非严格不等式采用可缩小/放大的常数表述。 |
| Assumption 3.2(i)，PDF 14 页 | `stationary`、`mean_u`、`cross_moment`；Z 可以就是联合 (f,u) 状态。不是把因子与噪声独立作为一般定理假设。 |
| Assumption 3.2(ii) | `noise_row_bound` 对称协方差的行绝对值和上界；主定理的 `hNc : Coercive Σu κ` 表达统一正特征值下界；`hvar` 是真实乘积方差正下界。`hpop` 的对角正下界是该强制性条件作用于单位坐标向量的直接结果，不是新增统计条件。 |
| Assumption 3.2(iii) | 原文无额外前因子的指数幂尾界直接存入 `factor_tail`、`residual_tail`，所有正阈值均量化。乘积和中心化时产生的前因子在中间证明中保留。 |
| Assumption 3.3 | 实际过去/未来 sigma 代数的 alpha 系数满足 exp(-c n^r)，保留一般时间依赖。接口只要求正指数，不额外要求原文的 3/ru+1.5/rf+1/r>1，因此覆盖原文条件；这里不把这一接口放宽宣传成原创统计结论。 |
| Assumption 3.4，PDF 15 页 | `loading_bound`、实际中心化残差内积的归一化四阶矩、实际向量载荷噪声的归一化四阶矩；另显式携带有限矩蕴含的可积性，避免 Lean 中不可积积分总化造成空洞假设。 |
| 增长条件 | p,T→∞，log p=o(T^(γ/6))、T=o(p²)；γ⁻¹=3/ru+1.5/rf+1/r+1。最终声明没有换为独立样本或已知 K。 |
| 因子数选择 (2.14) | 固定候选上界 M≥K，实际最小化损失×exp(k g)，正损失时与 log 损失+k g 等价。零损失按扩展实数 log 约定优先，平局取最小 k；不是使用 Lean 的 log 0=0。IC1、IC2 的一致性从源条件证明，不作为最终输入。 |
| 实际 PCA 与对齐 | 有序特征值、确定且可测的正交特征基、实际 Khat 列；对齐为 K 与 Khat 间的矩形矩阵。Khat=K 时等于原 H 的转置约定；选错时仍定义真实误差并保留坏事件概率，没有将误差置零。 |
| 自适应残差阈值 (2.11)、(3.2) | 同一观测样本的实际 PCA 残差；经验乘积方差 thetaHat；阈值 C sqrt(thetaHat) omega；对角线保留。C0 存在后，任意一次固定 C≥C0 都成立，不按每个失败概率重新选 C。 |
| q 稀疏性 | 0<q<1 采用行绝对值 q 次幂和；q=0 单独采用非零支持计数，不用 0^0 代替支持指示。 |

## 对应的主结论

记 omega=sqrt(log p/T)+1/sqrt(p)，r=m omega^(1-q)（q=0 时 r=k omega）。O_P 在 `Consistency.lean` 中展开为明确的概率量词。

1. **Theorem 3.3，PDF 19 页**：`SelectedRecovery.selected_joint_recovery_original_rates`，实际随机维数下的载荷最大欧氏误差 O_P(omega)，因子最大欧氏误差 O_P(T^(-1/2)+T^(1/4)/sqrt(p))。不是固定坐标误差或事先假设恢复率。
2. **Corollary 3.1，PDF 19 页**：`SelectedCommonComponent` 的共同成分逐元素统一误差，O_P((log T)^(1/rf) sqrt(log p/T)+T^(1/4)/sqrt(p))。
3. **Theorem 3.1，PDF 15–16 页**：`POETResidual`、`POETResidualExact`、`POETResidualInverse`，实际阈值残差协方差的 L2 算子误差 O_P(r)；r→0 时实际残差逆的同阶误差和一致性。
4. **Theorem 3.2，PDF 17–18 页**：`POETTheorem32.selected_POET_theorem_3_2_approximate_sparse` 和 `_exact_sparse` 将同一估计器、同一 C 的三条结论合并：最大条目误差 O_P(omega)；相对 Frobenius 误差 O_P(sqrt(p) log p/T+r)；r→0 时实际完整估计矩阵奇异概率→0，完整逆误差 O_P(r) 并依概率趋零。

相对 Frobenius 范数确实是 p^(-1/2)‖Σ^(-1/2)EΣ^(-1/2)‖F，见 `RelativeFrobenius` 与 `CovarianceWhitening`，不是普通 Frobenius 范数或 L2 算子范数。逆是 Lean 的真实矩阵逆，奇异分支没有人为删除；另有奇异概率 1/(n+1) 的审计实例检查这一边界。

一般阈值规则只要求两个确定性性质时，概率不等式也可按外测度解释。对联合可测的规则，`PCAMeasurable`、`POETPrecisionEvents`、`RelativeCovarianceSource` 已证明误差和奇异事件可测；具体硬阈值满足这一要求，完整实例采用硬阈值。因此对实际使用的规则是普通概率。不能对任意非可测阈值规则也声称普通概率。

## 完整实例与新旧范围的可检查分离

`TernarySourceLaw` 到 `TernaryPOETInstance` 构造每个标量取 -2、0、2，概率分别 1/8、3/4、1/8 的模型：均值 0、方差 1、四阶矩 4。单个共同因子、所有载荷为 1、残差总体协方差 I，p=T=n+2，真实 K=1，候选 0/1/2。IC1 和 IC2 都由数据实际选择，源参数、尾界、平稳/混合、全部矩条件和增长条件均已证明。

由 `actual_covariance`，观测总体协方差对角为 2、非对角为 1。`full_precision` 在这一完整模型上证明实际 POET 逆误差趋零。独立性仅用于构造此具体例子，没有替代一般定理的混合条件。

`DenseBaselineSeparation` 进一步证明：任意 q≥0 和任何覆盖该真实总体矩阵行 q 次幂和的预算 m，都有 m≥p；当 p=T 时，直接稀疏阈值定理的尺度 m(log p/p)^((1-q)/2)≥log p→∞。这是旧定理的消失误差率条件无法满足的正式证据；它不等于证明所有直接阈值估计器都不一致。此例还有非高斯分布差异，但上述稀疏率障碍本身独立于分布，因此新旧差别不是仅由高斯假设造成。

结论：两项新增核心结果涵盖不可观测因子的实际恢复、随机因子数选择、残差自适应阈值及稠密总体逆估计，超出直接稀疏协方差定理的小型误差传递。它们是同一篇 2013 年论文的相连核心结果，不是两篇新论文，也不是我们发现的新数学定理。首次性另见 `POET-NOVELTY-AUDIT.md`。
