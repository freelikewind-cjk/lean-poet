# 筛股后最小方差组合的夏普比率

Caner、Capponi、Sun、Tan 在 2026 年 3 月发布、8 月修订的 arXiv 预印本《Designing Agentic AI-Based Screening for Portfolio Investment》中，在附录 A 的假设 A.2 后明确猜测，采用 Fan 等人给出的逆协方差谱范数一致性，定理 A.1 的一致性结论仍成立。第 4.1.3 节识别了 POET 估计器并说明如何用于配置。[猜想原句](https://arxiv.org/html/2603.23300v2#A1.p8.1) · [定理 A.1](https://arxiv.org/html/2603.23300v2#A1.p70.1) · [实证方法](https://arxiv.org/html/2603.23300v2#S4.SS1.SSS3)

## 命题

记目标股票数为 $d=p^*$，实际选入数为 $h=\hat p$。令 $\Gamma$ 为目标股票的逆协方差，$\mu$ 为平均收益向量，$\mathbf1$ 为全 1 向量。令 $A=\mathbf1^\top\Gamma\mu$，$B=\mathbf1^\top\Gamma\mathbf1$。最小方差组合的夏普比率为 $A/\sqrt B$。在实际入选的股票上用估计值计算相应的 $\hat A,\hat B$。分子和分母都用同一份名单。

设两份股票名单嵌套，逆协方差估计矩阵对称，按作者式 (A.1)–(A.2) 排序后，两份名单在重合股票上的估计块逐项相同。若 $|h-d|/d$ 依概率趋零，目标块逆协方差的谱范数误差和均值的最大坐标误差也依概率趋零，则在下述界成立时，

$$\frac{(\hat A/\sqrt{\hat B})^2}{(A/\sqrt B)^2}\xrightarrow{P}1.$$

| 原文条件 | 证明中使用的位置 |
|---|---|
| A.1 与式 (A.1)–(A.2) | 按次观察在共同顺序中取较小和较大股票池，共用同一个估计矩阵的重合块，允许多选或少选。仅仅选对数量并不足以让两个不同名单的矩阵相同。 |
| Condition A.1 | 变动股票所涉及的子块行绝对和有界。对称性将相应的行界转为列界。Lean 的 `fringe_of_blocks` 给出统一常数。 |
| A.2 的谱范数替换 | 目标块误差 $E$ 满足 $\|E\|_{\rm op}=o_P(1)$。 |
| A.3–A.4 | 平均收益有界，坐标估计误差一致趋零，目标精度矩阵的最大行绝对和有界。这也保证估计均值在概率趋于一的事件上有界。 |
| A.5 | $|A|/d$ 与 $B/d$ 有统一正下界。后者只需在预算方向成立，原文 A.5(ii) 的最小特征值条件蕴含它。 |

## 证明

对目标块，Cauchy–Schwarz 给出 $|\mathbf1^\top E v|/d\leq\|E\|_{\rm op}\|v\|_2/\sqrt d$。取 $v=\mathbf1$ 或估计均值向量，右边都依概率趋零。对多选或少选部分，将双重求和拆成额外的行与列。子块行列和有界，每多一只股票对这两项之和的贡献有统一上界，除以 $d$ 后误差为 $O_P(|h-d|/d)$。目标均值的估计误差由 A.3–A.4 控制。因此 $\hat A/A$ 和 $\hat B/B$ 都趋于 1，且 $\hat B$ 以趋于一的概率为正，得到所需的平方比结论。[Lean 通用证明](PoetFormal/ScreenedSharpe.lean)

项目的 POET 推论从近似稀疏模型的样本协方差构造目标股票块，直接调用已有定理获得逆矩阵谱范数一致性。其他股票的估计块和平均收益仍满足上表中的筛股条件。对任意名单重新拟合 POET 时，需要另外核实共同块兼容性；分别取两个协方差子矩阵再求逆通常没有这种兼容性。本结果评价夏普比率估计误差，不预测策略收益。[POET 推论](PoetFormal/POETScreenedSharpe.lean) · [POET 原文定理 3.2，2013 年《JRSS B》](https://arxiv.org/html/1201.0175#S3.Thmthm2)

## 复验

从项目根目录执行 `lake build`，再执行 `lake env lean Audit/ScreenedSharpe.lean`。公理审计覆盖谱误差界、分块界、预算方向下界、概率极限定理及 POET 推论。
