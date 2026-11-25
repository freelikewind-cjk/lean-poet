# 从 Bickel–Levina 出发的 Lean 定理体系：可行性评估

评估日期：2026-11-10。基线提交：`2d91d1e`；研究分支：`research/covariance-extension-study`。

## 结论与“新”的含义

可以建立至少两条相互衔接、有明确应用设定的扩展定理：**观测误差下的阈值协方差保证 → 同一批数据上近似优化的真实损失保证**。现有集中不等式和阈值算子证明可作为主要基础，剩余关键步骤有直接数学证明路线；本文没有宣称两个完整统计定理已经通过 Lean。

“某定理没有被已检查的库收录”不推出“所有后续结果均未被收录”。逻辑上，A 可推出 B，并不排除已有库从另一条定理 C 推出 B；还可能已有一个更一般的 B。此前的库缺失结论也只能覆盖已检查版本，不能覆盖所有公开或私有 Lean 工程。

两条候选结果的统计思想已有文献支持，当前不足以声称数学原创。可争取的是有明确范围的形式化贡献：在同一工程中，从实际随机样本一直证明到决策误差，保留中心化、显式常数、失败概率和数值求解误差。是否首次形式化，仍须针对最终定理签名继续查重。

## 共同设定与符号

有 n≥1 个 p≥1 维零均值随机向量 X_t，样本之间独立，样本内坐标可以相关；共享协方差 Σ。沿用现有高斯/次高斯模型及可测性、矩条件。Σ 对称，Σ_ii≤V，V≥0。用 0<q<1 和 m≥0 表示近似稀疏性：每行满足 Σ_j |Σ_ij|^q≤m。这允许许多小的非零相关性。

S_X 是除以 n 的中心化样本协方差。现有 `sampleCovariance_entry_confidence` 给出逐元素统一界：

P(max_ij |S_X,ij−Σ_ij|>δ)≤α。

这里 δ 不是假设进去的未知统计答案：令 K>0 为现有 Orlicz 次高斯上界，u>0，

- D(n,b,u)=b[8√(u/n)+64u/n]；
- b₁=K²+2K²/log 2，b₂=K/√(log 2)；
- δ=D(n,b₁,u)+D(n,b₂,u)²，α=2(p²+p)exp(−u)。

这些量直接来自已有形式化集中不等式；选择 u 足够大才能得到有用的小失败概率。高斯假设到 K 的转换沿用现有 Gaussian 模块。

## 候选定理 A：带观测误差的稀疏协方差有限样本保证

实际可用数据为 Y_t=X_t+e_t。e_t 是可测误差，可依赖全部 X，不要求误差与样本独立。额外要求提供一个可验证的误差预算：η≥0、β∈[0,1]，且

P(max_i n⁻¹Σ_t e_ti²>η²)≤β。

这可以描述测量误差或估计残差。但“误差预算成立”必须由测量条件、算法误差证明或单独统计定理提供，不能省略。

定义

d=δ+2η√(V+δ)+η²，λ=2d，ε=3m(2d)^(1−q)。

对 Y 的中心化样本协方差 S_Y 施加原论文约定的硬阈值 T_λ：绝对值小于 λ 的元素置零，等于 λ 的保留。候选结论是

**P(‖T_λ(S_Y)−Σ‖op>ε)≤α+β。**

算子范数 ‖·‖op 表示矩阵对单位长度向量的最大放大倍数，它使下一条定理可以控制所有决策方向。

证明路线：在两个好事件的交集上，S_X,ii≤V+δ；中心化不增加误差的平均平方。展开 S_Y−S_X 得到两项 X 与 e 的交叉乘积和一项 e 自乘。柯西–施瓦茨不等式分别控制它们，得到逐元素界 2η√(V+δ)+η²。加上干净样本误差 δ，调用已有 `inclusive_threshold_opNorm_bound`；两个坏事件的并集概率至多 α+β，不需要独立性。

需要补的 Lean 步骤：样本均值的加法性质、中心化平方和恒等式、中心化交叉项界，以及两个事件到阈值估计的连接。已有 `residual_secondMoment_bound` 只覆盖未中心化二阶矩，不能直接冒充这一证明。

在 K、V 固定、log(p)/n→0、u 为 log(p) 同阶时，δ 为 √(log(p)/n) 同阶；若 η 也不超过该量的常数倍，保留原阈值估计速率。若 η 不趋零，则不能由本结论声称一致性。

## 候选定理 B：同一批数据上近似优化的真实损失保证

令 B=T_λ(S_Y)。对决策向量 w 定义 Q_A(w)=wᵀAw；当 A=Σ 时，这是线性组合的真实方差。取非空紧致可行集 F，且其中所有向量满足 ‖w‖₂≤R。令 w* 最小化真实 Q_Σ，令可测的、依赖同一批数据的 ŵ∈F 满足

Q_B(ŵ)≤min_{w∈F}Q_B(w)+τ，τ≥0。

τ 是数值求解允许的误差。紧致性与连续性保证最小值存在；定理对任何满足条件的可测求解器成立，不宣称已经构造了可测最优选择器。

候选结论是：以至少 1−α−β 的概率，

**0≤Q_Σ(ŵ)−Q_Σ(w*)≤2R²ε+τ。**

证明路线：矩阵误差事件同时保证每个 w 的 |Q_B(w)−Q_Σ(w)|≤ε‖w‖₂²。把真实损失差拆成“ŵ 处估计误差 + 估计目标上的优化误差 + w* 处估计误差”，三个部分分别至多 R²ε、τ、R²ε。因此不需要另拆一批样本来评估 ŵ。

F 的范围控制是必要条件；阈值矩阵也未必正定。紧致 F 使此结论不依赖 B 正定，若改成无界可行集则必须另证优化问题良定义。B 依赖 A 的 ε 和失败概率；这构成统计估计到决策保证的完整连接，而不是两个孤立声明。

这条谱范数路线可以处理仅控制欧氏长度的决策集；它不宣称总优于已有按权重绝对值总和控制的结果。具体哪一个上界更小，取决于 m、q、R 及可行集。

## 文献依据与差异

1. **Bickel–Levina, Covariance regularization by thresholding**：2007 年 10 月收稿、2008 年 2 月修订；Annals of Statistics，2008 年 12 月，36(6):2577–2604。它是当前工程的统计基础；当前形式化的适用范围见 `SOURCE-FIDELITY.md`，不能扩大成完整复现论文所有情形。
2. **Fan–Liao–Mincheva, High-dimensional covariance matrix estimation in approximate factor models**：2011 年 5 月收稿、10 月修订；Annals of Statistics，2011，39(6):3320–3356。已阅读[原文](https://arxiv.org/pdf/1105.4292) Assumption 2.2、Theorem 2.1 及相关证明。它明确讨论估计残差和测量误差对阈值协方差的影响。因此 A 的问题设定有依据，但不能把这一思想称为原创。A 的中心化、统一阈值、独立样本和显式有限样本常数也不等同于该文全部模型。
3. **Fan–Zhang–Yu, Vast Portfolio Selection With Gross-Exposure Constraints**：预印本始于 2008 年 12 月；JASA 2012 年 6 月期次，107(498):592–606，正式版本 7 月 24 日在线。已阅读[期刊原文](https://fan.princeton.edu/papers/12/Portfolio-JASA.pdf) Theorem 1 及附录证明。其按权重绝对值总和约束得到估计风险与真实风险的比较。B 改用欧氏长度和谱范数，并显式保留 τ、观测误差与失败概率；这是组合式扩展候选，不足以认定数学原创。

以上两篇扩展文献的原文均已读取；没有把搜索摘要当成全文审查。

## 已有 Lean 工作与查新边界

本次在 `repository-lock.json` 固定的 mathlib、StatsMLlib、StatLean、statlean4、statlib 源码中，检查 portfolio、Markowitz、quadratic risk、residual covariance、contaminated covariance 等相关关键词与匹配文件；结合此前 CKSD 审查，未发现与 A→B 全链条直接匹配的证明。关键词检索不能排除异名或一般化形式。

新增检查 **formal-applied-math/formal-mathfin**，提交 `406ddbb248eb1b4ea7dbc3cb010a1d2de820efbf`。其 [MarkowitzLagrangian.lean](https://github.com/formal-applied-math/formal-mathfin/blob/406ddbb248eb1b4ea7dbc3cb010a1d2de820efbf/MathFin/Choice/Portfolio/MarkowitzLagrangian.lean) 已包含多资产约束方差优化的充分条件；相关文件含协方差半正定、组合方差与优化结果。该文件不是从带误差样本推导 A→B 的证明，但足以说明不能笼统宣称“投资组合后续定理 Lean 都没有”。本次查看源码，未在本工程编译该外部库。

GitHub 连接器检索包括：MathFin 的 `covariance`、`estimation error`，以及相关库中的 `threshold covariance risk`、`contaminated covariance`。结果用于发现候选文件，不作为全球缺失证明。上述提交及查询比“所有 Lean 库都没有”更准确。

## 实际验证与下一步

`Audit/ExtensionFeasibility.lean` 已实现并由 Lean 检查：

- `quadratic_risk_error`：实际矩阵算子范数误差推出二次型误差；
- `approximate_minimizer_excess`：两处二次型误差加近似最优条件，推出 2R²ε+τ。

命令：`lake env lean Audit/ExtensionFeasibility.lean`；退出码 0。两个声明的公理依赖均只有 `propext, Classical.choice, Quot.sound`，没有 `sorryAx`。记录见 `research/extension-probe-verification.txt`。两条是已知基本推导的工程验证，不计作两项数学创新。没有把这次单文件检查描述为重跑全部旧证明验证。

推荐按 A→B 顺序推进完整形式化，先完成中心化扰动与事件连接，再把概率结论接到可测决策函数。最需要实质选择的是 η 的来源：若目标是因子模型，必须继续证明因子估计产生的残差预算；单有 A 并不等于完整 POET。

若要求至少两条**数学文献层面的原创定理**，此次评估还没有达到该标准；需要找到已有理论未处理的条件或更强界，再做针对性查新。若目标是**连贯、可复用的 Lean 统计理论扩展**，上述体系有明确设定、现有证明基础和可克服的形式化步骤，值得推进。
