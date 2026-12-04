# 逐笔数据与潜在风险的先行研究

Li、Linton、Zhang 于 2024 年 3 月公开 arXiv 稿，2025 年 3 月 19 日的澳门大学工作论文保留了注 3.1(iii)。其核 POET 用每笔成交之前的时长为报价加权，再提取共同因子、估计剩余协方差。作者提出，将原采样假设改到什么程度能允许成交时间受市场影响，仍有待研究。第 5 节以 353 只股票、66 个交易日的行情估计日内风险矩阵。[原算法](https://arxiv.org/html/2403.06246v1#S2.SS3) · [原问题](https://fba.um.edu.mo/wp-content/uploads/RePEc/doc/202523.pdf#page=14) · [实证样本](https://arxiv.org/html/2403.06246v1#S5)

“同一份行情可能隐藏不同波动率”在高频金融中已有明确先例。以下结果解释本项目反例与它们的关系。

- Yingying Li、Mykland 于 2007 年 8 月在 *Bernoulli* 发表的工作研究了成交价如何随潜在价格变化。定理 1 表明，按文中条件对带噪成交价作两尺度估计，会得到一个变换后价格过程的累计二次变差。[模型及定理 1](https://arxiv.org/pdf/0709.0440#page=3)
- Aït-Sahalia、Jacod 在 2014 年 7 月由 Princeton University Press 出版的《High-Frequency Financial Econometrics》§7.1.3 给出取整行情的先例。即使连续观察整条取整后的价格路径，潜在价格的二次变差仍可能无法确定。[原书第 214 页](https://ndl.ethernet.edu.et/bitstream/123456789/44413/1/266.pdf#page=239) · [出版页](https://academic.oup.com/princeton-scholarship-online/book/43500/chapter-abstract/363953695)
- Chong、Delerue、Li 在 2021 年 6 月的预印本、2025 年 1 月在线发表于 *JASA* 的论文中分析了布朗价格叠加独立分数布朗噪声。在特定粗糙度区间，不同常数波动率可以给出相互绝对连续的观察路径律，由此排除同时一致的估计。[原文命题 2.3](https://arxiv.org/pdf/2106.16149#page=6) · [期刊](https://doi.org/10.1080/01621459.2024.2428466)

本项目核对的具体组合是一个强共同因子、稀疏的个股剩余风险、近等距的内生成交时刻，以及未知但有正下界的确定报价噪声幅度。构造使所有频率的完整时间戳和报价逐项相同，同时让等权组合在日中的真实方差相差 $9/16$。截至 2026 年 12 月 4 日，所核对的论文中未找到包含这组条件和结论的同一构造。[数学证明](common-factor-identification.md) · [本项目的 Lean 命题](../../PoetFormal/EndogenousSpotIdentification.lean#L56)
