# 已实现的协方差到决策定理体系

**2026-11-10 定位修正：以下 A、B 是正确且完整验证的辅助扩展，但不满足用户要求的“论文核心结论级别、具有实质新内容的数学形式化里程碑”。A 主要是给定误差预算后的扰动传播，B 主要是标准优化比较；它们不应计作已交付的两项重大后续里程碑。此前把形式化正确性验收等同于研究目标达成，是选题与验收标准上的错误。详见 `research/milestone-scope-correction.md`。**

目标：已有统计数学的完整 Lean 形式化扩展，而非数学原创声明。当前结果的查新结论严格限于 `research/library-audit-20261110.json` 与既有源码审查范围。

## 两条主定理

### A. `noisy_threshold_covariance_confidence`

独立零均值次高斯向量 X_t 具有共同协方差 Σ；每行满足 Σ_j|Σ_ij|^q≤m（0<q<1），且 Σ_ii≤V。次高斯条件的含义是控制大幅偏离的概率；高斯版本 `gaussian_noisy_threshold_covariance_confidence` 已将此条件从真实联合高斯分布及对角方差界推出，不要求样本内坐标独立。

观测为 Y=X+e。误差可依赖 X，要求给出其均方预算 E≥0：除概率 β 的事件外，每个坐标的 n⁻¹Σ_t e_ti²≤E。这是外部观测误差条件，不是假设协方差估计已经准确。

定义 D(n,b,u)=b(8√(u/n)+64u/n)，

δ=D(n,K²+2K²/log 2,u)+D(n,K/√(log 2),u)²，
d=δ+2√((V+δ)E)+E，ε=3m(2d)^(1−q)，α=2(p²+p)e^(−u)。

对真正减去样本均值、除以 n 的样本协方差进行阈值化，阈值取 2d，等于阈值时保留，得到

**P(‖Σ̂−Σ‖op>ε)≤α+β。**

证明调用链：样本均值加法 → 中心化不增加平方误差 → 交叉项的柯西–施瓦茨界 → 已证明的样本集中界 → 稀疏阈值算子界 → 坏事件并集界。没有将干净样本集中结论改成假设。

### B. `noisy_decision_excess_confidence`

Q_A(w)=wᵀAw。可行集 F 中的向量长度不超过 R；w* 是真实 Q_Σ 的最小化者，ŵ 是使用同一批 Y 得到的可测决策规则，在估计目标 Q_Σ̂ 上距离最优值至多 τ≥0。

将 A 的全部样本、观测误差与稀疏性假设直接带入，得到

**P(不满足 0≤Q_Σ(ŵ)−Q_Σ(w*)≤2R²ε+τ)≤α+β。**

这里的估计矩阵是 A 中同一个 Σ̂，不是任意假设为准确的矩阵；概率界实际调用 A。无需样本分割，也不假设 ŵ 与数据独立。

`exists_quadraticRisk_minimizer` 另证：非空紧致 F 上任意实矩阵的二次型都有最小值，因而不需要错误地假设阈值后矩阵必为正定。主定理接收满足条件的可测近似求解器，不包含一般可测选择定理，也没有声称实现数值优化算法。

## 原文依据与准确范围

- Bickel–Levina，*Covariance regularization by thresholding*，2007 年 10 月收稿、2008 年 2 月修订，Annals of Statistics 2008 年 12 月。沿用本工程已完成的独立高斯/次高斯集中与稀疏阈值证明；旧基线的完整范围仍见 `SOURCE-FIDELITY.md`。
- Fan–Liao–Mincheva，*High-dimensional covariance matrix estimation in approximate factor models*，2011 年 5 月收稿、10 月修订，Annals of Statistics 39(6)，2011。[原文](https://arxiv.org/pdf/1105.4292) Assumption 2.2、Theorem 2.1 支持估计残差/测量误差设定。A 是相关已知误差传播方法的显式有限样本、中心化、统一硬阈值版本；不是该文含时间依赖和自适应阈值的完整 Theorem 2.1。没有证明因子估计器本身的残差预算，不称完整 POET。
- Fan–Zhang–Yu，*Vast Portfolio Selection With Gross-Exposure Constraints*，预印本 2008 年 12 月；JASA 2012 年 6 月期次、7 月正式在线。[原文](https://fan.princeton.edu/papers/12/Portfolio-JASA.pdf) Theorem 1 与附录提供估计误差到真实风险的比较。B 使用欧氏长度/算子范数并纳入 τ 与观测误差，未冒充原文的权重绝对值总和版本或其期望不等式。

因此成果定位是：**已知数学机制的完整、明确条件下的统计定理体系；本次审查范围内未找到等价的完整 Lean 链条。** 不把两个基本扰动引理算作两项新形式化成果，也不声称已经证明全球首次。

## 验证入口

运行 `./Verify.ps1 -IncludeStats`，同时覆盖旧证明及新增模块。

2026-11-10 12:19:34（Asia/Shanghai）完整命令退出码 0：共 57 项公理检查、27 个边界/模型例子通过。独立审查未发现 Critical/Important 问题；两个非阻断例子改进与范围取舍见 `EXTENSION-REVIEW.md`。证明提交为 `95956a6`，本轮源文件哈希见 `evidence/extension-source-hashes.json`。

- `Audit/CovarianceDecision.lean`：10 个公理依赖检查、6 个边界例子，包括零误差、中心化消除常量误差、观测误差消除样本变化、非正定估计下紧致最小值和精确优化。
- `Audit/CorrelatedGaussian.lean`：从标准高斯乘积测度构造独立样本；每个样本的两个坐标完全相关。实际构造均值、协方差与非零观测误差预算后，调用 A 的高斯版本，避免只有抽象接口而没有可实现模型。
- 验证成功与否以 `evidence/verification-summary.json` 及对应日志为准；本说明不替代实际命令结果。

## 手机通知状态

2026-11-10：Dot 插件搜索未返回可用接口。三个浏览器控制入口超时；随后 Computer Use 因无法可靠识别当前浏览器网址而中止操作。本轮没有发出 Dot 手机通知，没有声称已接通。此项仍待恢复可用的受支持通知入口后完成。
