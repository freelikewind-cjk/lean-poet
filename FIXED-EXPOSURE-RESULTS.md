# 固定因子敞口的相对风险保证

设资产的真实协方差为 `BBᵀ + N`。`B` 是载荷矩阵，表示各资产对共同因子的敏感度，`N` 描述扣除共同因子后的联动。组合的因子敞口是 `Bᵀw`。投资者可以规定敞口等于同一个目标，并同时加上预算、多头或其他凸约束。固定敞口是公开优化软件支持的设定。[MOSEK 因子模型](https://docs.mosek.com/portfolio-cookbook/factormodels.html) · [Cvxportfolio 因子约束](https://www.cvxportfolio.com/en/stable/constraints.html)

## 证明结论

在同一个凸可行集内，所有权重产生的共同因子方差相同。设 `x` 按真实协方差最优，`y` 按 POET 输出的残差协方差最优。若真实残差协方差的最小特征值至少为 `κ > 0`，估计它的算子范数误差至多为 `ε < κ`，则

```text
0 ≤ 真实方差(y) − 真实方差(x)
  ≤ [ε² / (κ² − ε²)] × 真实方差(x)。
```

证明沿两组权重之间的线段使用估计目标的一阶最优性，再用真实残差方差的曲率控制二次项。它覆盖位于约束边界的最优解。以同一个样本误差事件，同时控制具有固定真实敞口的各个凸可行集。精确与近似稀疏的 POET 残差算子误差为 `Oₚ(r)` 时，得到相对超额方差 `Oₚ(r²)`。[有限样本定理](PoetFormal/FixedExposurePortfolio.lean) · [POET 概率结果](PoetFormal/POETFixedExposurePortfolio.lean)

若按残差协方差求出的组合仍有真实因子方差，可把它限制在 `a‖y‖²` 以内。此时，与同一凸可行集内任一比较组合相比，真实方差的倍数上界为 `(1 + a/κ)κ²/(κ² − ε²)`。这条界量化了遗留的因子风险。若按估计敞口和真实敞口定义出不同的可行集，还需控制两者的最优风险差。[有限样本定理](PoetFormal/FixedExposurePortfolio.lean)

## 同一个随机模型中的实例和反例

在 `p=T`、两组载荷为 `+1/-1`、残差协方差为单位矩阵的模型中，等权组合符合预算、多头和零敞口约束。真实最优方差恰为 `1/p`。用 IC1 或 IC2 从数据选因子数，再以 POET 阈值化残差协方差求解，可得到相对超额方差 `Oₚ(r²)`，其中 `r = √(log p / p) + 1/√p`。

给每个载荷统一加上 `1/√p` 后，估计零敞口仍存在多头解。然而全额投资使这些组合的真实敞口都等于 `−1/√p`。这一项单独贡献 `1/p` 方差，残差方差至少为 `1/p`，所以任何估计零敞口组合的真实方差都至少是原真实零敞口最优值的两倍。这个结论甚至适用于精确给出残差协方差时。统一偏差是构造的扰动，实例未将它归因于 POET 的载荷估计过程。[Lean 实例和反例](PoetFormal/TernaryFixedExposurePortfolio.lean)

## 与已有论文的关系

Fan、Liao、Mincheva 的 POET 原论文于 2013 年 8 月在线发表，同年 9 月刊于 *JRSS B*。Ding、Li、Zheng 的论文于 2020 年 6 月完成公开稿，2021 年 5 月刊于 *Journal of Econometrics*，已经研究了其统计因子模型下的最小方差组合相对风险一致性。这批成果在本项目新增的是固定真实敞口下的有限样本界、对实际 POET 的证明连接，以及同一模型里的载荷偏差反例。它的定位是可复验的 Lean 扩展，数学优先权尚未独立核实。[POET 原文](https://doi.org/10.1111/rssb.12016) · [Ding 等预印本](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=3628496) · [期刊论文](https://doi.org/10.1016/j.jeconom.2020.07.013)

Carvalho 与 Palma 于 2026 年 10 月在 *Mathematics* 发表单因子研究，指出按估计载荷施加等式约束会产生实际敞口偏差，并用置信集限制偏差。这里的反例补充了一个明确的高维尺度：每项载荷的误差降到 `1/√p`，仍足以使真正的零敞口风险基准至少翻倍。[论文 §3](https://doi.org/10.3390/math14203743)

## 复验

在已配置 Lean 4.35.0 和锁定依赖的目录内运行：

```powershell
lake build
lake env lean -DautoImplicit=false Audit/FixedExposurePortfolio.lean
```
