# Goldberg、Papanicolaou、Shkolnik 猜想（25）的 Lean 核对

**2026 年 12 月 4 日复核。** 对照 2022 年 5 月发表于 *SIAM Journal on Financial Mathematics* 的《The Dispersion Bias》期刊版。第 534 页的猜想要求，对每个满足假设的固定观测天数和市场模型，股票数乘以校正后优化偏差平方的期望有统一的有限上界。[原文第 534 页](https://cdar.econ.berkeley.edu/sites/default/files/publications/the_dispersion_bias_1.2022.pdf#page=14)

**原文式（25）在一个符合假设的单因子市场中为假。** 取六个观测日，股票对共同因子的载荷交替为 1/2 和 3/2。市场因子和每只股票的噪声都是独立标准正态。对每个股票数 $p>6$，用作者方法从收益矩阵选出方向并校正后，优化偏差平方的期望均为正无穷。

`gaussianCounterexample` 证明上述逐维结论。`manuscript25_supremum_infinite` 证明原文上确界等于正无穷，式中的倍数 $p$ 放在期望内。这两个定理均无外部证明前提。

| 期刊原文 | 具体化及 Lean 可核对处 |
| --- | --- |
| 式（8）及共同概率空间 | `seedLaw` 同时生成六天市场收益与无限多只股票的噪声。任意股票数都截取同一列股票的前缀。`returns` 给出每只股票每天的收益，即固定载荷乘市场收益再加个股噪声。|
| 假设 2.1、2.3 | 市场和噪声各坐标均为独立标准正态。`seed_mean`、`seed_variance`、`distinct_seed_cross`、`market_coordinate_nonzero` 核对零均值、单位方差、不同坐标乘积均值为零和市场收益几乎处处非零。`seeds_independent` 和 `seeds_standard_normal` 给出独立性与同分布。|
| 假设 2.2、式（9） | 载荷依次为 1/2、3/2。`exposure_mean_limit` 与 `exposure_dispersion_limit` 分别给出原文均值极限 1 和相对离散度极限 1/2，涵盖奇偶股票数。|
| 猜想额外的矩条件 | `uniform_eighth` 给出所有噪声八阶矩的同一个有限上界。`six_day_fourth` 与 `six_day_inverse_fourth` 验证六天市场向量长度的四次方和负四次方可积。|
| 式（10）—（12） | `leadingDirection` 从收益矩阵的未中心化二阶矩选最大特征值的单位特征向量，取与等权单位方向内积非负的符号。`leading_eq`、`leading_maximal`、`leading_unit`、`leading_sign` 核对这四个属性。`relativeGap` 从其余非零特征值的平均值计算原文的相对间隙平方。|
| 式（17）、（19）、（21）、（23） | `sampleBias` 从未经简化的校正方向计算偏差。`sampleBias_eq23` 在两个分母均非零时，证明它等于期刊版式（23）。|
| 式（25） | `gaussianSecondMoment` 对同一收益模型下的平方偏差取可表示正无穷的非负积分。`scaledMeanSquare` 直接对股票数乘以平方偏差取期望。`manuscript25_supremum_infinite` 给出全体正整数股票数上的上确界。单独的七只股票已足够否定上界，`gaussianCounterexample` 另外给出每个 $p>6$ 的发散。|

这些对应关系可对照[原文假设 2.1、2.2](https://cdar.econ.berkeley.edu/sites/default/files/publications/the_dispersion_bias_1.2022.pdf#page=8)、[假设 2.3、样本矩阵和特征向量](https://cdar.econ.berkeley.edu/sites/default/files/publications/the_dispersion_bias_1.2022.pdf#page=9)、[校正公式及式（23）](https://cdar.econ.berkeley.edu/sites/default/files/publications/the_dispersion_bias_1.2022.pdf#page=13)。

## 发散来自分母附近的样本

记预算单位方向为 z，真实因子单位方向为 b，样本第一特征方向为 h。置 a = ⟨h,z⟩、m = ⟨b,z⟩、s = ψ²。式（23）给出偏差

$$
m-\frac{a\langle b-mz,h\rangle}{s-a^2}.
$$

两种载荷保证真实方向在 z 的垂直方向有非零分量，见 `witness_transverse`。固定 0 < s < 1，把 h 取为标准高斯向量除以自身长度。固定其余坐标后，记沿 z 的高斯坐标为 x，其余坐标平方和为 R。分母化简为与 sR − (1−s)x² 成比例的量。几乎每组固定的其余坐标都给出一个正根，分子在该根非零。当 x 从邻域趋近该根时，平方损失具有不可积的二阶极点。`gaussianSphereBias_infinite` 在实际的标准高斯积分下验证了这个结论。`divergent_for_every_extension` 进一步验证，配合下述已证的联合分布，给分母恰为零的样本任取可测的非负损失，都不能消除邻域造成的发散。

`paper_denominators_regular` 还证明，在这个单因子市场中，式（21）和（23）里的两个分母恰好等于零的概率都是零。因而几乎每个样本都能直接使用原文的除法。

## 联合分布怎样由原始数据推出

把参照数据取为元素独立标准正态的 $p \times 6$ 矩阵。以下三个步骤已通过 Lean。

1. `white_top_gap` 从六个观测日形成的 $6\times6$ 矩阵 $Y^\top Y/6$ 入手，其中 $Y$ 的每一行是一只股票的六天收益。其特征多项式和导数的结式是原始数据的多项式。一组确定的对角样本使该多项式非零，因此独立高斯数据使它等于零的概率为零。这排除了六个时间方向特征值的重根。空间与时间二阶矩的前六个特征值相同，从而在股票方向上最大特征值几乎必然唯一。`gap_strict_of_top` 给出相对间隙平方在 0 和 1 之间。
2. `rotate_preserving` 证明对六天的股票收益向量分别施加同一个 $p\times p$ 正交变换，整张数据矩阵的联合分布保持不变。`leading_rotate_sign` 证明原程序选出的第一特征直线随之旋转。`joint_sphere_product` 对任意可测的间隙集合限制分布，再用球面上旋转不变概率的唯一性，证明方向与间隙独立。
3. `whiteSpectralLaw_of_six_le` 把联合分布用在作者的两个方向内积上。特征向量改符号时，两项统计量都不变，故结论适用于代码中与等权向量内积非负的实际选向。`white_to_factor` 通过高斯密度下界，将白噪声参照数据的发散性传回原文的单因子市场。

实高斯矩阵关于奇异向量和旋转不变性的经典结果也可见 Dmitriy (Tim) Kunisky 2025 年秋季随机矩阵讲义 §2.5。上述 Lean 证明由原始数据推出这些步骤。[讲义 §2.5](https://www.kunisky.com/static/teaching/2025fall-rmt/rmt-notes-2025.pdf#page=31)

## 原猜想与后续研究

2020 年 3 月的工作稿已给出相同形式的猜想。2022 年 5 月期刊版在式（25）中明确增加矩条件，本反例满足这些条件。原文定理 4.1 讨论几乎处处的渐近行为，式（25）则需控制对所有样本求平均后的平方偏差。Gurdogan、Kercheval 于 2022 年 8 月发表于 *SIAM Journal on Financial Mathematics* 的后续工作也区分了这两种结论。本次题名与引文检索未找到相同反例，Gurdogan 2021 年博士论文的全文未取得，首发性仍有检索边界。[2020 年作者稿](https://cdar.berkeley.edu/sites/default/files/publications/the_dispersion_bias_3.8.20_0.pdf#page=16) · [原文定理 4.1](https://cdar.econ.berkeley.edu/sites/default/files/publications/the_dispersion_bias_1.2022.pdf#page=13) · [后续论文作者稿第 5 页](https://www.math.fsu.edu/~kercheva/papers/MAPS_SIAM-6.pdf#page=5)

## 复核

在项目根目录运行以下命令。第二条同时显示定理的完整前提和 Lean 内核报告的公理。上述两个性质需要分别查看。

```sh
lake build PoetFormal.GoldbergRegularity
lake env lean Audit/GoldbergDispersion.lean
```
