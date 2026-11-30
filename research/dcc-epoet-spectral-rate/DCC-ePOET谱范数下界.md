# DCC-ePOET 的谱范数限制：稀疏目标也会产生维度放大

**2026 年 11 月 29 日 · 研究笔记**

Dai 与 Matsuda 在 *Estimation of High-Dimensional Volatility Matrices with Dynamic Conditional Correlation-embedded Mixed Factor Structures*（2026 年 5 月，东北大学 DSSR 工作论文第 152 号）第 3.5 节末尾，把 DCC-ePOET 的联合高维矩阵范数速率列为开放问题。这里解决其中一个子问题。只假定论文的动态条件二阶矩结构，即使直接观察真实残差，知道目标矩阵、边际波动率和所有因子贡献，未归一化谱范数下仍可能有 \(N/\sqrt T\) 量级的最优误差。[工作论文第 3.5 节，正文第 16 页](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

## 定理

设 \(N\ge2\) 为序列个数，\(T\) 为观测时点数。存在一个严格平稳的 DCC 子模型，具有 \(S_e=I_N\)、\(D_t=I_N\)、已知 \(b=1/4\) 和唯一未知的 \(a\in[1/8,1/4]\)。残差的所有坐标有界，条件协方差始终有统一的正定下界。对一步预测目标 \(R_{T+1}\)，

\[
\inf_{\widehat R}\ \sup_{a\in[1/8,1/4]}
\mathbb E_a\big\|\widehat R(e_1,\ldots,e_T)-R_{T+1}\big\|_{\mathrm{op}}
\asymp \frac{N}{\sqrt T}.
\]

这里 \(\|\cdot\|_{\mathrm{op}}\) 是未归一化谱范数。上下界常数与 \(N,T\) 无关，下界甚至以固定正概率成立。下界也适用于论文的混合因子模型，可以在残差之外加上独立的可观测因子和稀疏载荷的弱潜因子，再把完整因子信息交给估计者。

## 1. 构造严格平稳的动态相关模型

记 \(b=1/4\)，令 \((J_t,Z_t,W_t)_{t\in\mathbb Z}\) 为随时间独立同分布的随机种子。这里 \(Z_t\) 的 \(N\) 个坐标独立且等概率取 \(\pm1\)，\(W_t\) 是独立的等概率符号，\(J_t\) 独立于二者且满足

\[
\mathbb P_a(J_t=0)=1-\frac{a}{1-b},\qquad
\mathbb P_a(J_t=k)=a b^{k-1},\quad k\ge1.
\]

若 \(J_t=0\)，令 \(e_t=Z_t\)。若 \(J_t=k\ge1\)，令 \(e_t=W_te_{t-k}\)。从任意 \(t\) 向过去追溯，遇到的时间严格递减，因而每一步都从尚未使用的独立种子读取下一个 \(J\)。追溯几乎必然停在一次 \(J=0\)。这给出定义在所有整数时点、由独立种子平移等变地生成的严格平稳过程。

这个构造沿用了离散自回归中的复制与刷新思想。乘上公共符号 \(W_t\) 使条件均值为零，而外积 \(e_te_t^\top\) 仍复制过去外积。几何分布的滞后权重用来对应下面的 DCC 递推。[Jacobs、Lewis，1978 年，JRSS B](https://academic.oup.com/jrsssb/article/40/1/94/7027578) · [Comets、Fernández、Ferrari，2002 年 9 月，Annals of Applied Probability](https://webspace.science.uu.nl/~ferna107/papers/comferfer02.pdf)

记 \(\mathcal F_t=\sigma(e_s:s\le t)\)。当期符号或新向量均与过去独立且均值为零，故 \(\mathbb E(e_t\mid\mathcal F_{t-1})=0\)。其条件协方差为

\[
R_t=\left(1-\frac a{1-b}\right)I_N+
a\sum_{k=1}^{\infty}b^{k-1}e_{t-k}e_{t-k}^{\top}.
\tag{1}
\]

每项外积的对角线均为 1，因此 \(\operatorname{diag}(R_t)=I_N\)，而 \(R_t\succeq(2/3)I_N\)。从（1）移位得到

\[
R_t=(1-a-b)I_N+a e_{t-1}e_{t-1}^\top+b R_{t-1}.
\]

这就是论文式（2.7）的 DCC 递推，取 \(S_e=I_N\)、\(D_t=I_N\) 且 \(Q_t=R_t\)。条件相关的归一化在这里是恒等变换。单个 \(e_t\) 在所有符号向量上均匀分布，因此 \(\mathbb E(e_te_t^\top)=I_N\)，目标矩阵也等于真实无条件协方差。\(I_N\) 属于论文式（2.8）的稀疏类，稀疏度为 1。边际波动率可由常数 GARCH 递推给出。模型使用有界的离散残差，满足所用条件矩设定。[DCC 递推及稀疏目标，正文第 8–9 页](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

## 2. 下界：参数相差 \(T^{-1/2}\)，预测矩阵相差 \(N/\sqrt T\)

对任意一组已观测的符号向量定义

\[
M_T=\sum_{k=1}^{T} b^{k-1}
\big(e_{T+1-k}e_{T+1-k}^\top-I_N\big),\qquad
R_{T+1}^{(T)}(a)=I_N+a M_T.
\]

由于 \(\|ee^\top-I_N\|_{\mathrm{op}}=N-1\)，真实目标与截断目标的距离不超过 \(a(N-1)b^T/(1-b)\)。对单位向量 \(v=e_T/\sqrt N\)，第一项的二次型为 \(N-1\)，每个后续二次型至少为 \(-1\)，所以

\[
v^\top M_Tv\ge N-\frac{1}{1-b}\ge\frac{N}{3}.
\tag{2}
\]

取 \(a_0=3/16\)、\(a_1=a_0+h/\sqrt T\)，其中 \(h>0\) 为小常数。对任何共同样本，两个截断预测矩阵相距至少 \(L=hN/(3\sqrt T)\)。

下面给出两个平稳样本分布的总变差上界。令 \(D\) 是从某时点的种子沿着复制链到最近根节点的总回溯距离。取 \(\theta=\log(4/3)\)，则

\[
\sum_{k\ge1}\mathbb P_a(J_t=k)e^{\theta k}=2a\le1/2.
\]

按回溯步数求和给出 \(\mathbb E_a e^{\theta D}\le2\)。若把 \(t\le-m\) 的全部历史固定为一个已知符号向量，并在 \(t>-m\) 使用相同种子生成近似样本，则某个 \(t\in\{1,\ldots,T\}\) 出现差别的概率至多 \(\sum_{t=1}^T2e^{-\theta(t+m)}\le C e^{-\theta m}\)。因此这一初始化只改变样本分布 \(O(e^{-\theta m})\) 的总变差，且界与 \(N\) 无关。

固定历史之后，样本是 \(T+m\) 组独立种子的可测函数。两参数下，种子的分布只在事件 \(J_t>0\) 的概率 \(p=a/(1-b)\) 上有差别，因为在 \(J_t>0\) 条件下，滞后 \(J_t\) 的几何分布与参数无关。单个种子的 KL 散度因此等于两个 Bernoulli 分布的 KL 散度，并至多为 \(C_1|a_1-a_0|^2\)，常数 \(C_1\) 仅取决于固定区间。独立性和 Pinsker 不等式给出近似样本的总变差上界 \(C_2\sqrt{T+m}|a_1-a_0|\)。取 \(m\) 为足够大的 \(\log T\) 倍数并固定足够小的 \(h\)，则两个平稳样本分布的总变差至多 \(1/4\)。

给定任一预测量，测试规则选择与它距离更近的截断目标。对充分大的 \(T\)，截断误差小于 \(L/4\)。若预测量到真实目标的误差也小于 \(L/4\)，测试必选对。任意两点检验的两类错误概率之和至少为 \(1-\mathrm{TV}\)。因此对至少一个参数，预测误差以至少 \(3/8\) 的概率达到 \(L/4\)。这同时给出期望损失下界。两个目标虽然依赖共同样本，但（2）对每个样本成立，所以检验推导可以直接使用这两个数据依赖的目标。

## 3. 上界：用可观测的相邻匹配率估计参数

记 \(c_N=2^{1-N}\)，即两个独立均匀符号向量在允许整体变号时匹配的概率。对 \(t=2,\ldots,T\)，令

\[
Y_t=\mathbf1\{e_t=\pm e_{t-1}\},\qquad
h_t^{\rm obs}=\sum_{k=1}^{t-1}b^{k-1}
\left(\mathbf1\{e_{t-k}=\pm e_{t-1}\}-c_N\right).
\]

同一定义求和到无穷得到 \(h_t^\infty\)。根据复制和重新抽样的条件概率，\(\mathbb E(Y_t\mid\mathcal F_{t-1})=c_N+a h_t^\infty\)。因为首项匹配且 \(c_N\le1/2\)，

\[
h_t^{\rm obs}\ge1-\frac{c_N}{1-b}\ge1/3,\qquad
|h_t^\infty-h_t^{\rm obs}|\le \frac{b^{t-1}}{1-b}.
\]

用 \(\sum_{t=2}^T(Y_t-c_N)/\sum_{t=2}^T h_t^{\rm obs}\) 估计 \(a\)，并将结果 \(\widehat a\) 投影到 \([1/8,1/4]\)。分子减去 \(a\) 倍分母等于有界鞅差的和加一个截断误差，后一项的绝对值有固定上界。鞅差正交给出其和的 \(L^2\) 范数 \(O(\sqrt T)\)，分母至少为 \((T-1)/3\)，所以 \(\sup_a\mathbb E_a|\widehat a-a|=O(T^{-1/2})\)。这个估计量只用已观测的残差序列。

取 \(\widehat R=I_N+\widehat a M_T\)。由 \(\|M_T\|_{\mathrm{op}}\le(N-1)/(1-b)\) 与尾项界，

\[
\sup_a\mathbb E_a\|\widehat R-R_{T+1}\|_{\mathrm{op}}
\le C_3 N(T^{-1/2}+b^T)=O(N/\sqrt T).
\]

这匹配了下界。

## 4. 对原开放问题的含义

可在上述残差之外叠加两个相互独立且独立于残差的标准正态白噪声因子。取一个因子可直接观测、载荷为全 1 向量，另一个因子为弱潜因子、载荷只有 \(\lfloor\sqrt N\rfloor\) 个非零元素且均为 1。两种因子的条件协方差是常数，弱因子的载荷平方范数为 \(\lfloor\sqrt N\rfloor\)。这符合论文的因子结构与稀疏诱导弱因子设定。即便把两个因子、载荷及全部样本残差交给估计者，增加的因子数据也独立于 \(a\)，总变差下界的计算不变。预测目标增加的两个已知矩阵在比较中抵消。[混合因子模型，正文第 7–8 页](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=8)

这个子模型中，稀疏目标 \(I_N\) 的谱范数为 1，动态条件相关矩阵的谱范数却至少为 \(aN\)，因为最近的外积项已经有一个 \(aN\) 的特征值。参数误差 \(T^{-1/2}\) 因此被一个动态的高维共同方向放大。由此得到两个具体结论。

- 仅靠稀疏目标、矩条件和参数一致性，无法保证 \(N\gtrsim\sqrt T\) 时的未归一化谱范数一致性。
- 在这个子模型中，以 \(N\) 作标量归一化后，最优误差为 \(T^{-1/2}\)。这个标量归一化结论与原论文中实际估计量的联合速率是两个不同的研究命题。

本定理给出条件二阶矩模型下的最坏情形下界。原文估计量在特定连续或高斯分布下的联合上界仍需独立分析。查新检索了工作论文题名及 “dynamic conditional correlation”“operator norm”“minimax lower bound”等组合。找到的相关工作包括 Engle、Ledoit、Wolf 的 *Large Dynamic Covariance Matrices*（2019 年，*Journal of Business & Economic Statistics*），该文第 4 节使用基于最小方差组合的损失。本次定向检索未发现这里的精确下界，现阶段将其作为待外部复核的研究结果。[Engle 等论文，第 4 节](https://www.ledoit.net/Engle_GARCH_2019.pdf)
