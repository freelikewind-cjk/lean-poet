# 可预测交易时长使核 POET 估计到另一组瞬时协方差

**命题。** 存在一个单因子布朗价格模型，每种资产的交易间隔都在上一笔成交时由本资产已有的有效价格信息确定，并始终介于 $3/(4n)$ 与 $5/(4n)$ 之间。每种资产的交易序号噪声独立同分布，均值为零、方差为一。在固定内点 $\tau=1/2$，Li、Linton、Zhang 的总瞬时协方差估计量满足

$$
\widehat\Sigma_{X,11}(\tau)
=2\left[1+\tfrac18\operatorname{sech}^{2}(X_1(\tau))\right]^2+o_P(1),
\qquad \Sigma_{X,11}(\tau)=2.
$$

这里“瞬时协方差”指单位时间的瞬时二次协变率，$\operatorname{sech}(x)=1/\cosh(x)$。这给出了备注 3.1(iii) 所提随机采样问题的一条边界。仅将假设 3(i) 的确定性间隔改为几乎处处满足相同上下界的可预测时长，无法保留式 (3.16)。作者将内生时点留作开放问题，并为推广预留了修改假设的空间。下述反例针对这一具体推广。原定理的采样时点是确定的。

论文于 2024 年 3 月提交 arXiv，澳门大学存有 2025 年 3 月 19 日修订稿，其备注 3.1(iii) 仍提出同一问题。作者网页于 2026 年列为要求修订的稿件。下文编号对应 arXiv v1。[原文 PDF，第 17 页定理 3.2](https://arxiv.org/pdf/2403.06246v1#page=17) · [估计量 §2.3](https://arxiv.org/html/2403.06246v1#S2.SS3) · [备注及定理 §3](https://arxiv.org/html/2403.06246v1#S3) · [2025 年修订稿，第 13–14 页](https://fba.um.edu.mo/wp-content/uploads/RePEc/doc/202523.pdf#page=14) · [作者稿件状态](https://sites.google.com/site/deguiliswebsite/submitted-and-working-papers)

## 1. 价格、时钟与噪声

在 $[0,1]$ 上取从零出发且相互独立的标准布朗运动 $F,U_1,U_2,\ldots$。令 $X_i=F+U_i$，其中 $F$ 是公共因子，$U_i$ 是资产 $i$ 的特异价格。真实总协方差与特异协方差分别为

$$
\Sigma=\mathbf1\mathbf1^\top+I_p,\qquad \Sigma_U=I_p.
$$

所有载荷为一，所有漂移为零。特异协方差正定且每行恰有一个非零元，可取原文的稀疏参数 $q=0,\ \varpi_p=1$。其余价格正则性条件由系数恒定直接满足。

把区间分为 $n/2$ 个长度 $2/n$ 的块，记 $s_r=2r/n$。块 $r\ge1$ 的两个噪声标记是资产 $i$ 在**上一块两个半段**的价格增量符号

$$
\begin{aligned}
A_{ir}&=\operatorname{sgn}\!\left(X_i(s_{r-1}+1/n)-X_i(s_{r-1})\right),\\
B_{ir}&=\operatorname{sgn}\!\left(X_i(s_r)-X_i(s_{r-1}+1/n)\right),\\
c_{ir}&=a\tanh X_i(s_{r-1}),\qquad a=1/4.
\end{aligned}
$$

令 $c_{i0}=0$，首块另取两个独立公平符号，与全体布朗运动独立。对每一频率、每一固定资产，全列 $A_{i0},B_{i0},A_{i1},B_{i1},\ldots$ 都是独立公平符号，因为价格在各个不交确定区间上的增量独立、对称且非退化。故创新序列严格平稳，正滞后的混合系数为零，并有一切指数矩。不同资产可共享因子而产生相关标记，符合原文假设 2。取原文式 (2.2) 的 $\beta_i=0,\ \chi_i(t)\equiv1$。

块 $r$ 的两笔成交时刻和观测价格规定为

$$
\begin{aligned}
t^i_{2r+1}&=s_r+(1+c_{ir}A_{ir})/n,&
Y_{i,t^i_{2r+1}}&=X_i(t^i_{2r+1})+A_{ir},\\
t^i_{2r+2}&=s_{r+1},&
Y_{i,t^i_{2r+2}}&=X_i(s_{r+1})+B_{ir}.
\end{aligned}
$$

第一笔的时刻在 $s_r$ 已知，严格晚于 $s_r$，故为本资产自然价格过滤的停止时。第二笔固定。首块时刻也固定。两笔各自的间隔在其上一成交时刻已经确定，且 $n\Delta t^i\in[3/4,5/4]$，末笔恰在 $1$。第一笔的时刻随本资产价格而变，不同资产通常不同。

## 2. 核平均所恢复的价格

令 $L(x)=K(x)=(1-|x|)_+$，两个核均为 Lipschitz 概率密度。记 $L_b(v)=L(v/b)/b,\ K_h(v)=K(v/h)/h$。论文 (2.7) 定义 $\widetilde X_i(u)=\sum_j\Delta t^i_j L_b(t^i_j-u)Y_{i,t^i_j}$。在某一块先把核固定在块起点，时长乘噪声的两项之和便是

$$
\frac{(1+c_{ir}A_{ir})A_{ir}+(1-c_{ir}A_{ir})B_{ir}}n
=\frac{c_{ir}+M_{ir}}n,\qquad
M_{ir}=A_{ir}+B_{ir}-c_{ir}A_{ir}B_{ir}.
\tag{1}
$$

令 $\mathcal F_t$ 为截至 $t$ 的全体价格驱动布朗运动及独立首块标记所生成的过滤。对 $r\ge1$，给定 $\mathcal F_{s_{r-1}}$，$A_{ir},B_{ir}$ 是独立公平符号，$c_{ir}$ 已知，故 $\mathbb E[M_{ir}\mid\mathcal F_{s_{r-1}}]=0$，且 $|M_{ir}|\le2+a$。$M_{ir}$ 在 $s_r$ 可测。每块平均留下 $c_{ir}/n$，除以块长 $2/n$，得到单位日历时间内的偏移 $a\tanh(X_i)/2$。

以下在确定性伪网格 $u_j=j/N$ 上估计余项。只取 $|u_j-\tau|\le h+1/N$，以便包含 (2.8) 所需增量的两个端点。充分大样本下，整个局部区间距 $0,1$ 均超过 $b+2/n$，也用不到首块。设

$$
H(x)=x+(a/2)\tanh(x),\qquad
R_n=\max_{i,j:\,|u_j-\tau|\le h+1/N}|\widetilde X_i(u_j)-H(X_i(u_j))|.
$$

对下节采用的多项式速率，

$$
R_n=O_P\!\left(\sqrt{\log(pnN)}
\left[\sqrt b+(nb)^{-1/2}+(nb)^{-1}\right]\right).
\tag{2}
$$

具体的四个误差界如下。

1. 核值每块移动至多 $2/(nb^2)$。任一核窗口最多与 $O(nb+1)$ 块相交，噪声绝对值为一、每块总时长 $2/n$，故冻结噪声核的代价为 $O((nb)^{-1})$。同一个 Lipschitz 求积界给出 $\sum_j\Delta t^i_jL_b(t^i_j-u)=1+O((nb)^{-1})$，对所有容许时钟逐路径成立。
2. 在冻结核后，$\sum_r L_b(s_r-u)M_{ir}/n$ 是确定性加权的有界鞅差和。增量界的平方和至多 $C(nb+1)/(n^2b^2)\le C'/(nb)$。Azuma–Hoeffding 不等式及对至多 $p(N+1)$ 项的并合界给出 $O_P(\sqrt{\log(pnN)/(nb)})$。
3. 对确定性块格有 $\sum_r(2/n)L_b(s_r-u)=1+O((nb)^{-1})$。用此式处理 $\sum_r L_b(s_r-u)c_{ir}/n$。核支撑内的 $s_{r-1}$ 至 $u$ 距离至多 $b+2/n$，且 $\tanh$ 为 1-Lipschitz，故与 $(a/2)\tanh X_i(u)$ 的最大差为 $O_P(\sqrt{b\log(pnN)}+(nb)^{-1})$。这里使用布朗运动短区间振幅界，将 $[0,1]$ 用 $O(1/b)$ 个长度 $O(b)$ 的重叠区间覆盖，在每个区间用反射原理，再对资产和区间作并合界即可。
4. 有效价格的原核平均减去 $X_i(u)$，绝对值至多为核支撑内的价格振幅乘以核权之和，再加 $|X_i(u)|O((nb)^{-1})$。同一振幅界及 $\max_i\sup_t|X_i(t)|=O_P(\sqrt{\log(pnN)})$ 给出 (2) 的其余项。

## 3. 对齐原文调参并检验总协方差

取偶整数 $m\to\infty$，令

$$
n=m^{16},\quad p=m^2,\quad N=m^4,\quad
b=m^{-8},\quad h=m^{-1},\quad\delta=1/3,\quad\kappa_1=1/16.
$$

此时 $N=n^{1/4}$。假设 3(ii) 的第一比值为 $m^4/\log n$，第二个和为 $m^{18}e^{-s_0m}$。假设 4(ii) 中 $h^{2\delta}\log(p\vee N)\to0,\ Nh=m^3,\ ph=m$，满足式 (3.6)。原文的 $\nu=O(m^{-4}\sqrt{\log m})$，由 (2) 同样有 $\sqrt N R_n=O_P(m^{-2}\sqrt{\log m})=o_P(1)$。原文总误差尺度

$$
\zeta=\sqrt N\,\nu+(ph)^{-1/2}
+\sqrt{\log(p\vee N)/(Nh)}+h^\delta
\asymp m^{-1/3}.
$$

可用 $M(\tau)=1,\ \rho(\tau)=\zeta$ 或任一满足假设 4(iii) 的阈值。取因子数 $k=1$。

令 $w_j=K_h(u_j-\tau)$，$\Delta Z_j=Z(u_j)-Z(u_{j-1})$。论文 (2.8) 的原始矩阵为 $S=\sum_j w_j\Delta\widetilde X_j\Delta\widetilde X_j^\top$。用 $r_i=\widetilde X_i-H(X_i)$ 表示价格误差。因为 $\sum_jw_j=O(N)$，有

$$
\max_i\sum_jw_j(\Delta r_i)^2=O_P(NR_n^2)=o_P(1).
$$

真实布朗增量的核协方差 $S^0=\sum_j w_j\Delta X_j\Delta X_j^\top$ 满足

$$
\|S^0-\Sigma\|_{\max}
=O_P\!\left(\sqrt{\frac{\log(pnN)}{Nh}}
+\frac{\log(pnN)}{Nh}\right)=o_P(1).
\tag{3}
$$

事实上，$\sqrt N\,\Delta X_j$ 独立跨 $j$，每一对坐标的乘积有一致有界的次指数范数。权重 $w_j/N$ 的最大值为 $O(1/(Nh))$，平方和为 $O(1/(Nh))$，总和与 1 的差为 $O(1/(Nh))$。对独立和使用 Bernstein 不等式，再对 $p^2$ 对坐标作并合界即得 (3)。

设 $d_i=H'(X_i(\tau))=1+\operatorname{sech}^2(X_i(\tau))/8,\ D=\operatorname{diag}(d_i)$。$H'$ 有界且 Lipschitz。由均值定理，在存在核权的增量区间上，

$$
|\Delta H(X_i)-d_i\Delta X_i|
\le C\,\omega\,|\Delta X_i|,\qquad
\omega=\max_i\sup_{|v-\tau|\le h+1/N}|X_i(v)-X_i(\tau)|
=O_P(\sqrt{h\log(pnN)})=o_P(1).
$$

由 (3)，$\max_i\sum_jw_j(\Delta X_i)^2=O_P(1)$。将上式与 $\Delta r_i$ 的平方和界代入加权 Cauchy–Schwarz 不等式，先把 $S$ 的增量替换为 $\Delta H(X_i)$，再替换为 $d_i\Delta X_i$，两步的逐元素最大误差均为 $o_P(1)$。因此

$$
\|S-D\Sigma D\|_{\max}=o_P(1).
\tag{4}
$$

论文 (2.9)–(2.11) 保留 $S$ 的首个主成分，只对余项逐元素施加函数 $s_\rho$。由其定义 $|s_\rho(u)-u|\le\rho$，直接得到 $\|\widehat\Sigma_X-S\|_{\max}\le\rho=o(1)$。式 (2.15)–(2.17) 的局部 PCA 使用同一奇异值分解，故同一等式成立。于是 (4) 给出开头的固定对角元公式。还可直接核查失败概率。$X_1(1/2)\sim N(0,1)$，在 $|X_1(1/2)|\le1$ 上真值与极限的差至少 $2[(1+\operatorname{sech}^2(1)/8)^2-1]>1/8$，从而

$$
\liminf_{m\to\infty}\mathbb P\{\widehat\Sigma_{X,11}(1/2)-2>1/8\}
\ge \mathbb P\{|Z|\le1\}\quad (Z\sim N(0,1)).
$$

这个下界约为 $68.27\%$。还可算出精确的极限概率。令 $z_*=\operatorname{arcosh}\sqrt{(4+\sqrt{17})/2}$。解上式中的极限偏差不等式，得到误差超过 $1/8$ 等价于 $\cosh^2(Z)<(4+\sqrt{17})/2$，即 $|Z|<z_*$。标准正态分布在 $\pm z_*$ 没有原子，故估计误差超过 $1/8$ 的概率趋于 $2\Phi(z_*)-1\simeq0.81508195$，其中 $\Phi$ 是标准正态分布函数。

这在同一固定内点直接排除了 (3.16) 的上述内生推广。误差来自状态相关价格偏移的导数，因而会进入差分后的二次协变率。

## 4. 特异协方差与相对 Frobenius 范数

记 $d=(d_1,\ldots,d_p)^\top$，因此 $D\Sigma D=dd^\top+D^2$。写 $S=dd^\top+D^2+E$，由 (4) 有 $\|E\|_{\max}=o_P(1)$。首特征值与单位特征向量记为 $\lambda,v$，取 $d^\top v\ge0$。因为 $1\le d_i\le9/8$，$\|d\|^2\asymp p,\ \|D^2+E\|_s=o_P(p)$。Weyl 特征值不等式和一维特征空间扰动界给出 $\lambda/\|d\|^2\to_P1,\ \|v-d/\|d\|\|=o_P(1)$。逐元素使用特征方程

$$
(\lambda-d_i^2)v_i=d_i\,d^\top v+(Ev)_i,\qquad
\max_i|(Ev)_i|\le\sqrt p\|E\|_{\max}.
$$

因此 $\max_i|\sqrt\lambda\,v_i-d_i|=o_P(1)$。由 (2.9) 及阈值误差界，特异协方差估计量满足 $\|\widehat\Sigma_U-D^2\|_{\max}=o_P(1)$，真实特异协方差是 $I_p$。固定第一项的误差极限 $d_1^2-1>0$ 几乎处处成立，所以 (3.13) 的最大元速率和 (3.14) 的谱范数速率均不能推广，后者因为谱范数至少为该对角元绝对值。

对于 (3.17)，原文定义 $\|A\|_{\Sigma}=\|\Sigma^{-1/2}A\Sigma^{-1/2}\|_F/\sqrt p$。令 $P=I_p-\mathbf1\mathbf1^\top/p$，并在 $Pd\ne0$ 时取 $e=Pd/\|Pd\|$。给定 $F(\tau)$，$d_i$ 独立同分布，且 $V_\tau=\operatorname{Var}(1+\operatorname{sech}^2((F+U_1)(\tau))/8\mid F(\tau))>0$，因为非退化高斯变量经此连续非恒定函数映射后有正方差。条件大数定律给出 $\|Pd\|^2/p\to V_\tau$ 几乎处处。由于 $\Sigma^{-1/2}e=e$，$D^2$ 有界，且 $\|\widehat\Sigma_X-D\Sigma D\|_s\le p\|\widehat\Sigma_X-D\Sigma D\|_{\max}=o_P(p)$，得到

$$
\frac{\|\widehat\Sigma_X-\Sigma\|_{\Sigma}}{\sqrt p}
\ \ge\ \frac{|e^\top(\widehat\Sigma_X-\Sigma)e|}{p}
\ =\ V_\tau+o_P(1).
$$

这里 $\sqrt p=m$。该参数序列下 (3.17) 的右端速率为 $\sqrt p\,\zeta^2+\zeta\asymp m^{1/3}$，除以 $\sqrt p$ 趋于零。所以上述正下界排除的是原文相对误差**速率**的直接外推，无需把 (3.17) 解读成该组参数下的相对一致性。整项构造证明的是这套时长加权估计量在所给时钟下的极限，对于其他估计量，识别与收敛需要分别论证。

## 5. 让所有采样频率共用同一列噪声

第 1 节使用当期前一块的价格增量，故原始布朗路径可固定，但标记会随采样频率改变。以下替代构造同时固定整条价格路径和整列创新，保留命题中的全部极限。

**用已发生的价格历史产生固定标记。** 让独立标准布朗驱动从 $-1$ 开始，记连续原始价格为 $\mathring X_i(t)=\mathring F(t)+\mathring U_i(t)$。样本内沿用以开盘为零点的价格 $X_i(t)=\mathring X_i(t)-\mathring X_i(0)$。令 $v_\ell=-2^{-\ell}$，$\ell=0,1,\ldots$。资产 $i$ 的 $A_{ir},B_{ir}$ 分别取原始价格在 $[v_{2r},v_{2r+1}]$ 和 $[v_{2r+1},v_{2r+2}]$ 上的增量符号，$r=0,1,\ldots$。这些区间互不重叠于内部，全部在样本开始前。对同一资产，这些标记独立同分布，且与所有资产的样本内价格增量联合独立。

每一频率都使用这串标记的同一前缀。将包络系数改成 $c_{ir}=a\tanh X_i(s_r)$，其余成交时间、噪声与观测价格的公式照用第 1 节。在自己截至 $s_r$ 的原始价格历史中，$A_{ir},B_{ir},c_{ir}$ 全都已知。给定所有资产以开盘为零点的样本内价格路径，所有 $c_{ir}$ 固定，每一资产的 $M_{ir}=A_{ir}+B_{ir}-c_{ir}A_{ir}B_{ir}$ 跨块独立、中心化且有界。因而第 2 节的加权集中界可直接由条件 Hoeffding 不等式得到。原来冻结在 $s_{r-1}$ 的 $\tanh X_i$ 现在冻结在 $s_r$，局部振幅界同样成立。其余推导只用 (2)、样本内布朗增量及矩阵恒等式，直接给出同样的极限和概率下界。

**仅使用 $[0,1]$ 内的自然价格过滤。** 若允许有界随机初价，可对每种资产先独立产生固定公平符号列 $S_{i\ell}$，使之与所有布朗驱动独立。取初价

$$
Q_i=\sum_{\ell\ge1}2\,\mathbf 1_{\{S_{i\ell}=1\}}\,3^{-\ell},\qquad
X_i(t)=Q_i+F(t)+U_i(t).
$$

只用三进制数字 $0,2$ 的展开唯一确定该符号列，所以 $S_{i\ell}$ 在资产 $i$ 的初价被观测时已知。取每两个连续符号作 $A_{ir},B_{ir}$，令 $\bar X_i(t)=X_i(t)-Q_i$，并以 $c_{ir}=a\tanh\bar X_i(s_r)$ 制定时钟。有效价格的二次协变率仍为 $\Sigma$，且可把 $Q_i$ 并入独立于因子的特异价格初值。给定所有中心化路径 $\bar X_i$，前段的条件集中论证成立。核权总量的误差为 $O((nb)^{-1})$，$0\le Q_i\le1$，所以被恢复的价格是 $Q_i+H(\bar X_i)$。其差分只留下 $H(\bar X_i)$ 的增量，所有对角偏差、概率与矩阵范数结论保持原数值，其中 $d_i=1+\operatorname{sech}^2(\bar X_i(\tau))/8$。这两种可选构造均无须使用样本未来的信息。
