# 同一成交日历下，什么样的噪声与时长相关会改变瞬时协方差

固定同一组有效价格和同一组逐笔成交时刻，只改变一个相关系数 $r(t,x)$。它衡量给定时刻 $t$、价格 $x$ 后，奇数笔的报价误差符号与该笔时长随机部分的关系。对下面的同质市场族，原核 POET 的四个矩阵速率在整个 $[h,1-h]$ 同时成立，当且仅当固定函数 $r$ 只随钟表时间变化。只要 $r$ 在某个日内时点随价格变化，四个速率各自失效。这里使用首末对齐的原共同网格。一般原增长条件下选足够大的固定阈值倍数，文中给出的幂次参数区域则适用原文允许的任意固定正阈值倍数。

Li、Linton、Zhang 的《Estimating Factor-Based Spot Volatility Matrices with Noisy and Asynchronous High-Frequency Data》于 2024 年 3 月提交 arXiv，澳门大学 2025 年 3 月工作论文保留了备注 3.1(iii) 的随机采样开放问题，第一作者的 2026 年稿件表列为要求修订。以下分析使用原式 (2.7)–(2.11) 和已知的单因子数。[LLZ 的估计量](https://arxiv.org/html/2403.06246v1#S2.SS3) · [LLZ 备注与四个速率](https://arxiv.org/html/2403.06246v1#S3) · [澳门大学修订稿](https://fba.um.edu.mo/wp-content/uploads/RePEc/doc/202523.pdf) · [作者稿件表](https://sites.google.com/site/deguiliswebsite/submitted-and-working-papers)

Dufour 与 Engle 于 2000 年 12 月在 *Journal of Finance* 报告了成交间隔与交易价格冲击、有符号交易序列相关性的关系，为把时长与符号放在同一模型内提供市场动机。下面的二笔块与具体参数是为可证明的比较而设定的。[Dufour 与 Engle](https://doi.org/10.1111/0022-1082.00297)

## 同一市场的两种报价机制

交易日长度为一。$F,U_1,U_2,\ldots$ 是从零出发的独立标准布朗运动，$X_i=F+U_i$ 是第 $i$ 种资产的有效价格。共同因子载荷全为一，真总瞬时协方差为 $\Sigma=\mathbf1\mathbf1^\top+I_p$，特异协方差为 $I_p$。后者每行只有一个非零元，原文的稀疏指数 $q=0$、行稀疏度 $\varpi_p=1$。真协方差的最小特征值至少为一。原载荷和全部协方差系数都是常数，满足原文任意 $0<\delta<1/2$ 的正则性。

把偶数 $n$ 笔成交划入 $n/2$ 个块。块 $k$ 从 $s_k=2k/n$ 开始。各资产、各块独立抽取公平符号 $Q_{ik},E_{ik}$ 和均匀变量 $W_{ik}\sim{\rm Unif}[0,1]$，三种随机源与全体价格独立。令 $a=1/2,\ g(x)=\tanh(x)/4$，以 $x=X_i(s_k)$ 决定连续两笔时长
$$
 d^+_{ik}=(1+g(x)+aQ_{ik})/n,\qquad
 d^-_{ik}=(1-g(x)-aQ_{ik})/n .
$$
两笔分别在 $s_k+d^+_{ik}$ 和 $s_{k+1}$ 成交。给定截至块初的价格和块初公布的时长符号 $Q_{ik}$，两个时刻已确定，均为该资产含块初信息的滤过的停止时。整段时长落在 $[1/(4n),7/(4n)]$，末笔恰在收盘。也可令 $Q_{ik}$ 取自该资产样本前不相交确定区间的价格增量符号。此时该资产自己的有效价格历史足以安排成交；各资产内部的符号仍独立公平且与全体样本内价格独立。后面的集中只在单个资产内使用块间独立。

取确定的 $r:[0,1]\times\mathbb R\to[-1,1]$，属于 $C^{1,2}$，且 $r_t,r_x,r_{xx}$ 一致有界，$r(0,0)=0$。令
$$
 V_{ik}=2{\bf1}_{\{W_{ik}\le(1+r(s_k,x))/2\}}-1,\qquad
 e_{i,2k+1}=Q_{ik}V_{ik},\qquad e_{i,2k+2}=E_{ik}.
$$
观测价为成交时的有效价格加该笔 $e$，对应 $\beta_i=0,\ \chi_i\equiv1$。给定全部样本内价格路径，$V_{ik}$ 的均值为 $r(s_k,x)$，并与 $Q_{ik}$ 独立。故 $Q_{ik}V_{ik}$ 仍是公平符号，与偶笔及其余块的符号独立。每种资产的整列报价创新条件和无条件都同分布于独立公平符号列，满足原假设 2 的平稳、中心化、单位方差、几何混合及指数矩条件。用同一组价格、$Q,E,W$ 生成任意两种 $r$，所有成交时刻及这些时刻的**有效价格**完全相同。改变的是时长与报价误差的联合分布。

给定块初的价格 $x$，但尚未揭示本块随机符号时，${\rm Corr}(nd^+_{ik},e_{i,2k+1}\mid X_i(s_k)=x)=r(s_k,x)$。因为 $nd^+-(1+g)=aQ$，而 $E[Q\cdot QV\mid x]=r$。整个块的时长加权报价误差均值是
$$
 E[d^+_{ik} e_{i,2k+1}+d^-_{ik} e_{i,2k+2}\mid X]=a\,r(s_k,x)/n .
$$
这里 $X$ 表示所有样本内有效价格路径，偶笔均值为零。除以块长 $2/n$，得到每单位日历时间的价格偏移 $m(t,x)=a\,r(t,x)/2$。记 $H(t,x)=x+m(t,x)$，并令 $H_i(t)=H(t,X_i(t))$。

## 原算法恢复的价格和协方差

取三角核 $K(u)=L(u)=(1-|u|)_+$，$L_b(v)=L(v/b)/b,\ K_h(v)=K(v/h)/h$。取原文允许的精确对齐网格 $u_l=l/N,\ 0\le l\le N$。设 $n,p,N\to\infty,\ N=O(n^{\kappa_0})$，并采用原 (3.5)–(3.7)。在这里
$$
 \ell_n=\log(e(p\vee n)),\quad \ell=\log(e(p\vee N)),\quad
 \nu=\sqrt{\ell_n}\big[(nb)^{-1/2}+(nb)^{-1}+\sqrt b\big],
 \quad
 \zeta=\sqrt N\,\nu+(ph)^{-1/2}+\sqrt{\ell/(Nh)}+h^\delta .
$$
对数中的 $e$ 只改变固定常数。记 $v_n=\sqrt N\,\nu+\sqrt{\ell/(Nh)}$，因此 $v_n=O(\zeta)$。原条件给出 $Nb\to0,\ Nh/\ell\to\infty,\ h^{2\delta}\ell\to0,\ \zeta\to0$。阈值沿用 $\rho(\tau)=M(\tau)\zeta$，$M$ 有固定正下界和有限上界。下文说明哪些结论用到下界足够大，以及何时任意正下界都足够。

**第一步。** 对 $0\le l<N$，以趋于一的概率同时有
$$
 \max_{i,l<N}|\widetilde X_i(u_l)-H_i(u_l)|\le C\nu. \tag{1}
$$
证明时先把每个块的两个报价核都冻结在 $s_k$。整个核窗至多涉及 $O(nb+1)$ 个块，核的 Lipschitz 常数为 $b^{-2}$，每块内移动至多 $2/n$，报价噪声绝对值等于一，故总误差 $O((nb)^{-1})$。冻结后，每个块的时长乘符号总和减去上述条件均值，给定所有价格独立、中心化且绝对值至多 $C/n$。乘 $L_b(s_k-u)$ 的各项界的平方和至多 $C/(nb)$。条件 Hoeffding 再对 $p(N+1)$ 项并合，余量至多 $C\sqrt{\ell_n/(nb)}$，失败概率趋于零。

剩下的均值是确定块格上 $\sum_k(2/n)L_b(s_k-u)m(s_k,X_i(s_k))$。设 $a_b(u)=\int_0^1 L_b(v-u)\,dv$。块格或实际成交格的核质量与 $a_b(u)$ 的差均为 $O((nb)^{-1})$，由总变差 $O(1/b)$ 乘最大格距得到。由布朗反射原理，对每个确定共同格点以半径 $b+2/n$ 取窗口，再对 $i,l$ 并合，窗口内的价格振幅统一至多 $C\sqrt{b\ell_n}$，全日价格水平统一至多 $C\sqrt{\ell_n}$，两者概率均趋一。用 $m_t,m_x$ 的上界冻结其值，连同实际有效价格部分，得到
$$
 \max_{i,l\le N}|\widetilde X_i(u_l)-a_b(u_l)H_i(u_l)|\le C\nu .
$$
充分大样本下 $b<1/N$，故 $1\le l<N$ 都有完整核窗。开盘 $X_i(0)=m(0,0)=0$，截去一半核质量的误差恰为零。最后共同点 $u_N=1$ 可以有截断偏差，但对**全部** $\tau\in[h,1-h]$，最后一笔收益的第二级核权 $K_h(1-\tau)=0$，所以每一笔正权收益的两端均满足 (1)。若只保留零初价而允许 $m(0,0)\ne0$，(1) 在开盘的这一步就会失去依据。

**第二步。** 记 $\Delta_l Z=Z(u_l)-Z(u_{l-1})$，$S(Z;\tau)=\sum_l K_h(u_l-\tau)\Delta_l Z\Delta_l Z^\top$。对 $H_i(t)$ 应用 Itô 公式，
$$
 dH_i=(m_t+m_{xx})(t,X_i(t))\,dt+d_i(t)\,dX_i(t),\qquad
 d_i(t)=1+m_x(t,X_i(t)).
$$
漂移与扩散系数有统一上界。设 $D(t)={\rm diag}(d_i(t))$，瞬时协方差为
$$
 \Gamma(t)=D(t)\Sigma D(t)=d(t)d(t)^\top+D(t)^2,\qquad d(t)=(d_i(t))_{i=1}^p. \tag{2}
$$
特别地，固定时刻 $t$ 的总对角和特异对角的候选极限分别是 $2d_i(t)^2$ 和 $d_i(t)^2$。

<a id="kernel-concentration"></a>

以下有限样本界同时控制所有 $\tau\in[h,1-h]$。对具有统一有界漂移、二次变差率的向量过程 $Y$，写 $C_Y$ 为其瞬时协方差，$M_i$ 为坐标的鞅部分。乘积公式给出条件中心化的
$\Delta_lM_i\Delta_lM_j-\int_{u_{l-1}}^{u_l}C_{Y,ij}(s)\,ds$。连续鞅的条件高斯尾界使其条件次指数尺度为 $C/N$。对长度不超过 $2Nh+3$ 的每一确定连续格段，指数鞅 Bernstein 界给出该段中心和的绝对值至多 $C(\sqrt{Nh\,\ell}+\ell)/N$，以 $p^2N^2$ 个格段与坐标对作并合后仍具有趋一概率。沿核权分部求和，乘上的变差至多 $C/h$。漂移的核加权平方和为 $O(1/N)$，与鞅的交叉项由 Cauchy–Schwarz 为 $O_P(N^{-1/2})$，这里鞅的核对角由同一个中心和界控制。由于 $Nh/\ell\to\infty$，所得统一误差为 $C\sqrt{\ell/(Nh)}$，中心正是 $\sum_l K_h(u_l-\tau)\int_{u_{l-1}}^{u_l}C_{Y,ij}(s)\,ds$。具体地，区间长度是 $1/N$，有界二次变差率给出条件尾界 $P(|\Delta M_i|>u\mid\mathcal F_{l-1})\le2\exp(-cNu^2)$。由 $|xy|\le(x^2+y^2)/2$，乘积在给定过去时有 $C/N$ 尺度的指数尾；减去绝对值至多 $C/N$ 的协变差积分仍有这一尾界。乘积公式使差的条件均值为零。对任一连续格段的条件矩母函数逐步迭代，即得上述 Bernstein 界。

把这个界用于 $Y=H$。观察到 $m_x$ 在时间上一致 $1/2$-Hölder。确实，对 $g_0(x)=m(t,x)-m(s,x)$ 有 $\|g_0\|_\infty\le C|t-s|,\ \|g_0''\|_\infty\le 2C$，将 $g_0'$ 与步长 $\sqrt{|t-s|}$ 的差商比较即可。空间方向由 $m_{xx}$ 控制。再将 $[0,1]$ 用 $O(1/h)$ 个长度 $O(h)$ 的重叠区间覆盖，用布朗反射原理对全部资产并合，得到在距离 $\le h+1/N$ 的时刻间 $\max_i|d_i(t)-d_i(s)|\le C\eta_n$ 的高概率界，其中 $\eta_n=\sqrt{h\ell}\to0$。由 (2) 且载荷有界，这也是 $\Gamma$ 的最大元连续模的上界。共同网格对第二级核质量的求积误差为 $O((Nh)^{-1})$，因为整个第二级核窗在日内。故加权积分与 $\Gamma(\tau)$ 的最大元差至多 $C[\eta_n+(Nh)^{-1}]$。若 $r$ 只随时间变，则 $\Gamma=\Sigma$ 恒定，$\eta_n$ 项直接消失。

最后由 (1)，误差收益在每个坐标的核加权平方和至多 $CN\nu^2$，因为 $\sum_l K_h(u_l-\tau)\le CN$。又因 $S(H;\tau)$ 的对角统一有界，用加权 Cauchy–Schwarz 展开两项交叉误差，得到原式 (2.8) 实际输入矩阵 $S=S(\widetilde X;\tau)$ 的界
$$
 \sup_{\tau}\|S-\Gamma(\tau)\|_{\max}\le C(v_n+\eta_n)
 \quad\text{以趋于一的概率成立}. \tag{3}
$$
在时间型 $r$ 下右边可换成 $Cv_n$。对局部族 $r_n=r_0(t)+\theta_n q_0(t,x)$，其中 $r_0,q_0$ 固定且具有相同正则性，$|\theta_n|\le C$，上面的连续模可换成 $C|\theta_n|\eta_n$，(3) 相应变为 $C(v_n+|\theta_n|\eta_n)$。任一时点的**实际总估计量**均满足 $\|\widehat\Sigma_X-S\|_{\max}\le\rho$，因为原式 (2.9)–(2.11) 的收缩只移动剩余条目且 $|s_\rho(z)-z|\le\rho$。原局部 PCA 写法 (2.15)–(2.17) 是对同一个加权收益矩阵作奇异值分解。

<a id="rank-one"></a>

## A 类中只随时间变化的相关系数

此时第一阶段看到的价格 $X_i(t)+m(t)$ 可以比有效价格高出固定量，但 $m(t)$ 是有界导数的确定漂移，故 (2) 的扩散协方差恰为 $\Sigma$。由 (3)，$S=\mathbf1\mathbf1^\top+I+E$，$\sup_\tau\|E\|_{\max}\le Cv_n$ 的概率趋一。为写明阈值如何作用，先给一个可复用的首特征向量估计。

设某时点 $S=dd^\top+D^2+E$，$\|d\|_\infty\le C,\ \|d\|^2\ge c p,\ \|E\|_{\max}\le\epsilon=o(1)$。给首特征对 $(\lambda,v)$ 取 $\|v\|=1,\ d^\top v\ge0$。因为 $\|D^2+E\|_{\rm op}\le C^2+p\epsilon$，Weyl 不等式和一维特征空间扰动界给出 $\lambda/\|d\|^2=1+O(\epsilon+1/p)$ 及 $\|v-d/\|d\|\|=O(\epsilon+1/p)$。逐坐标特征方程是
$$
 (\lambda-d_i^2)v_i=d_i\,d^\top v+(Ev)_i,\qquad
 \max_i|(Ev)_i|\le\sqrt p\,\epsilon .
$$
由 $\lambda\asymp p,\ |d^\top v-\|d\||\le\|d\|\,\|v-d/\|d\|\|$，可知 $\max_i|\sqrt\lambda\,v_i-d_i|\le C'(\epsilon+1/p)$。因此共同部分 $\lambda vv^\top$ 与 $dd^\top$、原始剩余 $S-\lambda vv^\top$ 与 $D^2$ 都有同一最大元误差上界。该论证容许 $d_i$ 异号或个别为零，可以在满足同一常数的全部时点同时使用。

在 A 类取 $d=\mathbf1,\ \epsilon=Cv_n$。若 $\inf_\tau\rho(\tau)$ 大于上述原始剩余非对角误差的统一上界，则原收缩把全部非对角剩余条目置零。对角对真值一的误差至多 $C(v_n+1/p)+\sup\rho=O(\zeta)$。于是 $\|\widehat\Sigma_U-I\|_{\max}$ 和 $\|\widehat\Sigma_U-I\|_{\rm op}$ 都是 $O_P(\zeta)$，这就是 $q=0,\varpi_p=1$ 的 (3.13)、(3.14)。总矩阵最大元由 (3) 和 $\rho$ 的位移界给出 (3.16)。

写 $\widehat d=\sqrt\lambda\,v,\ u=\widehat d-\mathbf1$，有 $\|u\|\le C\sqrt p\,\zeta$。原相对范数定义为 $\|A\|_\Sigma=p^{-1/2}\|\Sigma^{-1/2}A\Sigma^{-1/2}\|_F$。由于 $\|\Sigma^{-1/2}\mathbf1\|\le1,\ \|\Sigma^{-1/2}\|_{\rm op}\le1$，展开 $(\mathbf1+u)(\mathbf1+u)^\top-\mathbf1\mathbf1^\top$，两项交叉乘积的相对范数之和至多 $2\|u\|/\sqrt p$，平方项至多 $\|u\|^2/\sqrt p$。剩余矩阵的相对范数至多其谱范数。合并得到全区间的 (3.17)
$$
 \sup_{h\le\tau\le1-h}\|\widehat\Sigma_X(\tau)-\Sigma\|_\Sigma
 =O_P(\zeta+\sqrt p\,\zeta^2).
$$
上述四个结论都是在同一高概率事件上对原完整区间给出的。

**调参范围。** 一般原 (3.5)–(3.7) 下，$v_n+1/p=O(\zeta)$，故选足够大的固定 $M$ 即满足置零条件；(3.13)、(3.16) 单独只需 $\sup M<\infty$。若 $v_n+1/p=o(\zeta)$，则原假设 4(iii) 中任意固定正下界都足够。在这个开阔的调参区域，上述固定机制分类适用于每个原允许的 $M$。一组具体值是偶整数 $k\to\infty$，
$$
 n=k^{16},\quad p=k^2,\quad N=k^4,\quad b=k^{-8},\quad h=k^{-1},
 \quad\delta=1/3,\quad\kappa_1=1/16 .
$$
此时 $N=n^{1/4}$；(3.5) 的两项分别为 $k^4/\log(p\vee n)\to\infty$、$k^{18}e^{-s_0k}\to0$；(3.6) 有 $h^{2\delta}\ell\to0,\ Nh=k^3,\ ph=k$；(3.7) 有 $\sqrt N\,\nu=O(k^{-2}\sqrt{\log k})$。所以 $v_n=O(k^{-3/2}\sqrt{\log k})$，$\zeta\asymp k^{-1/3}$，确有 $v_n+1/p=o(\zeta)$。更一般地，可取 $n\asymp k^\alpha,\ N\asymp k^\gamma,\ p\asymp k^\pi,\ b\asymp k^{-\mu},\ h\asymp k^{-\lambda}$，将 $n$ 取为偶数、$N,p$ 取整，并用 $u_l=l/N$。下列严格不等式定义一个开放区域：
$$
 0<\lambda<\min(\pi,\gamma),\qquad
 \gamma<\min(\mu,\alpha-\mu),\qquad \mu<\alpha(1-4\kappa_1),\qquad
 \min\!\left\{\frac{\mu-\gamma}{2},\frac{\alpha-\mu-\gamma}{2},
                    \frac{\gamma-\lambda}{2},\pi\right\}>\lambda\delta .
$$
前三项保证原增长条件，最后一项给出 $v_n+1/p=o(h^\delta)$。以上具体值在该区域内。[原假设及阈值](https://arxiv.org/html/2403.06246v1#S3.SS1)

## B 类中随价格状态变化的相关系数

取固定 $\tau\in(0,1)$ 使 $r(\tau,\cdot)$ 非恒定。对固定连续 $r$，若状态差异出现在开盘或收盘，则由时间连续性它也出现在某一内点，故 A、B 穷尽上述类。写 $d(x)=1+m_x(\tau,x)$。若 $d(x)^2\equiv1$，连续性及实线连通性迫使 $d\equiv1$ 或 $d\equiv-1$。第二种使 $m_x=-2$ 处处成立，与 $m$ 有界矛盾；第一种使 $m$ 恒定，也与 B 的定义矛盾。因此有开区间 $J$ 和常数 $c_J>0$，使 $|d(x)^2-1|\ge c_J$ 在 $J$ 成立。并且 $d$ 本身非恒定，因为常导数的有界函数只可能为常数。

给定 $F(\tau)=f$，各 $X_i(\tau)=f+U_i(\tau)$ 条件独立同分布于 $N(f,\tau)$。它给每个开区间正质量，故条件大数定律保证随 $p\to\infty$，至少一个资产落在 $J$ 的概率趋一。变换后的共同强度也仍然是 $p$ 阶。事实上
$$
 \int_{f-1}^{f+1}d(x)\,dx=2+m(\tau,f+1)-m(\tau,f-1)\ge 2-a .
$$
在这个区间内条件高斯密度有仅依赖 $\tau$ 的正下界；Cauchy–Schwarz 给出 $E[d(f+U_i(\tau))^2]\ge c_\tau>0$，一致于 $f$。于是 $\|d(\tau)\|^2/p$ 条件几乎处处收敛到不小于 $c_\tau$ 的量。在这一固定时点，(3)、上节的首特征向量界和 $O(\zeta)$ 的阈值位移给出
$$
 \|\widehat\Sigma_X-\Gamma(\tau)\|_{\max}=o_P(1),\qquad
 \|\widehat\Sigma_U-D(\tau)^2\|_{\max}=o_P(1). \tag{4}
$$
因而以趋于一的概率，真总矩阵最大元误差至少为 $c_J$，真特异矩阵最大元误差和谱误差至少为 $c_J/2$。谱范数大于等于任一对角元绝对值。原 (3.13)、(3.14)、(3.16) 的右边在本模型均为 $O_P(\zeta)$ 且 $\zeta\to0$，故三者逐项失效。只看一只固定股票，处在 $J$ 的概率也严格为正。

对第四个界，令 $P=I-\mathbf1\mathbf1^\top/p$。给定 $F(\tau)=f$，连续非恒定的 $d$ 在全支撑高斯分布下具有严格正方差
$$
 V(f)={\rm Var}\{d(f+U_1(\tau))\}>0 .
$$
条件大数定律给 $\|Pd(\tau)\|^2/p\to V(F(\tau))$ 几乎处处。在 $Pd\ne0$ 时取单位向量 $e=Pd/\|Pd\|$，于是 $\Sigma^{-1/2}e=e$。由 (4)，总矩阵相对 $\Gamma$ 的谱误差为 $o_P(p)$，且 $\|D^2\|_{\rm op}=O(1)$。代入这一方向得到
$$
 \frac{\|\widehat\Sigma_X-\Sigma\|_{\Sigma}}{\sqrt p}
 \ \ge\ \frac{|e^\top(\widehat\Sigma_X-\Sigma)e|}{p}
 \ =\ V(F(\tau))+o_P(1). \tag{5}
$$
而 (3.17) 的目标率除以 $\sqrt p$ 为 $\zeta^2+\zeta/\sqrt p\to0$。这排除了第四条速率，包含它的右边本身允许发散的配置。固定 B 的这四个反结论对原 (3.5)–(3.7) 的全部上述对齐调参都成立，只用到 $\sup M<\infty$ 和 $\zeta\to0$。

## 同一组日历上的数值对照

上述有限符号分布、整块加权均值、有界光滑响应保持方差的充要条件，以及全支撑分布下的正概率误差，均有独立的 [Lean 形式证明](../../PoetFormal/EndogenousSpotMarketSplit.lean)。整套价格平滑、日内主成分和四项渐近界采用本页的概率证明。

取 $w(t)=\sin^2(\pi t)$，令
$$
 r_A(t,x)=w(t)/2,\qquad
 r_B(t,x)=w(t)(1+\tanh x)/2 .
$$
在开盘两者均为零，日中 $w(1/2)=1$。两侧每个时点的**无条件**奇笔时长噪声协方差也相同，因为 $E\tanh X_i(t)=0$，从而 ${\rm Cov}(nd^+,e_{\rm odd})=aE r(t,X_i(t))=a w(t)/2$。日中该无条件相关系数位于 $[1/\sqrt5,1/2]$，因为 ${\rm Var}(nd^+)=a^2+{\rm Var}(g(X_i))$，且 $|g|\le1/4$。这个日中量直接对应块初 $s_k=1/2$ 时的交易；上述偶数 $k$ 的具体调参确保存在该块。两侧区分统计结局的是条件相关怎样随价格改变。

日中 A 的总方差极限是二。B 的首资产总方差估计为
$$
 2\big[1+\operatorname{sech}^2(Z)/8\big]^2+o_P(1),\qquad Z=X_1(1/2)\sim N(0,1).
$$
其中 $\operatorname{sech}z=1/\cosh z$。极限相对真方差二的绝对误差超过 $1/8$ 等价于 $\cosh^2 Z<(4+\sqrt{17})/2$。令 $z_*=\operatorname{arcosh}\sqrt{(4+\sqrt{17})/2}$，标准正态在 $\pm z_*$ 无原子，所以实际估计误差超过 $1/8$ 的概率在 A 趋于零、在 B 趋于 $2\Phi(z_*)-1=0.81508195\ldots$，其中 $\Phi$ 为标准正态分布函数。[相同导数下的独立计算](counterexample.md)

## 状态相关性逐渐减弱时的边界

设 $r_n(t,x)=r_0(t)+\theta_n q_0(t,x)$，其中 $r_0,q_0$ 固定并具有前述有界导数，$r_0(0)=q_0(0,0)=0$，每个 $r_n$ 都取值于 $[-1,1]$，且 $\sup_n|\theta_n|<\infty$。要求至少有一个内部 $\tau$ 使 $q_0(\tau,\cdot)$ 非恒定。在上述调参及相应阈值条件下，
$$
 \text{(3.13)、(3.14)、(3.16)、(3.17) 同时成立}
 \quad\Longleftrightarrow\quad |\theta_n|=O(\zeta). \tag{6}
$$
证明正向的充分条件时，令 $d_i=1+(a/2)\theta_n(q_0)_x(t,X_i(t))$。若 $|\theta_n|\le C'\zeta$，那么 $d_i=1+O(\zeta)$ 一致，且 $\|d\|^2\asymp p$ 一致于时间。(3) 的定量局部版本保证原始剩余相对 $D^2$ 的最大元误差至多 $C[v_n+|\theta_n|\eta_n+1/p]$。在 $v_n+1/p=o(\zeta)$ 时这一量是 $o(\zeta)$，允许任意原正阈值倍数；一般原调参取足够大的倍数。故非对角剩余被置零，$\|D^2-I\|_{\rm op}=O(\zeta)$，且 $\widehat d-\mathbf1$ 的最大元为 $O(\zeta)$。沿 A 类的四个范数计算便得同时充分性。

反之，若 $|\theta_n|$ 不是 $O(\zeta)$，取子列使 $|\theta_n|/\zeta\to\infty$，再取 $\theta_n\to\theta_*$。由 (3) 的定量局部版本及阈值位移，$\|\widehat\Sigma_X-\Gamma_n\|_{\max}=o_P(|\theta_n|)$。若 $\theta_*\ne0$，极限属于固定 B，某内部开区间的 $|d^2-1|$ 有固定正下界。若 $\theta_*=0$，在某区间 $|(q_0)_x(\tau,x)|\ge c>0$，而
$$
 |d_i^2-1|=|(a/2)\theta_n(q_0)_x|\,
             |2+(a/2)\theta_n(q_0)_x|\ \ge c'|\theta_n|
$$
对落入该区间的资产最终成立。两种情况下高斯全支撑都给出违反 (3.16) 的子列，因而四条同时成立的必要性得证。式 (6) 的逆向只需这一个总矩阵条目或最大元界；固定 B 的四项逐条下界由 (4)–(5) 另行证明。

## 多维价格反馈的矩阵极限

若第 $i$ 种资产的相关系数为 $r_i(t,\mathbf X(t))$，沿用完全相同的日历、符号构造和条件集中。设 $m_i=a r_i/2,\ m_i(0,\mathbf0)=0$，且以下上界统一于 $p,i,t,x$：
$$
 |(m_i)_t|+\sum_j|\partial_jm_i|+\sum_{j,k}|\partial_{jk}m_i|\le C .
$$
这包含每种资产依赖固定多个价格、各资产可选不同坐标的情形。令 $J_{ij}=\mathbf1_{\{i=j\}}+\partial_j m_i(t,\mathbf X(t))$。Itô 公式给出漂移 $(m_i)_t+\tfrac12\sum_{j,k}\partial_{jk}m_i\Sigma_{jk}$ 和扩散行 $J_{i\cdot}\,d\mathbf X$，故在同一原网格上
$$
 \sup_{h\le t\le1-h}\|\widehat\Sigma_X(t)-J(t)\Sigma J(t)^\top\|_{\max}=o_P(1).
$$
一阶导数行和界使价格振幅在 (1) 中仍只受坐标最大振幅控制。二阶导数总和使一阶导数行的 $\ell_1$ 差至多 $C\|x-y\|_\infty$。时间方向对任意 $\|v\|_\infty\le1$ 在直线 $x+sv$ 上使用第二步的差商，再取方向上确界，得到梯度行在 $\ell_1$ 下的 $C\sqrt{|t-s|}$ 界。于是每条漂移、二次变差率和协方差连续模均满足 (3) 所用的一致界。对多维反馈，$J\Sigma J^\top=(J\mathbf1)(J\mathbf1)^\top+JJ^\top$ 明确给出哪些风险方向被改变；其中 $JJ^\top$ 可以含有新的非对角条目。前面四条逐项失效的充要分类使用的是同质、单坐标的 $r(t,X_i(t))$。

固定维数和固定内点 $t$，还可以精确回答何时对所有价格状态保持整个真总协方差。写 $H(x)=x+m(t,x)$，若 $J(x)\Sigma J(x)^\top=\Sigma$ 对所有 $x$ 成立，令 $f(z)=\Sigma^{-1/2}H(\Sigma^{1/2}z)$，则 $Df(Df)^\top=I$。因为这是方阵，列向量 $f_j=\partial_j f$ 也构成标准正交基，$G_{jk}=\langle f_j,f_k\rangle=\delta_{jk}$。由混合偏导相等，
$$
 2\langle \partial_{jk}f,f_l\rangle
    =\partial_j G_{kl}+\partial_k G_{jl}-\partial_l G_{jk}=0 .
$$
所以每个二阶导数都是零，$H(x)=Ax+b_0$。而 $H(x)-x$ 在全空间有界迫使 $A=I$。反向直接由 $J=I$ 得到。固定 $t>0$ 时，$\mathbf X(t)$ 有全支撑高斯密度，且 $J$ 连续，所以只要求等式在该随机状态几乎处处成立，也有相同结论。随维数增长的稀疏反馈可以在不同矩阵范数下产生不同量级的偏差，其大小还取决于受影响的资产数。
