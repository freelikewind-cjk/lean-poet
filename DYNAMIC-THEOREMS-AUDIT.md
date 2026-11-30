# 两项动态因子结果的原文与 Lean 审计

2026 年 12 月 1 日的发布包含下列两项研究、静态组合证明以及动态组合的条件风险界。后文 11 月 30 日的文献与 GitHub 检索记录对应当时的公开版本。[全部结论](README.md) · [本次构建与公理检查](evidence/2026-12-01-publication-checks.json)

## Yu、Chen、Xiao、Han 的效率排序猜想

原文是 *Dynamic Matrix Factor Models for High Dimensional Time Series*（2024 年 7 月，arXiv 预印本）。命题 4 已在 \(\Sigma=\sigma_\xi^2 I\) 下证明 \(\Xi_1\preceq\Xi_2\)，备注 8 把强信号下一般创新协方差的推广称为猜想。反例比较的是同一模型、同一归一化坐标中原文式（9）的 LSE 和式（12）的 L2E。Lean 观测构造取 \(d_1=d_2=\lambda=T+2,\sigma=1\)，满足两条强信号门槛。对 \((A_1)_{12}\) 方向，\(\Xi_2-\Xi_1\) 的二次型为 \(-579/1156\)。这是对备注 8 中矩阵排序的直接反例。命题 4 证明的球形情形保持成立。[原文定义](https://arxiv.org/html/2407.05624v1#S3.E12) · [原文定理与备注](https://arxiv.org/html/2407.05624v1#Thmproposition4)

Lean 模块 [DynamicMatrixFactorEfficiency.lean](PoetFormal/DynamicMatrixFactorEfficiency.lean) 核验了式（12）的加权目标重写、样本滞后矩的端点项、七个归一化参数方向的 Jacobian 满秩、总体 Hessian 可逆、两个精确方差和总体夹心矩阵的双向不可比。

Lean 现在也使用了论文的八个参数坐标、两个 Kronecker 得分块和归一化校正 \(\gamma\gamma^\top\)。原文 v1 的定理 4 和附录式（65）对 \(Q_t\) 第二块的写法不同。[DynamicMatrixFactorPaperFormula.lean](PoetFormal/DynamicMatrixFactorPaperFormula.lean) 逐项检验两种写法，并证明两者在 \((A_1)_{12}\) 上都给出同一个方差反转。

[DynamicMatrixFactorGaussian.lean](PoetFormal/DynamicMatrixFactorGaussian.lean) 构造了独立高斯初值和创新的乘积概率空间及矩阵自回归，证明每个时点的总体二阶矩、与未来创新的正交性，以及按论文公式逐项取期望所得协方差矩阵的排序失败。[DynamicMatrixFactorMoments.lean](PoetFormal/DynamicMatrixFactorMoments.lean) 也核验了强信号门槛。这里的高斯构造已核验二阶平稳性。[书面证明](research/dynamic-matrix-factor-counterexample/反例与修正.md) · [原文附录式（65）](https://arxiv.org/html/2407.05624v1#A1.E65)

[DynamicMatrixFactorObservation.lean](PoetFormal/DynamicMatrixFactorObservation.lean) 在同一个概率空间按原文式（1）构造了高维观测矩阵。潜在创新向量独立同分布且相对于四维 Lebesgue 测度绝对连续，各坐标均值为零并具有有限二阶矩。独立高斯观测噪声在线性方向上的二阶矩恰为该方向的欧氏范数平方。采用真实正交载荷投影时，测量误差的期望平方 Frobenius 范数为 \(4/\lambda^2\)。对实际的估计载荷仍需独立处理样本误差。[原文 §4 假设 1–2](https://arxiv.org/html/2407.05624v1#S4)

[DynamicMatrixFactorSampleObjective.lean](PoetFormal/DynamicMatrixFactorSampleObjective.lean) 从式（9）和式（12）得到确切的有限样本方向导数，并证明该方向可取为保持 \(\|A_1\|_F=1\) 的路径。按正文各阶样本矩的统一分母 \(T\)，式（9）比归一化的式（11）多出与参数无关的常数和最后一项预测能量 \(\|B x_T\|^2/T\)。将样本矩换成附录的逐滞后分母时，两个投影目标的归一化全局最小解分别由右系数的精确缩放对应。反例所用的左坐标在这个对应下保持相同。[原文式（9）与（11）](https://arxiv.org/html/2407.05624v1#S3.E9) · [原文式（12）](https://arxiv.org/html/2407.05624v1#S3.E12)

[DynamicMatrixFactorSampleScore.lean](PoetFormal/DynamicMatrixFactorSampleScore.lean) 证明高斯因子各时点均值为零，核对总体零阶、一阶滞后矩。两个样本得分权重连续地对应到总体权重 \(I\) 和真实转移矩阵 \(B\)，前提是样本矩收敛到这些总体矩。估计方程端点项在 \(\sqrt T\) 尺度下的逐坐标尾概率至多为 \(16/(\varepsilon\sqrt T)\)。估计载荷的随机误差和实际全局最小解的这一坐标的渐近展开由后面的观测层证明处理。

[DynamicMatrixFactorGaussianScore.lean](PoetFormal/DynamicMatrixFactorGaussianScore.lean) 证明 \((A_1)_{12}\) 对应的原文得分只用因子矩阵第二行作预测，乘第一行的创新。两组变量来自相互独立的高斯坐标。给定预测路径，有限样本得分是中心高斯，条件方差是两个样本二阶矩的明确加权和。Lean 核验了特征函数的积分公式，及任意正样本量下两种条件方差的期望 \(11\) 和 \(26/25\)。还证明若这项条件方差依概率收敛，则该方向的真实因子得分依分布收敛到对应的中心高斯。[原文定理 2、4 与附录式（65）](https://arxiv.org/html/2407.05624v1#A1.E65)

[DynamicMatrixFactorGaussianLLN.lean](PoetFormal/DynamicMatrixFactorGaussianLLN.lean) 把当期因子乘积减去总体二阶矩，再与任一平方可积的过去变量相乘。下一时点的对应期望恰等于当前期望乘以两个自回归系数的乘积。由此证明所有零滞后样本矩条目的均方误差至多为 \(C/n\)，两种条件方差因而分别依概率收敛到 \(11\) 和 \(26/25\)。在这一高斯模型中，把原文逆 Hessian 作用于八维真实因子得分后，\((A_1)_{12}\) 坐标依分布收敛到方差分别为 \(11/4\) 和 \(650/289\) 的中心高斯。观测数据的实际因子估计误差与全局最小解的这一坐标通过后面的观测层定理接入这一极限。

[DynamicMatrixFactorGaussianLagMoments.lean](PoetFormal/DynamicMatrixFactorGaussianLagMoments.lean) 证明真实因子下，使用原文统一分母 \(T\) 的各固定阶滞后样本矩 \(\widehat\Gamma_\ell\) 依概率收敛到 \(B^\ell\Gamma_0\)。证明将每次增加的滞后项写成不同时点正交的创新乘积。由总体矩可逆及行列式的连续性，样本矩不可逆的概率趋零。样本得分权重 \(\widehat\Gamma_\ell(\widehat\Gamma_0^{-1})^\top\) 实际依概率收敛到 \(B^\ell\)。式（9）和（12）中的两项权重分别趋于 \(I\) 和 \(B\)。这些结论使用真实因子。后面的观测层证明控制估计载荷引起的样本矩误差，并把得分极限传给实际全局最小解的目标坐标。[原文式（9）及（12）](https://arxiv.org/html/2407.05624v1#S3.E9)

[DynamicMatrixFactorObservationBridge.lean](PoetFormal/DynamicMatrixFactorObservationBridge.lean) 处理已经构造的观测序列 \(d_1=d_2=\lambda=T+2\)，并验证其满足原文较强的信号条件。因子投影定义从 \(T\) 个观测矩阵拟合两侧载荷，再用同一对载荷投影各时点。若该拟合满足原文命题 3 式（20）、（21）的对齐样本矩误差率，则换成式（9）、（12）的统一分母 \(T\) 后，所有样本矩条目的误差乘以 \(\sqrt T\) 仍依概率趋零。Lean 将第一阶段速率保留为显式假设，还验证了该结论所需的 \(2/T\) 速率上界。另有确定性结论控制载荷变化对双侧投影的影响，以及因子重建误差对样本矩的影响。两侧正交旋转通过共轭同时作用于各个样本矩和系数，保持原目标值、逆协方差权重的对应关系及左系数单位 Frobenius 范数。因此正规化全局最小解在两种坐标中精确对应。[命题 3](https://arxiv.org/html/2407.05624v1#Thmproposition3)

[DynamicMatrixFactorMinimizers.lean](PoetFormal/DynamicMatrixFactorMinimizers.lean) 验证了在样本矩可逆且权重接近总体权重时，两种目标的归一化全局最小解都存在。任意全局最小解的 Kronecker 转移误差可由真实转移的样本残差控制。随样本矩收敛，在统一符号约定 \(L_{11}\ge0\) 下，左右两个系数矩阵分别收敛到真实值。Lean 从全局最小解导出精确的一阶方程，并将 \((A_1)_{12}\) 单独分离。真值处的一阶与二阶曲率分别是 \(2\) 和 \(17/25\)。有限样本余项的绝对值至多为真实转移的样本残差范数乘以一项由右系数和样本权重误差控制的量。

[DynamicMatrixFactorEstimatorProbability.lean](PoetFormal/DynamicMatrixFactorEstimatorProbability.lean) 证明真实因子下，原文统一分母的样本残差是创新乘积和与末项之差除以 \(T\)。用创新乘积和的精确二阶矩及末项的一阶矩，证明残差 Frobenius 范数乘以 \(\sqrt T\) 后依概率有界。对满足全局最小解及符号条件的任意估计量，只要矩阵样本矩收敛且残差满足这个概率界，\((A_1)_{12}\) 的线性化余项乘以 \(\sqrt T\) 后依概率趋零。该结论已应用到使用真实因子的原文两个目标。第一阶段命题 3 的逐项误差界也已推出 Frobenius 范数下的 \(\sqrt T\) 可忽略误差。

[DynamicMatrixFactorEstimatorLimit.lean](PoetFormal/DynamicMatrixFactorEstimatorLimit.lean) 证明真实因子下原文式（9）、（12）的可测全局最小解在 \((A_1)_{12}\) 方向的极限分布。证明精确匹配创新时点和预测时点，保留共同分母 \(T\) 与末项，再证明末项依概率趋零。真实样本权重改用总体权重引起的得分差在 \(\sqrt T\) 尺度下消失。以一致的拟合曲率消去一阶方程的系数后，两种拟合坐标乘以 \(\sqrt T\) 分别收敛到方差 \(11/4\) 和 \(650/289\) 的中心高斯。该定理量化所有满足符号和可测性条件的全局最小解，使用的是实际样本矩与真实因子。[原文式（9）及（12）](https://arxiv.org/html/2407.05624v1#S3.E9)

[DynamicMatrixFactorObservedEstimator.lean](PoetFormal/DynamicMatrixFactorObservedEstimator.lean) 接入了按原模型从 \(X_t\) 投影得到的估计因子。把每阶样本矩共轭回真实因子的坐标保持 Frobenius 误差和可逆性。原目标的任意全局最小解在旋转回去并统一符号后仍是对应目标的全局最小解。在命题 3 的零至二阶样本矩误差界下，对齐后的实际拟合坐标乘以 \(\sqrt T\) 和拟合曲率，与具有已证明高斯极限的真实因子得分之差依概率趋零。真实因子得分的分布极限已通过第一坐标的边际律转到随 \(T\) 变化的观测概率空间。[命题 3](https://arxiv.org/html/2407.05624v1#Thmproposition3)

[DynamicMatrixFactorObservedLimit.lean](PoetFormal/DynamicMatrixFactorObservedLimit.lean) 在随样本量变化的观测概率空间中，证明拟合曲率依概率收敛到 \(2\) 或 \(17/25\)。用有界 Lipschitz 测试函数控制分布极限，再消去拟合曲率。两种方法对同一个观测模型使用相同的拟合载荷和旋转。原文两个加权样本目标的可测全局最小解，在对齐后的 \((A_1)_{12}\) 坐标分别具有方差 \(11/4\) 和 \(650/289\) 的高斯极限。二者差为 \(-579/1156\)。这一通用观测层定理以命题 3 的误差界为输入，具体 iTIPUP 的误差界由下述结果提供。[原文命题 3](https://arxiv.org/html/2407.05624v1#Thmproposition3) · [附录推导](https://arxiv.org/html/2407.05624v1#A1)

[DynamicMatrixFactorTIPUP.lean](PoetFormal/DynamicMatrixFactorTIPUP.lean) 写出 Han 等式（2.7）中滞后一步的样本矩。两个方向的总体因子矩都是严格正对角矩阵，样本因子矩依概率收敛到相应总体量。对行、列两个方向，标准化纯噪声项的 Frobenius 范数平方期望均为 \(1/((T-1)(T+2))\)。两项因子与噪声乘积的平方期望各为 \(C/((T-1)(T+2))\)，其中 \(C\) 是四个平稳因子坐标的方差之和。三项合并后，真实观测的滞后矩相对嵌入的随机秩二因子矩的 Frobenius 扰动为 \(O_P(1/T)\)。[Han 等论文，2020 年 6 月 arXiv 初版，2024 年 12 月《Annals of Statistics》](https://arxiv.org/pdf/2006.02611#page=7)

[DynamicMatrixFactorTIPUPSVD.lean](PoetFormal/DynamicMatrixFactorTIPUPSVD.lean) 从观测滞后矩选取式（2.8）的前两个左奇异向量。Lean 证明其列正交、估计量可测，且在所有秩二正交投影中最小化 Frobenius 残差。由样本因子矩的可逆性与逆的局部有界性，将上一段的扰动界传到两个方向的实际初始化载荷。各估计投影与真投影的 Frobenius 误差为 \(O_P(1/T)\)。另验证了原算法一次迭代的可测性和正交性，按顺序先用旧列载荷更新行载荷，再用新行载荷更新列载荷。迭代输入对异侧投影的扰动有确定性界。这里按命题 3 的固定秩理论设定取 \(r_1=r_2=2,h_0=1\)。[式（2.8）与算法 1](https://arxiv.org/pdf/2006.02611#page=7)

[DynamicMatrixFactorTIPUPIteration.lean](PoetFormal/DynamicMatrixFactorTIPUPIteration.lean) 证明投影更新保留 \(O_P(1/T)\) 的 Frobenius 投影误差。先用真实异侧投影控制统计量，证明两个混合项与投影前相同，并通过秩二投影后的噪声能量控制剩余纯噪声项。然后把真实投影换成从同批数据估计的投影，用两者间的误差乘上有界的归一化样本能量。由此证明按算法 1 顺序完整更新的行、列投影都满足所需速率。归纳和有限并集界将速率扩展到任意固定上限内由数据决定的迭代次数。[算法 1](https://arxiv.org/pdf/2006.02611#page=8)

[DynamicMatrixFactorTIPUPAlignment.lean](PoetFormal/DynamicMatrixFactorTIPUPAlignment.lean) 用秩二三角分解构造可测的正交对齐，对任意正交载荷给出由投影误差控制的对齐误差。应用于实际的一轮 iTIPUP，两侧在同一坐标系下的载荷误差都是 \(O_P(1/T)\)。证明还核对两种估计目标接收的有限样本只用 \(X_1,\ldots,X_T\)，得到的载荷与上述一轮算法逐点相同。对两种估计目标使用的因子坐标，Lean 给出逐点误差上界，右侧由两个对齐载荷误差、归一化观测的 Frobenius 范数和真实载荷投影后的噪声组成。[Yu 等命题 3](https://arxiv.org/html/2407.05624v1#Thmproposition3)

[DynamicMatrixFactorTIPUPResult.lean](PoetFormal/DynamicMatrixFactorTIPUPResult.lean) 推出实际 iTIPUP 因子估计的全样本均方重建误差为 \(O_P(T^{-2})\)。利用柯西–施瓦茨不等式，它证明任意固定滞后阶的样本矩误差满足命题 3 对这个高斯观测序列的速率，分母按原文式（20）、（21）处理。定理 `gaussianTIPUP_variance_reversal` 将该速率直接代入观测层证明。它采用固定秩二、滞后一步、最多迭代一轮的 iTIPUP，对原文两个目标的任意可测全局最小解证明同一坐标的渐近方差反转。[原文目标](https://arxiv.org/html/2407.05624v1#S3.E12) · [备注 8](https://arxiv.org/html/2407.05624v1#Thmproposition4)

[DynamicMatrixFactorTIPUPMinimizer.lean](PoetFormal/DynamicMatrixFactorTIPUPMinimizer.lean) 利用零滞后样本矩阵的 Gram 分解，证明只要目标中要求的样本矩阵可逆，原始目标就在正规化参数集上达到全局最小值。给右系数施加逐渐增大的整数上界，在各个紧集选取可测最小点，再选取达到全局最小值的第一个紧集。两条路径只要给出同一段 \(X_1,\ldots,X_T\)，选出的系数就完全相同。定理 `gaussianTIPUP_constructedFits_variance_reversal` 无需预设二阶段可测最小解。它同时给出强信号、稳定性、创新协方差正定性、式（9）和式（12）的可测全局解、该方向的高斯极限，以及原文定理表述和附录表述下的半正定排序失败。交替最小二乘算法的收敛需要另行分析。

## Dai、Matsuda 的 DCC-ePOET 联合速率

原文是 *Estimation of High-Dimensional Volatility Matrices with Dynamic Conditional Correlation-embedded Mixed Factor Structures*（2026 年 5 月 17 日，东北大学 DSSR 工作论文第 152 号）。第 3.5 节提出的目标是式（3.15）实际估计器的联合高维矩阵范数速率。本项目给出一个反例子模型，固定预测第 \(T+1\) 期时，实际总协方差估计的未归一化谱范数误差可以不依概率趋零。该下界限制了哪些条件下能够证明收敛。附加条件下的完整联合速率仍然开放。[作者原问题](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17) · [固定日主定理](PoetFormal/DCCEpoetFixedTerminalCounterexample.lean#L94)

### 原始估计公式的有限样本联合界

[DCCRawPerturbation.lean](PoetFormal/DCCRawPerturbation.lean) 使用式（2.6）和（2.7）的同一递推。原始状态的谱范数误差至多为 \(\hat b^t\) 乘初始误差，加上历期目标矩阵误差、冲击外积误差和 \(a,b\) 参数误差的几何加权和。目标矩阵权重和初始对角线为非负时，更新后每条对角线至少为相应目标对角线乘 \(1-a-b\)。[原文式（2.6）和（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

[DCCEpoetPerturbation.lean](PoetFormal/DCCEpoetPerturbation.lean) 将原始状态 \(Q\) 写成条件协方差 \(WQW\)，其中 \(W_{ii}=\sigma_i/\sqrt{Q_{ii}}\)。当拟合与真实原始矩阵的对角线均有正下界时，Lean 控制 \(W\) 的误差，再用 `dccEpoet_joint_error_le` 把两个因子载荷误差、各自的 DCC-GARCH 波动误差及残差波动误差合成到式（3.15）的一个谱范数界中。每一块可以使用不同的参数和对角下界。[原文式（3.15）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14)

该文件也形式化式（3.13）、（3.14）的自适应软阈值。对 \(0<q<1\)，若观测矩阵相对去波动总体矩在各条目上满足半阈值误差界，且该总体矩满足给定的行稀疏界，阈值部分的误差至多为 \(3\Lambda^{1-q}m\)，其中 \(\Lambda\) 是各阈值的上界。到 DCC 递推目标的误差还要加上总体矩与目标的谱范数差。若只替换目标、目标对角线相同，`conditionalCovariance_target_shift` 给出传播到最终条件协方差的精确表达式，几何系数为 \((1-a-b)(1-b^t)/(1-b)\)。[原文残差阈值与目标一致性讨论](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16)

`lastShock_error_not_controlled_by_average` 给出二维例子。共 \(n\) 期标准化冲击中只改最后一期的一个符号，平均平方误差是 \(4/n\)，下一期协方差的谱范数误差至少为 \(1/2\)。两边的参数、目标和边际标准差相同。这说明单凭全样本平均因子误差无法推出期末预测速率。统计证明还需控制递推所需时点的因子和残差误差、拟合 GARCH/DCC 参数误差，以及实际阈值的误差界。[原文第 3.5 节的载荷与因子误差](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16)

### 从边际 GARCH 输入到原文的三块协方差

[DCCMarginalGarch.lean](PoetFormal/DCCMarginalGarch.lean) 形式化式（2.6）、（2.7）的任意有限阶 GARCH。允许真实和拟合递推的输入、系数和初始方差都不同。若非负拟合 GARCH 系数之和有统一严格上界 \(\bar\beta<1\)，则可为每个边际选同一个 \(\rho<1\)。若 \(K\) 控制初始误差，\(F_s\) 控制第 \(s\) 期各坐标的截距、参数和滞后数据误差，则第 \(n\) 期方差向量的最大坐标误差至多为
\[
\rho^n K+\sum_{s=1}^n\rho^{n-s}F_s.
\]
非负滞后权重和非负预样本方差也保证更新后的边际方差不低于其截距。[原文式（2.6）与（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

[DCCGarchInputs.lean](PoetFormal/DCCGarchInputs.lean) 用同一条边际方差路径计算当期标准差和历期标准化冲击。对共同正方差下界 \(u\)，标准差的最大坐标误差至多为方差误差除以 \(2\sqrt u\)。标准化冲击的欧氏误差至多为原始输入误差除以 \(\sqrt u\)，加上真实输入的欧氏范数乘以方差误差除以 \(2u^{3/2}\)。Lean 把两项传到每期冲击外积，再沿 DCC 的递推权重传到预测时点。对附录步骤 3 的实际残差，另核验两组载荷误差和弱因子输入误差的逐期传递式。[原文附录图 A.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=33)

定理 `dccEpoetFittedGarch_error_le` 使用原文附录步骤 4a、4b 的 \(T^{-1}\sum_{s=1}^T\widehat\eta_s\widehat\eta_s^\top\)，只对残差目标应用式（3.13）和（3.14）的自适应软阈值，再给出式（3.15）的联合谱范数误差界。未阈值目标的逐元素误差可用标准化冲击各坐标的样本均方误差控制。形式化以拟合路径、参数、初始状态和阈值常数为输入。时间零存储初始状态，样本目标使用第 1 至第 T 期。真实和拟合的潜因子在同维坐标下比较。原文从数据选择因子个数、求解 SOFAR、GARCH 与 DCC 参数并交叉验证阈值后，怎样以高概率同时达到这些分项控制，仍需统计证明。[原文式（3.15）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14) · [原文第 3.5 节](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 原文残差阈值目标的概率界

[DCCShockTarget.lean](PoetFormal/DCCShockTarget.lean) 把式（3.13）保留的对角线单独控制，并应用式（3.14）的软阈值处理其余条目。对角线的经验乘积方差可为零。稀疏性施加在真实 DCC 目标 \(S_e\) 的行上，涵盖 \(q=0\) 的精确稀疏和 \(0<q<1\) 的绝对幂和。原始 DCC 的总体二阶矩 \(\bar S_e\) 允许不同于 \(S_e\)。两者的逐元素偏差进入阈值所需的误差上界。[原文式（3.13）与（3.14）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14) · [原文对 \(\bar S_e\) 偏差的讨论](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16)

[DCCShockProductVariance.lean](PoetFormal/DCCShockProductVariance.lean) 的 `standardizedResidualTarget_confidence_moments` 对附录图 A.1 的实际残差目标给出有限样本概率界。在平稳、指数混合、边际指数型尾界及定理所列样本长度条件下，真实冲击的二阶和四阶经验矩同时有 \(\sqrt{y/T}\) 量级的逐元素误差界，失败概率显式依赖维数和置信参数 \(y\)。利用拟合标准化冲击逐行的平均平方和四次方误差，Lean 从总体非对角乘积方差的上下界推出经验阈值所需的范围。目标的谱范数半径为
\[
\delta+3\bigl(C_{\max}\omega_{NT}\sqrt U\bigr)^{1-q}m_N,\qquad
\delta=w+2\sqrt{(K+w)e_2}+e_2+\delta_{\rm bias}.
\]
这里 \(w\) 是真实经验二阶矩的误差半径，\(K\) 是总体矩上界，\(e_2\) 是逐行平均平方拟合误差半径，\(\delta_{\rm bias}\) 控制 \(\bar S_e-S_e\) 的最大元素误差，\(U\) 是非对角经验乘积方差上界。结论要求 \(\delta\) 低于阈值规定的半阈值界。允许阈值常数与拟合路径使用同一批数据，越出所需区间的概率单独计入。[原文图 A.1 及附录阈值选择](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=33)

[DCCGarchTargetTransfer.lean](PoetFormal/DCCGarchTargetTransfer.lean) 在式（3.15）的误差上界中，将残差目标的贡献写成上述半径乘以一个非负系数，并给出该系数的公式。未决的统计环节包括两种因子和残差的实际拟合误差、边际 GARCH 及 DCC 参数的概率界、期末冲击、所选阈值常数的范围与目标偏差。原文第 3.5 节的完整联合收敛率仍待证明。[原文第 3.5 节](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 有界平稳模型中的总体目标偏差与样本预测

[DCCBiasPath.lean](PoetFormal/DCCBiasPath.lean) 构造一个严格平稳的二维标准化冲击。每期两坐标的绝对值为 \(1/5\) 和 \(7/5\)，顺序由公平硬币决定。一个二元符号决定两坐标的乘积。它以概率 \(175/576\) 沿用上一期符号，否则重抽均值为 \(10625/22456\) 的符号。另一个公平符号同时翻转或保留两坐标，保证给定过去的均值为零。

[DCCBiasCovariance.lean](PoetFormal/DCCBiasCovariance.lean) 证明给定该过程自身的完整过去，条件协方差恰是原文式（2.7）的矩阵归一化，其中 \(a=7/24,\ b=0\)，真实目标 \(S_e\) 的非对角元为 \(1/8\)。边际 GARCH(1,1) 的截距为 \(3/4\)，两个滞后系数分别为 \(0\) 和 \(1/4\)，给出恒为一的边际方差。状态矩阵两条对角线之积恒为 \((24/25)^2\)。总体二阶矩 \(\bar S_e\) 的非对角元为 \(425/3208\)，比递推目标大 \(3/401\)。这核验的是第 3.5 节允许 \(\bar S_e\ne S_e\) 的原始递推设定。Aielli 已于 2013 年 7 月在 *Journal of Business & Economic Statistics* 证明原始 DCC 的相关目标估计可能不一致。这一构造把该问题具体化为有界、严格平稳、可逐项核验的例子。[原文式（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9) · [原文第 3.5 节](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16) · [Aielli 2013](https://doi.org/10.1080/07350015.2013.771027)

[DCCBiasSample.lean](PoetFormal/DCCBiasSample.lean) 对 \(T\) 期未去中心的样本二阶矩证明逐条目均方误差至多 \(272/T\)，中心为有偏的 \(\bar S_e\)。[DCCBiasForecast.lean](PoetFormal/DCCBiasForecast.lean) 核验真实目标正定，并直接写出式（3.13）至（3.15）中残差块的预测。输入真实残差、真实参数和真实边际方差，仍按原文用样本目标进行软阈值。若阈值乘数非负且有统一上界，阈值率趋于零，下一期条件协方差的谱范数误差至少为 \(425/153984\) 的概率趋于一。乘数可以与拟合使用同一批样本。实际两步拟极大似然的参数极限及整个混合因子估计器的联合速率仍需分析。[原文附录图 A.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=33)

### 允许用同一份数据重新拟合相关性参数

[DCCBiasRefit.lean](PoetFormal/DCCBiasRefit.lean) 比较两段符号相反、振幅次序相同的冲击历史。对任意一对共享的 DCC 系数，两段无限历史至少有一段的相关系数误差达到 \(1/2000\)。[DCCBiasRefitRuns.lean](PoetFormal/DCCBiasRefitRuns.lean) 将无限历史换成长度为 \(L\) 的两段有限历史。只要拟合持续性系数 \(b\) 有统一上界 \(B<1\)，估计目标接近样本二阶矩的总体极限，足够长的两段历史仍保证至少有一次协方差谱范数误差达到 \(1/4000\)。

[DCCBiasRefitProbability.lean](PoetFormal/DCCBiasRefitProbability.lean) 在同一个样本概率空间把两段历史和式（3.13）–（3.14）的估计目标接起来。若样本容纳 \(m\) 个互不重叠的候选块，每块出现该历史对的概率为 \(p_L>0\)。全部时点的误差都小于 \(1/4000\) 的概率至多为 \((1-p_L)^m+1088/(T\delta^2)\)。当阈值率趋于零、阈值乘数和初始矩阵有界时，Lean 证明这个概率趋于零。两项相关性系数、阈值乘数和初始化可由同一批样本选择。该结论对 \(1\le t\le T+1\) 取最大误差。上一段的 oracle 结果另给定了 \(t=T+1\)，使用的是真实相关性系数。[原文残差拟合公式](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

[DCCBiasPrincipalBlock.lean](PoetFormal/DCCBiasPrincipalBlock.lean) 验证样本二阶矩、软阈值、DCC 递推和对角归一化都可直接限制到同一组坐标。只要两维主子块使用构造中的残差和已知边际方差，且估计的因子协方差贡献在该块为零，两维误差下界就传到任意增长维数下的整矩阵谱范数。自动拟合的边际 GARCH 和实际因子载荷能否满足这些条件仍待证明。[原文联合估计公式（3.15）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14)

### 不限制持续性系数远离一的预测下界

同一组拟合系数可以使用两段历史及其他资产的信息。在 \(a,b\ge0,\ a+b\le1\) 的整个参数域内，只要递推目标足够接近有偏的总体二阶矩，两个连续的异号冲击段仍迫使标准化残差预测至少有一期发生 \(1/4000\) 的谱范数误差。对 \(b\le 0.999999\) 使用两段有限历史的分离。对更接近一的 \(b\)，拟合相关矩阵的单期变化至多为 \(12000(1-b)\)，原模型在两段交接时的非对角元变化为 \(49/288\)，所以共同拟合无法跟上这次变化。这个条件覆盖原文的 \(a+b<1\)，并允许初始矩阵的范数至多为 3、对角元至少为 \(1/25\)。[Lean 全域分离](PoetFormal/DCCBiasRefitRuns.lean#L323) · [原文参数域](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=11)

任意延后评价窗口中都可以使用这些分离事件。若窗口容纳 \(m\) 个互不重叠的块，且预测误差阈值加输入近似误差不超过 \(1/4000\)，所有预测都准确的概率至多为 \((1-p_L)^m+P(\mathrm{bad})\)。这里 \(p_L>0\) 是一个指定长度为 \(2L\) 的冲击段出现的概率，\(P(\mathrm{bad})\) 计入目标和拟合输入近似失效的概率。即使只取一个预设窗口，也存在一个与样本取值无关的确定性日期，错误概率至少为 \((p_L-P(\mathrm{bad}))/(2L+1)\)。指定 \(T+1\) 的结果仍需单独论证。[Lean 窗口概率界](PoetFormal/DCCBiasRefitProbability.lean#L163) · [Lean 确定性日期](PoetFormal/DCCBiasLateDateRisk.lean#L15)

对同一组递推系数，估计目标、初始化和第 \(k\) 期起的冲击外积各有至多 \(\varepsilon\) 的误差，最初 \(k\) 个外积误差至多为 \(M\)，则第 \(k+l\) 期原始状态的误差至多为 \(\varepsilon+Mk/(l+1)\)。这是因为 \(ab^l\le1/(l+1)\) 对整个参数域成立，允许把估计边际方差的早期初始化误差移出后段评价窗口。[Lean 原始状态扰动界](PoetFormal/DCCResidualCorrelationPerturbation.lean#L109)

### 单独评估第 \(T+1\) 期

[DCCBiasTerminalForecast.lean](PoetFormal/DCCBiasTerminalForecast.lean) 证明了固定预测时点的正概率下界。假设用全样本拟合的有效权重 \(\hat a/(1-\hat b)\) 依概率趋于某个确定值 \(w\in[0,1]\)。在两个符号中选一个会使参考权重 \(w\) 产生误差的符号。该符号在样本末段连续出现的概率为 \(p^L>0\)，其中 \(p\) 是单次指定重置的概率。扣除样本目标偏离和拟合权重偏离两个尾概率后，第 \(T+1\) 期谱范数误差达到 \(1/4000\) 的概率，对足够大的 \(T\) 至少为 \(p^L/2\)。拟合和目标都可使用末段数据，所需的稳定性只涉及有效权重。该定理继续使用已知边际方差，实际残差两步拟极大似然权重的稳定性仍待验证。[原文递推及估计步骤](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=33)

[DCCBiasMarginalLikelihood.lean](PoetFormal/DCCBiasMarginalLikelihood.lean) 验证当前模型每个坐标的平方冲击按时间独立，偏离 1 的绝对值恒为 \(24/25\)。任意有上下界且可由过去预测的方差，其总体 Gaussian 拟似然超额风险控制与单位方差的均方距离。两期方差的误差进一步控制 ARCH 系数和 \(\omega+\alpha+\beta-1\) 的平方。Lean 也验证了给定初始化误差的全路径方差上界。单位方差模型的总体最优参数满足 \(\alpha=0\)、\(\omega+\beta=1\)，\(\omega\) 与 \(\beta\) 存在参数识别缺口。下一节构造了非恒定方差，解决了这一边际识别缺口。实际样本拟似然的统一收敛及完整混合因子预测仍需证明。[原文 §3.5 的正则条件与联合速率问题](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16)

### 非恒定且可识别的 GARCH 边际

[DCCBiasIdentifiableGarch.lean](PoetFormal/DCCBiasIdentifiableGarch.lean) 在同一标准化冲击过程上构造严格平稳的二维收益。两个边际满足原文式（2.7）的 GARCH(1,1) 递推，截距、ARCH 系数和 GARCH 系数分别为 \(1/2,1/8,1/4\)。条件方差始终在 \([1/2,1]\) 内，任一时点的方差都非常数。按观测收益的历史可以重建方差和标准化冲击，所以条件均值和协方差是针对收益自身的完整历史。Lean 还证明，与真实方差路径一致的 GARCH 参数恰为上述三项，以及总体 Gaussian 拟似然风险控制预测方差的均方误差。[原文模型式（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

标准化冲击和软阈值样本目标逐点保持相同。因此真实递推目标与总体二阶矩的非对角元之差仍是 \(3/401\)。[DCCBiasVaryingForecast.lean](PoetFormal/DCCBiasVaryingForecast.lean) 证明，把相关矩阵转回收益协方差后，谱范数误差至少是原误差的一半。若提供真实边际方差，且实际选择的有效相关权重 \(\hat a/(1-\hat b)\) 依概率趋于一个确定值，第 \(T+1\) 期协方差误差达到 \(1/8000\) 的概率有正下界。真实相关递推仍取 \(b=0\)。下一节处理实际有限样本边际拟合。相关参数拟合的极限及完整混合因子联合速率仍待证明。[原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 用实际残差样本拟合边际方差

[DCCBiasSampleGarch.lean](PoetFormal/DCCBiasSampleGarch.lean) 定义用第 1 至 \(T\) 期观测和单位初始方差拟合的 Gaussian 拟似然。拟合参数属于 \([1/4,1]\times[0,1/4]\times[0,1/2]\)，真实参数 \((1/2,1/8,1/4)\) 在盒内。全局最小解可以选成只依赖有限样本的可测函数。对构造中的有界收益，实际样本目标与使用过去无限历史的平稳样本目标相差至多 \(216/T\)，该界在整个拟合区间一致成立。[原文 §3.3 的边际拟合步骤](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

[DCCBiasSampleGarchPopulation.lean](PoetFormal/DCCBiasSampleGarchPopulation.lean) 证明真实参数唯一最小化总体拟似然。平稳样本目标和总体目标在同一参数距离下都满足 Lipschitz 界。通过有限网格把逐参数收敛传到整个参数区间，再把它用于有实际初始化的全局最小解。[DCCBiasSampleGarchLaw.lean](PoetFormal/DCCBiasSampleGarchLaw.lean) 控制两个时点的似然协方差。将第 \(s\) 期以前的随机种子替换后，准则变化有统一可求和上界。由过去和未来种子的独立性，得到按滞后几何衰减的协方差和 \(O(1/T)\) 的平均目标均方误差，因此三个边际拟合系数依概率收敛到真值。该文件还把参数收敛传给同一有限样本产生的第 \(T+1\) 期边际方差预测。[原文附录图 A.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=33)

### 估计边际方差后的一步协方差预测

[DCCBiasFittedMarginal.lean](PoetFormal/DCCBiasFittedMarginal.lean) 把样本拟合的 GARCH 方差用于标准化第 1 至 \(T\) 期残差，初始边际方差取 1，DCC 的样本前冲击取 0。[DCCBiasFittedTarget.lean](PoetFormal/DCCBiasFittedTarget.lean) 证明原文式（3.13）和（3.14）的软阈值目标误差至多为 \(1792(T^{-1}+\delta_T)+128C_T\omega_{NT}\)，其中 \(\delta_T\) 是两组边际参数距真值的最大距离。将样本前误差贯穿整个 DCC 递推后，[DCCBiasFittedForecast.lean](PoetFormal/DCCBiasFittedForecast.lean) 给出第 \(T+1\) 期协方差的有限样本谱范数误差界。比较对象是使用真实边际方差、同一相关参数和初始矩阵所得的预测器。[原文式（3.13）–（3.14）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

[DCCBiasFittedRisk.lean](PoetFormal/DCCBiasFittedRisk.lean) 将样本边际拟合的一致性传给上述误差界，并证明第 \(T+1\) 期估计协方差距真值至少 \(1/16000\) 的概率有正下界。[DCCBiasFittedObservation.lean](PoetFormal/DCCBiasFittedObservation.lean) 核验给定相关参数、阈值系数和初始矩阵时，预测只读取第 1 至 \(T\) 期残差。定理允许用同一样本选择相关参数，并假定 \(\hat b\le B<1\)、有效权重 \(\hat a/(1-\hat b)\) 依概率收敛到确定值、阈值率趋零。残差在构造中可直接观测。第二阶段相关参数拟合的收敛及含估计因子的联合速率仍待证明。[原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 第二阶段相关参数的样本拟似然

[DCCCorrelationLikelihood.lean](PoetFormal/DCCCorrelationLikelihood.lean) 与 [DCCCorrelationSample.lean](PoetFormal/DCCCorrelationSample.lean) 核验原文式（3.9）中相关拟似然的对数行列式和逆矩阵二次型。边际拟合固定后，只依赖标准化残差的项可在最优化时约去。采用 \(Q_0=I_2\)，在 \(a,b\ge0,\ a+b\le3/4\) 上联合拟合。若实际软阈值目标距标准化冲击的总体二阶矩不超过 \(1/8\)，各期相关矩阵的行列式至少为 \(1/256\)，样本目标连续且能达到全局最小值。[原文式（3.9）–（3.11）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=11)

[DCCCorrelationTransfer.lean](PoetFormal/DCCCorrelationTransfer.lean) 同时传递初始 GARCH 方差、标准化观测和软阈值目标的误差。[DCCCorrelationProbability.lean](PoetFormal/DCCCorrelationProbability.lean) 证明全局最小解以趋于一的概率存在，且实际准则在整个联合拟合区间内与使用真实边际方差、总体二阶矩目标的同样本准则一致接近。任意实际全局最小解代入参考准则后，距其最小值的差依概率趋零。参考准则的总体极限见下一节。[原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 第二阶段拟似然的平稳总体极限

[DCCCorrelationStationary.lean](PoetFormal/DCCCorrelationStationary.lean) 证明从更远历史启动的 DCC 递推在谱范数下收敛，所得极限满足同一更新方程。长度 \(t\) 的初始化误差至多为 \(64(3/4)^t\)，这一界在整个二维参数三角形成立。[DCCCorrelationStationaryLoss.lean](PoetFormal/DCCCorrelationStationaryLoss.lean) 给出平稳逐期似然的总体期望，证明它与时点无关，并将固定初始矩阵对样本平均的影响控制在 \(O(1/T)\)。

[DCCCorrelationStationaryLaw.lean](PoetFormal/DCCCorrelationStationaryLaw.lean) 用独立种子替换远端历史。当时点间隔为 \(k\) 时，平稳似然的协方差绝对值有 \(C(9/10)^k\) 上界。由这个可求和界得到样本平均的 \(O(1/T)\) 均方误差。[DCCCorrelationPopulation.lean](PoetFormal/DCCCorrelationPopulation.lean) 用参数方向的统一 Lipschitz 界和有限覆盖，将逐参数弱大数定律扩展到联合参数区间。

[DCCCorrelationIdentification.lean](PoetFormal/DCCCorrelationIdentification.lean) 将上述一致大数定律传给原样本准则，包括已拟合的边际方差和样本软阈值目标。任一精确样本最小解的总体风险依概率接近总体最小值。该文件还证明，若所有总体最小解具有同一有效权重 \(a/(1-b)\)，则实际最小解的有效权重依概率收敛到该值。[原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 两阶段联合拟合的一步预测反例

[DCCCorrelationContrast.lean](PoetFormal/DCCCorrelationContrast.lean) 和 [DCCCorrelationConditionalRisk.lean](PoetFormal/DCCCorrelationConditionalRisk.lean) 由真实条件二阶矩求出总体相关拟似然。令 \(s\) 为真实相关、\(r\) 为候选相关。条件超额拟似然至少为 \((r-s)^2\)，在 \(|r|,|s|\le1/5\) 时至多为 \((6/5)(r-s)^2\)。

[DCCCorrelationWeightExclusion.lean](PoetFormal/DCCCorrelationWeightExclusion.lean) 给出一个总体风险分离。对所有 \(a/(1-b)\le0.27\) 的参数，上一期状态为负时，候选相关与真值之差至少为 \(0.013\)，该状态的概率至少为 \(1/4\)。候选参数 \((7/24,0)\) 在每种状态的相关误差至多为 \(7/1250\)。两项界合起来，前者的总体风险至少比后者高 \(1/250000\)，所以任何精确样本最小解落在低权重区间的概率都趋零。

[DCCCorrelationFittedTerminal.lean](PoetFormal/DCCCorrelationFittedTerminal.lean) 证明，在同一种有固定正概率的末段历史上，所有 \(a/(1-b)>0.27\) 的参数都产生预测偏差。因此，直接观测二维残差、用同一样本拟合两阶段、取 \(Q_0=I_2\)、在 \(a,b\ge0,\ a+b\le3/4\) 上取精确全局最小解时，第 \(T+1\) 期预测的谱范数误差达到 \(1/16000\) 的概率有统一正下界。定理沿用前文边际参数区间和趋零阈值率，结论量化所有全局最小解。它表明原始 DCC 的总体二阶矩目标偏差在这个子模型中经过参数拟合仍会保留。原文含估计因子的高维联合速率仍待解决。[原文式（2.7）、（3.9）和 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17) · [Aielli 的目标矩阵先例](https://doi.org/10.1080/07350015.2013.771027)

### 残差提取误差怎样传入二维预测

[DCCResidualMarginalPerturbation.lean](PoetFormal/DCCResidualMarginalPerturbation.lean) 将首 \(T\) 期残差的最大逐点误差 \(\varepsilon\) 传入初始化的边际 GARCH 滤波。方差误差至多为 \(2\varepsilon\)，包括 \(T+1\) 期。真残差平方不超过 2 且两份输入绝对值不超过 2 时，样本边际准似然误差对所有候选参数一致地不超过 \(88\varepsilon\)，所以在提取残差上重新拟合得到的参数代回真样本后，目标值差至多为 \(176\varepsilon\)。[DCCExtractedResidualFit.lean](PoetFormal/DCCExtractedResidualFit.lean) 由此得到二维反例中各坐标的边际参数一致性，只要求样本内残差最大误差依概率趋零，允许提取残差依赖同一份数据。

[DCCResidualCorrelationPerturbation.lean](PoetFormal/DCCResidualCorrelationPerturbation.lean) 给出适应性软阈值目标和原始 DCC 状态的共同误差预算 \(288\varepsilon+128C_\tau\omega_{NT}\)。当两个样本目标都有统一的正定下界时，这个预算也控制了归一化后的一步协方差差异。[DCCExtractedCorrelationLoss.lean](PoetFormal/DCCExtractedCorrelationLoss.lean) 把同一预算传给样本相关准似然，界在整个 \(a,b\ge0,\ a+b\le3/4\) 上一致。两个比较共用同一边际参数和候选相关参数。[DCCResidualForecastPrefix.lean](PoetFormal/DCCResidualForecastPrefix.lean) 逐步验证标准化冲击、阈值目标、样本准似然、第 \(T+1\) 期边际方差和 DCC 状态只需首 \(T\) 期数据。要得到原文的联合结论，还需由式（3.12）的因子估计证明样本残差误差条件，并控制高维联合相关拟合及式（3.15）的两个因子项。[原文 §3.2–3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=12)

### 提取残差上重新优化后的预测下界

[DCCExtractedResidualRefit.lean](PoetFormal/DCCExtractedResidualRefit.lean) 在二维反例的概率模型中量化所有样本内最大误差依概率趋零的提取残差。边际 GARCH 参数和相关参数都在提取残差上重新拟合。实际相关准则以概率趋一存在全局最小解，并在参数三角形上一致逼近总体风险。此前的总体风险差排除低有效权重，允许不同样本选到不同最小解。对任意这样的选解，\(T+1\) 期残差协方差预测的谱范数误差达到 \(1/16000\) 的概率仍有统一正下界。该结论的残差误差条件和二维优化范围都有明确陈述。原文式（3.12）的潜因子提取、高维相关性联合拟合和式（3.15）中两个估计因子项仍待验证。[原文 §3.2–3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=12)

### 秩一因子提取产生的残差误差

[DCCRankOneSOFAR.lean](PoetFormal/DCCRankOneSOFAR.lean) 核对原文式（3.12）在潜因子秩为一时的目标及两个约束。在任一归一化得分 \(f\) 下，每个加载系数的唯一最优解是对 \(T^{-1}\sum_t f_t\widehat U_{ti}\) 作阈值 \(\eta_{NT}/T\) 的软阈值。这个公式适用于所有联合全局最小解。若 \(T\sum_t\widehat U_{ti}^2\le\eta_{NT}^2\)，第 \(i\) 个加载系数为零。若另有潜因子列的残差能量严格越过同一阈值，每个全局最小解都保留非零信号。[原文式（3.12）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=12)

[DCCFactorExtraction.lean](PoetFormal/DCCFactorExtraction.lean) 使用一维可观测因子的精确 OLS 残差分解。对真实潜因子载荷为零且 \(|e_{ti}|\le M\) 的坐标，若 \(\eta_{NT}\ge TM\)，其估计潜因子载荷为零，估计残差与真残差之差恰为 \(-x_t T^{-1}\sum_s x_s e_{si}\)。[DCCSignedFactorOLS.lean](PoetFormal/DCCSignedFactorOLS.lean) 在可观测因子为独立对称符号且与整个噪声路径独立时，把两坐标的样本内最大误差超过 \(\delta\) 的概率界为 \(2M^2/(T\delta^2)\)，并在同一个无穷乘积概率空间内证明该最大误差依概率趋零。结论允许噪声跨时间依赖，也允许 SOFAR 选解随数据变化。[原文 §3.2](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=12)

### 因子提取与二维残差预测的联合下界

在独立可观测因子与二维残差的联合模型中，固定潜因子拟合秩为一，取 \(\eta_{NT}\ge 3T/2\)。对真实潜因子载荷为零的两个坐标，从收益上先做 OLS 和秩一 SOFAR 全局拟合，再用提取的残差重新拟合边际波动与二维相关性。定理证明，一步残差协方差预测误差达到 \(1/16000\) 的概率有统一正下界，目标条件化于过去可观测因子和这两个坐标的收益。原文的数据驱动秩选择、高维相关参数联合拟合及总条件协方差中的两个因子估计项仍待处理。[Lean 联合下界](PoetFormal/DCCJointResidualRefit.lean#L183) · [原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 数据驱动秩选择的充分条件

原文 §3.2.1 比较 \((N\vee T)^{-1}UU^\top\) 的相邻有序特征值。Lean 证明，谱范数至多为 \(\varepsilon\) 的扰动使每个间隔改变至多 \(2\varepsilon\)。若该矩阵与单列信号 Gram 矩阵的偏差至多为 \(\varepsilon\)，信号能量至少为 \(\delta+2\varepsilon\)，且阈值 \(\delta>2\varepsilon\)，规则唯一选出秩一。这三个条件失败的概率趋零时，误选概率也趋零。若数据驱动的二维预测在选中秩一时等于原来的秩一预测，先前的 \(1/16000\) 下界在同一联合模型中保留。[Lean 秩选择](PoetFormal/DCCRankSelection.lean#L175) · [Lean 下界传递](PoetFormal/DCCRankSelection.lean#L221) · [原文 §3.2.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

Onatski（2010 年 11 月，*Review of Economics and Statistics*）第 IV 节在校准窗口内回归五个相邻特征值，取斜率绝对值的两倍为阈值。Lean 证明，若窗口中的五个特征值相同，阈值就是零。此时直接套用包含等号的间隔比较，会选到最大的候选秩。仅靠零特征值填充构造高维实例，无法在落入这一情形时验证原文假定的正阈值。对具体弱因子反例，仍需验证校准窗口、迭代阈值及选秩，并完成高维相关联合拟合和总协方差分析。[Lean 校准退化](PoetFormal/DCCRankSelection.lean#L48) · [Onatski 原文](https://www.jstor.org/stable/40985808)

### Onatski 校准迭代

Lean 按 Onatski 第 IV 节从第 `kmax` 个特征值开始取五点窗口，并在每次选秩后移动到所选秩的下一个特征值。若窗口谱值有仿射参考边缘，阈值等于参考斜率绝对值的两倍。令 \(w_i\) 为去均值后的回归横坐标，五个窗口谱值各自偏移至多 \(\varepsilon\) 时，阈值偏移至多 \(2\varepsilon\sum_i|w_i|/\sum_i w_i^2\)。用初始窗口和秩一窗口各自的偏移界检验相邻间隔后，第一次迭代选到秩一，之后每次都保持秩一。[Lean 校准误差](PoetFormal/DCCEdgeCalibration.lean#L72) · [Lean 迭代定理](PoetFormal/DCCEdgeCalibration.lean#L111) · [Onatski 原文](https://www.jstor.org/stable/40985808)

一个确定性样本族验证这些条件可以同时成立。对归一化 Gram 矩阵，首个特征值取 \(4+\sqrt T\)，其余特征值取 \(2-i^{2/3}/(1+T^{2/3})\)，其中 \(i=1,\ldots,T-1\)。由非负谱构造显式方阵样本。只要 \(1<k_{\max}\) 且 \(k_{\max}+4\le T\)，实际校准迭代始终在第一次更新后稳定到秩一。该样本族确定了可实现的谱形，原文随机弱因子模型经 OLS 后以足够概率出现该谱形或其稳定邻域仍需证明。[Lean 确定性样本](PoetFormal/DCCEdgeCalibration.lean#L234)

### 全维相关性准似然与二维下界

对完整的正定相关矩阵 \(R=\left[\begin{smallmatrix}A&B\\B^\top&D\end{smallmatrix}\right]\) 和标准化观测 \((x,y)\)，将式（3.9）中相关性目标取为 \(\log\det R+(x,y)^\top R^{-1}(x,y)\)，略去与相关参数无关的项和公共倍数。Lean 将目标精确拆为二维块 \((A,x)\) 的目标，和以 \(D-B^\top A^{-1}B\)、\(y-B^\top A^{-1}x\) 计算的条件目标。对同一批日期取平均后分解依然成立，并保留所有跨块相关性。[Lean 正定分解](PoetFormal/DCCFullCorrelationLikelihood.lean#L101) · [原文式（3.9）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=11)

现有二维总体准似然把有效权重不超过 \(27/100\) 的参数与基准隔开至少 \(1/250000\)。若全维拟合的条件目标在这类参数上相对基准的下降不超过 \(1/1000000\)，且该界以趋一概率成立，那么全维拟合的选择也排除这类参数。由此仍可得到以固定正概率出现的 \(1/16000\) 二维一步残差预测误差。证明沿用紧参数域 \(a+b\le 3/4\) 和局部正定准似然，将条件目标控制作为显式假设。实际随机高维模型能否满足此控制及原文开放参数域的拟合仍待处理。[Lean 全维拟合传递](PoetFormal/DCCFullCorrelationLikelihood.lean#L192) · [原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 总协方差预测下界的传递

对平方恒为一的单个可观测因子，Lean 证明一阶 GARCH 的任意全局准似然最优解在至少两个观测时给出下一期方差一。每一期的高斯损失在拟合方差一处唯一最小，可行参数可以同时使所有训练期方差达到一。实际最优解必须使第二个训练期的方差为一，递推因此在以后各期继续给出一。这个结论允许 GARCH 参数本身有多个全局最优解。[Lean 可观测因子拟合](PoetFormal/DCCTotalForecast.lean#L51) · [原文式（3.10）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=11)

在指定的符号因子与残差联合模型中，两个坐标的 OLS 载荷依概率收敛，秩一 SOFAR 在给定惩罚下使其两个拟合潜因子载荷恰好为零。若总协方差真值在这两个坐标上满足式（2.5）的分解，且同一批全维残差预测的主子块已有 \(1/16000\) 的正概率误差下界，那么实际聚合公式（3.15）的完整矩阵也以固定正概率有至少 \(1/32000\) 的谱范数误差。后续各节分别处理全历史条件化以及特定随机模型的实际选秩。剩余的连接是用同一模型、同一份数据验证 SOFAR 后全维条件准似然的概率控制及其在原文参数域下的结论。[Lean 总协方差下界](PoetFormal/DCCTotalForecast.lean#L240) · [原文式（3.15）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14)

### 以全部资产历史为条件的真值

考虑由共同可观测符号因子、原有二维残差及独立辅助随机路径组成的模型。其他资产可使用共同因子和二维残差的历史，也可使用辅助路径。只要其他资产的历史不揭露二维过程的未来，给定可观测因子和全部资产的过去收益，这两个坐标的总条件协方差仍为 \(aa^\top+\Sigma_e(t)\)。证明利用完整历史包含原二维观测历史，并处于可观测因子和残差的过去加辅助路径所生成的信息以内。两端信息下对应的条件一、二阶矩一致，因此可用条件期望塔性质得到完整历史下的结论。[Lean 全部历史下的主子块](PoetFormal/DCCFullObservedCovariance.lean#L312) · [原文式（2.5）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

同一文件核验了全维 DCC 的跨坐标约束。若冲击系数正、两坐标的目标交叉项为零，且相邻两个递推状态的交叉项都为零，则该期两个标准化冲击的乘积必为零。因此，把持续有波动的独立资产按块对角方式补进二维反例，不能直接满足原文式（2.7）的共享 DCC 递推。要构造全维反例，仍须在同一个随机模型中验证跨坐标递推、选秩和全维准似然条件。[Lean 跨坐标约束](PoetFormal/DCCFullObservedCovariance.lean#L357) · [原文式（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

### 保留二维过程的全维一步 DCC 转移

在式（2.7）中取 \(a=7/24,\ b=0\)，把二维目标 \(\left[\begin{smallmatrix}1&1/8\\1/8&1\end{smallmatrix}\right]\) 与额外坐标的单位阵组成正定稀疏目标。给定上一期两个冲击的离散状态和任意其他坐标冲击，Lean 构造了下一期有限支撑的联合概率分布。原先两个坐标逐值使用同一离散冲击，额外坐标由一个共同项和各自的随机项产生。在该分布下，全部标准化冲击的均值为零、方差为一，任意一对坐标的二阶矩均等于原文 DCC 归一化矩阵项，包括两个原坐标与新增坐标之间的交叉项。转移可从任意有限初始化逐期使用。仍需给出双向严格平稳路径，并对同一路径验证选秩和全维准似然条件。[Lean 一步矩](PoetFormal/DCCJointTransition.lean#L511) · [Lean 状态更新](PoetFormal/DCCJointTransition.lean#L537) · [原文式（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

以同一新离散状态和同一随机符号驱动两条路径时，额外坐标的单步均方差至多为初始平方差的 \(7/17\) 倍。该比例来自冲击权重与目标权重之比，并且与维数无关。多步转移将这个界迭代为 \((7/17)^n\)，把零初始化向过去再移一日期所带来的均方差也至多为该值。[Lean 单步收缩](PoetFormal/DCCJointTransition.lean#L764) · [Lean 初始化误差](PoetFormal/DCCJointTransition.lean#L847)

### 全维转移的不变分布

无论初始冲击多大，一次更新都会把新增坐标送入同一个有界区间，区间半径与维数无关。固定离散状态和新随机符号后，更新对上一期连续坐标是连续的。这使任意有界连续函数在转移下的条件期望仍连续。Lean 将从确定状态开始的前 \(n+1\) 个边缘分布取平均。平均分布在更新前后的差，对每个有界连续测试函数都只剩首尾两项之差除以 \(n+1\)。因此平均分布的弱聚点给出任意有限维度下的不变概率分布。原来的一步矩恒等式在这个不变分布所用的同一个转移核上成立。[Lean 一致有界](PoetFormal/DCCJointTransition.lean#L751) · [Lean 转移矩](PoetFormal/DCCJointStationary.lean#L346) · [Lean 不变分布](PoetFormal/DCCJointStationary.lean#L448)

### 严格平稳的多期样本与条件协方差

从不变分布出发，用上一节的转移构造时间 \(0,1,\ldots\) 上的一条样本路径。初始分布与转移后的分布相同，且删除首期后，每一期仍按同一个只依赖前一期的规则转移。由有限维分布唯一确定路径概率，删除首期不改变路径分布，因此任意有限个日期的联合冲击分布在共同平移下保持不变。给定截至 \(n\) 的标准化冲击，下一期冲击的条件均值为零，条件协方差是 \((17/24)S+(7/24)z_nz_n^\top\) 的对角归一化，精确对应式（2.7）在 \(a=7/24,\ b=0\) 时的形式。这里用到塔式法则，右侧由已观测到的最后一期冲击直接计算。双向扩展，以及同一模型上实际选秩和全维拟合后的误差界，仍待核验。[Lean 严格平稳性](PoetFormal/DCCJointPath.lean#L251) · [Lean 条件协方差](PoetFormal/DCCJointPath.lean#L493) · [原文式（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

### 全维样本保留原二维反例的联合分布

原二维过程和新高维过程对前两个冲击使用同一个三位布尔变量的转移律。两条平稳过程的符号均值均由 \(m=10625/32256+(175/576)m\) 决定，代回一步转移得到相同初始分布。对样本长度归纳，任意有限个时点的受保护冲击联合分布相同。其总体交叉二阶矩在全维模型中仍为 \(425/3208\)，递推目标的交叉项为 \(1/8\)。Lean 还构造了一个共同概率空间，保留原二维模型的双向随机驱动与新全维模型的单向样本律，并在所有非负日期逐期识别前两个冲击。这提供了已有二维结果所需的保测映射。实际二维提取误差、作者选秩和全维拟合的条件仍须在这同一个模型中验证。[Lean 原二维转移](PoetFormal/DCCBiasPairLaw.lean#L76) · [Lean 全段样本律](PoetFormal/DCCJointPath.lean#L704) · [Lean 总体二阶矩](PoetFormal/DCCJointPath.lean#L722) · [Lean 同一样本空间](PoetFormal/DCCJointPath.lean#L823)

### 全维总体协方差与辅助坐标的尺度

任意翻转辅助坐标的符号，并同样翻转其新随机符号，和原来的 DCC 更新可交换。新模型的初始分布取原不变分布在所有这些符号选择下的均匀平均。该平均仍是不变分布，同时使不同辅助坐标之间、辅助坐标与原二维坐标之间的总体交叉项为零。每一坐标的单位方差由原条件矩公式得出。全维总体协方差因此是二维块 \(\left[\begin{smallmatrix}1&425/3208\\425/3208&1\end{smallmatrix}\right]\) 和辅助单位阵的直和。给予辅助坐标固定边际尺度 \(s_i\) 后，辅助块总体协方差恰为 \(\operatorname{diag}(s_i^2)\)，可以为候选选秩谱指定总体尺度。作者 §3.2.1 的边缘分布法使用去除可观测因子后的样本谱，还需给出样本谱偏差界并核验估计秩。[Lean 保持不变分布](PoetFormal/DCCJointStationary.lean#L501) · [Lean 全维总体协方差](PoetFormal/DCCJointPath.lean#L742) · [Lean 尺度公式](PoetFormal/DCCJointPath.lean#L756) · [原文 §3.2.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

### 全维样本的辅助非对角协方差误差

两条路径用同一新冲击转移，并让初始状态只在一个辅助坐标上不同。该坐标的均方收缩使期望绝对差至多缩为原来的 \(2/3\)。涉及这一坐标的非对角乘积在翻转其符号后变号，且这种奇对称性在逐期条件平均下保持。对样本路径使用塔式法则后，跨 \(k\) 期的交叉乘积协方差以 \((2/3)^k\) 衰减。Lean 求和得到每个此类样本矩的均方误差至多 \(C/T\)。再对有限矩阵的条目求平方和，将所有辅助行的非对角样本块的算子范数尾界控制为 \(C d(d+2)/(T\varepsilon^2)\)。常数 \(C\) 独立于维数和样本长度。在 \(d=o(\sqrt T)\) 的增长范围内，该样本块依概率趋零。[Lean 跨期协方差](PoetFormal/DCCJointPath.lean#L368) · [Lean 条目均方误差](PoetFormal/DCCJointSampleCross.lean#L90) · [Lean 算子范数尾界](PoetFormal/DCCJointSampleCross.lean#L211)

### 全维样本矩与实际 OLS 后的谱

每一坐标的条件二阶矩恒为一，所以平方冲击减去一后在不同期之间不相关。对角条目的均方误差和受保护二维块的误差都由 \(C/T\) 控制。把它们与辅助非对角项合并，得到完整标准化样本协方差算子范数偏差的尾界 \(CN^2/(T\varepsilon^2)\)。对独立的标量随机符号因子，实际 OLS 从原样本协方差中精确减去拟合系数向量的外积。若潜在因子与噪声合成面板的所有条目绝对值至多为 \(M\)，这个修正的算子范数超过 \(\varepsilon\) 的概率至多为 \(NM^2/(T\varepsilon)\)。该修正界适用于任意满足有界性和独立性条件的面板。[Lean 全维样本界](PoetFormal/DCCJointSampleCovariance.lean#L227) · [Lean 实际 OLS 修正](PoetFormal/DCCOLSGram.lean#L132)

在构造的标准化 DCC 面板上，用独立随机符号构造可观测因子，再按原式做 OLS。若 \(N\le T\)，原文时间 Gram 矩阵前 \(N\) 个特征值，与归一化空间 Gram 矩阵的全部特征值一致。由特征值扰动界，OLS 后的这些样本特征值与总体特征值的最大偏差超过 \(\varepsilon\) 的概率至多为 \(4CN^2/(T\varepsilon^2)+2R^2N/(T\varepsilon)\)，其中 \(R\) 是冲击绝对值的上界。[Lean OLS 后样本谱](PoetFormal/DCCJointSampleCovariance.lean#L280) · [原文 §3.2.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

### 含潜在因子的随机面板选秩

设 \(s\) 是 OLS 后留下的秩一信号能量，\(\nu\) 是 OLS 后噪声的归一化 Gram 矩阵算子范数。信号和噪声的交叉项给出扰动上界 \(\nu+2\sqrt{s\nu}\)。若观测因子与潜在因子的样本内积为 \(q\)，OLS 后能量是原载荷平方和的 \(1-q^2\) 倍。用这两个界控制五点回归校准和相邻特征值间隔。当 \(k_{\max}=2\)、\(6\le T\) 且 \(N\le T\) 时，有一个明确的常数 \(D\)，使得保留能量超过 \(D\) 倍原噪声归一化 Gram 矩阵算子范数，即足以让每轮选出秩一。[Lean 判据](PoetFormal/DCCLatentRank.lean#L216) · [原文 §3.2.1](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=13)

在同一联合 DCC 路径上，两条需保留的资产仍用原尺度的非恒定波动收益。观测与潜在得分是彼此独立并且独立于噪声的随机符号。令潜在因子在 \(m\) 个辅助资产上的载荷为一，其余载荷为零。取 \(m\ge24D\) 后，任一轮选错秩的概率至多为 \(CN^2/T+4/T\)，分别来自噪声 Gram 和两个得分的重叠。因而在 \(N=o(\sqrt T)\) 时选中秩一的概率趋于一。[Lean 概率界](PoetFormal/DCCStochasticRank.lean#L283)

### 同一样本的实际选秩和 SOFAR 残差提取

取统一噪声界 \(M=2+\mathrm{fullBiasShockRadius}\)，在同一模型中用固定非零载荷 \(4M\) 替换单位载荷，并设式（3.12）的惩罚为 \(TM\)。若 \(|q|\le1/2\)，真潜在得分与任一有载荷的 OLS 残差列的内积至少为 \(3TM/2\)，严格越过 \(TM\)。因此每个全局最小解都保留非零潜在因子。对所有真实载荷为零的列，最优拟合载荷恰为零，剩余误差等于该列的 OLS 投影修正。对这些列，样本内最大误差达到 \(\delta\) 的概率至多为 \(NM^2/(T\delta^2)\)。[Lean 非零判据](PoetFormal/DCCRankSelectedSofar.lean#L22) · [Lean 零载荷坐标误差](PoetFormal/DCCRankSelectedSofar.lean#L133) · [原文式（3.12）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=12)

若 \((4M)^2m\ge24D\)，选错秩、SOFAR 的拟合载荷全为零、或受保护资产的任一期残差误差达到 \(\delta\) 这三个事件的并集，概率至多为 \(CN^2/T+8/T+9/(2T\delta^2)\)。两条受保护收益路径的边际分布保持为原反例的双向过程。结论使用作者式（3.12）的全局最小解和指定惩罚，作者附录中按网格选择惩罚以及数值迭代的行为仍需另有依据。[Lean 联合概率界](PoetFormal/DCCRankSelectedSofar.lean#L229)

### 同一样本的全维残差协方差预测

使用同一份 SOFAR 残差逐列拟合边际 GARCH，并按式（3.13）–（3.14）对拟合后的标准化冲击计算软阈值目标。提前固定一个足够长的末段窗口。在实际残差误差趋零时，边际拟似然估计和目标误差的尾概率趋零。初始时点的标准化误差经过原始递推只留下一个反比于预测日期的误差项，此界允许第二步拟合选择无限接近 \(a+b=1\) 的参数。Lean 允许样本维数和整个概率空间随样本长度变化。[Lean 拟合输入扰动界](PoetFormal/DCCExtractedOpenRefit.lean#L65) · [Lean 两阶段残差下界](PoetFormal/DCCExtractedOpenRisk.lean#L124)

在 \(N=o(\sqrt{T})\)、\(k_{\max}=2\) 及上述载荷和惩罚条件下，对充分大的 \(T\)，末段固定长度窗口中存在一个与样本取值无关的日期。选秩正确、SOFAR 保留非零因子且全维残差预测的指定二维主子块误差至少为 \(1/16000\) 的联合概率有统一正下界。主子块使用完整面板各列的拟合结果和完整阈值目标，相关性参数可由任何满足 \(a,b\ge0,\ a+b<1\) 的全维拟合选出。[Lean 全维残差预测](PoetFormal/DCCRankSelectedOpenRefit.lean#L161)

### 全资产收益历史下的条件协方差真值

对由全维状态过去决定的任一事件，条件于两个受保护资产的整个冲击路径求其概率，结果只依赖截至同一天的两资产冲击。Lean 对有限前缀验证这一点。全维状态与二维投影都使用同一个两资产转移概率，因此加入未来冲击时，条件概率的分子和分母乘以同一因子。由有限前缀决定整条路径上的测度，结论延伸到整个冲击路径。由此，两条受保护收益的条件均值和协方差在加入全维残差历史后保持原公式。[Lean 条件路径证明](PoetFormal/DCCJointPath.lean#L1004) · [Lean 残差历史真值](PoetFormal/DCCJointPath.lean#L1263)

将潜在和可观测因子的得分独立加入同一面板，然后按实际信息集，用两条受保护资产的样本前收益、全部样本内过去收益和可观测因子作条件。受保护坐标的真潜在载荷为零，因此从它们的收益减去真可观测载荷乘以可观测得分，得到过去的真实残差。这使二维真值在上述信息集下可测。Lean 证明这个真值正是全资产可见历史下的二维残差协方差，并把 \(1/16000\) 下界传到该真值。[Lean 残差真值](PoetFormal/DCCJointObservedTruth.lean#L253) · [Lean 实际信息集下界](PoetFormal/DCCRankSelectedOpenRefit.lean#L202)

### 式（3.15）的总收益协方差

把有限样本的两组因子得分延伸到双向时间轴，保持原面板的样本分布。Lean 核验每个样本内收益与原面板逐点相等，并定义样本外第 \(T+1\) 期收益。条件于同一可见历史，两个受保护坐标的真收益协方差是可观测载荷外积加上真残差协方差。可观测因子独立于当期残差、条件均值为零且条件方差为一，真潜在载荷为零。这个条件协方差可由同一有限样本表示，拉回随时间运行的模型后仍等于真正的条件协方差。[Lean 真收益协方差](PoetFormal/DCCSelectedReturnTruth.lean) · [原文式（2.5）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

估计端使用同样本的 OLS、选秩和 SOFAR。每个 SOFAR 全局解在两个受保护坐标上的潜在载荷为零，因而任何潜在波动拟合都不改变该主子块。对秩一可观测得分，在初始化方差为一的 GARCH 拟似然中，每个全局最小解在 \(t\le T+1\) 的拟合方差都等于一。若两个真可观测载荷的绝对值有上界 \(L\)，残差最大误差至多 \(\delta\) 时，拟合与真可观测因子贡献的谱范数差至多 \(2\delta(2L+\delta)\)。合并残差误差下界后，在固定长度末段窗口中有一个不依赖样本取值的确定性日期，总收益协方差未归一化谱范数误差至少 \(1/32000\) 的概率有统一正下界。这个结果允许所有合法的样本相关参数和有界阈值乘数，并保留选秩成功事件。[Lean 总协方差下界](PoetFormal/DCCSelectedTotalForecast.lean) · [原文式（3.15）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14)

这个窗口定理使用平方恒为一的可观测因子。当截距与两个递推系数之和为一时，多组参数生成相同的因子波动率。下面的固定日构造采用两个平方都随时间变化的因子，并逐一验证其边际 GARCH 参数的可识别性。[因子参数识别](PoetFormal/DCCIdentifiableFactor.lean) · [原文 §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 固定末期的三坐标比较

取原二维块与同一 DCC 面板的一个辅助坐标。在一步基准中，辅助坐标与第一坐标的目标交叉项为零。当辅助冲击绝对值有正下界时，这两个坐标归一化后的相关系数绝对值随共享权重严格增大。匹配它因此迫使候选权重等于真值 \(7/24\)。此时原二维块仍有由目标的 \(1/8\) 与 \(425/3208\) 之差造成的误差。Lean 在有界冲击范围内证明了独立于候选权重的统一正下界。[Lean 三坐标分离](PoetFormal/DCCThreeCoordinateTerminal.lean#L135)

在实际高维转移中，固定原二维冲击为 \((1/5,7/5)\)。对指定辅助坐标翻转其独立新符号，其余随机量保持相同，则两个可能值至少有一个绝对值超过一个与维数无关的正下界。结合指定二维冲击的转移概率，整个构型以至少 \(1/16\) 的统一条件概率出现。Lean 还验证了真正的高维原始状态限制到这三个坐标后恰等于三坐标模型的真值。一步基准允许选择权重时使用刚实现的全维冲击。[Lean 高维构型](PoetFormal/DCCJointTransition.lean#L880) · [Lean 一步基准](PoetFormal/DCCThreeCoordinateTerminal.lean#L226)

对一般持续性参数 \(b<1\)，末段 \(\ell\) 期近似常量冲击的原始预测状态可用同一个三坐标混合形式近似，有效权重为 \(w=a(1-b^\ell)/(1-b)\)。误差由 \(b^\ell\) 加权的段首状态误差及段内目标和冲击偏差控制。段首参考状态可以同时保留第一期初始化的剩余权重。[Lean 递推扰动界](PoetFormal/DCCThreeCoordinateTerminal.lean#L391)

### 实际末段轨迹与初始化

对重复的二维正冲击，令共同新符号为负、指定辅助坐标的新符号为正。这个组合使该辅助坐标按照同一个一维函数迭代。Lean 对所有初始值证明收缩系数至多 \(15/16\)，唯一固定点 \(x_\star\) 至少为 \(16/31\)。从有界状态出发的误差至多为 \((15/16)^k\) 乘以两倍状态半径。因此可以给定任意精度和任意固定末段长度，先用足够多次更新进入所需邻域。[Lean 收缩与固定点](PoetFormal/DCCJointTransition.lean#L999)

准备一步的概率至少为 \(1/8\)，随后每个指定更新的转移概率至少为 \(1/32\)。在实际平稳路径中，给定任何由较早历史确定且有正概率的事件，长度为 \(k+\ell\) 的指定更新仍有至少 \((1/8)(1/32)^{k+\ell}\) 的条件概率。这里 \(k\) 是进入固定点邻域所需的更新次数。界不依赖资产数或窗口起点。[Lean 实际路径概率](PoetFormal/DCCJointPath.lean#L421)

若初始化为单位阵，保留至第 \(n\) 期的权重为 \(b^n\)。对任意合法的 \(a,b\)，它和长度固定的末段冲击权重的乘积满足 \(w b^n\le \ell/(n+1)\)。三坐标参考预测的谱范数误差加上这一乘积有统一正下界。因此在长样本中，即使 \(b\) 可以趋近一，初始化也无法消去参考下界。[Lean 初始化比较](PoetFormal/DCCThreeCoordinateTerminal.lean#L494)

### 末段开始前的几何加权状态

从全维平稳 DCC 面板中取任意固定数量的坐标。选定块的 Gram 谱范数尾界只取决于块内条目数，和总资产数无关。对样本截止日期固定的所有足够长后缀，在平方数长度上应用逐窗口概率界，再以冲击有界性控制相邻平方数之间的长度。由此得到对所有长后缀同时成立的均值误差界，最小窗口长度可以独立于资产总数和样本截止日期选择。[Lean 投影 Gram 尾界](PoetFormal/DCCJointSampleCovariance.lean) · [Lean 后缀一致控制](PoetFormal/DCCTerminalHistory.lean#L170)

用 Abel 分部求和将几何加权冲击写成长短后缀和的非负线性组合。若长度至少 \(K\) 的后缀均值误差至多 \(\delta\)，所有单期已中心化冲击外积的算子范数上界为 \(M\)，则旧历史的加权误差至多 \(\delta+aMK\)。由 \(a\le1-b\)，可以统一覆盖足够接近一的 \(b\)，允许参数使用整份样本选择。此时由真实标准化残差和总体目标计算的末段前 DCC 原始状态，接近总体目标加尚未衰减的初始化项。[Lean 几何权重界](PoetFormal/DCCTerminalHistory.lean#L32) · [Lean 同一条路径的历史状态](PoetFormal/DCCTerminalHistory.lean#L416)

把该事件选在末段开始前，与随后第三坐标的稳定末段相交。二者在实际平稳轨迹上的联合概率至少为 \((1/16)(1/32)^{k+\ell}\)，其中 \(k\) 是进入固定点邻域的更新次数，\(\ell\) 是接下来的指定长度。[Lean 联合事件](PoetFormal/DCCTerminalHistory.lean#L451)

### 固定 \(T+1\) 期的参考预测下界

在真实高维平稳样本上，以真实标准化残差、其总体二阶矩和单位阵初始化计算三坐标参考预测。对低持续性参数，末段前状态的影响由几何衰减直接控制。对高持续性参数，使用末段前的统一加权误差界。准备段的有限次冲击由 \(a b^\ell\le 1/(\ell+1)\) 控制，所以两种参数范围都可以使用同一个稳定末段事件。该事件仅使用第 \(T\) 期及以前的状态。[Lean 准备段递推界](PoetFormal/DCCTerminalHistory.lean#L125) · [Lean 固定期事件](PoetFormal/DCCFixedTerminalReference.lean#L223)

对充分大的 \(T\)，存在正的误差阈值和概率下界，与总资产数无关。在上面同一个可测事件上，所有合法共享 \(a,b\) 的参考预测在固定 \(T+1\) 期的相关矩阵误差都达到这一阈值。参数可以使用整段样本选出。比较对象是给定全维标准化冲击历史的真实三坐标条件协方差。该事件同时给出参考原始状态的对角下界和算子范数上界。[Lean 条件协方差真值](PoetFormal/DCCFixedTerminalReference.lean#L45) · [Lean 固定期定理](PoetFormal/DCCFixedTerminalReference.lean#L425)

在加入独立因子的同一概率空间上，若使用同一对相关参数的实际估计原始矩阵依概率逼近参考矩阵，相关矩阵的固定期误差下界随之保留。下一节给出满足这一前提的实际数据拟合。[Lean 固定期传递](PoetFormal/DCCFixedTerminalReference.lean#L442)

### 从样本收益到固定日预测

取一个可观测因子和一个弱潜因子。令 \(m=\lfloor T^{1/8}\rfloor+3\)、\(N=m^2\)，其中 \(m\) 是潜因子非零载荷的个数。此时 \(m=\lfloor\sqrt N\rfloor\)，可观测因子的载荷平方和为 \(N-3\)，而 \(N^2/T\to0\)。在这个序列上，作者式（3.16）的阈值速率最终等于 \(\log(T)/\sqrt m\to0\)。两个因子的边际 GARCH 都有三个可识别的系数。可观测因子的系数为 \((1/2,1/8,1/4)\)，潜因子按单位无条件方差归一后为 \((5/8,1/8,1/4)\)。[维数、载荷和式（3.16）](PoetFormal/DCCIdentifiableFactorGrowth.lean) · [因子过程和参数识别](PoetFormal/DCCIdentifiableFactor.lean)

对同一份收益先做最小二乘回归，再用作者式（3.12）的全局最小解提取潜因子。三个指定资产上的提取残差均以趋于一的概率在全样本逼近真实残差。以这些残差而非真实冲击为输入，逐行拟合 GARCH。第三行的条件方差恒为一，它的平方冲击仍有足够的随机波动。这使拟合方差从首期至 \(T+1\) 一致趋于一。原先两行在一段仅依赖容许误差的初始化期之后满足同样的冲击误差控制。[三行残差](PoetFormal/DCCIdentifiableFactorFullPanel.lean) · [样本方差的识别](PoetFormal/DCCAuxQmlIdentification.lean) · [三行拟合冲击](PoetFormal/DCCSelectedTerminalShock.lean)

用同一批拟合冲击构造逐项软阈值目标和原始 DCC 递推。初始化前补零冲击的影响至多为 \(O(1/T)\)。阈值常数只需非负且有统一上界，允许用全样本选择。对任意用样本选出的合法共享相关参数 \(a,b\)，固定 \(T+1\) 期三行拟合相关矩阵的谱范数误差仍有正概率超过固定常数。这里的谱范数是矩阵在欧几里得向量上的算子范数。[样本目标与递推](PoetFormal/DCCFixedTerminalRawLaw.lean) · [实际拟合相关矩阵的下界](PoetFormal/DCCIdentifiableTerminalCorrelation.lean)

令 \(\mathcal F_T\) 表示送入估计器的第 \(1,\ldots,T\) 期可观测因子和全部资产收益所生成的信息。三行真实协方差来自给定这段数据后下一期收益的条件一阶矩和二阶矩。在本构造中，当天受保护资产的收益就能区分两种冲击幅度，因此这个真值可以在没有样本前观测的情况下精确算出。三个资产的真因子载荷为零。在正确选秩的样本上，SOFAR 将它们的潜因子载荷估计为零，可观测因子估计带来的三行扰动依概率趋零。若全矩阵协方差的谱范数误差很小，则该主子块也很接近真值。再用各自的正对角线换算成相关矩阵，三行相关误差也必须很小。这与三行相关下界矛盾。于是存在常数 \(\varepsilon,p>0\)，使下式对所有充分大的 \(T\) 成立。[有限历史上的真条件协方差](PoetFormal/DCCFixedTerminalTotalFinite.lean)

\[
\Pr\!\left(\widehat K=1,\ \widehat B\ne0,\quad
  \|\widehat\Sigma_y(T+1)-\operatorname{Cov}(y_{T+1}\mid\mathcal F_T)\|_2
    \ge\varepsilon\right)\ge p.
\]

具体估计器使用确实存在的可测 SOFAR 全局解及逐行高斯拟似然全局解。边际参数盒为 \(\omega\in[1/4,1]\)、\(\alpha\in[0,1/4]\)、\(\beta\in[1/8,1/2]\)，从而 \(0<\alpha+\beta<1\)。潜因子和可观测因子的波动率均从有限样本拟合。相关性下界对所有合法的 \(\hat a,\hat b\) 同时成立，包括用全维数据求出的解。选秩失败时采用何种估计也不改变不一致结论。[实际估计器和不一致定理](PoetFormal/DCCEpoetFixedTerminalCounterexample.lean) · [全维相关拟似然选择](PoetFormal/DCCFullQmlSelector.lean) · [原文式（3.15）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=15)

**原文的正阈值。** 式（3.14）要求 \(C_\tau>0\) 且足够大。给定含真权重 \((7/24,0)\) 的合法非空紧域，凡样本阈值目标正定，都有用同一批数据取得全局最优的全维相关拟似然解。若目标正定的概率趋于一，则「目标正定、选秩正确且总协方差误差超阈」的联合概率有固定正下界。无需事先假定目标总是可行，也能排除「目标以趋于一的概率正定且合法拟合的预测误差依概率趋零」。附录 A.2 把搜索区间下端定义为保证正定的阈值。这个证明没有另行推导该交叉验证区间非空的概率。[全维拟似然与预测下界](PoetFormal/DCCFixedTerminalQmlExample.lean) · [原文式（3.14）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=14) · [原文附录 A.2](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=34)

作为边界校验，取 \(C_\tau=0\) 后，残差目标恰是半正定样本 Gram 矩阵。在 \(b\ge b_0>0\) 的非空合法紧域上，每份样本都有可测的全维相关拟似然全局解，同一个解满足固定日下界。这个具体紧域将真值 \(b=0\) 排除在外。[零阈值实例](PoetFormal/DCCFixedTerminalQmlExample.lean)

反例使用原始 DCC、单位阵初始化、\(k_{\max}=2\)，以及式（3.12）允许的一个确定正惩罚（\(T>0\)）。正交因子回归采用全局解。作者附录还描述了数值求解、惩罚网格与阈值交叉验证，此处的结论对满足这些数学条件的返回值适用。两个因子的边际参数都可识别。辅助残差的条件方差可识别，但当 \(\alpha=0,\ \omega=1-\beta\) 时，不同的 \(\beta\) 给出同样的单位方差。这一构造无法回答要求每条辅助残差的三个 GARCH 系数都分别可识别的版本。原始 DCC 的目标偏差已有 Aielli（2013 年 7 月，*Journal of Business & Economic Statistics*）的结果。这里检验的是该偏差在混合因子提取、边际重拟合及阈值估计后对固定日总协方差预测的影响。[Aielli 原文](https://doi.org/10.1080/07350015.2013.771027) · [Dai、Matsuda §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16)

### 残差子模型的最小最大速率

子模型固定 \(S_e=D_t=I_N\)、\(b=1/4\)，令有界离散残差直接可观测并只估计 \(a\)。其一步协方差预测在未归一化谱范数下有匹配的最小最大上下界 \(\Theta(N/\sqrt T)\)。仅用式（2.7）的条件二阶矩结构和式（2.8）的稀疏目标，无法保证 \(N\gtrsim \sqrt T\) 时未归一化谱范数的一致性。

Lean 模块 [DCCForecastSeparation.lean](PoetFormal/DCCForecastSeparation.lean) 核验了有限历史下的 DCC 递推、对角线为一、对所有符号历史成立的几何截断误差界、任给共享历史的 \(N|a_1-a_0|/3\) 谱范数分离，以及样本依赖目标的有限数据两点检验不等式。

[DCCSignKernel.lean](PoetFormal/DCCSignKernel.lean) 验证了有限历史的一步复制与重置混合确实给出非负、归一化的期望，且其条件均值为零，条件协方差恰等于截断 DCC 矩阵。

[DCCCopyPath.lean](PoetFormal/DCCCopyPath.lean) 和 [DCCCopyLaw.lean](PoetFormal/DCCCopyLaw.lean) 构造了双向时间轴上的严格平稳复制过程，证明每个时点的反向追溯几乎处处终止，并核验 \((a,b)\) 在书面证明给定范围内的几何滞后权重和几乎处处一步递推。用相同随机种子比较平稳样本与固定初始历史样本。当初始化截止点距各观测至少 \(nL\) 时，包含 \(T\) 个观测的整段样本发生差异的概率至多
\[
T\left[3^{-n}+(nL+1)\frac{4a}{3}\,4^{-L}\right].
\]
这里 \(n\) 是追溯步数，\(L\) 是允许的最大单次滞后。这是直接的有限样本耦合界。两者之间任一可测事件的概率差不超过这项耦合的分歧概率。

[DCCStationaryMoments.lean](PoetFormal/DCCStationaryMoments.lean) 以过程自身的完整过去作为条件信息，证明了条件均值为零，条件协方差逐项等于无限历史的预测矩阵。矩阵对角线恒为 1，满足原文式（2.7），残差的无条件协方差也确实为 \(I_N\)。[原文模型式（2.7）与稀疏类（2.8）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=9)

[DCCPairEstimator.lean](PoetFormal/DCCPairEstimator.lean) 证明两个不同坐标的符号乘积在相邻时点的乘积，其条件均值等于 \(a\) 乘一个过去可预测的几何加权项。该项的有限样本版本至少为 \(2/3\)，与无限历史版本的差按几何速度衰减。[DCCMartingaleScore.lean](PoetFormal/DCCMartingaleScore.lean) 证明估计方程的剩余项在不同时点正交，其前 \(n\) 项之和的二阶矩至多为 \(4n\)。[DCCSampleEstimator.lean](PoetFormal/DCCSampleEstimator.lean) 据此证明，从两个坐标的 \(n+1\) 个观测时点构造的参数估计量，其期望绝对误差至多为 \(5/\sqrt n\)，其中 \(n\ge 1\)。

[DCCForecastRisk.lean](PoetFormal/DCCForecastRisk.lean) 证明同一批 \(T\ge2\) 个观测可以同时用于估计 \(a\) 和构造下一期协方差预测。预测目标是给定全部过去（含样本窗口之前的时点）的真实条件协方差。期望谱范数误差至多为 \(7(N+1)/\sqrt{T-1}\)。

[DCCSeedLikelihood.lean](PoetFormal/DCCSeedLikelihood.lean) 核验两参数下有限种子块的似然比、其精确二阶矩及任一事件的概率差上界。[DCCSampleLaw.lean](PoetFormal/DCCSampleLaw.lean) 用有限种子块近似原平稳过程，把这个上界传递到真正观测的符号样本。对 \(T\ge400\)，[DCCLocalAlternatives.lean](PoetFormal/DCCLocalAlternatives.lean) 取参数间距 \(1/(1024\sqrt T)\)，把两参数下所有样本事件的概率差控制在 \(1/8\) 以内。

[DCCForecastLowerBound.lean](PoetFormal/DCCForecastLowerBound.lean) 把两点检验应用到随相同样本变化的条件协方差目标。对 \(N\ge2, T\ge400\)，任意只看到这 \(T\) 个观测的预测器，在至少一个允许的参数下，误差达到 \(N/(12288\sqrt T)\) 的概率至少为 \(1/4\)。同一文件的 `stationaryCopyForecast_minimax_bounds` 对同一类预测器和同一目标给出了期望谱范数损失的上下界 \(N/(49152\sqrt T)\) 和 \(7(N+1)/\sqrt{T-1}\)。

式（2.7）允许常数边际方差，例如 GARCH(1,1) 的 \(\omega=1/2,\alpha=\beta=1/4\) 配合单位平方观测及单位初始方差。该常数方差子模型只估计 \(a\)，联合估计三个边际 GARCH 系数时会有识别问题。作者第 3.5 节讨论的是式（3.15）实际联合估计器，两种因子及残差的估计误差仍需一并分析。[子模型书面证明](research/dcc-epoet-spectral-rate/DCC-ePOET谱范数下界.md)

### 同时含可观测和弱潜在因子的下界

[DCCMixedForecast.lean](PoetFormal/DCCMixedForecast.lean) 令资产数 \(N=2M\ge4\)，构造一个可观测因子和一个弱潜在因子。两因子各期取独立对称符号，与整个残差过程独立。可观测因子的载荷平方和是 \(N/2\)，弱因子有恰好 \(\lfloor\sqrt N\rfloor\) 个非零单位载荷，载荷平方和也是 \(\lfloor\sqrt N\rfloor\)，对应原问题的强度指数 \(1/2\)。两因子均满足单位方差的 GARCH(1,1) 与标量 DCC 递推。两类载荷在后 \(N/2\) 个坐标都为零。两个相近参数下的样本事件概率之差仍由全维残差原定理控制，独立因子数据只是在同一对参数上对两点检验取平均。[原文式（2.1）至（2.7）](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=8)

[DCCMixedCovariance.lean](PoetFormal/DCCMixedCovariance.lean) 直接对可见因子和收益的完整过去取条件期望，证明真实条件协方差的后半主块等于残差 DCC 目标相应主块，也等于式（2.5）混合因子分解的对应主块。对任一只用 \(T\ge400\) 期可见因子和收益样本的可测预测器，至少有一个允许的参数使完整协方差的未归一化谱范数误差达到 \(N/(24576\sqrt T)\) 的概率至少为 \(1/4\)。相同模型的期望误差下界为 \(N/(98304\sqrt T)\)。因此，即使两种因子都存在，这个模型类上的一致性仍要求 \(N/\sqrt T\to0\)。该下界量化所有可测预测器。式（3.15）实际估计器在更强统计条件下的匹配上界仍待证明。[作者第 3.5 节的原问题](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

## 公开先例检索（2026 年 11 月 30 日）

使用全文关键词、Crossref、arXiv 和 RePEc 前向引用查找相同定理，比较模型、估计目标、损失和结论。检索词包括 `2407.05624`、`Remark 8`、`L2E`、`innovation covariance`、`DCC-ePOET`、`minimax`、`operator norm`、`one-step prediction`，并查找公开 Lean 形式化。

- **效率排序**。Yu 等（2024 年 7 月，arXiv v1）第 4 节备注 8 仍将一般创新协方差下的排序列为猜想。核读的后续工作包括 Barigozzi、Trapin 的联合 EM 估计，以及 Fan、Zhang、Wang 的混合自回归因子模型。在所查的版本和引用中，未发现对原文同一对 LSE/L2E 估计量、同一半正定排序结论的反例。Chen、Xiao、Yang（2021 年 5 月，*Journal of Econometrics*）按误差协方差结构比较多种 MAR 估计器，是本题的理论先例。[原文备注 8](https://arxiv.org/html/2407.05624v1#Thmproposition4) · [Barigozzi、Trapin，2025 年起 arXiv 预印本](https://arxiv.org/html/2502.04112#S2) · [Fan 等，2025 年起 arXiv 预印本](https://arxiv.org/html/2503.05340#S4) · [Chen 等，2021](https://www.sciencedirect.com/science/article/pii/S0304407620302050)

- **DCC 子模型的一步预测**。Dai、Matsuda 2023 年 6 月的 DSSR 第 135 号工作论文第 3.4 节，以及 Dai 2023 年 10 月公开的博士论文第 4 章，使用静态残差 POET 协方差，讨论了把残差改为动态的可能性。Chen、Lin、Zhu（2025 年 10 月首发，2026 年 9 月 arXiv v4）定理 2 的最小最大下界针对 BEKK-ARCH 的回归系数和平方 Frobenius 损失。Ding、Zheng（2024 年 6 月，*Annals of Statistics*）估计无条件协方差。Engle、Ledoit、Wolf（2017 年 12 月在线发表，2019 年 4 月刊于 *Journal of Business & Economic Statistics*）第 4 节研究基于组合方差的损失。在这些全文及定向检索中，未发现观测符号残差 DCC 子模型下、以真实下一期条件协方差为目标的 \(\Theta(N/\sqrt T)\) 期望谱范数最小最大定理。[2023 年工作论文](https://tohoku.repo.nii.ac.jp/record/139961/files/dssr135.pdf#page=11) · [Dai 博士论文](https://tohoku.repo.nii.ac.jp/records/2000224) · [Chen 等，定理 2](https://arxiv.org/html/2510.17578#Thmtheorem2) · [Ding、Zheng](https://projecteuclid.org/journals/annals-of-statistics/volume-52/issue-3/High-dimensional-covariance-matrices-under-dynamic-volatility-models--Asymptotics/10.1214/24-AOS2381.full) · [Engle 等，第 4 节](https://www.ledoit.net/Engle_GARCH_2019.pdf)

### 发表优先权复核

- **Yu 等的原猜想。** arXiv 的版本记录仅列 2024 年 7 月 8 日的 v1，合作者 Yuefeng Han 的研究页面将其列为 2024 年投稿。OpenAlex 列出 24 条引文记录，Semantic Scholar 列出的 6 条均可在其中找到，包括 2026 年 9 月末公开的异方差噪声因子模型预印本。复核了最贴近原猜想的全文，还检查了原作者参与的 GDELT 应用稿，该稿引用原文并讨论预测。所查材料中未发现针对式（9）与式（12）的同一排序反例或等价定理。Chen、Xiao、Yang（2021 年 5 月，*Journal of Econometrics*）第 4.1 节已比较矩阵自回归下投影、最小二乘和按创新协方差加权的估计效率。方差加权的证明思路有先例，待核定的具体贡献是原文未加权的一阶、二阶方法在强信号下的排序失败。[arXiv 版本记录](https://arxiv.org/abs/2407.05624) · [作者研究页](https://yuefenghan.github.io/research.html) · [OpenAlex 引用记录](https://api.openalex.org/works?filter=cites%3AW4400480958&per_page=100) · [GDELT 应用稿](https://yuefenghan.github.io/papers/Dynamic_Matrix_Factor_Model_paper_Draft.pdf) · [Chen 等的公开全文 §4.1](https://arxiv.org/html/1812.08916#S4.SS1)
- **DCC 子模型。** 看过去并复制或抽取新值的离散自回归构造，已有 Jacobs、Lewis（1978 年，*JRSS B*）的混合时间序列工作。Comets、Fernández、Ferrari（2002 年 9 月，*Annals of Applied Probability*）证明了长记忆过程用有限随机回溯构造平稳样本的一般方法。本项目中，外积过程 \(Y_t=e_te_t^\top\) 具有离散复制结构，因为公共符号的平方为一。公共符号使 \(e_t\) 保持条件零均值，几何滞后权重让其条件协方差精确满足论文式（2.7）。查新针对的是这个条件矩子模型下、所有基于同一 \(T\) 期观测的预测器、以下一期真实条件协方差为目标的期望谱范数 \(\Theta(N/\sqrt T)\) 界。现有检索尚未找到这一定理。已有 DCC 谱建模工作分析相关矩阵的特征值和预测，Chen、Lin、Zhu 的定理 2 则对 BEKK-ARCH 的参数给出下界。[Jacobs、Lewis 原文](https://academic.oup.com/jrsssb/article/40/1/94/7027578) · [Comets 等原文](https://webspace.science.uu.nl/~ferna107/papers/comferfer02.pdf) · [动态谱条件相关](https://doi.org/10.1093/ectj/utag017) · [BEKK-ARCH 定理 2](https://arxiv.org/html/2510.17578#Thmtheorem2)
- **Lean 形式化。** 公开代码检索未发现上述两个精确命题的对应实现。公开 Causalean 库已有通用的 Le Cam 两点下界，包含实值固定目标及独立观测的专门化。DCC 文件中的定理比较的是依赖历史、随样本变化的矩阵预测目标。Yu 结果的 Lean 范围以本审计前文为准。[Causalean 的最小最大模块](https://causalsmith.org/library/Stat/Minimax/)

### 追加查新记录（2026 年 11 月 30 日）

- **查新命题。** 查找满足原文强信号条件的一般正定创新协方差，使原文式（9）、（12）的渐近协方差之差 \(\Xi_2-\Xi_1\) 有负方向。也查找同一模型下两个方向分别出现正、负差的结果，以及使用其他记号描述的等价结果。重新核对 arXiv 版本历史、作者发表清单、Crossref 题名搜索及 OpenAlex 的 24 条引用记录。全文检查优先覆盖矩阵动态因子估计、异方差和矩阵自回归估计的候选。部分索引条目只取得摘要或书目信息，2021 年 NBER–NSF 海报能核对摘要，未取得录像转写。未在核读材料中找到等价结论。[arXiv 版本记录](https://arxiv.org/abs/2407.05624) · [作者研究页](https://yuefenghan.github.io/research.html) · [OpenAlex 引用记录](https://api.openalex.org/works?filter=cites%3AW4400480958&per_page=100) · [2021 年海报](https://nber-nsf2021.rice.edu/dynamic-matrix-factor-model/)
- **最接近的数值比较。** Yu 等（2024 年 7 月，arXiv）第 5.1–5.2 节已经在非球形高斯创新下比较 LSE 和 L2E，评价量是有限样本的整体系数平方误差。Kołodziejski（2025 年 5 月，arXiv）第 2 节用一阶矩构造另一种矩阵 Yule–Walker 估计器，第 4.4 节用预测误差和时间比较该估计器、Burg 法与 LSE。两项比较的评价量都与备注 8 的逐方向渐近方差不同，后一项还使用不同的矩估计式。[Yu 等的仿真](https://arxiv.org/html/2407.05624v1#S5.SS2) · [Kołodziejski 的数值比较](https://arxiv.org/html/2505.15220#S4.SS4)
- **DCC 子模型的补充对照。** Abadir、Rockinger（2026 年 7 月，*The Econometrics Journal*）分析 DSCC 与 DCC 可覆盖的相关矩阵集合，并给出预测方法。本文检查的最小最大下界面向使用同一段样本、预测下一期真实协方差的所有方法，损失是期望谱范数。该结果的适用范围仍为上述有界离散残差子模型。Dai、Matsuda 的原稿第 3.5 节仍将完整估计器的高维矩阵范数理论列为开放问题。[Abadir、Rockinger 原文](https://academic.oup.com/ectj/advance-article/doi/10.1093/ectj/utag017/8728350) · [Dai、Matsuda 原文第 3.5 节](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)

### 引用正文与公开版本复核

- OpenAlex 返回 24 条记录，其中包括同一工作的不同版本。Semantic Scholar 的 6 条均可在其中找到。补查 RePEc 发现另有 Lopetuso、Caporin（2026 年 4 月，arXiv）的矩阵协整稿，原文在引言引用 Yu 等，正文研究带单位根的系数估计和检验。Chan、Zhang（2024 年 9 月 arXiv 初版，2026 年 6 月 v4）比较贝叶斯矩阵因子模型及其预测，Yu 等被用作模型结构对照。Barigozzi、Trapin（2025 年 2 月 arXiv 初版，2026 年 1 月修订）明确将其联合 EM 估计与 Yu 等的两阶段估计区分。逐篇核对最相关的模型、估计目标及主要定理，未见同一 LSE/L2E 排序反例。[OpenAlex](https://api.openalex.org/works?filter=cites%3AW4400480958&per_page=100) · [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2407.05624/citations?fields=title,year,externalIds) · [RePEc](https://ideas.repec.org/p/arx/papers/2407.05624.html#cites) · [矩阵协整](https://arxiv.org/html/2604.00723#S1) · [贝叶斯矩阵因子](https://arxiv.org/html/2409.08354#S1) · [联合 EM](https://arxiv.org/html/2502.04112#S2)
- Yu 等工作早于 arXiv 版已有 2021 年 NBER–NSF 海报、2023 年 3 月香港科技大学讲座及 2023 年 8 月 JSM 报告。可核读的公开摘要介绍模型和估计，未见排序反例。完整讲稿与 Rutgers 学位论文正文未取得，属于本次查新的覆盖缺口。[2021 年海报](https://nber-nsf2021.rice.edu/dynamic-matrix-factor-model/) · [香港科技大学讲座摘要](https://www.math.hkust.edu.hk/intranet/file/?c=seminar_abstract&f=20230227165556_1_Rong+CHEN_0316.pdf) · [JSM 报告摘要](https://ww2.amstat.org/meetings/jsm/2023/onlineprogram/abstract.cfm?sid=1603&tid=1603-p1)
- Gong、Jiang（2026 年 9 月，arXiv）的 Tensor-BEKK 是相近的条件协方差研究。其第 3 至 5 节固定维数，主要渐近结果针对 QMLE 和诊断检验。DCC 子模型结果则让维数进入一步预测的谱范数损失，并对所有预测器给出下界。[Tensor-BEKK 第 3 节](https://arxiv.org/html/2609.18157#S3)
- GitHub 远端唯一公开分支 `main` 指向 2026 年 11 月 25 日的 POET 快照 `d82b52f`，未包含后来的动态因子反例和 DCC 下界。该快照记录的是已有 POET 理论的形式化，两个新结论的公开优先权还需完整证明公开后才能主张。[公开仓库快照](https://github.com/freelikewind-cjk/lean-poet/tree/d82b52f33a4a3c135b30703fa7f659419cbc5718)

### 证明方法与近期文献对照

- **矩阵因子反例。** L2E 使用更远滞后的思想在原文第 3.3.2 节追溯到 Hannan（1963 年 12 月，*Biometrika*）。Hansen（1982 年 7 月，*Econometrica*）定理 3.2 已给出矩条件固定时的最优权重理论。Chen、Xiao、Yang（2021 年 5 月，*Journal of Econometrics*）推论 5 比较的是矩阵自回归最小二乘与利用创新协方差结构的最大似然。它的 \(\Xi_2,\Xi_3\) 指向 LSE 和 MLE。Yu 等的备注 8 则比较相同 Kronecker 约束下、按式（9）、（12）构造的一阶与二阶估计量。Zhao、Chen（2026 年 9 月，arXiv）虽然也比较同期和滞后矩，但其定理针对向量因子的载荷空间。Bolivar、Chen、Han（2025 年 11 月，arXiv）第 1 节引用 Yu 等作为动态建模先例，第 3 节分析带状态切换的张量因子估计。逐一对照参数、权重和结论，均未找到对备注 8 的同一反例。[Yu 等 §3.3.2](https://arxiv.org/html/2407.05624v1#S3.SS3.SSS2) · [Hannan](https://doi.org/10.1093/biomet/50.3-4.293) · [Hansen 定理 3.2](https://larspeterhansen.org/wp-content/uploads/2016/11/Hansen-econometrica-GMM.pdf) · [Chen 等 §4.1](https://arxiv.org/html/1812.08916#S4.SS1) · [Zhao、Chen §3](https://arxiv.org/html/2610.00766#S3) · [Bolivar 等 §3](https://arxiv.org/html/2511.19796#S3)
- **DCC 残差预测。** Deng、Shen、Chan（2026 年 11 月，arXiv）定理 2 已证明单变量非参数 GARCH 的样本内条件方差轨迹最小最大下界，损失是时间平均平方误差。其定理 3 给出所提方法的样本外预测上界。本文查新对象是 DCC 残差子模型下一期条件协方差矩阵的期望谱范数最小最大界，维数 \(N\) 直接进入风险。[Deng 等 §3](https://arxiv.org/html/2611.04157#S3) · [本地 Lean 定理](PoetFormal/DCCForecastLowerBound.lean#L260)
- **公开代码与材料缺口。** GitHub 代码检索以论文编号、方法名及 Lean 声明名为入口，命中论文书目、综述和不同任务的代码，未发现两条精确结果的形式化。对 Yu 等的 2021 年 NBER–NSF 报告，已找到原作者录像，字幕端点未返回文字，未能核读报告正文。Rutgers 电子学位论文检索返回人机验证页面，未取得论文正文。[2021 年原作者录像](https://www.youtube.com/watch?v=F4S3EVK2ijM) · [Rutgers 学位论文库](https://etd.libraries.rutgers.edu/)

### 估计量与下界机制的进一步对照

- **Yu 等原猜想。** Jiang、Shen、Li、Gao（2024 年 10 月 arXiv 初版）的第 3.2 节分析直接观测的矩阵自回归系数，比较的是普通、带状和稀疏正则化最小二乘。Yuan、Xu、Kong、Guo（2025 年 12 月 arXiv 预印本）的第 4 节分析带马尔可夫状态切换的矩阵因子模型及其极大似然估计。核对两个全文的目标函数、定理和文献表，均未出现 Yu 等式（9）和式（12）的强信号渐近效率反例。再次请求引文索引，OpenAlex 仍返回 24 条记录，Semantic Scholar 返回 6 条，后者均出现在前者中。[Jiang 等，第 3.2 节](https://arxiv.org/html/2410.11320#S3.SS2) · [Yuan 等，第 4 节](https://arxiv.org/html/2512.20005#S4) · [OpenAlex](https://api.openalex.org/works?filter=cites%3AW4400480958&per_page=100) · [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2407.05624/citations?fields=title,year,externalIds)

- **DCC 下界的数量级已有静态先例。** Cai、Ma、Wu（2013 年 5 月 arXiv 初版，2014 年 4 月在线发表于 *Probability Theory and Related Fields*，2015 年卷期）定理 4 的证明式（81）已经给出独立高斯样本下秩一尖峰的检验下界。取秩一且尖峰量级为 \(N\)，两个静态总体协方差的谱范数间距为 \(N/\sqrt T\) 量级，检验错误概率有常数下界，因此未平方的期望谱范数损失也有这一量级的下界。本项目的具体贡献是在**已知且稀疏的单位残差目标、已知边际方差和因子贡献**时，仅由 DCC 动态产生同阶下界，预测对象为依赖已观测历史的真实下一期条件协方差。Chen、Li、Linton（2019 年 4 月在线发表于 *Journal of Econometrics*）定理 1 给出按多个变量条件化的协方差的一致性上界。Cheng Yu、Li、Jiang、Zhu（2023 年 6 月 arXiv 初版，2024 年 11 月在线发表于 *Journal of the American Statistical Association*，2025 年卷期）定理 2 给出 Matrix GARCH 拟极大似然参数的正态极限。两篇均不包含这里的 DCC 一步预测下界。[Cai 等，定理 4 的两点检验](https://arxiv.org/html/1305.3235#S7.E77) · [Cai 等期刊版](https://doi.org/10.1007/s00440-014-0562-z) · [Chen 等，定理 1](https://eprints.whiterose.ac.uk/id/eprint/137792/1/CLL_2017402_23_October_2018.pdf#page=13) · [Cheng Yu 等，定理 2](https://arxiv.org/html/2306.05169#Thmtheorem2) · [Cheng Yu 等期刊版](https://doi.org/10.1080/01621459.2024.2415719)

- **公开时间戳。** GitHub API 的分支、递归文件树及 release 查询确认截至本次复核，公开仓库仅有 main 及现有快照 d82b52f，没有 release。完整文件树中未出现两个动态结果的 Lean 模块。[GitHub 公开分支](https://api.github.com/repos/freelikewind-cjk/lean-poet/branches) · [GitHub 公开文件树](https://api.github.com/repos/freelikewind-cjk/lean-poet/git/trees/main?recursive=1) · [GitHub Releases](https://github.com/freelikewind-cjk/lean-poet/releases)

截至 2026 年 11 月 30 日，在已核对的公开论文、预印本和代码中未发现两个精确命题的等价结果。公开优先权以完整结论和证明的可核验公开日期为准。原作者早期报告全文和 Rutgers 学位论文仍是查新覆盖缺口。

### 原始文献与 DCC 目标偏差补查（2026 年 11 月 30 日）

- **矩阵因子排序反例。** 重新查询原文版本、作者研究页、Crossref 题名以及三套前向引文。arXiv 仍只有 2024 年 7 月 8 日的预印本，作者研究页仍列为投稿。OpenAlex 返回 24 条引文记录，包括同一工作的不同版本。Semantic Scholar 返回 6 条，均在 OpenAlex 结果中。最接近的公开理论是 Chen、Xiao、Yang 对矩阵自回归的最小二乘与按误差协方差加权估计的比较。Yu 等自己的仿真已经比较非球形创新下两种方法的有限样本整体系数误差。已核读的材料中，未发现对原文式（9）和（12）给出逐方向渐近方差反转，或由更一般定理推出这一反转的先例。Rutgers 的 2024 年毕业典礼名册核实了 Ruofan Yu 的导师信息，未列学位论文标题，论文正文仍未取得。[备注 8](https://arxiv.org/html/2407.05624v1#Thmproposition4) · [OpenAlex](https://api.openalex.org/works?filter=cites%3AW4400480958&per_page=100) · [RePEc](https://ideas.repec.org/p/arx/papers/2407.05624.html#cites) · [Chen 等 §4.1](https://arxiv.org/html/1812.08916#S4.SS1) · [Rutgers 名册](https://sites.math.rutgers.edu/~zeilberg/Theses/SGS2024program.pdf)
- **DCC 递推目标的一致性已有先例。** Aielli 的 2011 年 11 月 Padova 工作论文 §2.1.2 已给出两维 DCC 型反例，递推目标与标准化冲击的总体二阶矩不同。§3.1.1 讨论了用同一目标重新拟合参数后的参数不一致性，期刊版发表于 2013 年 7 月的 *Journal of Business & Economic Statistics*。Dai、Matsuda 2026 年 5 月的 DSSR 工作论文 §3.5 已引用这一问题。本文查新针对的是**样本内最大条件协方差预测误差**的定量下界，且对样本重新拟合的一对共享参数适用。已核读材料中尚未定位到同结构、同量词的预测误差定理。[Aielli 工作论文 §2.1.2、§3.1.1](https://economia.unipd.it/sites/economia.unipd.it/files/20110142.pdf) · [Aielli 期刊版](https://doi.org/10.1080/07350015.2013.771027) · [Dai、Matsuda §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=16) · [样本误差下界](PoetFormal/DCCBiasRefitProbability.lean#L279)
- **DCC 一步预测的最小最大界。** Cheng Yu、Zhoufan Zhu、Ke Zhu（2025 年 2 月，arXiv 预印本）的张量 DCC 在式（15）–（17）讨论目标偏差，在结论中将两阶段估计的渐近理论留为开放问题。其研究也未给出有界残差 DCC 子模型上、所有基于同一段样本的预测器的下一期条件协方差期望谱范数最小最大界。[张量 DCC §2.3](https://arxiv.org/html/2502.13461#S2.SS3) · [张量 DCC 结论](https://arxiv.org/html/2502.13461#S6) · [本地最小最大定理](PoetFormal/DCCForecastLowerBound.lean#L306)

### 首发性复核（2026 年 11 月 30 日）

- **Yu 等的备注 8。** 复查 arXiv 版本记录、作者主页和引文。OpenAlex 在本次查询返回 24 条记录，Semantic Scholar 的 6 条全部包含其中。补查 Fan、Zhang、Wang（2025 年 3 月 arXiv 初版，列入 *Statistica Sinica* 预刊）混合矩阵自回归第 4 节，以及 *Modewise Additive Factor Model*（2025 年 12 月 arXiv 初版）的推断部分。前者分析正则化梯度估计，后者分析因子载荷的正态近似。Broze、Francq、Zakoïan（2002 年 5 月，*Journal of Time Series Analysis*）的公开摘要已报告减弱噪声假设后，高阶自相关可提高标量自回归估计的效率。具体待查的贡献是同一高维强信号模型中，原文式（9）与（12）的方向渐近方差反转。以上材料中未发现等价结论。Rutgers 的公开查询入口可访问，后端返回人机验证页，学位论文与早期报告全文仍存在覆盖缺口。[原文和版本记录](https://arxiv.org/abs/2407.05624) · [OpenAlex 引文](https://api.openalex.org/works?filter=cites%3AW4400480958&per_page=100) · [Semantic Scholar 引文](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2407.05624/citations?fields=title,year,externalIds) · [Fan 等 §4](https://arxiv.org/html/2503.05340#S4) · [加性因子论文](https://arxiv.org/html/2512.25025) · [Broze 等论文](https://doi.org/10.1111/1467-9892.00265) · [Rutgers 学位论文入口](https://etd.libraries.rutgers.edu/)
- **DCC 一步预测。** van Os、van Dijk（2023 年 3 月 Tinbergen 修订稿，2025 年 8 月在线发表于 *Journal of Business & Economic Statistics*，2026 年 1 月刊期）命题 1–3 控制部分共享相关矩阵的正定性，并分析预测实证表现。其工作论文讨论 Aielli 已指出的标准 DCC 目标偏差。在本次核读的材料中，未发现已知稀疏目标与边际波动率的平稳残差子模型内，从同一段长度为 \(T\) 的样本预测下一期真实条件协方差的未归一化谱范数最小最大阶 \(\Theta(N/\sqrt T)\)。Dai、Matsuda 原文 §3.5 留下的完整 DCC-ePOET 联合收敛率仍待解决。[van Os、van Dijk 工作论文](https://papers.tinbergen.nl/21083.pdf) · [期刊版](https://doi.org/10.1080/07350015.2025.2526431) · [Dai、Matsuda §3.5](https://www2.econ.tohoku.ac.jp/~DSSR/DDSR-DP/no152.pdf#page=17)
- **公开代码与校验。** 按方法名和原论文题名补查 GitHub，结果是相关算法实现和书目，未找到这两条精确定理的其他公开 Lean 证明。自己的公开 `main` 仍为 `d82b52f`，递归文件树包含 POET Theorem 3.2，两个动态定理文件尚未公开。对应本地两模块重新编译通过，`#print axioms` 仅列出 `propext`、`Classical.choice`、`Quot.sound`。[GitHub 公开文件树](https://api.github.com/repos/freelikewind-cjk/lean-poet/git/trees/main?recursive=1) · [Yu 定理](PoetFormal/DynamicMatrixFactorTIPUPMinimizer.lean#L364) · [DCC 定理](PoetFormal/DCCForecastLowerBound.lean#L306)

## 本地复核

2026 年 11 月 30 日用本项目固定的 Lean 4.35.0 运行以下命令。全项目构建通过，Lake 报告 3,886 个构建任务。逐项核对的 1,108 个不同声明与审计清单完全一致，使用的公理仅有 `Classical.choice`、`propext`、`Quot.sound`。

    lake build
    lake env lean Audit/DynamicTheorems.lean

2026 年 12 月 1 日将三块动态协方差误差传入同一凸约束内的最小方差组合。设误差预算为 $\varepsilon$，真实协方差最小特征值下界为 $\kappa>\varepsilon$。在这些条件下，估计组合的真实超额方差至多为最优方差的 $\varepsilon^2/(\kappa^2-\varepsilon^2)$ 倍。全项目构建通过 3,887 个任务，动态审计逐项核对 1,109 个声明，静态组合的两组审计分别核对 31 和 20 个声明。[组合风险定理](PoetFormal/DCCEpoetPortfolioRisk.lean#L14) · [动态定理公理记录](evidence/dynamic-theorems-axioms.txt)
