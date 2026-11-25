# POET 核心证明进度

> 最终状态入口（2026-11-11）：[源文对应](../POET-SOURCE-FIDELITY.md)、[查新](../POET-NOVELTY-AUDIT.md)、[最终验收](../POET-FINAL-REVIEW.md)。以下按检查点保留过程，旧的未完成项不代表最新状态。

2026-11-10。目标仍是 `milestone-scope-correction.md` 中的两个核心里程碑。**目前均未完成。** 下列是朝完整主定理推进的已验证部件，不另算里程碑。最新进展：实际可测 PCA 和随机维数恢复事件已于 2026-11-11 闭合，见本文末节；各历史段落中的“仍待完成”以较新段落为准。

## 已落地

`PoetFormal/FactorPCA.lean` 从实际观测矩阵 Y 构造时间 Gram 矩阵 YᵀY/T，按降序选择 K 个特征向量并乘 sqrt(T)，得到估计因子。再用 Y Fhat/T 得到载荷、用 Y−Bhat Fhatᵀ 得到残差。这里是原文零均值数据的二阶矩约定，不把它误写成之前 Bickel–Levina 模块的样本去均值协方差。

已证明：

- 因子归一化、按序特征方程、残差正规方程。
- 载荷 Gram 矩阵等于选中特征值对角阵，载荷满足空间协方差特征方程，选中特征值非负。
- 残差二阶矩 = 样本二阶矩 − 拟合低秩部分。
- Appendix (C.2) 的矩阵恢复分解，以及 (C.4) 的载荷分解，均已连接到实际 PCA 估计器。初次矩阵证明未拆分噪声 Gram；下述 `FactorRecoveryIdentity` 增量现已完成期望与中心化四项拆分。对齐矩阵 R=Hᵀ 没有被假设成精确正交矩阵。

`PoetFormal/FactorMoments.lean` 证明 C.8(ii) 所用的有限样本矩界。若每个原始波动量 Z_st 的四次幂可积且期望不超过 M/p²，则

`P(存在 t，mean_s Z_st² > C sqrt(m)/p) ≤ M/C²`。

这里 m 是列/时点数，n 是平均所用行数；POET 用 n=m=T。证明从有限和柯西–施瓦茨、Markov 不等式和有限并集界推出，**无需这些波动量独立**。后续已通过下述 FactorFluctuation 模块连接实际残差内积；C.8 其他项及 Thm 3.3 仍未完成。

### 后续增量：原始残差矩条件到实际 PCA（2026-11-10）

`FactorFluctuation.lean` 定义 `Δ_st = u_sᵀu_t−E(u_sᵀu_t)` 和 `ζ_st=Δ_st/p`。由 `E(Δ_st/sqrt(p))⁴≤M` 推出 `E ζ_st⁴≤M/p²`，再利用已从实际 PCA 构造证明的每列能量 T，得到

`μ.real {存在 t，‖T⁻¹ Σ_s fhat_s ζ_st‖ > sqrt(K C sqrt(T)/p)} ≤ M/C²`。

固定 K、C 时，阈值具有原文 C.8(ii) 的 `T^(1/4)/sqrt(p)` 尺度。估计因子可以与残差来自同一批数据；没有独立性或已知恢复误差前提。由于经典选取特征基的可测性尚未完成，目前明确作为外测度尾界记录，不能悄悄升级为可测估计器主定理。

`Audit/FactorFluctuation.lean` 的具体模型令两个时点共用一个取值 0/1、等概率的随机变量，Y=U。证明真实中心化残差内积为 ω²−1/2、四阶矩恰为 1/16、可积性和概率测度，再实例化实际 PCA 尾界，得到失败外测度≤1/16。新增 6 项公理检查通过；这是 C.8(ii) 模块的非退化同数据实例，仍不是完整因子恢复模型验收。

本增量的根构建和独立公理/实例日志保存在 `evidence/factor-fluctuation-build.txt`、`evidence/factor-fluctuation-axioms.txt`，源文件哈希与时间见 `evidence/factor-fluctuation-verification.json`。旧验证记录保留原有范围，不用旧记录覆盖新代码。

## 本次验证与范围

### 交叉项与混合协方差增量（2026-11-10）

`FactorCrossMoments.lean` 从原始因子 F 和 `W_t=Bᵀu_t/sqrt(p)` 的一致四阶矩界 MF、MW，推出原文两项 η、ξ 的有限样本上界：阈值为 `sqrt(K a b sqrt(T)/p)`，各自的失败外测度不超过 `MF/a²+MW/b²`。η 使用因子平均能量与噪声最大能量；ξ 交换平均与最大的位置。两者均使用实际 PCA 因子，未输入估计器误差率或独立性前提。

`Audit/FactorCrossMoments.lean` 的同数据模型明确构造 Y=B Fᵀ+U，因子与噪声共用同一个伯努利变量，逐一证明四阶矩，得到两个尾界各≤1/16。该例子专门验证交叉矩模块允许相关输入；它不满足最终模型的因子-残差不相关条件，不充当完整 POET 模型。另有 η=10、ξ=12 的数值检查，检验两项时间指标方向未被颠倒。

`MixingCovariance.lean` 复用 StatLean 已有的有界实/复协方差界和 Davydov 不等式，保留原证明体并在当前 Lean 4.35 上编译。只提取所需的 α 系数与双 σ-代数证明，共 816 行，未导入与此无关的 Markov 链材料。原始提交、文件哈希、选取行范围和 Apache-2.0 许可证均保存在 `vendor/`。这是上游复用，不算新的形式化成果。

`FactorTemporal.lean` 在该批次先证明总体时间协方差与中心化波动的精确拆分，以及从总体协方差列绝对和≤L到实际 PCA 时间项≤`sqrt(K L²/T)` 的传递。当时尚未从平稳/混合假设推出 L；后续补充见下节。

该批次当时尚缺因子四阶矩从指数尾条件的统一推导和样本谱下界，现已在下文补充。可测估计器、因子数选择以及完整统计主链仍待完成。

本批根模块构建通过；交叉项审计 9 项、混合/时间项审计 5 项，均只有三个标准基础公理。一个同数据概率模型、一个交叉项方向例子和一个零时间项例子通过。上游 788 行选取证明体逐字比较一致，mathlib/StatsMLlib 工作树未改动。证据在 `evidence/cross-mixing-verification.json` 及对应日志。未重跑所有旧的独立统计审计，也未将这些局部验收当作主定理完成。

### 初次 PCA / FactorMoments 验证（10f5244）

- 根模块 `lake build` 通过，包含两个新模块和既有导入。
- `Audit/FactorPCA.lean`：11 项传递公理检查，4 个例子；`Audit/FactorMoments.lean`：3 项传递公理检查，2 个例子。全部通过，仅 `propext`、`Classical.choice`、`Quot.sound`。
- 例子涵盖无因子、零数据、非零残差的具体矩阵计算、非正交对齐、所有随机数组元素完全相同、无列事件。
- 非零残差和非正交对齐是确定性公式的数值检查；不是完整随机 PCA 恢复实例。没有把它们作为统计主定理验收。
- 原统计链未改动；本次没有重跑旧的全部独立审计。旧 `verification-summary.json` 保留其原始时间与范围；新证据单独在 `evidence/poet-core-verification.json`。

### 时间协方差从混合条件到实际 PCA 的连接

`MixingSummability.lean` 证明任意 `c>0,r>0` 时 `sum_n exp(-c n^r)` 收敛，包括 `0<r<1`，未限制为几何衰减。Davydov 取两个四阶范数，得到 `8 D² exp(-(c/2)|lag|^r)` 的双边协方差包络；定义其可求和常数 L，证明任意长度、任意列的有限窗口总和都≤L。

`MixingProcess.lean` 从有限维分布平移不变推出两时刻乘积积分平移不变，再用锚定在零时刻的过去/未来 σ-代数控制任意时间间隔。证明可测坐标继承联合过程的平稳性及混合界；零间隔的 α≤1 单独处理，所以只要求原文的正间隔混合条件。时间指标采用整数，与原文 Eq. (3.1) 的双边 σ-代数一致。

`FactorTemporal.pca_temporal_bound_of_joint_mixing` 由联合过程的严格平稳、均值零、指数混合和一致 L4 界，推出实际 PCA 时间项≤`sqrt(K L²/T)`。L 不依赖 p、T；结论对每个数据矩阵 Y 成立，因此可以直接代入同一批观测，无独立性要求。没有把总体协方差可求和或 PCA 恢复速率装入前提。

该批次完成的是 L4 版本及 C.8(i) 的有限样本连接；当时尚缺指数尾到 L4 的推导，现已补充，见下一节。原文 C.5 正文明确依赖 Assumption 3.2(iii) 的尾条件，尽管引理标题只提 Assumption 3.3。完整源文模型和两个主里程碑仍未完成。

验证：根模块构建通过（3315 jobs），13 项传递公理检查仅依赖 `propext`、`Classical.choice`、`Quot.sound`；3 个例子分别检查 r=1/3 的慢指数衰减可求和、r=0 时不成立、联合因子/残差过程的坐标平稳性继承。证据与当前源码哈希在 `evidence/temporal-mixing-verification.json`，构建及审计日志独立保存。没有重跑未改动的全部旧统计审计，也没有把这些边界例子当作完整 POET 随机模型实例。

### 指数尾到矩界，以及 C.5 / C.8 的原始条件连接

`TailMoments.lean` 使用尾概率积分公式，直接从 `P(|X|>s)≤exp(-c s^r)` 推出 X⁴ 可积且期望≤`tailFourthBudget c r`。这里的常数是 `4∫₀∞ s³ exp(-c s^r) ds`，对任意 c,r>0 证明可积，不先假设随机变量矩存在。随后导出 `MemLp X 4` 和统一四阶范数界，并证明原文 `exp(-(s/b)^r)` 与 c=(b^r)⁻¹ 的转换。没有 Gaussian 分布或独立性假设。

`FactorTailBounds.temporal_covariance_sum_of_source` 和 `pca_temporal_bound_of_source` 将这一结果代入联合平稳/混合证明，得到 C.5 及 C.8(i) 的显式有限样本界。现已消除额外 L4 前提：输入是源文的联合过程、均值零、边际指数尾和正间隔混合条件。常数只依赖尾与混合参数，不依赖 p、T。

同文件从逐坐标尾条件推出因子向量四阶矩≤`K² tailFourthBudget`，允许因子坐标任意相关，包含 K=0 边界。`pca_factor_cross_tails_of_source` 据此将 C.8(iii),(iv) 接到原文因子边际尾条件及 Assumption 3.4(iii) 的实际载荷加权残差四阶矩。后者是原始模型的矩条件，而非估计器误差假设；Bochner 期望同时明确要求可积，防止不可积时积分默认值造成伪界。

C.8(ii) 已由 `FactorFluctuation.lean` 从 Assumption 3.4(ii) 的原始残差内积矩界推导。当前四个时间/波动/交叉贡献均有实际 PCA 的有限界；概率结论继续使用外测度，未借此绕过最终估计器的可测性要求。C.7 和样本谱下界的后续进展见下节；因子数选择及主定理组合仍未完成。

本批根模块构建通过（3317 jobs）；13 项公理检查仅使用三个标准基础公理。检查覆盖 c=r=1 时预算恰为24、r=1/3 的可积性、非零两点随机变量的源文尾条件与矩界、两个坐标完全相同的因子向量。后两个例子只验证边际尾/向量矩连接，不充当完整混合 POET 模型。当前源码哈希和日志在 `evidence/factor-tail-verification.json` 及对应文件；未重跑未修改的所有旧统计审计。

### C.7 的四类平均平方贡献

`FactorMeanSquare.lean` 定义实际 PCA 加权列向量的平均平方范数 `pcaMeanSquare`，并证明原文每个选中坐标的平均平方≤该向量界。当前 K 固定且 K≤T；未知 Khat 的一致选择仍须另证，不能把这些部件当作已完成的未知因子主定理。

1. 时间项：`pca_temporal_mean_square_of_source` 从原始联合平稳、尾和混合条件，推出≤`K L²/T`，L 为此前已证明有限、与 p,T 无关的常数。
2. 残差波动：`pca_residual_mean_square_tail` 从 Assumption 3.4(ii) 的实际中心化残差内积四阶矩≤M，推出平均平方超过 `K C/p` 的外测度≤`M/C²`。使用两个时间指标的有限平均和四阶矩 Markov 界，没有套用最大值界引入额外的 T 因子。
3. 两类交叉项：确定性界为 `K/p × 因子平均能量 × 加权噪声平均能量`。继而推出阈值 `K A B/p`、失败外测度≤`MF/A²+MW/B²`；`pca_factor_cross_mean_square_tails_of_source` 将 MF 从原文因子边际指数尾推出，W 明确为实际 `Bᵀu/sqrt(p)`。η、ξ 交换平均的位置，均无需独立性。

这些是 C.7 四项在固定 K 下的显式有限界；尚未与样本信号特征值、Khat 一致性和因子误差分解组合成 Theorem 3.3。原文 C.7(ii) 用四重和及柯西–施瓦茨；本实现使用双时间平均的 Jensen/Markov 界，得到相同 1/p 尺度及显式失败概率，未增加模型假设。

验证：根模块构建通过（3319 jobs），11 项公理检查仅依赖三个标准基础公理。例子验证同批完全相关伯努利观测下的实际 PCA 残差均方尾界，以及空因子集合；前一例只实例化 C.7(ii) 的原始矩输入，不充当完整 POET 模型。日志及源码哈希在 `evidence/factor-mean-square-verification.json`。未重跑未改动的全部旧统计审计。

### C.2 四项到实际因子均方误差

`FactorRecoveryIdentity.lean` 将实际 PCA 的矩阵恒等式逐坐标展开，严格得到原文 C.2 的 γ、ζ、η、ξ 四项。这里 λ 是 `YᵀY/T` 的实际选中特征值，因此逆缩放为 `p/λ`；η 对应 `UᵀBFᵀFhat`，ξ 对应 `FBᵀUFhat`，时间指标与原文一致。

`FactorRecoveryBounds.lean` 在明确的样本事件 `所有 λ_k≥d p` 上证明逐时点平方误差和平均平方误差≤`4/d²` 乘四项贡献之和。该事件不是总体模型假设；其概率在后述 `FactorSpectrumSource` 中由源条件推出，并在 `FactorRecoveryClosed` 中代入同一过程的均方误差定理。

`FactorRecoveryProbability.lean` 把实际均方误差事件包含在坏谱事件和三个随机贡献的坏事件并集中。原始四阶矩版本的阈值为

`4/d² × [G + K C/p + 2 K a b/p]`，

失败外测度≤`P*(存在 λ_k<d p) + M/C² + 2(MF/a²+MW/b²)`。`FactorRecoverySource.pca_factor_mean_error_of_source` 已将 G 从联合平稳、残差零均值、边际指数尾与指数混合条件推出为 `K L²/T`，将 MF 从因子边际尾条件推出为 `K² tailFourthBudget`。原始残差内积与载荷噪声四阶矩对应 Assumption 3.4(ii),(iii)。没有假设因子估计已经准确，也没有删除未证明趋零的坏谱概率。当前仍是固定 K 的有限界，不能宣称完整 C.9 或 Theorem 3.3 已完成。

验证：根模块构建通过（3323 jobs），14 项传递公理检查只有 `propext`、`Classical.choice`、`Quot.sound`。确定性例子使用 B=F=1、U=2 的实际 PCA，先证明实际特征值为9，再在不指定特征向量符号的情况下证明平均平方误差恰为64/81；另检查零观测不满足正谱下界、空因子集合误差为零。这些例子不充当完整 POET 随机模型。日志及源码哈希保存在 `evidence/factor-recovery-verification.json`，未重跑未改动的全部旧独立统计审计。

### C.4 所需的维数归一化样本二阶矩误差

`ProductMoments.lean` 把既有四阶矩层蛋糕公式应用于 X²，严格从源文 `exp(-(x/b)^r)` 尾条件得到 X 的八阶矩；没有新增矩假设。由 `(XY)^4≤X^8+Y^8` 得到相关坐标乘积的四阶矩及 Davydov 所需的 L4 范数界。

`MixingSampleMean.lean` 从有限维分布平移不变推出均值和协方差的平移不变。对非零均值的乘积过程也直接使用 Davydov 协方差界，不再要求原始变量均值为零。严格证明有限平均的期望平方误差等于双时间协方差之和除以 T²，再用双边可求和包络得到≤L/T。

`MatrixMeanSquare.lean` 对所有矩阵条目求平方和，通过有限和柯西–施瓦茨控制真正的欧氏算子范数。若各条目均方误差≤L/T，则 p×q 矩阵满足

`P*(Σ_ij error_ij² > p q a) ≤ L/(T a)`。

对于 p×p 矩阵，进一步得到 `P*(‖error‖op > ε p) ≤ L/(T ε²)`。这里通过积分求和抵消 p²，没有用逐项并集界，也没有增加 `p²/T→0` 的限制。

`ProductSampling.lean` 将上述界接到联合平稳/指数混合过程的两个可测坐标之积；边际尾参数可以不同，故可处理因子—残差交叉项。`sampleProductError_eq` 证明其确为实际样本二阶矩减去时间零的总体二阶矩。`sample_second_moment_norm_tail_of_source` 的 L 仅由统一尾参数和混合参数决定，与 p、T 无关。本批当时只处理因子与残差坐标；Y=Bf+u 的完整组合见下节。

这条路线为 C.4 提供所需的 p 归一化谱扰动控制；它**不提供** C.3 的最大条目 `sqrt(log(p)/T)` 界，也不替代最终主定理所需的指数集中证明。该批当时缺少的总体谱下界、空间/时间有序谱对应和实际 PCA 坏谱概率组合，现已在后续模块补上。

验证：根构建通过（3327 jobs），19 项传递公理检查只有三个标准基础公理。5 个例子包括完全相关的两个时点（均值方差为1/4而非1/8）、全矩阵共享同一伯努利变量的非平凡尾界、相关矩阵平方和为p²、空时间窗和空矩阵。前两个例子验证有限均方与概率聚合环节，未把非混合的恒定随机过程当作完整源文模型。证据在 `evidence/product-sampling-verification.json`；未重跑未修改的旧独立审计。

### 实际观测协方差误差与空间样本特征值

`AverageLinear.lean` 证明中心化时间平均的可测性与有限线性性，以及允许完全相关输入的加权均方界。`ObservationCovarianceIdentity.lean` 定义实际可观测坐标 `y_i=Σ_k B_ik f_k+u_i`，将其样本二阶矩误差严格展开为因子—因子、因子—残差、残差—因子和残差—残差四项。各项均减去自身总体均值，恒等式不借助因子和残差独立或不相关的额外假设。

`ObservationCovarianceBounds.observed_second_moment_norm_tail_of_source` 从同一联合过程的平稳、尾、混合条件，以及 `|B_ik|≤C`，推出实际观测二阶矩误差满足

`P*(‖S_Y−E(y_0 y_0ᵀ)‖op > ε p) ≤ Lobs/(T ε²)`，

其中 `Lobs=4(K⁴ C⁴ LF + K² C² LFU + K² C² LUF + LU)`；四个 L 均是已从原文参数推出的有限时间协方差和。原文 Assumption 3.4(i) 正是载荷最大条目一致有界，且明确 K 固定，因此 Lobs 与 p,T 无关。没有给 Y 另外施加指数尾条件，没有额外的 `p²/T→0` 限制。这一较粗谱控制适用于 C.4，仍不代替 C.3 的最大条目指数集中界。

`SampleCovarianceSpectrum.lean` 证明观测窗口恰为 `B Fᵀ+U`，误差恰为实际 `Y Yᵀ/T` 减去总体二阶矩，并验证两个矩阵为 Hermitian。空间有序特征值使用 mathlib 的排序线性算子接口；Weyl 定理直接复用锁定的 StatsMLlib，没有重新宣称为首次形式化。

`observed_spatial_bad_spectrum_tail` 在**明确保留总体前 K 个特征值≥2dp** 的条件下，推出实际空间样本前 K 个特征值有一个小于 dp 的失败外测度≤`Lobs/(T d²)`。该模块自身保留总体下界；后续 `FactorSpectrumSource` 从源条件推导它并完成到实际 PCA 的传递。

### 强因子条件到实际 PCA 的谱失败界

`GramSpectrum.lean` 复用 mathlib 的矩形乘积特征多项式恒等式。先把两侧特征值列表补零到同一长度，再用半正定性和递减排序唯一性证明逐序号相等。由此得到空间 `YYᵀ/T` 前 K 个特征值等于 `pcaEigenvalues` 使用的时间 `YᵀY/T` 前 K 个特征值；允许 p<T、p>T、重复特征值及秩不足，不增加满秩条件。

`PopulationSpectrum.lean` 从 `E ffᵀ=I` 和 `E fuᵀ=0` 证明实际总体二阶矩为 `BBᵀ+Σu`，然后把 `BᵀB` 的强因子下界传给 `BBᵀ`，用已审计 Weyl 界得到 `λk(ΣY)≥a p−‖Σu‖`。归一化有原文依据：Eq. (2.1) 为 `Cov(f)=I`，Section 2.3、PDF 第11页明确 `Ey=Ef=0`；Assumption 3.2(i) 给出因子噪声不相关。这里没有把估计误差小或总体观测谱大当作新假设。

`FactorSpectrumSource.observed_pca_bad_spectrum_tail_of_source` 组合源边际尾、联合平稳与混合、载荷界、上述归一化/交叉矩、强因子及残差行和界。残差算子范数通过基线 Schur 界由行和界推出。若 `λk(BᵀB)≥4dp`、残差行和≤N、`N≤2dp`，则

`P*(存在 k≤K: pcaEigenvalues(Y)k < dp) ≤ Lobs/(T d²)`。

所有乘积可积性均由源尾条件推出。固定 K 和统一源常数下，Lobs 与 p,T 无关；`N≤2dp` 是明确的大 p 条件，无额外 p/T 增长限制。这关闭了固定 K 的 C.4 型有限样本谱概率缺口。

`FactorRecoveryClosed.pca_factor_mean_error_closed_source` 进一步使用同一个联合过程构造 F、U 和实际观测 Y，把该谱失败界代入已有 C.2/C.7 均方误差链。对正的调节参数 Q,a,b，误差阈值为 `4/d² [K L²/T + K Q/p + 2K ab/p]`，失败外测度≤`Lobs/(T d²) + M/Q² + 2(MF/a²+MW/b²)`。L、MF、Lobs 均由源尾/混合参数推出，M、MW 是 Assumption 3.4 的残差内积/载荷噪声四阶矩界。右侧已无未证明的谱事件概率；可测的原始因子向量由坐标可测性推出，没有新增因子估计准确的假设。后续最大误差和渐近接口见下节；Khat 和可测估计器仍待完成。

### 固定 K 的 C.9 三条渐近误差率

`FactorUniformRecovery.lean` 从 C.2 的实际因子行误差得到四项范数之和上界，再组合三个已经对所有时点统一控制的 C.8 事件。这一步没有额外乘 T。`FactorUniformSource.lean` 接入相同联合过程的源参数及已关闭谱失败界，得到阈值

`d⁻¹ [sqrt(K L²/T) + sqrt(K Q sqrt(T)/p) + 2sqrt(K ab sqrt(T)/p)]`

对应失败外测度仍≤`Lobs/(T d²) + M/Q² + 2(MF/a²+MW/b²)`。

`FixedFactorSource.lean` 将这些证明实际使用的原始条件封装成模型数据：联合过程、载荷、因子、残差、源尾/混合/矩条件及正维数。参数 `FactorSourceParameters` 在整个三角阵列中保持不变；各行可以使用不同概率空间和状态空间。记录中没有因子误差界、样本谱事件或集中结论字段，也没有把残差阈值化/随机 K 所需的全部条件假称为已形式化。

`FactorRecoveryRates.lean` 把真实最大范数和最大坐标均方误差连接到有限事件，证明调节参数和速率常数的选择。`FactorRecoveryAsymptotic.lean` 已推出固定 K、p,T→∞ 下的三条外概率 O_P 结论：

- `max_coordinate_mean_error_isBigO`：所有因子坐标的最大平均平方误差为 `O_P(1/T+1/p)`，K>0。
- `mean_error_isBigO`：向量平均平方误差为 `O_P(1/T+1/p)`。
- `uniform_error_isBigO_original_rate`：所有观测时点的最大范数误差为 `O_P(1/sqrt(T)+T^(1/4)/sqrt(p))`。

证明对每个失败预算 ε 先选固定调节参数 s，使 `(M+2MF+2MW)/s²≤ε`，再使用 `Lobs/(T d²)→0`。速率常数可以依赖 ε 和统一源参数，但不依赖阵列行号。原本要求的 `N≤2dp` 由 p→∞ 自动最终满足。均匀速率的根式和原文四分之一次幂形式相等也已形式化。

源文核对：原文 Lemma C.9(i)(ii)(iii) 正是上述三条速率；其证明先处理 Khat=K，再用 C.6 推到随机 K。当前已经完成固定 K 的部分，尚未证明 Khat 一致性，因此不宣称完成原文含随机因子数的完整 C.9 或 Theorem 3.3。估计载荷的统一速率、可测 PCA 选择及完整非退化随机模型实例也仍待完成。

## 尚需完成，不能作为假设跳过

1. 当前特征基由 mathlib 的经典选择定义；需构造可测的有序特征基/等价估计器并完成对应证明，才能用于完整概率定理。
2. 当前 K 固定，且 K≤T。原文 Khat 的信息准则构造及一致性（Bai–Ng 2002 / C.6）尚缺；不能用固定已知 K 冒充完整论文。
3. 固定 K 的 C.9 三条渐近速率已从统一源参数推出；需补 Khat 一致性及随机 K 转移，才能覆盖原文完整因子恢复。
4. 严格平稳、指数混合、指数尾分布下的 C.3 集中界。现有二阶矩路线足以支持固定 K 的 C.9，不能替代后续载荷/残差最大条目所需的指数集中界。
5. C.9–C.11、阈值方差估计、自适应残差 Thm 3.1、相对 Frobenius/逐项/精度矩阵 Thm 3.2 的完整统计链。
6. 一个完整的稠密共同因子模型实例、完整源文保真复核和精确查新。

## 原文与上游审阅证据

本次读取本地原文 Sections 2.2–2.4、3.1–3.4、Appendices A、C.1–C.4，包括 C.7–C.8 的具体推导。原文为 Fan–Liao–Mincheva，初稿 2011-12-30，修订 2013-01-14，JRSS B 75(4)，2013 年 9 月。[原始论文](https://arxiv.org/abs/1201.0175)。

源文 PDF 第 49 页已渲染核对：C_T 是 p×K，而 C.12(i) 在 p 维 Σ 加权范数中印成 C_Tᵀ C_T；后面的主定理证明使用 C_T C_Tᵀ。形式化采用维数正确的后者，不照抄排印错误。其他疑似排印错误继续按推导逐项核对。

上游可复用项：mathlib 已有 Woodbury 逆公式 `Matrix.add_mul_mul_inv_eq_sub`；StatsMLlib 谱扰动已在之前审计；StatLean `TimeSeries/Mixing/Inequalities.lean` 的 `abs_covariance_le_davydov` 已从 Lean 4.34.1 版本提取，在当前 4.35 上编译和审计通过（28e3ab5）。上游文件头明确记载 Bosq 指数不等式存在未完成缺口；不能把其协方差界或 CLT 当成 POET 所需的指数集中界。

有界检索：本地五库 `.lean` 检索没有找到 POET/Bai–Ng 完整主定理；公开网页搜索 `POET Lean covariance formalization` 没有给出可直接审计的实现。两次 GitHub 宽泛关键词检索返回大量无关结果，属于非有效查新证据，不用来支持“全球首次”。

## 下一个实质步骤

下一步推进载荷恢复链所需的 C.3 指数混合集中界、可测估计器和 Khat 一致性。固定 K 的 C.10 进度见下文新增记录。固定 K 的 C.9 三条渐近速率已经关闭，不能把它直接当作包含随机 K 和载荷统一恢复的 Theorem 3.3 完成。

C.10 原文 PDF 第47–48页已继续读取：先界定 H，再比较旋转后因子样本协方差与单位阵。可采用等价的确定性路线：记 R=Hᵀ、E=Fhat−FR、e=‖E‖F²/T、S=FᵀF/T，由实际归一化 FhatᵀFhat/T=I 得 `‖Rᵀ S R−I‖F≤2sqrt(K e)+e`；在 `‖S−I‖op≤1/2` 上可推出 `‖R‖F²≤4K+4e`，再控制 `RᵀR−I`。这是最初推导记录；下文新增模块已证明相应不等式，使用更强的 Frobenius 小误差事件来控制算子误差。固定 K 的 S−I 可复用已证明乘积二阶矩采样界取得 T^(-1/2) 控制；仍不替代对 p 个载荷同时控制所需的 C.3。已定位 mathlib `Matrix.frobenius_norm_mul`（Analysis/Matrix/Normed.lean:657）。

已复用 mathlib `Matrix.charpoly_mul_comm'`（`LinearAlgebra/Matrix/Charpoly/Basic.lean:249`），在 `GramSpectrum` 中完成非负有序特征值的补零对应。C.3 指数混合集中界、可测估计器和 Khat 一致性仍需完成。

当前本地 mathlib、StatsMLlib、StatLean 的有界关键字搜索未找到可直接导入的“可测有序特征基”定理。mathlib 的 Michael 连续选择定理要求闭凸值，不能直接用于正交特征基集合；不能把任意经典选取宣称为可测。

已复用的 mathlib 接口：`MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`（`Integral/Layercake.lean`）取 G(x)=x⁴、g(x)=4x³；`integrableOn_rpow_mul_exp_neg_mul_rpow`（`Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean:73`）取 s=3。该辅助定理不要求随机变量高斯。尾概率比较、有限积分到 `MemLp 4` 和统一范数常数的 Lean 连接现已完成。

C.3 的集中界依赖已追到具体原文：

- Fan–Liao–Mincheva, *High-dimensional covariance matrix estimation in approximate factor models*, Annals of Statistics 39(6), 3320–3356 (2011；收到 2011 年 5 月、修订 10 月)，[原文](https://arxiv.org/pdf/1105.4292) Appendix A.3(i)，PDF 第 21 页，明确调用 Merlevède–Peligrad–Rio Theorem 1；A.4 再对四次产品使用相应集中界。
- Merlevède–Peligrad–Rio, *A Bernstein type inequality and moderate deviations for weakly dependent sequences*, [2009-02-03 原始预印本](https://arxiv.org/pdf/0902.0582)，Theorem 1 / Remark 1 在 PDF 第 6 页。需要控制弱相关和非有界变量；证明 Section 3 使用分块、截断与拉普拉斯变换界，不能由现有 iid Bernstein 或 CLT 直接推出。已读定理、强混合到 τ 混合的接口以及 Proposition 1 的分块构造开头，完整证明尚未全部读取或形式化。

本批验证：总构建 3340 jobs 成功；22 项公理检查仅含 propext/Classical.choice/Quot.sound，5 个有限模型/边界示例通过。新矩阵定义使用 spatialSampleSecondMoment、processPopulationSecondMoment 避免与基线重名；前者与基线样本定义的一致性已证明。Verify.ps1 语法及依赖锁定/上游已跟踪文件状态检查通过。证据见 evidence/observation-covariance-*.txt/json；未重跑旧的独立统计审计。本批不宣称完成 C.4 或 POET 核心里程碑。

后续谱/均方组合批验证：总构建 3344 jobs 成功；15 项新增传递公理检查和7个矩阵/有限分布示例通过，依赖仅 propext/Classical.choice/Quot.sound。重新运行观测协方差审计22项和5个示例通过，因原私有产品展开定理改为公开复用。已核对原文PDF第11页零均值说明、Eq.(2.1)、Assumptions 3.1–3.4；残差行和到算子范数复用已证明的基线 Schur 界。证据为 evidence/factor-spectrum-*.txt/json；依赖锁定及上游已跟踪文件状态、Verify.ps1语法和git diff检查通过。未重跑全部旧独立统计审计，未宣称完成POET两个核心里程碑。

固定 K 统一误差/渐近批验证：总构建3349 jobs通过；28项传递公理检查只含propext/Classical.choice/Quot.sound，6个示例通过（两种速率数值、空因子、真实PCA非零最大误差、相关两时点的1/2事件及统一组合）。原文C.9三条速率、C.10推导开头及Assumption 3.4(iii)的向量四阶矩已核对。证据见evidence/factor-uniform-*.txt/json；依赖锁定、上游已跟踪文件、Verify.ps1语法与git diff检查通过，未重跑未改动的全部旧独立统计审计。随机K、可测估计器、完整模型实例和两个核心里程碑仍未完成。


### 固定 K 的 C.10：实际对齐矩阵的两个正交性误差

新增 `FrobeniusEnergy`、`AlignmentEnergy`、`AlignmentDefect`、`FactorGramSampling`、`AlignmentProbability`、`AlignmentAsymptotic` 六个模块。公开命题使用显式 `matrixFrobenius`，避免误改其他模块的算子范数实例。

令 R=Hᵀ、Q 为实际 PCA 因子、E=Q−FR、e=‖E‖F²/T、S=FᵀF/T、δ=‖S−I‖F。由 QᵀQ=T I 及 δ≤1/2，直接推出 ‖R‖F²≤4K+4e；没有预设 H 有界或近似正交。继而证明

`‖RᵀR−I‖F ≤ δ(4K+4e)+2sqrt(K e)+e`。

迹的循环恒等式给出左右两种 Gram 缺陷的 Frobenius 范数相等，即 ‖RᵀR−I‖F=‖RRᵀ−I‖F。这不意味着两个缺陷矩阵相等。

对同一个原始联合过程，既有乘积采样矩界推出 Eδ²≤K² Lff/T，因此 δ=O_P(T^(-1/2))。与已证明的 e=O_P(1/T+1/p) 结合，`alignment_both_gram_errors_isBigO` 得到两种缺陷均为 O_P(T^(-1/2)+p^(-1/2))。概率证明保留因子样本矩阵偏差事件，未假设它恒为零。

该结果只覆盖固定 K、共享源参数的三角阵列，使用外概率界；仍未解决随机 K 的一致性、可测特征基、p 维载荷统一恢复或完整源模型实例。因此它是 C.10 的固定 K 证明部件，不计作两个核心里程碑之一。

本批验证（2026-11-10T19:42:36.1984072+08:00）：总构建3355 jobs成功；31项传递公理检查仅含propext/Classical.choice/Quot.sound，5个示例通过：I₂的Frobenius能量、非对称矩阵的左右缺陷、R=2的精确界、空因子、真实标量PCA的80/81对齐误差。新增审计无错误或警告；总构建回放两个旧模块的既有linter警告。依赖锁定、上游已跟踪文件、Verify.ps1语法与git diff检查通过。未重跑全部旧独立统计审计，完整主定理仍未完成。证据见evidence/alignment-*.txt/json。

### C.3 集中证明的两组指数矩步骤（2026-11-10）

`LaplaceBounds.lean` 已从有界性证明指数矩可积；零均值使其至少为1，并在 |t|M≤1 时得到保留真实二阶矩的对数指数矩上界 t² E X²。

`MixingLaplace.lean` 用 exp(tX)−1 与 exp(tY)−1 的有界协方差界，推出两组分解误差≤4αt²MN exp(|t|(M+N))，并证明对数版本和改变截断变量时的 L1 比较。平方阶 t² 和指数包络均保留；没有把两组当独立。该证明是直接 α 混合路线，不能宣称已经得到 MPR 的 τ 耦合定理或其印刷常数。

`BlockLaplaceProcess.lean` 将上述界接入实际有限时点和：证明可测性、零均值、包络，并从有限维严格平稳性推出一般可测观测函数的积分平移恒等式。它把任意切点的两组变换移到原假设的零切点，不额外假设无限过去/未来 sigma 代数的平移不变性。

MPR 原始2009-02预印本 Proposition 1 的间隔构造和 Step 2 前半部分已进一步读取。该论文2010-06在线、2011-12刊于 Probability Theory and Related Fields；元数据来自出版商。后期作者版PDF抓取超时，本批没有声称完成最终版逐式核查。详细源文定位、与 τ 路线的区别及下一步见 research/mixing-concentration-proof.md。

本批总构建3358 jobs通过，26项传递公理检查仅含标准三项，5个示例通过。关键非独立例子：两组共享一个±1随机变量，在t=log2时分解误差精确为9/16；并实际调用平稳过程两组界。其余覆盖保留方差的小参数界、与零变量比较及空组。该随机过程不满足渐近混合，不冒充完整POET源模型。总构建只回放旧模块的既有linter警告，新增审计无警告。依赖锁定、上游跟踪源码、Verify.ps1语法及git diff检查通过；未重跑全部未改旧审计。

接下来必须从原始尾条件证明实际中心化截断过程的损失与统一方差，再完成递归间隔、误差吸收和Chernoff/维数并集步骤。C.3、载荷恢复、随机K、可测PCA及两个完整核心里程碑均未完成。证据见 evidence/block-laplace-*.txt/json。

## 实际截断过程、二阶指数矩比较与原始观测传递（2026-11-10）

`Clipping`、`ClippingTail` 从原始边际指数尾推导实际截断差的 L1 界，并显式减去每个截断变量自身的期望。对 0<N≤M，中心化截断差≤`4D exp(-ct*N^rt/2)`，其中 D 为源尾条件已导出的 L4 预算；没有对称分布或独立性前提。

`ClippingProcess` 证明中心化截断继承严格平稳性且不增加 alpha 混合系数，并对任意 n 个不同整数时间点的和证明二阶矩≤`n*V`。V 是既有协方差包络的全整数和，与截断阈值及时间点位置无关；相关变量间的交叉协方差保留在证明中。

`CenteredLaplaceChange` 先从指数函数中减去线性部分，再利用零均值消去其积分，得到任意实数 t 下的比较界 `t² B exp(|t|B) E|X−Y|`。`ClippedLaplace` 将其接到实际截断块，使阈值变化的误差也保留 t² 因子；没有额外的 |t| 下界。`ClippedBlockSplit` 组合实际平稳块的混合误差和两侧阈值变化，完成一次带间隔分组的指数矩递推。混合误差与截断损失的指数包络均未删去。

`ClippingTransfer` 推导返回原始零均值观测的概率界：若 `b=2D exp(-ct*M^rt/2)`，则 `P(|S|>z+n*b)≤P(|S_M|>z)+n exp(-ct*M^rt)`。S_M 是重新中心化的实际截断和；即使观测没有被截断，重新中心化的偏差仍须计入。

原文重新核对 MPR 2009-02 预印本 Proposition 1、式(3.5)、Step 1–2（PDF第10–13页）。当前走直接 alpha 混合比较，L1 损失通过 Holder 与源 L4 预算推出；与原文 tau 路线的常数和多项式因子不同。新增二阶比较消除了仅有 |t| 因子的松弛，但递归保留至少一半索引的构造、全层误差吸收、剩余索引覆盖、Chernoff 与维数并集仍未证明。这里没有宣称完成 MPR 集中不等式或 POET C.3。

验证：总构建3365 jobs成功，42项传递公理检查仅含propext/Classical.choice/Quot.sound，10个例子通过。非对称两点分布检查截断改变均值、重新中心化、方差与L1损失、偏差项不可忽略以及任意t的二阶比较；完全相关的X和2X检查协方差总和27，另检查非连续时间[-7,3,20]、零截断与空块。该离散分布不冒充满足全部原始指数尾条件的模型。新增模块及审计无警告，总构建仅回放旧模块既有警告。依赖锁定/上游跟踪文件、Verify.ps1语法与占位证明扫描通过；未重跑未改动的全部旧独立统计审计。证据见 evidence/clipping-*.txt/json。两个完整核心里程碑仍未完成。

## 实际递归分组、半样本保留与重编号（2026-11-10）

`CantorBlocks` 构造实际自然数索引并证明无重复、位于声明区间、有限和的左右子树分解。深度d、叶块长度b的保留数为2^d*b，区间长度为保留数加加权间隔和。`CantorGapSchedule` 选定0≤q<1、ρ=(1−q)/8和目标间隔 `G_j=ρA[(q/2)^j+2^(−d)]`，对其向下取整得到整数间隔，证明加权间隔和≤A/4。叶长取 `(A−gapMass)/2^d` 的整数商；终端余数严格小于2^d，未忽略取整。若4*2^d≤A，实际有限集合位于{0,…,A−1}内且至少保留A/2点；若ρA/2^d≥2，整数间隔至少为G_j/2。

`CantorLaplace` 对实际索引逐层应用已验证的截断分组界，在叶块应用原始尾/混合条件导出的方差界，得到 `log L≤t²*保留数*V + Σ_(j<d)2^j*nodeError_j`。误差总和与递归定义的等式已证明，但尚未证明它可忽略或吸收到目标常数中。`CantorSource` 构造正且递减的截断阈值 `M_j=(1+G_j)^(r/rt)`，证明其尾幂恰为 `(1+G_j)^r`，并将实际半样本集合接入概率结论。取q=2^(1−1/γ)、0<γ<1时，几何项恰为2^(−j/γ)的等式亦已证明。

`CantorSubsequence` 允许任意严格递增的整数时间映射。它证明这种映射不压缩整数间隔，再在原始平稳过程的实际时间点上应用混合和方差界。没有假设删点后的子序列仍然平稳。有限补集的严格递增嵌入构造和逐次覆盖全部原始索引仍待完成。

本批核对MPR 2009-02预印本Proposition 1的Step 1–2（PDF第10–13页）。当前使用自叶块向上构造和两个几何尺度相加的方案，与原文奇偶取整/max方案常数不同；不声称逐常数复刻。C.3所需的实际t/深度选择、全层误差吸收、全样本覆盖、Chernoff/维数并集以及完整POET主定理仍未完成。

验证：总构建3370 jobs通过，46项公理检查只含propext/Classical.choice/Quot.sound，11个例子通过。非均匀间隔得到精确索引[0,1,3,4,8,9,11,12]；X_s(w)=s*w+1的和为48*w+8，经n↦n+floor(n/2)后为70*w+8。A=256,d=3,q=1/2时，间隔和42、叶长26、保留208点、区间长250；A=257时终端余数7。另验证具体保留比例、间隔下界、缺少深度预算的失败边界、零叶块与γ=1/2。以上是组合/算术回归例子，不充当完整统计模型。新增源码与审计无警告，总构建只回放旧模块既有警告。依赖锁定和上游跟踪文件、Verify.ps1语法与占位扫描通过；未重跑全部未改旧统计审计。证据见evidence/cantor-*.txt/json。

## 全层指数包络吸收与实际参数窗口（2026-11-10）

新增六个模块：`CantorErrorAbsorption`、`GeometricScaleControl`、`CantorWindow`、`CantorScheduleAbsorption`、`CantorLeafWindow`、`CantorAbsorbedLaplace`。它们证明从一个整体参数条件推出所有层的截断变化和混合分离包络，再对真实子块大小平方作几何求和。保留点数N的树满足加权子块平方和≤N²/2，无须额外乘深度或节点总数。

设a=r/rt、ρ=(1−q)/8、L=ρA/2^d，r和rt分别为混合与边际尾指数，c和ct为其正常数。定义K=2^a*ρ^(a−r)*max(1,2^(a−r))、k=min(c*(1/2)^r/8,ct*(q/2)^r/8)、J=2*(4ρ)^a。在L≥2下，实际参数窗口为

`|t|≤min((k/K)*A^(r−1−a), J⁻¹*(2^d/A)^(1+a))`。

它严格为正。第一项推出所有内部节点的包络，第二项推出实际叶块的指数矩小参数条件；没有把逐层不等式放入最终定理假设。取r=γ(1+a)、0<γ<1、q=2^(1−1/γ)时，证明两个幂次分别恰为r(γ−1)/γ和r/γ，并证明所需几何幂条件。正、负的a−r两种情况均覆盖。

令E=min(ct*(1+L)^r/4,c*(L/2)^r/2)、D为原始尾条件导出的L4预算。累计误差证明为

`≤8*t²*N²*(M0*D+M0²)*exp(−E)`。

最终半样本定理将这个误差接入同一原始平稳混合过程的实际中心化截断和，并同时给出样本区间包含关系、至少保留一半和`t²*N*V`主项。另一个端点允许任意严格递增的整数时点映射，不假设重编号过程平稳。

原文进一步核对MPR 2009-02预印本Proposition 1（PDF第10页）、Step 2及式(3.17)–(3.21)（第14–16页），确认上述两个窗口幂次。当前直接alpha路线的常数、余项多项式和截断阈值仍与原文tau路线不同。**余项多项式尚未通过深度选择吸收到统一方差常数；全样本覆盖、Chernoff、POET的维数增长范围仍待证明。C.3和两个核心里程碑未完成。**

本批总构建3376 jobs通过；48项传递公理审计仅含propext/Classical.choice/Quot.sound，11个边界/参数例子通过。例子包含平方质量252、正负尺度幂、q=1/2且r=rt=c=ct=1、A=256,d=3时窗口恰为1/16384、E=1/2、实际阈值M_j=3+16*(1/4)^j，及在该非零t上调用全层、叶块和累计误差定理。零深度与窗口非空也通过；这些例子不充当完整统计源模型。新增模块及审计无警告，总构建仅回放两个旧模块的既有警告。依赖锁定、上游跟踪源码、Verify.ps1语法和占位扫描通过；未重跑全部未改旧审计。证据见`evidence/cantor-absorption-*.txt/json`。

## 原始时点集合上的递归覆盖（2026-11-10）

`FiniteTimeEmbedding` 将严格递增的有限时点序列延拓为整个整数轴上的严格递增映射，保留原序列；空集合使用恒等映射。已证明排序枚举的像集、任意加法求和和整数间隔下界。删除时点后的过程不被假设为平稳过程。

`FiniteCantorSelection` 对任意原始时点有限集构造实际抽取子集，证明包含关系、精确点数、在深度预算下剩余点数≤原点数/2，以及抽取部分与剩余部分的精确求和分解。其概率端点通过上述显式映射调用已证明的半样本界，平稳性和混合条件始终作用于原始过程。

`CantorCoverage` 按给定深度序列递归抽取，证明剩余集合嵌套、各块互不重叠且与终端剩余不交，并给出完整求和/点数恒等式。若前k步各自满足深度预算，剩余点数≤floor(A/2^k)。最终剩余明确保留，未丢弃。**这里完成的是精确集合与求和覆盖；各块截断阈值的统一、兼容全部参数窗口的深度/停止规则及全样本指数矩合成仍未完成。**

验证：总构建3379 jobs通过，40项传递公理检查仅含propext/Classical.choice/Quot.sound，13个例子通过。[-7,3,20]的延拓跨负数、内部及上边界检查通过，重编号后的平方和恰为458；空集也覆盖。对256个实际时点3*n−7，深度3、1、0依次得到剩余48、4、0，三个预算、块不交和任意函数的完整三块求和等式均已验证。该例子仅检验组合覆盖，不声称已找到共同的概率参数或完整统计源模型。新增模块及审计无警告；根构建仅回放两个旧模块的既有警告。证据见`evidence/cantor-coverage-*.txt/json`；两个完整核心里程碑仍未完成。

## 实际自适应截断分解与相关块合并（2026-11-10）

新增WeightedLaplace、BernsteinCombination、FiniteClippingChange、AdaptiveCantorDecomposition、AdaptiveCantorCombination五个模块。归一化指数矩的有限Jensen证明不要求块独立；权重w_i=(σ_i/Σσ)(1−|t|Σc)+|t|c_i给出合并界(Σσ)²t²/(1−|t|Σc)，没有额外乘块数。这是MPR Lemma 3的有界中心化版本，不冒充该引理全部一般性。

实际原始时点的截断和被严格分解为每步抽取块Y、剩余集合上的阈值变化块Z和终端剩余T。阈值变化块本身的对数指数矩由源尾条件控制，保留t²，并证明在对应窗口内的指数吸收；不是两个对数指数矩之差的估计。最后的合并定理作用于这一真实随机和，但各块的数值窗口和幅度仍是显式前提。

核对MPR 2009-02预印本Proposition 2式(3.25)–(3.34)（PDF第17–19页）及Lemma 3（第29页）；其期刊版本2010-06在线、2011-12刊于Probability Theory and Related Fields。**共同深度/停止规则、实际相邻阈值比较、从源条件推出全部块预算及几何总和仍未闭合；完整集中不等式、POET C.3和两个核心里程碑仍未完成。**

验证：根构建3384 jobs通过；43项公理检查仅含propext/Classical.choice/Quot.sound，14个示例通过。共享非对称随机变量的两块交叉矩为3/2，并实际应用合并定理得到t=1/8时上界9/16；不等权重、负t均检查。16个时点抽取14个、剩余2个，实际阈值变化块取值−1、3；省略它会把原和−16错误替换成−15。等阈值和零阶段边界也通过。这些离散例子不充当完整统计源模型。新增审计无警告，根构建仅回放两个旧模块既有警告。依赖锁定、上游跟踪源码、PowerShell语法、占位扫描及diff检查通过；未重跑未改旧审计。证据见evidence/adaptive-combination-*.txt/json。

## 从实际剩余集合自动选择深度和停止时间（2026-11-10）

`CantorDepthSelection` 取满足A≤B*2^d的最小自然数d；在A>B时证明d>0和B/2<A/2^d≤B。B≥8推出保留半样本所需预算，ρB≥4推出间隔基线≥2。`CantorStoppingSchedule` 每轮从实际剩余集合计算深度，证明首次剩余点数≤B的停止时间存在、至多为初始所选深度，并保留每轮floor(A/2^j)上界。

`CantorAdaptiveScale` 从实际根整数间隔推出相邻剩余点数下界ρA_j/2；根间隔目标位于[ρA_j,2ρA_j]，因此即使深度变化，实际根截断阈值仍递减。`StoppedCantorClipping` 在停止后冻结阈值，证明整个序列为正且递减，并接入精确随机和分解。若n为下一轮剩余点数、a=r/rt，则M_j≤(1+4n)^a、M_(j+1)^rt≥(1+ρn)^r；终端阈值≤(1+2ρB)^a。

`StoppedCantorSource` 把这些几何事实代入原始源尾条件：当16|t|n(1+4n)^a≤ct(1+ρn)^r时，实际变化块Z_j的对数指数矩≤16t²n²(1+4n)^a D exp(−ct(1+ρn)^r/4)。终端块在|t|B*2(1+2ρB)^a≤1时，由源平稳/混合/尾条件得到t²*剩余点数*V的界。没有外加独立性或估计误差速率。

验证：根构建3389 jobs通过，52项传递公理检查仅含propext/Classical.choice/Quot.sound，14个例子通过。1024个时点3*n−7自动选深度4、2、0，剩余点数192、28，首次停止轮数恰为2，实际根截断阈值69、16、4.5；停止后阈值冻结，全部变化块和终端块保留在精确分解中。两个条件式源例子分别在非零t=1/1000000、1/2048实际调用变化块和终端概率端点；它们保留原始统计源假设，不冒充完整模型存在性证明。新增审计无警告，根构建仅回放两个旧模块的既有警告。首次审计与根构建并发时遇到被重建的olean缺失，根构建成功后已顺序重跑审计并通过。依赖锁定、上游源码、PowerShell语法、占位扫描、diff和源码哈希证据已记录；未重跑未改旧审计。证据见evidence/cantor-stopping-*.txt/json。

**尚未完成：B随样本量和参数的最终选择、多项式余项吸收、合并窗口/幅度及其几何总和、外层分块集中证明、POET原增长范围、C.3及两个完整核心里程碑。**重新核对MPR 2009-02预印本第20–22页Section3.2及式(3.38)–(3.40)：Proposition2之后还用奇偶块和有明确误差的独立耦合完成Theorem1。当前直接alpha路线必须证明相应外层步骤或足以满足POET原条件的替代结论，不能直接把块内Laplace界称为最终集中定理。期刊版本2010-06在线、2011-12刊于Probability Theory and Related Fields。

## 从原始源条件合成整个有限截断和的指数矩（2026-11-10）

`GeometricRemainderSums` 对任意正幂e证明包含终端剩余的总和Σ_(j≤k) A_j^e≤A^e/(1−2^(−e))，不额外乘抽取轮数，并证明最后一个变化块在内的剩余点数都严格大于ρB/2。`CantorScaleBudgets` 把自动深度代入统一衰减下界E_B与每轮参数窗口T(A_j,B)，正性和比较均已证明。

`CantorPieceBudget` 从原始平稳、尾和混合条件推出实际抽取块的数值二次预算v_Y=A_j V+8A_j²(U_j D+U_j²)exp(−E_B)，其中U_j=(1+2ρA_j)^(r/rt)。变化块和终端预算接用上一批已证源估计。`StoppedCantorBudgets` 给三类块定义明确的尺度c_i和幅度σ_i。为处理零方差，σ_i=√(v_i+ε_i)，两类逐轮块使用ε_i=2^(−j)、终端使用1；`CantorAmplitudeSums` 证明新增的总幅度至多1+2/(1−1/√2)，与轮数无关。

`StoppedCantorLaplace.stoppedCantor_logLaplace_of_source` 已将这些数值预算全部代入相关块合并：当|t|Σc_i<1时，整个实际中心化截断和S_M满足log E exp(tS_M)≤(Σσ_i)²t²/(1−|t|Σc_i)。该定理不再把每块的概率估计作为输入；输入为源条件、明确的几何参数条件和实际有限集合。**这仍是有限截断块的指数矩定理；Σσ_i、Σc_i的最终速率控制、B的最终选择、多项式余项吸收、外层分块、原始观测/乘积尾条件衔接与POET C.3仍未完成。两个完整里程碑也未完成。**

验证：总构建3395 jobs通过，41项传递公理检查仅含propext/Classical.choice/Quot.sound，13个例子通过。256个时点3*n−7自动取深度2、剩余36并停止，初始阈值21、统一衰减1/2、抽取参数窗口1/16384；实际三类块尺度总和恰为562048/13。±1/100000均落在合并窗口内，完整源端点已对所有|t|≤1/100000调用验证。还覆盖包含终端的点数幂和，以及一阶段/零阶段正则项。完整端点例子保留原始概率源假设，不冒充完整随机模型存在性证明。新增审计无警告，根构建只回放两个旧模块的既有警告。依赖锁定、上游跟踪源码、Verify.ps1语法、占位扫描、diff和源码哈希均检查；未重跑未改旧审计。证据见evidence/stopped-laplace-*.txt/json。

## 显式合并尺度与误差幅度总和（2026-11-10）

新增五个模块：`CantorPolynomialBudgets`、`CantorScaleTotals`、`CantorVarianceEnvelopes`、`CantorAmplitudeTotals`、`QuantitativeCantorLaplace`。令a=r/rt、p=1+a−r、G(e)=1−2^(−e)，谐和关系r=γ(1+a)、γ<1推出p>0。抽取、变化、终端三类参数尺度分别被P*A_j^p+J*B^(1+a)、Z*n^p、T*B^(1+a)控制，其中P=K/κ、Z=16*5^a/(ct*ρ^r)、T=2*(1+2ρ)^a，均为明确的源参数函数。

全尺度总和已证明≤C(A,B,k)=(P+Z)A^p/G(p)+(kJ+T)B^(1+a)。轮数k只乘共同叶块尺度项，未错误地乘到全部尺度上。全幅度总和已证明≤S(A,B)：主项为√V*√A/G(1/2)，再加CY exp(−E_B/2) A^(1+a)/G(1+a)、CZ exp(−F_B) A^(1+a/2)/G(1+a/2)及与深度无关的正则项。其中CY=√8√(D+1)(1+2ρ)^a、CZ=4√D*5^(a/2)、F_B=ct(ρ²B/2)^r/8；最后一个变化块亦包含在共同衰减证明中。

这些总和已代入原始源条件推导的完整有限截断和定理：|t|C<1时，log E exp(tS_M)≤S(A,B)²t²/(1−|t|C(A,B,k))。已明确证明分母放缩方向，不再保留隐藏的各块数值总和。**仍待完成：选择B并证明目标主导速率、多项式余项最终吸收、Chernoff概率界、外层分块集中、原始观测/乘积尾条件衔接和POET C.3；两个完整核心里程碑未完成。**

验证：根构建3400 jobs通过，30项传递公理检查仅含propext/Classical.choice/Quot.sound，14个例子通过。q=1/2、c=r=ct=rt=1时三类系数为64、1280、9/4；抽取、变化和终端多项式界分别验证18432、46080、9216。A=256、B=64、k=1时总尺度上界699392；对任意256点原始时点集，由自动停止轮数≤2推得统一上界701440。±1/1000000均落在窗口内，新的定量源端点对全部|t|≤1/1000000验证通过。另覆盖空块尺度、平方根指数恒等式和变化衰减1/64。源端点例子仍保留统计源假设，不充当完整模型存在性证明。新增审计无警告，根构建仅回放两个旧模块既有警告。依赖锁定、上游跟踪源码、PowerShell语法、占位扫描、diff及源码哈希检查通过；未重跑未改旧审计。证据见evidence/cantor-totals-*.txt/json。

## 对数终端尺度、固定速率常数与原始和尾界（2026-11-10）

新增六个模块：`BernsteinTail`、`CantorProbabilityTail`、`CantorLogarithmicScale`、`CantorLogDecay`、`CantorLogRates`、`CantorRateTail`。设A≥1、a=r/rt、m=1+a、p=m−r>0、n=1+a/2。取H=1+log A、B0=8+ceil(4/ρ)、δY=min(ct*(ρ/2)^r/8,c*(ρ/4)^r/4)、δZ=ct*(ρ²/2)^r/8、L=max(1,m/δY,n/δZ)，显式选择自然数B=B0+ceil((L*H)^(1/r))。已证明B≥8、ρB≥4、B^r≥LH、取整后的上界，以及实际停止轮数k≤log A/log 2+1。所有比较对每个A≥1成立，无未指定的渐近起点。

两项余项已分别吸收：exp(−E_B/2)A^m≤1、exp(−F_B)A^n≤1。利用H^b≤(1+1/(p/b))^b A^p（b=1+m/r），完整总幅度≤Kσ√A、总尺度≤Kc A^p；Kσ、Kc均为明确且不依赖A的源参数函数。没有将这些常数声称为原文逐常数复刻。

双侧Chernoff转换选择t=x/(2V+Cx)，包含C=0。最终`stoppedCantor_original_rate_tail`直接处理实际原始时点集合上的和：令E0=ct*(1+ρA)^r、bias=2AD exp(−E0/2)，则对x>0，P(|sum_s X|>x+bias)≤2exp(−x²/(4Kσ²A+2Kc A^p x))+A exp(−E0)。终端尺度、停止轮数及各块预算已从结论消去；源平稳、混合、尾条件和零均值仍明确保留，未假定独立性。截断偏差、截断概率损失及严格尾事件均未省略。

验证：根构建3406 jobs通过；45项传递公理审计仅含propext/Classical.choice/Quot.sound，无sorryAx；12项例子/检查通过（含一个分布积分恒等式）。检查包含C=0与C>0的Chernoff参数、指数−1/2、δY=1/256/δZ=1/4096/L=6144、A=1时B=6216与实际停止轮数0、所有A≥1的取整与两项吸收、对称两点随机变量的实际双侧尾界及对任意正点数有限集合调用完整源端点。两点分布仅验证通用Chernoff转换，不充当全部原始统计源模型。新增源码与审计无警告；根构建仅回放两个旧模块的既有警告。依赖锁定/上游跟踪文件、PowerShell语法、占位扫描、diff和哈希记录均检查；未重跑未修改的全部旧独立审计。证据见evidence/cantor-rate-tail-*.txt/json。

**仍未完成：外层分块集中、中心化乘积的尾前因子衔接、POET原始维数增长范围与C.3，以及两个完整核心里程碑。**当前A^p项一般不足以直接得到所需高维高斯区间，不能把这一有限块概率界当作最终POET集中定理。

## 真实相关块的外层尾概率合成（2026-11-11）

新增七个模块以有限分区事件比较替代独立耦合：K个标签的联合尾事件与边缘卷积之差至多Kα；逐块归纳得到边缘指数矩乘积加KΣα，既有误差不乘指数上确界。对[-H,H]内变量构造全局可测的有限向下量化，证明取整、端点、尾阈值偏移nε和指数矩单调性。该路线不以独立块为前提，也不声称数学首创。

从有限维严格平稳性推出路径移位不变性及任意锚点的α系数相等（此部分明确复用并署名StatLean）。实际长度A的间隔块继承原过程的exp(-cA^r)混合界，边缘指数矩由平稳性化为同一规范块。奇偶块覆盖前2nA个时点，余下R个时点全部保留。若规范块具有V、C的对数指数矩界，则对N≥2A、n=floor(N/(2A))、R=N mod(2A)，原有界过程满足P(|sum_N X|≥2x+RM)≤4exp(-x²/(16nV+4Cx))+(16n²AM/x+8n)exp(-cA^r)。

验证：根构建3414 jobs通过；47项传递公理检查仅含propext/Classical.choice/Quot.sound，无sorryAx；14项例子及辅助检查通过。包括非整除量化、负时点、奇偶覆盖平方和506、余项平方和313与总和819、共享同一符号的两块实际尾概率1/2而独立卷积为1/4，并实际调用全外层端点。该共享符号过程不满足混合趋零，仅验证带显式误差的接口，不充当原始统计模型。新增源码及审计无警告；旧模块警告与验证边界见evidence/outer-block-verification.json。

**该端点仍以规范单块的指数矩界为输入。尚待代入此前从源条件推导的Cantor速率，统一真实截断层级、转回原始无界观测、优化A并匹配POET原增长范围。乘积尾前因子、C.3及两个完整核心里程碑均未完成。**

## 从原始源条件闭合外层概率界（2026-11-11）

`OuterSourceLaplace` 构造规范时点集{0,...,A−1}并证明其点数和求和恒等式，在该实际集合上计算初始截断层级M_A。已证明(1+ρA)^r≤M_A^rt和M_A≤(1+2ρA)^(r/rt)。此前Cantor速率已代入规范块指数矩：V_A=Kσ²A、C_A=Kc A^(1+r/rt−r)，C_A非负及扩大后的参数窗口均由已证结果推出。

`OuterSourceTail` 将该界作用于同一条原过程的中心化截断过程，继承严格平稳性和原始混合上界，再转回实际原始无界观测。对于A>0、N≥2A、n=floor(N/(2A))、R=N mod(2A)、x>0，证明P(|sum_N X|>2x+2RM_A+2ND exp(−ct M_A^rt/2))≤4exp(−x²/(16nV_A+4C_Ax))+(32n²AM_A/x+8n)exp(−cA^r)+Nexp(−ct M_A^rt)。全部原始时点、余项、中心化偏差和截断损失保留；单块概率界不再是前提。

输入仍明确包含源严格平稳、可测、零均值、前因子为1的拉伸指数尾、正间隔α混合，以及数值条件0<q<1、(q/2)^(r/rt−r)≤2、1+r/rt−r>0。**外层块长尚未优化，原始POET增长范围、乘积尾前因子、C.3及两个完整核心里程碑仍未完成；全球Lean首证也未确认。**

验证：根构建3416 jobs通过，17项公理检查仅含propext/Classical.choice/Quot.sound，无sorryAx，7项例子通过。包括规范四时点平方和14、空集合、实际单点截断层级9/8、实际中心化截断和±2、任意A的上下界、正负非零窗口，以及A=1/N=3的完整原始源端点（余项9/4、偏差指数−9/16、损失指数−9/8）。最后一项保留原始源假设，不冒充完整非退化统计模型。新增源码与审计无警告；根构建只回放两个旧模块警告。依赖锁定与上游源码、PowerShell语法、占位扫描和diff检查通过；未重跑全部未改旧审计。证据见evidence/outer-source-*.txt/json。

## 对数外层块长与原文增长范围的标量集中界（2026-11-11）

新增六个模块：OuterSourceEnvelope、OuterBlockChoice、OuterGaussianWindow、OuterConfidenceTail、OuterBlockAsymptotic、PoetGrowthConcentration。先消去实际截断计划、整除块数和余项，记a=r/rt、m=1+a、K=(1+2ρ)^a、d=ctρ^r。取L=max(1,4/c,2/d)、H=y+log N、A=ceil((LH)^(1/r))，证明A>0、LH≤A^r、A≤2(LH)^(1/r)，并将N³exp(−cA^r)、Nexp(−dA^r/2)、Nexp(−dA^r)同时吸收到exp(−y)。

在明确的数值条件2A^m≤√N下，证明N≥2A、A^(m−r)√(Ny)≤N及所有末块/偏差比较。最终实际原始和满足P(|sum_N X|>(2+4K+2D)√N√y)≤4exp(−y/(8Kσ²+4Kc))+(32K+9)exp(−y)。常数不依赖N、y；主导半径不多乘log N。所有概率界仍由源严格平稳、混合、可测、零均值和前因子为1的标量尾条件推出。

随后证明：N→∞、y≥1最终成立、y=o(N^β)、β>0和2mβ<r蕴含实际取整块长的数值条件最终成立。重读POET原文第14–15页，γ=(3/ru+1.5/rf+1/rm+1)^(-1)包含末尾+1。对保守候选尾指数rt=(4/ru+4/rf+1)^(-1)，证明任意正ru、rf、rm均有2(1+rm/rt)(γ/6)<rm，且q=1/2满足此前全部几何指数条件。最终标量端点支持沿不同概率空间的序列、原始y=o(N^(γ/6))增长范围，无外加块预算或估计误差率。

**明确边界：该端点依然要求标量尾前因子为1；没有证明中心化坐标乘积满足它。原文第43页C.2恰给出exp(1−(s/b)^r)，因此前因子问题不能省略。乘积/中心化尾界及坐标联合界未完成，C.3、两个完整核心里程碑和全球Lean首证仍未完成。**

验证：根构建3422 jobs通过，42项传递公理检查仅含propext/Classical.choice/Quot.sound，无sorryAx；9项例子通过。包含K=9/8与L=32，整数和非整数取整160/2，拒绝N=3的不充分样本门槛，实际高斯半径512与指数比较，N=2^64的真实取整块门槛，γ=2/13、rt=1/9和裕度20/39，以及异质指数、任意正指数的条件、y=log N的真实渐近序列、完整源端点调用。数值大样本例子仅检验公式和接口，不声称常数实用；最后源端点保留原始概率假设，不充当完整非退化模型。新增源码与审计无警告；根构建仅回放两个旧模块警告。依赖锁定/上游源码、PowerShell语法、占位扫描及diff检查通过；未重跑全部未改旧审计。证据见evidence/outer-confidence-*.txt/json。

## 带前因子的直接集中路线与 C.3 三项样本乘积速率（2026-11-11）

本批将原始坐标尾条件接到实际中心化乘积、矩阵条目联合概率和明确的 O_P 量词。重新读取 POET 原文第43页 C.2/C.3：乘积允许尾前因子，C.3(i)固定K的因子乘积是T^(-1/2)，(ii)残差乘积和(iii)未中心化因子—残差乘积均为sqrt(log p/T)。

**路线调整及原因。** 原有Cantor路线保留。它的已完成端点要求前因子为1，不能直接应用于中心化乘积。本批从K exp(-ct*x^rt)直接推导L4常数D、截断偏差2D sqrt(K) exp(-ct*M^rt/2)和方差常数V=1+sum_z covarianceEnvelope。使用已有有界块指数矩与直接alpha外层组合，取M=A^(r/rt)、A=ceil((L(y+logN))^(1/r))、L=max(1,4/c,2/ct)。较短的窗口只需2A^(1+r/rt+r)≤sqrtN；严格证明它仍由原始POET增长条件推出，因此无须把24个Cantor模块全部泛化到前因子版本，也没有额外要求独立样本或降低维数增长范围。

核心有限样本结果为P(|sum_N X|>(6+2D sqrtK)sqrtN sqrty)≤4exp(-y/(8V+8))+(40+K)exp(-y)。原始两坐标允许任意依赖，统一减弱尾指数后得到乘积尾，再推导中心化尾；严格平稳与alpha混合均从同一联合过程继承，没有假设乘积误差速率。

`ProductUniformConcentration` 将原始和严格识别为N倍`sampleProductError`，合并所有a*b条目。`ProductLogConfidence` 令B=8V+8、y=4B logd（a,b≤d），得到半径C sqrt(logd/N)和联合失败界(44+K)/d²。所有常数不依赖样本量、维数；取整块长条件已从logd=o(N^(gamma/6))消去，其中gamma保留原文的末尾+1。

`SourceProductRates` 在现有`FixedFactorSource`上给出三项完整概率速率声明：`factor_products_uniform_isBigO`、`residual_products_uniform_isBigO`、`raw_cross_products_uniform_isBigO`。`UniformEntryBigO` 明确写出任意失败预算δ、统一常数C和最终所有条目同时受控的量词。第一项复用已证固定K的因子Gram均方界；后二项使用新集中链。原文(iii)的无中心化表达式由模型中的零交叉矩严格推出。真因子K固定与估计器选择的随机K是不同对象，本批没有把后者改成已知。

边界：这完成的是现有原始条件记录上的C.3证明链，不是两个完整核心里程碑。后续仍需将这些样本误差接入载荷统一恢复、实际随机因子数选择、残差阈值与协方差/精度矩阵主定理；完整原模型实例与最终查新仍待验收。旧记录中“C.3未完成”的文字是当时状态，以本节及本批实际审计证据为准。

验证入口为`Audit/PrefactorProducts.lean`（45项核心声明、13项例子/接口，共58项传递公理检查），日志与最终机器记录为`evidence/prefactor-products-*`。例子包括同一Bernoulli坐标自乘的真实边际尾、中心化乘积尾，以及中心化后在阈值1/4处概率为1、从而任何正系数的前因子1尾界均不成立的证明；该例子检验尾界衔接，不充当全时域混合模型。还覆盖原增长裕度22/39、任意正异质指数、空坐标集合、矩形条目计数与三项源速率的共同调用。

本批验收：根构建3433 jobs成功，随后顺序运行58项传递公理检查，全部仅依赖propext/Classical.choice/Quot.sound，无sorryAx；新增模块和审计均无警告。根构建只回放FactorCrossMoments、FactorUniformSource两个旧模块的既有警告。依赖锁定、上游跟踪源码、PowerShell语法、占位扫描和diff检查通过；未重跑所有未改动旧审计。下一步从`pca_loading_error_decomposition`接入C.3、已证因子平均误差及C.10对齐界，证明p个载荷的统一恢复，然后处理实际随机K及主定理其余边界。

## 固定真实 K 的实际 PCA 载荷统一恢复（2026-11-11）

新增`LoadingBounds`、`LoadingSource`、`LoadingRateAlgebra`、`LoadingAsymptotic`。按原文第48–49页(C.4)，把实际PCA载荷误差拆成三项：归一化残差—因子乘积乘R、原始观测乘因子恢复误差、载荷乘因子样本Gram偏差乘R。R=Hᵀ，行误差因此正好对应原文bhat_i−H b_i的转置。没有把R假设成正交矩阵。

确定性统一条目界为K*z*D+sqrt(V*e)+K²*C*g*D，其中z为因子—残差样本乘积最大条目，g为真实因子样本Gram偏差的Frobenius界，e为实际PCA因子平均平方误差，C为原载荷界。D和V不是新统计前提：在g≤1/2、e≤1和残差样本条目误差≤1的事件上，归一化与平均因子误差推出D=sqrt(4K+4)；原始因子/残差的样本对角能量推出V=4K²*C²+2(N+1)。N是源残差总体矩阵的绝对行和上界。

`loading_entry_tail`保留四个坏事件：真实因子Gram、因子平均误差、残差样本误差、因子—残差交叉样本误差。逐一使用此前原始模型结果并各分配δ/4，不假设这些事件独立。`poet_entry_rate_tendsto_zero`从原文logp=o(T^(gamma/6))及正源指数推出sqrt(logp/T)→0，消去能量事件的样本门槛。

`loading_entries_isBigO`证明实际PCA全部载荷条目为O_P(sqrt(logp/T)+1/sqrtp)。`loading_max_error_isBigO`进一步证明所有载荷行的最大欧氏范数具有同一速率；从条目到向量明确保留sqrtK因子。`fixed_K_joint_recovery_original_rates`在同一源模型上联合给出载荷与因子最大误差的两项原文速率，后者为1/sqrtT+T^(1/4)/sqrtp。

**范围仍是固定真实K、现有源条件记录及外概率。** 可测特征基、实际随机K选择一致性、完整模型实例、残差估计和协方差/精度矩阵主定理仍未完成。没有把本批重新命名为完整Theorem3.3，也没有改变目标。已重新读取原文第12–13页(2.14)和第44页C.6：Khat须为残差对数损失加K1*g(T,p)在有限候选集上的极小值，惩罚满足g→0、min(p,T)*g→∞；原文引用Bai–Ng(2002) Theorem2证明一致性。下一步需读取该原始证明并完成实际选择器及概率桥，不能只把一致性当作假设塞入最终声明。

本批审计入口`Audit/LoadingRecovery.lean`含22个核心声明和9个例子/接口。实际标量例子B=F=1、U=2、Y=3，不固定PCA特征向量符号，严格证明R=Q/9、平均因子误差64/81、载荷误差26/9；以D=1/9、z=2、g=0、V=9、e=64/81代入新有限样本端点。还检查带负号矩阵乘积、观测能量9与统一预算14、四坐标向量的范数因子2，以及空因子边界。该例子是实际PCA代数检验，不充当满足全套源条件的概率模型。构建与公理证据保存为`evidence/loading-recovery-*`。

本批验收：根构建3437 jobs通过，顺序运行31项公理检查全部仅含propext/Classical.choice/Quot.sound，无sorryAx；新增四个模块和审计无警告。总构建仅回放两个旧模块的既有警告。依赖锁定/上游跟踪源码、PowerShell语法、占位扫描和diff检查通过；没有重跑所有未修改的旧审计。

## 实际因子数选择器、有限比较与原惩罚（2026-11-11）

新增FactorSelection、FactorSelectionBounds、FactorSelectionTail、FactorSelectionPenalty。选择器在0..M上使用实际PCA残差损失，按最小因子数打破平局。以loss*exp(k*g)实现，在全部损失为正时证明等价于原文(2.14)；对零损失给出明确延拓，避免Lean的log0=0误选。精确证明loss(k)=（总观测能量/T−前k个样本特征值之和）/p，以及loss(k)−loss(k+1)=下一特征值/p。

若全部候选损失位于[v,V]、少选损失至少d、多选每增加一因子的改善至多b，则Mg<d/V、b/v<g保证选中真实K。证明直接处理对数比较，未线性近似代换对数。实际选择错误外概率至多为残差下界失败、上界失败、少选间隔失败、多选改善上界失败这四类事件概率之和，不假定事件独立。这里的四类界仍是待由原始源条件推出的接口，不能视作已经证明一致性。

IC1/IC2采用原文公式。对m=min(p,T)≥2，证明0≤g≤2log(m)/m及log(m/2)≤m*g。因此p,T分别趋于无穷即推出g→0、m*g→∞，没有增加p/T的相对增长限制。允许逐项任选IC1或IC2，故各自固定选择也是已证特例。

本轮读取了Bai–Ng作者托管原稿和一页勘误，保存原PDF和带页码文本。勘误明确指出原式(11)和引理4推导的不等式错误，并在更强噪声结构或迹矩条件下修补。POET原条件是否足以推出所需的多选控制仍需独立证明；本轮未找到反例，不宣称POET错误。不能通过加独立性、假定目标谱速率、改变惩罚或固定K消除此缺口。详见factor-selection-source-audit.md。

审计覆盖20项核心声明和8项例子：非零常数平局取最小、任意维零矩阵与任意惩罚、实际Y=[3]的两个残差损失9与0、任意有限惩罚仍选择一因子、正损失[4,1,0.9]和g=1/4时选中间候选、无惩罚时多选、p=T=2时IC1为0，以及p=100/T=10000的两项精确惩罚。例子验证选择定义和比较机制，不充当原始平稳混合随机模型。

根构建3441 jobs通过；随后顺序审计记录见evidence/factor-selection-axioms.txt与factor-selection-verification.json。仍未完成两个完整核心里程碑。

### 同日接入少选损失的原始源界

新增FactorSelectionUnderfit。由逐因子损失恒等式证明任意j≤k的实际PCA残差损失单调性；若前K个样本特征值≥d*p，则对每个j<K，loss(j)−loss(K)≥d。调用已有`observed_pca_bad_spectrum_tail_of_source`，严格识别同一实际观测矩阵，得到少选损失间隔失败概率≤`S.spectralFailure K T`，并由已证维数门槛与谱失败界极限推出此事件概率趋零。

这是四类事件中少选间隔的原始条件证明；尚未把它单独称为实际选择器少选概率趋零，因为还需接损失上界和惩罚比较。残差正下界、上界与多选改善的统计控制仍未闭合。增加实际Y=[3]的间隔9检验，以及K=0时少选事件为空的边界检验。最新审计共25项核心声明、10项例子，35项公理检查；以更新后的factor-selection验证记录为准，之前28项是上一提交的历史状态。

## 实际少选概率、残差均方恢复与多选损失下界（2026-11-11）

本批沿完整原文目标推进，不把新增模块另算里程碑。`SelectionLossUpper` 从原始样本矩界推出所有 PCA 残差损失受固定源常数控制的概率趋于一；`SelectionNoUnderfit` 将它与已证少选损失间隔及原 IC1/IC2 相接，证明实际所选因子数小于真实 K 的外概率趋零。比较使用 loss*exp(k*g)，允许真实 K 处零残差，无需额外正下界。

`SelectionNoiseSpectrum` 使用锁定 StatsMLlib 的算子范数 Eckart–Young–Mirsky 定理：秩至多 K 的信号加噪声，其第 K+1 个时间 Gram 特征值至多为噪声时间 Gram 的算子范数。由逐主成分损失恒等式，任意 j≥K 的损失改善至多 (j−K)*s，其中 s=||UᵀU/T||op/p。常数为 1，没有因子估计率输入。`SelectionOverfitReduction` 给出基于正残差下界与该谱量的实际选择器比较和外概率界。

为消去“样本残差损失正下界”这一接口，新增 `ResidualRecoveryBounds/Source/Asymptotic`。精确分解实际 U−Uhat 为载荷误差乘估计因子、对齐载荷乘因子误差、真实载荷乘对齐 Gram 缺陷再乘真实因子三项。保留 R=Hᵀ 的 RRᵀ−I 项，未假定正交。由实际 PCA 归一化和原始源推出对齐能量与真实因子能量界，再合并载荷、因子平均误差、对齐及样本因子 Gram 的四个坏事件，得到：

max_i T⁻¹ Σ_t (u_it−uhat_it)² = O_P((sqrt(log p/T)+1/sqrt p)²)。

这是 C.11 的均方部分在固定真实 K、当前原始源条件及外概率意义下的证明；同时证明任意固定正阈值的超越外概率趋零。它没有增加误差预算假设，不要求额外的 p/T 相对增长，也没有覆盖 C.11 的全部时点最大误差或随机 K。

`SelectionLossLower` 从总体噪声方差下界 c、对角样本误差 z、实际残差逐行均方误差 e 推出候选 M 的损失至少 (c−z)/2−e−(M−K)*s。取 z=c/2、e=c/8，当 M*g≤1 且 s<(c/16)*g 时，该损失至少 c/16，实际选择器不会多选。这里 c 是总体噪声的方差下界，对应原文假设3.2(ii)的后果；不是样本损失或估计误差的假设。最终完整源记录仍需接入原文最小特征值下界。

`SelectionConsistencyReduction` 证明对角样本误差的坏事件概率趋零，并把原 IC1/IC2 的实际因子数一致性完整归结到唯一额外的统计界：P((c/16)*g≤s)→0。该界仍未从原始 POET 条件证明，故带 `of_noise_tail` 的声明只是明确依赖的归约，绝非完整 C.6。充分条件 s=o_P(g) 比勘误使用的 s=O_P(1/min(p,T)) 更弱；不必为了保持原 IC 惩罚而证明后者，但仍不能假定前者。

本批审计覆盖实际非零秩一信号的无噪声次特征值、无因子噪声损失改善、零数据排除正损失下界、真实标量 PCA 残差误差4、矩形矩阵能量15/2、非零残差扰动下界、零因子半径，以及少选控制并不排除多选的反例。例子用于接口和边界验证，不冒充满足全套原文源条件的模型实例。联合构建和三组审计证据保存到 evidence/selection-residual-build.txt、selection-no-underfit-axioms.txt、selection-overfit-axioms.txt、residual-recovery-axioms.txt；最终数量、退出状态与哈希以 selection-residual-verification.json 为准。

仍未完成：原条件下噪声谱量与原惩罚的概率比较；可测 PCA/随机 K 转移；C.11 最大条目误差；自适应阈值及协方差/精度矩阵主定理；完整源模型实例和最终查新。完整两个里程碑均未完成。

本批最终验收：根构建3451 jobs通过；三组审计13+14+27=54项全部通过，其中42项核心声明、12项实例；传递公理仅propext/Classical.choice/Quot.sound，无sorryAx。新增源码和审计无警告，构建仅回放两个旧模块的既有警告。依赖锁定与上游跟踪源码、PowerShell语法、占位扫描、diff检查通过。未重跑所有未修改旧审计。详见evidence/selection-residual-verification.json。

## 原始噪声四阶矩、维数分支及高阶矩比较基础（2026-11-11）

本批继续补足因子数选择的噪声谱条件，不改变原 IC1/IC2，也不将时间块假设为独立。以下均为主定理的证明部件，两个完整里程碑仍未完成。

`NoiseBlockMoments/NoiseBlockSpectrum` 从假设3.4(ii)的实际中心化残差内积四阶矩出发，证明任意 N 个长度 b 的块满足：中心化块 Gram 的 Frobenius 范数超过 a 的联合外概率至多 N b⁴ p² M/a⁴。该结果允许块重叠甚至完全相同；均值谱界使用原始平稳、尾和混合条件已推出的时间协方差绝对和 L。对于块内索引单射、N≤T，`NoiseBlockAsymptotic` 将实际块 Gram 范数超过 (L+1)max(p,T) 的外概率控制为 b⁴ M/min(p,T)。任意固定对数幂长度的块均满足该界趋零，已经连接到同一 `FixedFactorSource`，没有输入估计器误差预算。

`NoiseLargeDimension` 用整个时间窗口作为一个块，得到 P*(L/T+a<s)≤M/(p²a⁴)，其中 s=||UᵀU||op/(pT)。在 p≥T² 分支上，原惩罚满足 T g→∞；因而任意 ε>0 时 P*({p≥T²}∩{εg≤s})→0。有限界保留显式常数 (256M/ε⁴)/(Tg)⁴。这只闭合极高维分支，不能据此宣称全维数噪声谱界或选择一致性已证。

`PositiveMatrixMgf/PositiveMatrixChernoff/PositiveMatrixMoments` 为下一步独立副本比较建立矩阵指数和任意阶迹矩界。输入明确要求正半定独立矩阵 X_i、||X_i||≤R，以及 ||Σ E X_i||≤v。已证明 E tr exp(l ΣX_i)≤p exp((exp(lR)−1)v/R)，继而证明迹 k 次幂可积且期望≤(k!/l^k) p exp((exp(lR)−1)v/R)，l>0。复用锁定 StatsMLlib 的 Lieb 递归；新步骤是正谱上的割线包络、均值矩阵控制及迹矩转换。这些独立副本结论尚未应用于实际相关时间块。

`MixingProduct` 已证明有界标量因子按时间顺序的乘积比较：每个因子绝对值≤1、对应过去/未来混合系数≤α时，|E∏F_i−∏E F_i|≤4Nα。显式保留全部依赖误差，无独立性前提。下一步仍需：展开矩阵迹多项式并按块归并因子、比较独立副本同阶矩、实际正半定块截断及分块覆盖、选择随维数增长的阶数与间隔，最终闭合 p<T² 的剩余分支。当前不声称这条路线已端到端证明。

本批根构建3558 jobs通过。独立审计入口为 `Audit/NoiseSpectrumProgress.lean`，日志、最终公理计数、源码哈希及验收范围见 `evidence/noise-spectrum-progress-*`。此前未修改的全部独立审计未重复执行。

最终独立审计39项通过（30个核心声明、9个实例），传递公理仅propext/Classical.choice/Quot.sound，无sorryAx。实例包括同一伯努利噪声的两个重复时间块、四阶范数维数因子的取等矩阵、空维数归一化、非对角正半定Gram的迹平方7与指数界、完全相关符号变量的乘积误差恰为1、保留混合误差的实际比较，以及非零常矩阵的三阶矩端点。上述例子不充当完整POET随机模型。新增源码/审计零警告；根构建仅回放两个旧模块的既有警告。上游锁定源码、占位扫描、PowerShell语法与diff检查通过。

### 同轮继续：有限多项式与实际独立副本

`MixingPolynomial` 新增按块标签归并一个标量单项式的恒等式。一个块的多次出现必须保留为该块内的乘积，不能把这些重复出现也独立化。对 W 个单项式、N 个块，所有归并因子绝对值≤1时，原依赖模型的多项式期望与逐块期望乘积之和相差至多4|W|Nα。进一步用真正独立副本的有限乘积积分公式，把右端连接到另一个概率空间上的多项式期望；逐单项式、逐块边际期望相同是明确且待实际块律证明的接口。

该模块未假定矩阵迹已经具有所需展开，也未消去单项式数随维数、阶数增长的代价。下一步须证明实际矩阵迹的有限多项式展开、块截断及其边际匹配，再将此比较与独立正半定迹矩界连接。原模型的独立性假设没有改变。最新根构建3559 jobs通过，更新后的审计与哈希记录覆盖此增量；前述39项是2759029的历史验收范围。

更新后的审计46项通过（34个核心声明、12个实例），新增与修改模块/审计零警告，标准公理边界不变。新增实例明确验证块标签[0,1,0]的重复因子归并、同一随机符号重复出现时二阶矩1与均值平方0的区别，以及原空间上两个完全相关块与乘积空间上两个真正独立副本的比较。完整矩阵谱结论仍未完成。

## 相关正半定矩阵块的原模型谱尾界（2026-11-11）

本批把前述标量多项式比较接到真实噪声矩阵块。`MatrixTraceWords` 按矩阵乘法的有序路径精确展开迹的 k 次幂，再把同一块的重复出现归并为块内条目乘积。没有交换矩阵相乘的次序。`MatrixTraceMixing` 保留全部单项式计数，给出依赖模型与实际独立副本的迹矩差上界 4p(Np)^k Nα；`MatrixMixingMoments` 从每个实际矩阵块的边际分布构造乘积空间上的独立副本，调用时不再要求另行提供副本或假定其矩界。

`MatrixMixingTail` 用正半定矩阵的 ||A||^k≤tr(A^k) 和 Markov 不等式转换为谱尾界。`MatrixBlockTruncation` 对整个块作截断：若 ||A||≤R 则取 A/R，否则取零。已经证明可测性、正半定性、单位范数界以及原始均值对截断均值的 Loewner 控制，并证明实对称正半定矩阵的范数单调性，避免在均值控制中额外损失维数因子。真实尾事件包含于“至少一个块截断失败”与“截断和超过阈值”两个事件的并集。

`NoiseSpatialBlocks` 将实际 p×b 残差块 V 转成 p×p 的 VVᵀ，证明其范数与先前已控制的 VᵀV 相同。从原始边际尾条件推出坐标乘积可积，由联合平稳性得到 E(VVᵀ)=bΣu，再由源总体行和界给出 ||Σ_j E(V_jV_jᵀ)||≤Nb S.N。没有把上述均值或误差界新增为统计假设。

`StationaryMixingShift` 的现有路径分布证明推广到任意可测状态空间，保留原 StatLean 来源与许可证。因而可以直接对原联合过程使用平移后的过去/未来混合系数，无须假设各坐标独立。

`FixedFactorSource.spatial_noise_blocks_source_tail` 已将以上结果与源模型四阶矩截断失败界连接。令 L=S.temporal、R=(L+1)max(p,T)、m=min(p,T)，对 N 个块内不重复、长度 b>0、过去与未来间隔至少 b 的实际时间块，l,x>0、整数 k>0，有

P*(R x≤||Σ_j V_jV_jᵀ||) ≤ b⁴ S.M/m + [(k!/l^k)p exp((exp(l)−1)Nb S.N/R) + 4p(Np)^k N exp(−S.c b^(S.r))]/x^k。

这里 N≤T；块索引、间隔、正参数是明确条件。源严格平稳、混合、边际尾和四阶矩条件均未改变。`SeparatedNoiseBlocks` 进一步定义实际索引 2jb+offset+s，在 2Nb+offset≤T+b 时落在观测窗口内；已证明单射和过去/未来的具体位置，offset=0 与 offset=b 分别给出偶、奇两组块。

**该有限样本结果仍不是全维数噪声速率，更不是完整选择一致性。** 下一步须合并两组块及不足一组的末尾时点，并选择随 min(p,T) 增长的矩阶、Laplace 参数及块长，使完整误差界趋零且谱阈值为原 IC 惩罚的小 o。随后仍需随机 K 转移、可测 PCA、完整原模型实例、协方差/精度矩阵主定理与最终查新。两个核心里程碑保持未完成。

本批验收：根构建3567 jobs通过；`Audit/MatrixMixingBlocks.lean` 的55项传递公理检查（40个核心声明、15个实例/接口检查）全部仅含propext、Classical.choice、Quot.sound，无sorryAx。实例覆盖非交换矩阵和的四次迹47及其闭合路径展开、重复块标签保留块内乘积、空维数/零次幂、截断等号保留与超阈值归零、矩形块的实际空间Gram、时间/空间谱范数对应、偶奇末块实际索引5/7、完全相关正半定块的实际二阶矩及混合界调用、二维联合状态的平移接口、非零均值的完整截断尾界调用。概率两点例子与联合状态接口不是完整POET模型实例。新增源码和审计零警告；根构建只回放两个旧模块的既有警告。锁定依赖、上游跟踪源码、占位扫描、PowerShell语法和diff检查通过；全部未修改的旧独立审计未重跑。证据及源码哈希见 `evidence/matrix-mixing-blocks-*`。

下一批候选参数推导（尚未形式化，不能计为已证速率）：在 p<T² 分支结合原 T=o(p²)，最终有 max(p,T)≤m²。令 H=1+log m、k=ceil(8H)、l=(log k)/2、x=4k/l；块长可取 `outerLogBlock (S.r/2) L H`，其中 L≥1 且 S.c L²≥64，使原有任意固定对数幂四阶门槛可复用。由k!≤k^k，独立矩项可望压成p·4^(−k)exp(S.N sqrt(k))，再由sqrt(k)=o(k)趋零。完整单项式误差必须保留；用N,p≤m²及k≤9H，可由exp(−S.c b^(S.r))吸收。末尾不足2b个时点的单块仍需保留；其截断失败可由原源界控制为至多16b⁴ S.M/m。合成后的阈值候选R(2x+1)/(pT)是原IC惩罚的小o，需逐步证明，不能用参数直觉替代Lean结论。

## 原 IC 因子数选择一致性闭合（2026-11-11）

本批新增七个模块 NoiseWindowAssembly、NoiseWindowTail、NoiseMomentOptimization、NoiseLogParameters、NoiseLogTail、NoiseLogAsymptotic、NoiseSelectionAsymptotic。实际噪声的空间 Gram 矩阵精确分解为奇偶隔块及完整末尾，末尾失败代价合入 18*b^4*M/min(p,T)。有限矩阶展开保留全部维数、词数和混合误差；具体对数矩阶、Laplace 参数和间隔选择使失败上界趋零，谱阈值相对于原 IC1/IC2 惩罚为小 o。

noise_original_IC_tendsto 将 max(p,T)≤min(p,T)^2 分支与已有 p≥T^2 分支组合。原增长 T=o(p²) 保证最终覆盖；没有假设统计谱速率，也未把时间块独立性加入源模型。selection_original_IC_consistency 随后直接给出实际有限 argmin 选择器选错 K 的外概率趋零。固定候选上界 M、总体噪声对角方差正下界及原文两项增长条件仍明确保留。此端点只针对原 IC1/IC2，不外推为任意满足抽象惩罚条件的 Bai–Ng 定理。

验证：根构建 3574 jobs 成功；43 个核心声明与 9 个边界/参数例子共 52 项传递公理检查通过，仅含 propext、Classical.choice、Quot.sound。新模块和审计无警告；根构建回放两个既有模块警告。例子检查七时点非整除窗口：两组块能量为 5、25，末尾能量 110，总量 140；另检查块长超过窗口、非整数矩阶向上取整、正均值门槛、最小 Laplace 参数和实际随维数增长的参数表。它们不是完整随机源模型实例。依赖锁定/上游已跟踪源码、Verify.ps1 语法、占位证明及 diff 检查通过；未重跑未修改的旧独立审计。证据见 evidence/noise-selection-closure-*.txt/json。

剩余：将固定真实 K 的恢复声明转移到实际随机 K；证明可测 PCA 选择；完成 C.11 逐项残差误差及自适应阈值、协方差和精度矩阵结论；完整非平凡原模型实例和最终查新。两个完整核心里程碑仍未完成，A/B 辅助扩展及本批选择一致性引理均不另算里程碑。

## 实际随机维数恢复与可测选择器（2026-11-11）

SelectedPCA 定义实际选出 Khat 列的因子、载荷和残差，以 K×Khat 的矩形 H 转置对齐真实 K 维模型。选错维数时仍计算实际误差，没有用固定真 K 的估计器替换，也没有把错误事件上的误差强设为零。Khat=K 时，因子/载荷最大行欧氏误差与已有固定 K 定义相等；实际残差的逐行均方误差亦相等。原文 Section 3.4 的 H 公式在未限定 Khat=K 时实际为 Khat×K；这里显式保留这个维数。

ProbabilityTransfer 用坏事件并集控制证明标量 O_P 与逐项统一尾界的转移。SelectedRecovery.selected_joint_recovery_original_rates 调用已证原 IC 一致性，从同一源条件给出实际随机维数的两项 Theorem 3.3 速率；selected_residual_rows_mean_square_isBigO 给出实际随机维数的 C.11 逐行均方速率。输入中不假设选择一致性或恢复误差，均由源模型推导。尚未把外概率恢复率称作全部里程碑验收完成。

SelectionMeasurable 从锁定 StatsMLlib 的 Weyl 扰动界证明有序时间 Gram 特征值连续，再由残差能量恒等式证明实际选择损失连续；最小平局选择器的单点原像由有限个 ≤ 和 < 比较刻画，故可测。因此实际 Khat 可测，选错事件可测，并得到普通概率 P(Khat=K)→1。此结论不依赖特征向量的可测性。当前 FactorPCA.timeEigenbasis 仍来自逐矩阵的任意经典选择；下一步需要构造明确的可测特征基，再替换该选择并复验，不能仅凭正交性或方程声称现有选择可测。

原文复核：POET arXiv:1201.0175v2，Section 3.4、Theorem 3.3、Corollary 3.1 和 Appendix C.2–C.3 的 C.11。初稿2011-12、修订2013-01，JRSS B 2013-09。Corollary 3.1 还需因子最大值的对数尾界及共同成分误差组合，当前未完成。

验证：根构建3578 jobs通过；26个核心声明与8个例子共34项传递公理检查，仅含propext、Classical.choice、Quot.sound，无sorryAx。新模块/审计零警告，根构建只回放两个旧模块既有警告。例子包括随实数输入改变并在零点平局的可测argmin、实际标量PCA归一化/选择、真实K=0但选出Khat=1时误差仍为1、随机列数的归一化，以及两点概率模型中错误事件明确产生1/2代价。它们不冒充完整POET源过程实例。证据见evidence/selected-recovery-*.txt/json。

完整目标仍未完成：可测特征基与估计器、Corollary 3.1/C.11最大条目恢复、残差自适应阈值、完整协方差/精度矩阵结果、非平凡原模型实例、最终查新及源文一致性验收。

## 实际可测 PCA 的构造及原恢复链复核（2026-11-11）

`MeasurableGramSchmidt` 从投影系数公式逐个归纳，证明有限 Gram–Schmidt 及归一化过程可测，包括输入相关、重复、零向量和秩变化。`MeasurableOrthonormalFrame` 将非零输出组成有限支集，按原始索引顺序选取；支集映射可测，支集的每个取值上选择规则固定，因此压缩后的向量可测。张成性和正交性给出支集大小恰等于空间维数，并构成真正的正交基。

`MeasurableSpectralProjector` 用有序乘积 ∏_j [(A−λ_j I)/(λ_i−λ_j)] 构造 λ_i 的投影，相等特征值的因子改为恒等。每个因子在 λ_i 子空间上为恒等；其余 λ_j 子空间被至少一个因子消去。已证明投影可测、输出在目标特征子空间、幂等。分支允许重特征值，不使用特征向量的可测选择作为前提。

`OrderedEigenframe` 证明对称算子的特征向量族经正交化后仍留在各自特征子空间：不同特征值的内积为零，同一特征值下的线性组合留在原子空间。`CanonicalEigenbasis` 按特征值顺序投影固定坐标基，得到 n² 个允许冗余的列，随后调用上述可测正交化和压缩。特征多项式证明保留重数后的有序特征值恰等于原库的有序谱。任意旧特征基只用于张成性和谱的存在性证明，不进入新向量选择规则。

`FactorPCA.timeEigenbasis` 已实际替换为此构造，不是另建一个与估计器无关的可测基。`PCAMeasurable` 用有序特征值的连续性证明实际 PCA 因子、载荷、残差可测；随机维数的因子/载荷使用不交并空间携带所选维数和实际矩阵，选错维数上的输出保持原定义。源模型的因子/载荷最大误差、残差逐行均方误差及对应阈值事件均可测，已有恢复概率界因而适用于普通概率。

本批完整替换构建 3584 jobs、最终加入可测接口后的根构建 3585 jobs 均通过。`Audit/CanonicalPCA.lean` 47 项公理审计（36 个核心声明、11 个实例/接口）通过，另重跑旧 `FactorPCA`（11 项公理、4 个实例）及 `SelectedRecovery`（34 项公理，含8个实例）。新批次审计及新增/修改证明模块零警告；仅回放既有 `FactorCrossMoments`、`FactorUniformSource` 警告，旧 `Audit/FactorPCA` 有一个未用 simp 参数警告。所有受审声明仅含 propext、Classical.choice、Quot.sound，无 sorryAx。

例子包含零矩阵的三重零谱投影、非对角矩阵 [[2,1],[1,2]] 的两个实际特征向量及投影、重复非零谱过滤、零前缀与重复输入、空维数、Y(x)=diag(1,x) 在 x=±1 特征值交叉以及 x=0 秩变化时的实际选基/随机维数估计量可测性。这些例子不充当完整 POET 随机源模型。证据及源码哈希见 `evidence/canonical-pca-verification.json`。

后续仍须：Corollary 3.1 的共同成分最大误差、C.11 的逐元素残差趋零、自适应残差阈值与整体协方差/精度矩阵主定理、完整非平凡源模型实例，以及最终源假设和查新验收。两个完整核心里程碑保持未完成。

## Corollary 3.1、完整 C.11 与实际残差样本协方差（2026-11-11）

新增九个证明模块。`FactorMaximum` 仅由原模型因子边际尾界作有限并集，证明实际 T×K 因子矩阵在 bf*2^(1/rf)*(log T)^(1/rf) 门槛下的失败概率至多 K/T；没有假定时间独立。`CommonComponentBounds` 保留四项重建误差，特别保留 R Rᵀ−I；由另一方向的 Gram 缺陷至多 1 推出每个 R 条目的绝对值至多 2，避免另加谱事件或假定 R 正交。

`CommonComponentSource/Asymptotic` 将载荷、因子、对齐和真实因子最大值的四个事件合并。`CommonComponentRates` 证明 log 因子增长慢于任意正幂，恢复原文 Corollary 3.1 的精确阶：r=(log T)^(1/rf)*sqrt(logp/T)+T^(1/4)/sqrtp。`CommonComponentRateLimit` 用 logp=o(T^(gamma/6))、gamma≤1 控制第一项；第二项等于 (T/p²)^(1/4)，由原 T=o(p²) 趋零。

`SelectedCommonComponent` 使用已证原 IC1/IC2 选择一致性，把上述界转到实际 Khat 列重建；选错 K 时依旧计算实际误差，不归零。误差矩阵定义为 U−Uhat，并证明恰等于实际 Lhat Qhatᵀ−B Fᵀ。所有逐元素尾事件已证明可测。`selected_common_entries_isBigO` 给出 Corollary 3.1；`selected_residual_entries_tendsto_zero` 给出 C.11 后半，`selected_residual_C11` 与此前逐行均方率合成完整 C.11 接口。`UniformEntryProbability` 提供矩阵条目率的坏事件转移及趋零接口。

`SelectedResidualCovariance` 继续从原始源条件证明实际选出残差的经验二阶矩（原文 A.1 的 sigmahat）误差。源噪声二阶样本乘积误差控制真实残差行能量；柯西–施瓦茨将实际残差行均方误差 E 转成协方差扰动 2*sqrt((N+1)*E)+E。结合 C.11 的 O_P(omega²)，得到实际残差样本协方差条目误差 O_P(omega)，omega=sqrt(logp/T)+1/sqrtp；并证明概率趋零和尾事件可测。没有把残差速率或样本协方差误差装入最终假设。

验证：最终根构建3594 jobs通过。两项新审计共53个声明（CommonComponent 39=30核心/接口+9例子；SelectedResidualCovariance 14=11核心/接口+3例子），全部仅含 propext、Classical.choice、Quot.sound，无 sorryAx。新增模块与审计零警告，根构建仅回放两个旧模块警告。例子包含真实非正交矩阵的15/16 Gram缺陷、实际PCA标量重建误差2、选错为零维时保留−1误差、零候选/空维数、T=p²边界项为1、两时点二变量实际残差协方差差矩阵及其行误差传播。这些是边界/接口例子，不是完整POET随机源模型。依赖锁定、上游跟踪源码、占位扫描、PowerShell解析与diff检查通过；未重复运行未修改的旧独立审计。证据及源码哈希见 `evidence/common-component-verification.json`。

下一步：原文 A.1 的经验乘积方差 thetaHat 的统一上下界，实际自适应阈值规则及其算子误差；再接 Theorem 3.2 的加权Frobenius/逐元素/精度矩阵结论。阈值常数的量词须明确，不能从“对每个失败概率另选阈值”偷换成“一次固定阈值的 O_P”。完整原模型实例、源假设逐条对应和全链查新仍未完成，两个完整核心里程碑继续保持未完成。

## 经验乘积方差 A2 与实际阈值（2026-11-11）

本批新增七个证明模块。`ResidualFourthMoments` 从原残差边际尾界推出统一四阶矩预算 J，利用既有保守乘积尾指数满足 4*rstar≤ru，将坐标平方后仍满足浓缩所需的 2*rstar≤ru/2。因而对 u_i² u_j² 的样本平均直接得到原维数增长条件下的统一误差 O_P(sqrt(logp/T))；未添加独立性或更强增长条件。总体乘积方差 theta_ij=Var(u_i u_j) 已证明等于总体四阶乘积矩减协方差平方，并满足 0≤theta_ij≤2J。

`EmpiricalProductVariance` 定义原文 thetaHat=T⁻¹Σ(Uhat_it Uhat_jt−sigmaHat_ij)²，证明四阶样本矩减 sigmaHat² 的精确恒等式。若实际残差最大误差≤a≤1、真实四阶样本矩误差≤b≤1、实际残差协方差条目误差≤w≤1，则 `SelectedProductVarianceSource` 给出统一 thetaHat 误差界 27*a*(1+2*(J+1))+b+(2*N+1)*w。其概率界保留三个坏事件，不将实际误差作为最终统计前提。

`SelectedProductVariance` 把已证 C.11、四阶样本矩浓缩和实际协方差条目率代入，证明最大 thetaHat 误差趋于零。加入原文 Assumption 3.2(ii) 的原始下界 v≤Var(u_i u_j)、v>0 后，所有 thetaHat 同时落在 [v/2,2J+1] 的概率趋于一。`ProductVarianceMeasurable` 证明所有估计量及事件可测，因此使用普通概率。`SelectedAdaptiveThreshold.selected_product_standard_deviation_A2` 给出 A2：平方根落在 [sqrt(v/2),sqrt(2J+1)]，且下端严格为正。实际 tau=C*sqrt(thetaHat)*omega 使用单个固定 C；其上下界概率趋于一且可测。

`SelectedThresholdedCovariance` 定义只对非对角条目阈值化的实际残差协方差，证明对角线保留、对称阈值、一般可测阈值规则及硬阈值下的估计器可测性。对 0<q<1，在上述方差带、条目误差≤下阈值/2，以及上阈值≤总体对角下界的明确事件/条件上，证明真正的 L2 算子误差≤3*(C*sqrt(2J+1)*omega)^(1−q)*m。这个条件界没有冒充已证明的固定阈值统计主定理；q=0 和逆矩阵端点也还须连接。

验证：最终根构建3601 jobs通过；独立审计57个声明（47核心/接口、10例子），仅含propext、Classical.choice、Quot.sound，无sorryAx。新模块/审计零警告；根构建回放两个既有模块警告。例子验证两时点的经验方差矩阵 [[9/4,25/4],[25/4,49/4]]、带符号乘积121/4、空/单时点、实际四阶扰动、两点总体乘积方差1/4、非恒定符号残差的平方方差0、标准差边界、保留低于阈值的对角线且删去等于阈值的非对角线，以及具体算子界调用。它们不是完整POET随机源实例。依赖锁定/已跟踪源码、占位扫描、PowerShell解析及diff检查通过；未重跑全部未修改旧独立审计。证据及源码哈希见 `evidence/product-variance-verification.json`。

下一步是一次固定阈值下的统计误差控制、q=0及残差逆矩阵，然后完整Theorem3.2。仅有O_P(omega)的条目界并不自动给出固定常数阈值的半阈值事件概率趋一；必须证明足够强的实际估计器界，或给出完整替代统计论证。完整源模型、最终源文对应与查新仍未完成；两个核心里程碑保持未完成。

## 固定阈值、残差算子/精度主链与完整矩阵条目界（2026-11-11）

本批新增11个模块。前述固定阈值量词缺口已闭合：`SpatialResidualProjection` 从实际 PCA 载荷及特征值构造 P=L diag(lambda⁻¹)Lᵀ，证明实际残差协方差为 (I−P) S(Y) (I−P)ᵀ。`ProjectedCovarianceBounds`、`PCAResidualCancellation` 证明 P 的条目为 O(1/p)、行绝对和有固定上界，并使用 P L=L 消掉共同成分的一阶误差。若样本总体矩误差为 e、载荷误差 l、旋转 Gram 缺陷 a，则实际残差协方差条目误差≤(1+D)²e+D*N*(2+D)/p+K*((1+D)*K*(2l+C*a))²，其中 D=K*(2KC+1)²/d。

`SourceFixedConfidence` 与 `ObservedFixedConfidence` 从原平稳、边际尾、混合和增长条件得到三个乘积及观测总体矩的固定常数浓缩。`ResidualFixedConfidence` 将载荷/对齐的 O_P 常数仅放入 omega² 余项；1/p≤omega²，且对齐率≤omega 最终成立。这样可先固定 B=(1+D)²E+1，再对任意失败预算吸收二次余项，而不是为每个概率预算重新选择阈值。`SelectedFixedThreshold` 使用原 IC1/IC2 已证一致性转移到实际随机 Khat，并与 A2 合并，得到存在 C0>0，对每个固定 C≥C0，半阈值条目误差和经验方差带的联合事件概率趋于一。原源条件、增长条件、实际选错维数时的值均未改变。

`POETResidual` 给出 0<q<1 时实际保留对角线估计器的算子误差 O_P(m*omega^(1−q))。`POETResidualExact` 将 q=0 实现为每行非零元素个数 k，证明 O_P(k*omega)，不使用 0^0。`POETResidualInverse` 在总体 Coercive 下界 kappa>0 和完整稀疏率趋零条件下，先证明好事件上的实际估计矩阵正定/可逆，再证明奇异概率趋零和逆矩阵同阶误差及一致性；没有把估计矩阵可逆当作输入。实际算子误差、逆误差与奇异事件对一般联合可测阈值规则可测，硬阈值满足该条件。无可测性前提的更一般规则版本仍按外概率理解。

`POETFullEntry` 定义完整估计器为 S(Y)−S(Uhat)+threshold(S(Uhat))，并证明精确等于实际随机维数载荷 Lhat Lhatᵀ 加阈值残差。阈值对每个条目的改变不超过 tau，对角线不变，因此得到完整总体矩阵条目误差 O_P(omega) 和一致性。这里没有要求完整总体矩阵稀疏。`observed_population_second_moment` 从实际因子/噪声的积分证明总体目标 BBᵀ+Sigma_u；`observed_population_covariance` 明确加入原零均值约定下的因子均值条件，从而连接真正协方差。不得把较弱源记录自动解释为已含因子零均值。

验证：最终根构建3613 jobs通过；`Audit/FixedThreshold.lean`覆盖72项声明（60核心/接口、12边界/数值例子），公理允许列表及日志以 `evidence/fixed-threshold-verification.json` 为准。例子覆盖半秩投影、非零残差、共同成分二次泄漏、噪声投影失真、空因子、稠密共同协方差、支持集计数的实际算子界、保留零总体对角时的非零样本误差、奇异点的实际逆、原始矩与协方差的区别及完整估计器的对角线。它们不冒充完整非平凡随机源模型。

接下来完成 Theorem 3.2 的相对 Frobenius/C.12 与全协方差逆/C.13–C.14；保留源实例、原假设逐项对齐和最终查新作为必要验收。Theorem 3.1 的两种稀疏率及残差逆统计端点已证，但两个完整研究里程碑仍未验收。未重跑未修改的全部历史独立审计。

## 总体相对 Frobenius 主定理（2026-11-11，基线 d01f9b8）

新增八个证明模块。`CovarianceWhitening` 定义 W=CFC.sqrt(Sigma^-1)，证明 W Sigma Wᵀ=I、W对称、算子范数由总体残差最小特征值下界控制，以及关键的 ‖WB‖≤1。最后一项由白化后的残差半正定推出，没有把 ‖B‖=O(sqrt(p)) 的维数损失带入交叉项。

`RelativeFrobenius` 的量为 Frob(W E Wᵀ)/sqrt(p)，与原文(3.3)一致。完整矩阵误差拆为载荷误差 Gram、两个交叉项、RRᵀ−I对齐项、残差估计项。`RelativeCovarianceBounds` 给出确定性上界 w²r+w²sqrt(p)l²+4wl+a/sqrt(p)。实际随机K估计器通过正确选择事件与固定K载荷相连；选错K上的误差未改值，其概率仍显式计入尾界。相对误差对联合可测阈值规则可测。

`RelativeCovarianceRates` 证明 sqrt(p)*omega²≤2sqrt(p)log(p)/T+2omega；总体残差对角下界c>0推出m≥c^q，故omega≤(1/c^q)m*omega^(1−q)（最终omega≤1）。q=0另由非零对角推出支持预算k≥1。没有增添m≥1或忽略omega余项。

`POETRelative` 两个最终源端点保留原时间依赖、边际尾、维数增长、IC1/IC2与一次固定阈值乘数量词。它们内部调用已经证明的实际残差率、载荷率、对齐率和选择一致性，得到原文 Theorem 3.2 的相对误差 O_P(sqrt(p)log(p)/T + m*omega^(1−q))，以及q=0的k*omega版本；没有把这些估计误差作为额外输入。阈值规则不要求可测的泛化版本仍是外概率界，实际硬阈值具有普通概率解释。

根构建3621项退出0；`Audit/RelativeCovariance.lean`共54项公理检查（43核心/接口、11实例），全部只含标准三公理，无sorryAx、新模块或审计警告。实例验证矩形Frobenius能量、任意维数归一化、乘性误差相对大小、稠密总体[[2,1],[1,2]]的正定与白化、载荷收缩、完整共同协方差一阶误差项、零因子与正对角支持预算。实例不是完整随机源模型。

后续必要工作：完整总体精度矩阵的同阶误差与可逆概率、非平凡原源模型、原假设逐项审计和精确命题查新。整体目标保持未完成。相对误差主定理是原计划第二个里程碑的组成部分，不另计为第三个里程碑。证据见 `evidence/relative-covariance-verification.json`。

## 完整精度矩阵的结构性界（2026-11-11，基线 f86c6b8）

四个新增模块已证明下一步所需的确定性理论。`PrecisionLoading`用实际载荷Gram逆证明(BBᵀ+N)^-1 B=(B−(BBᵀ+N)^-1 N B)(BᵀB)^-1，并由残差与Gram的Coercive下界给出算子范数界。`PrecisionSpectrum`直接使用有序正交特征基的坐标表示，从逐特征值下界推得二次型下界；对角版本用于实际PCA载荷Gram。Gram下界为d*p、载荷范数上界为b*sqrt(p)时，逆矩阵—载荷乘积上界为((1+v/kappa)b/d)/sqrt(p)。

`PrecisionPerturbation`把完整误差写成L Eᵀ+E RᵀBᵀ+B(RRᵀ−I)Bᵀ+(V−N)，E=L−BR。左右乘实际逆矩阵后，交叉项分别与A^-1 L及Sigma^-1 B配对。`PrecisionRowBounds`因此给出线性于逐行载荷误差l、对齐缺陷a和残差算子误差r的界，sqrt(p)因子精确抵消；未假设完整协方差的绝对算子误差很小。

这是一条与原文目标兼容的确定性证明路线，不声称已形式化原附录每个中间命题。源统计端点仍须从原模型推得所有输入界并处理可逆性。具体连接、常数及五类事件记录在`research/full-precision-next.md`；没有把中间接口的范数输入当作最终统计定理的允许新增假设。

最终根构建3625项、`Audit/PrecisionStructure.lean`17项公理检查（12核心、5实例）通过，标准三公理，无新警告。实例覆盖稠密矩阵的真实逆及逆—载荷乘积、大共同因素扰动后的实际逆差、对角二次型下界及空载荷Gram可逆性。源统计包装、模型实例与最终验收继续待完成；未新增研究里程碑。


## 完整精度统计端点与统一 Theorem 3.2（2026-11-11，基线 7f18f5e）

新增五模块。PrecisionSourceBounds 从原有载荷条目界、总体有序谱和残差谱下界推得完整精度扰动所需常数；实际 PCA Gram 对角谱与已证谱失败概率接合。好事件上同时证明实际估计器正定及线性逆误差界。POETPrecisionEvents 定义实际完整逆误差，证明其与奇异事件可测，并把奇异或超界联合事件归入选错因子数、载荷、旋转、残差和谱的五项失败事件；奇异或选错分支上的真实逆误差没有被修改。

POETPrecisionAsymptotic 使用 delta/5 预算与固定模型常数，推出奇异概率趋零、完整逆误差 O_P(rate) 和一致性。POETPrecision 的最终两种稀疏端点在内部调用已证残差统计率；不暴露估计器误差假设。POETTheorem32 将逐元素、相对 Frobenius 与完整精度结论合成同一估计器和同一固定阈值 C 的声明。阈值量词为存在 C0>0、对每个固定 C>=C0；只有精度部分要求完整稀疏率趋零。原平稳混合、维数增长与 IC1/IC2 保留，总体目标的协方差解释仍通过显式因子均值零条件完成。

根构建3630项通过。Audit/FullPrecision.lean 的26项检查为19核心/接口与7例子，标准三公理、无sorryAx、新模块和审计无警告。例子含真实奇异概率1/(n+1)的三角阵列；在奇异分支上实际逆误差为1，未按好事件截断。该例检验联合尾转移，不冒充完整POET源模型。证据见 evidence/full-precision-verification.json；未重跑未修改的全部历史独立审计。

完整非平凡原模型实例、最终源文对应和精确Lean查新仍是必要验收。当前两个完整研究里程碑继续未验收，不把本批中间声明计为额外里程碑或原创数学成果。

## 完整源实例、范围分离与最终复验（2026-11-11）

新增十个模块：IIDSourceProcess、TernarySourceLaw、FiniteIndependentFourth、TernaryVectorLaw、TernaryPairLaw、TernaryFactorProcess、TernaryFactorMoments、TernaryFactorSource、TernaryPOETInstance、DenseBaselineSeparation。实现完整非退化源过程、所有矩/尾/平稳混合/增长条件、实际两类 IC 选择器及主定理实例；并证明稠密总体的旧稀疏误差尺度趋向无穷，而新完整逆误差依概率趋零。

本轮全量 Verify.ps1 -IncludeStats 退出 0，3665 jobs、55 组 1562 次传递公理检查通过，仅三个标准公理；完整源与分离审计 95 项通过。逐条源文和有界查新完成，全球首次仍未确证。两个所选论文核心结论级形式化目标现已验收；不将其称为两篇新论文或数学原创。完整证据、精确边界与哈希见 ../POET-FINAL-REVIEW.md 及 ../evidence/poet-final-verification.json。
