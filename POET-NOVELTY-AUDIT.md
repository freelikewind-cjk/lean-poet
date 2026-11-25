# POET 核心形式化查新：有界证据与结论

日期：2026-11-11。结论限定为：本次检查的源码和公开索引中，没有发现可替代本工程 **POET 3.3/3.1/3.2 完整统计链** 的实现。不能据此保证全球首次；尤其不能声称首次 Lean 因子模型、首次 PCA 误差或首次阈值协方差。

## 精确待比较对象

固定真实 K、p,T→∞；联合严格平稳与 alpha 混合；边际指数幂尾和原四阶矩条件；同一批真实观测上的 IC1/IC2 选 K、可测 PCA、因子/载荷统一恢复、实际残差经验方差自适应阈值；q=0 或 0<q<1；完整协方差最大条目/相对 Frobenius 误差，以及完整稀疏率趋零时的实际完整逆误差。详细假设和原文位置见 `POET-SOURCE-FIDELITY.md`。

## 已有实质相关工作

| 项目 / 固定源码 | 已有内容与本次检查 | 与当前命题的区别 |
|---|---|---|
| [AxiomMath/PrincipalComponentError](https://github.com/AxiomMath/PrincipalComponentError/tree/ac419e26b93ef95e3ef9826f29344540be25f6a5) | 实际读取 README、模型/渐近假设、`Solution/Basic.lean` 六条挑战解答、外部输入接口及主方向误差/可观测 Gram 极限证明。是实质统计形式化：主方向角误差分解、子空间外误差可估计、旋转误差范围。源码有实际证明体；未在本机编译此项目。 | 样本数 n 固定、p→∞，噪声元素独立；目标为几乎处处角误差极限和不可识别性。本工程是 p,T 同时增长、一般时间混合、实际 IC 选择、统一恢复概率率及残差/全协方差/全逆。不是同一命题，也不能据本工程否认它已完成因子模型统计定理。 |
| [lean-CKSD FactorAnalysis](https://github.com/bjbraams/lean-CKSD/blob/e1ef25e9cd755a1dd65136cfc8c2e302864b350d/CKSD/LinearModels/FactorAnalysis.lean) | 完整读取实际文件：因子协方差旋转不变性、规范载荷到符号的识别性、紧致可识别参数集上的因子最大似然一致性；有证明体，未本机编译。 | 固定 p,m；MLE 一致性输入样本协方差依概率收敛、紧致性和识别性。没有当前增长维数下的 IC/PCA 统一速率或 POET 阈值精度矩阵链。 |
| [StatsMLlib 谱扰动](https://github.com/Lean-MoDS/StatsMLlib/blob/edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f/StatsMLlib/LinearAlgebra/Matrix/Perturbation.lean) | 已复用的特征值、谱投影、特征向量和奇异值扰动基础，项目编译并有四条传递公理审计。 | 基础工具是已有贡献；本工程不把它们计为首次结果。独立各向同性次高斯矩阵集中也不能直接替代相关残差与时间混合源链。 |
| [StatLean 因子协方差](https://github.com/StatLean/Stat-Lean/blob/e436d8a184421c2a0ed8db0b2688c6cd26a7f5a2/StatLean/StatisticalModels/FactorModels/Moments.lean) | 源码已有因子概率模型的协方差分解；本次使用锁定源码检索，先前实际声明核查见 `ECOSYSTEM-AUDIT.md`。 | 分解恒等式不是估计器的统一统计速率。 |
| [lean-CKSD 阈值界](https://github.com/bjbraams/lean-CKSD/blob/59a27796ceef96984fb25270a1fcc0e22d1a1eb7/CKSD/Nonparametric/CovarianceThresholding.lean) | 已有精确稀疏确定性 Schur/阈值算子误差界，先前完整源码审阅与副本保留。 | 给定条目误差后的确定性传递，不是从未知因子模型到真实残差的统计保证。 |
| [Prove2Me 阈值任务](https://prove2.me/missions/High-Dimensional_Statistics_V%3A_Thresholding-Based_Covariance_Estimation) | 2026-11-09 核查记录为相关精确稀疏任务报告 PROVED；实际证明下载需认证，未取得闭包。这是此前快照，当前未重新核验状态。 | 不能因公开模板有 `sorry` 就判断其解答未证明；也不能在未取得闭包前把它算作当前 POET 命题的重复实现。 |

AxiomMath 的 `Challenge/Basic.lean` 是命题模板；本次另读了 `Solution/Basic.lean` 的实际解答，避免把模板中的 `sorry` 误判成解答漏洞。其 comparator 配置列出六个待检定理、三个标准许可公理和 Nanoda 开关；这是配置与源码证据，不冒充本机执行成功记录。该项目的 README、模型、解答及 comparator 已保存到 `evidence/prior-art-PCE-*`。

## 检索范围与可复核记录

- 五个本地仓库：mathlib、StatsMLlib、StatLean、statlean4、statlib；精确提交在 `repository-lock.json`。本次对这些锁定源码再次检索 `POET|Mincheva|principal orthogonal`，无命中；不是对当前全球全部仓库无命中的断言。
- GitHub 公开 Lean 代码索引：`POET language:Lean` 返回 41 条（名称歧义项）；`Mincheva language:Lean` 返回 0 条；`"principal orthogonal" language:Lean` 返回 4 条；`"factor model" language:Lean` 返回 85 条。接口均报告 `incomplete_results=false`，已保存返回的路径和 URL 到 `evidence/poet-novelty-search-20261111.json`。索引的完整返回不代表全球穷尽，短语匹配也不代表整篇命题匹配。
- 因子模型查询找到上述 AxiomMath 与 lean-CKSD 相关工作，继续阅读实际定义、假设和结论，而没有只按标题排除。
- 这些查询不覆盖私有证明、未索引分支、所有 PR/Zulip、不同命名的实现或刚发布成果。没有把“未发现”升级为“确定不存在”。

## 能支持的成果定位

相对第一条直接稀疏协方差证明，新增核心理论有真实范围差异：`DenseBaselineSeparation.directSparseRate_diverges` 与完整模型的 `full_precision` 分别证明旧消失率条件失效、新逆估计依概率一致。未知因子恢复、选择和实际残差误差均由源条件推出，最终输入没有直接假设这些结论。

因此可称为“已有 POET 核心结果的完整 Lean 形式化，并在本次核查范围内未发现同一完整链”。不能称为新数学定理、两篇原创论文、数学史重大里程碑，或已确证的全球首次。若用于正式投稿，贡献应围绕准确规格、机器证明链、时间依赖下的源条件连接、可测估计器及可复核实例，并明确引用上述先行工作；本审计不保证发表。
