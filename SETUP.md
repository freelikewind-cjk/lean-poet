# 本地使用与复验

此工程使用工作区内的便携版 Lean 4.35.0，无需修改系统 PATH。源文件在 `outputs/lean-poet`，依赖与工具在同一聊天目录的 `work`。只复制 `outputs/lean-poet` 不能离线重建；这是有意使用本地源码依赖的研究工作区。

在本文件所在目录打开 PowerShell，执行：

```powershell
.\Verify.ps1 -IncludeStats
```

脚本核对源码提交和工具链，编译项目，检查原 POET、组合和动态模型的证明。日志写入 `evidence/`。审计允许的基础公理为 `propext`、`Classical.choice`、`Quot.sound`。加上 `-IncludeStats` 会再审计 StatsMLlib 的 4 个谱扰动定理。[12 月 1 日发布复核的范围和结果](evidence/2026-12-01-publication-checks.json)

若需交互运行 Lean：

```powershell
$env:PATH=(Resolve-Path '..\..\work\tools\lean-4.35.0-windows\bin').Path+';'+$env:PATH
lake env lean Audit/CoreProbe.lean
```

该 PATH 变更只作用于当前终端。VS Code 的 Lean 扩展是额外的编辑器功能，本次验收使用实际的 `lake`/`lean` 命令行，没有把安装编译器等同于配置好编辑器。

## 环境来源

- 编译器：[Lean v4.35.0 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.35.0)，Windows x86_64 ZIP。
- ZIP 长度 902262322 字节；官方 SHA-256 与实测一致：`5fc033e93e1a7bc59c5ebf311103d2c9cd18d4b3eddda4ffa3414e8adb0ef79e`。
- 解压目录：`../../work/tools/lean-4.35.0-windows`。
- Mathlib、StatsMLlib 的提交、传递依赖及其他候选库的版本见 `repository-lock.json`；这两个主项目依赖使用同一 Lean 4.35.0 和同一 Mathlib 提交，不混装不同工具链的统计库。
- Mathlib 缓存位置：`../../work/tools/mathlib-cache`。`.lake/packages` 使用 Windows 目录联接复用锁定依赖；它不进入 Git。

## 在另一台机器重建

保持 `outputs/lean-poet`、`work/repos/mathlib` 和 `work/repos/StatsMLlib` 的相对结构；按锁文件克隆这两个依赖，checkout 对应完整提交，保留它们随提交提供的 `lake-manifest.json`。安装同版 Lean；从已锁定的 manifest 获取依赖，并按需运行 `lake exe cache get`，主工程运行 `lake build`。首次统计构建可先在 Mathlib 仓库获取相应 `Mathlib.Probability.Moments` 等导入模块的缓存；把 StatsMLlib 模块名直接交给 Mathlib 缓存工具不能代替这一依赖获取。

不要运行无参数的 `lake update`：它会重新解析所有依赖，其中的 main/master 分支可能已移动，导致传递依赖偏离本次锁定版本。若显式升级依赖，应当作为独立变更重新生成锁文件并重新审计。也不要把其他库的工具链直接提升到 4.35.0 后宣称其原版本已验证。

本次网络排查按用户要求先比较代理和直连：HTML 直连成功，二进制代理分段更快。仅调整相应下载进程，没有修改系统代理。

## 从 GitHub 获取固定版本

先安装 `lean-toolchain` 指定的 Lean 4.35.0（例如通过 elan），然后在一个新的空目录中执行下列命令。Git、Lean 和 Lake 应在 PATH 中。

```sh
mkdir outputs work
git clone https://github.com/freelikewind-cjk/lean-poet.git outputs/lean-poet
mkdir work/repos
git clone https://github.com/leanprover-community/mathlib4.git work/repos/mathlib
git -C work/repos/mathlib checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
git clone https://github.com/Lean-MoDS/StatsMLlib.git work/repos/StatsMLlib
git -C work/repos/StatsMLlib checkout edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f
cd work/repos/mathlib
lake exe cache get
cd ../../../outputs/lean-poet
lake build
lake env lean -DautoImplicit=false Audit/FullPrecision.lean
lake env lean -DautoImplicit=false Audit/TernarySource.lean
lake env lean -DautoImplicit=false Audit/Portfolio.lean
lake env lean -DautoImplicit=false Audit/FixedExposurePortfolio.lean
lake env lean -DautoImplicit=false Audit/DynamicTheorems.lean
lake env lean -DautoImplicit=false Audit/GoldbergDispersion.lean
lake env lean -DautoImplicit=false Audit/EndogenousSpot.lean
lake env lean -DautoImplicit=false Audit/ScreenedSharpe.lean
```

以上是源码获取、构建及关键审计命令。完整 `Verify.ps1 -IncludeStats` 仍按上文要求使用 `work/tools/lean-4.35.0-windows/bin` 的 Windows 便携工具链。记录中的历史哈希和计数对应此前实际验收，不表示这份公开快照已在新的机器上重建。
