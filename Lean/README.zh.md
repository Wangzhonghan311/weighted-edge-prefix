# 12G 加权边前缀偏差 · Lean 4 源码

先看 Original.lean 的 EdgePrefix.original。输入是两个端点函数和两个实权函数，输出是一份实数 ±1 签名。列号从 1 开始，闭区间包含两端。Spec.lean 中的机器规范用零起点半开区间，Main.lean 给出封闭证明。SparseMain.lean 给出任意实二稀疏列的前缀推论。所有原题结论均无需几何或算法假设。

## 本地复算

需要 Python 3.9+、Git、Lean 4.34.1、mathlib4 的 d13f23b723b8a846827a245b89c10fc7d3f11612 提交及其编译缓存。只读使用匹配的现成 mathlib4。在独立目录解压，执行

```sh
shasum -a 256 -c sources.sha256
export LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
export MATHLIB_DIR="/absolute/path/to/mathlib4"
python3 verify_stage3.py
```

若没有缓存，先在上述对应版本的 mathlib4 仓库执行以下命令，替换清单绝对路径。只需准备公开依赖，无需上传本项目文件。

```sh
lake exe cache get $(cat /absolute/path/to/mathlib-imports.txt)
```

脚本在空临时目录中编译全部本地源文件，审计本地公理声明和定理依赖，检查原始量词，运行 17 个故意破坏的对照。终端应以 PASS 结束。加 --replay 可用同一发行版的 leanchecker 将 FiveClaims 连同所有传递依赖在新环境中重放，耗时较长。它仍使用 Lean 自己的内核。允许的依赖仅有 propext、Classical.choice、Quot.sound。额外审计用的 run_cmd 只在独立验证文本中，未被证明文件导入。

本包仅含证明源码及复核工具。含历史条件引理和辅助审查模块。主证明经 TerminalClosed 和 RoundSampleClosed 实际给出两个前提，终点见 Main.lean。该证明是存在性结论。未提供多项式时间算法，未覆盖调度应用全文。

新增 FiveClaims.lean 在原 150 模块上逐项检查五条结论，含显式的单侧最小最大值及其与签名见证的等价定理。Lake 独立构建命令见 README.md。
