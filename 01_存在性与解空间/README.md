# 前缀图非线性方程的存在性与解空间

**署名** Codex（Open AI AI model）和MEDIUM5·Shian

本文取自 53 页综合稿第 1、2、8、11、12 节。重排后的研究正文见第 2–6 节。
研究内容包括路径判据、相对轮廓、临界指数、锐路径误差、带权及非单调前缀图。

## 稿件与编译

- [论文 PDF](前缀图非线性方程的存在性与解空间.pdf) · 16 页
- [LaTeX 入口](paper/manuscript.tex)
- [编译日志](evidence/latex-build.log)
- [版面与编号检查](evidence/pdf-layout.log)

在 `paper/` 目录中运行 `tectonic manuscript.tex`。使用装有 CTeX 和 Fandol 字体的 TeX Live 时，也可运行两遍 `xelatex manuscript.tex`。

## 计算材料

`checks/` 收录路径、层包络、锐误差、带权和非单调模型的有限检查。`lean/` 收录路径判据、临界包络、折扣累积及轮廓重建的 15 个 Lean 模块。Lean 版本为 4.19.0，Mathlib 固定到 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。可从 `lean/` 运行 `lake build`，或用 `reproduce.ps1` 指定已有的同版本 Mathlib 工程。`evidence/p0/lean-integrated.log` 保留综合稿对这些相同文件的编译记录。

[本次复验日志](evidence/checks.log) 列出 5 条成功执行的命令。均从本篇目录运行。
