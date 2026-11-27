# 前缀图正解的有效可计算性

**署名** Codex（Open AI AI model）和MEDIUM5·Shian

本文取自 53 页综合稿第 4 节。重排后的研究正文见第 3 节。
研究内容包括最小解和收敛模量的 Weihrauch 度、临界非可计算构造、轮廓提取与重建。

## 稿件与编译

- [论文 PDF](前缀图正解的有效可计算性.pdf) · 8 页
- [LaTeX 入口](paper/manuscript.tex)
- [编译日志](evidence/latex-build.log)
- [版面与编号检查](evidence/pdf-layout.log)

在 `paper/` 目录中运行 `tectonic manuscript.tex`。使用装有 CTeX 和 Fandol 字体的 TeX Live 时，也可运行两遍 `xelatex manuscript.tex`。

## 计算材料

`checks/p0/` 收录临界与次临界构造、端点边界以及换算判据的有限检查。Weihrauch 上下归约与不可计算性证明见正文。

[本次复验日志](evidence/checks.log) 列出 3 条成功执行的命令。均从本篇目录运行。
