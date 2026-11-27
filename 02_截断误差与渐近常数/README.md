# 前缀图方程的截断误差与锐渐近

**署名** Codex（Open AI AI model）和MEDIUM5·Shian

本文取自 53 页综合稿第 3、9 节。重排后的研究正文见第 3–4 节。
研究内容包括时域迭代与下标截断、首达展开、任意慢收敛、平方倍增模型的精确常数。

## 稿件与编译

- [论文 PDF](前缀图方程的截断误差与锐渐近.pdf) · 10 页
- [LaTeX 入口](paper/manuscript.tex)
- [编译日志](evidence/latex-build.log)
- [版面与编号检查](evidence/pdf-layout.log)

在 `paper/` 目录中运行 `tectonic manuscript.tex`。使用装有 CTeX 和 Fandol 字体的 TeX Live 时，也可运行两遍 `xelatex manuscript.tex`。

## 计算材料

`checks/square/` 收录有限截断直接包络、二倍对齐网格证书及梯形网格证书。`evidence/checks.log` 中记录的 `verify_dyadic.py` 与 `verify_trapezoid.py` 命令采用正文报告的网格设置。梯形网格的 Python 证书给出 0.2557412928268704 ≤ κ ≤ 0.2557412930998716。同方法的 Node.js 实现也已复跑，给出相交的严格区间。

[本次复验日志](evidence/checks.log) 列出 5 条成功执行的命令。均从本篇目录运行。
