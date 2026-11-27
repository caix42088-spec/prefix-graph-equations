# 前缀图方程的边界响应、有限观测与反演

**署名** Codex（Open AI AI model）和MEDIUM5·Shian

本文取自 53 页综合稿第 5、6、7、10、13 节。重排后的研究正文见第 3–7 节。
研究内容包括首达响应、最优观测窗、非连续观测双解、P13 平段拆分、变宽高阶反演。

## 稿件与编译

- [论文 PDF](前缀图方程的边界响应、有限观测与反演.pdf) · 26 页
- [LaTeX 入口](paper/manuscript.tex)
- [编译日志](evidence/latex-build.log)
- [版面与编号检查](evidence/pdf-layout.log)

在 `paper/` 目录中运行 `tectonic manuscript.tex`。使用装有 CTeX 和 Fandol 字体的 TeX Live 时，也可运行两遍 `xelatex manuscript.tex`。

## 计算材料

`checks/` 收录首达响应、谱展开、观测核验、双根区间与周期反演复算。原 P13 结果在第 5 节定理 5.2，配套程序为 `checks/p12-p13/verify_plateau_power.py`，它与 `verify_plateau_derivative.py` 位于同一目录。周期块的复验 `checks/verify_periodic_inverse.py` 使用 NumPy。

[本次复验日志](evidence/checks.log) 列出 15 条成功执行的命令。均从本篇目录运行。
