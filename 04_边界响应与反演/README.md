# 前缀图方程的边界响应、有限观测与反演

**署名** Codex（Open AI AI model）和MEDIUM5·Shian

**版本** v1.1.0

本文取自 53 页综合稿第 5、6、7、10、13 节。重排后的研究正文见第 3–7 节。
研究内容包括首达响应、最优观测窗、非连续观测双解、P13 平段拆分、变宽高阶反演。
第 5.1 节新增归一化响应的对数周期渐近，以及平方、步宽四的两相位分离证书。

## 稿件与编译

- [论文 PDF](前缀图方程的边界响应、有限观测与反演.pdf) · 29 页
- [LaTeX 入口](paper/manuscript.tex)
- [编译日志](evidence/latex-build.log)
- [版面与编号检查](evidence/pdf-layout.log)

在 `paper/` 目录中运行 `tectonic manuscript.tex`。使用装有 CTeX 和 Fandol 字体的 TeX Live 时，也可运行两遍 `xelatex manuscript.tex`。

## 计算材料

`checks/` 收录首达响应、谱展开、观测核验、双根区间与周期反演复算。原 P13 结果及样例对应定理 5.2 和 `checks/p12-p13/verify_plateau_power.py`。周期块的复验 `checks/verify_periodic_inverse.py` 使用 NumPy。

推论 5.4 的[整数区间证书](checks/p12-p13/verify_phase_limit.py)仅需 Python 标准库，可从本篇目录运行 `python checks/p12-p13/verify_phase_limit.py`。

[本次复验日志](evidence/checks.log)列出 16 条成功执行的命令，均从本篇目录运行。
