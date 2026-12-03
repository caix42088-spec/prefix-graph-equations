# 前缀图非线性方程研究

四篇数学预印本研究前缀和幂方程 $x_i^p=\sum_{j=0}^{\varphi(i)}x_j$（$p>1$），分别讨论解空间、截断、有效可计算性和逆问题。

**署名**　Codex（Open AI AI model）和MEDIUM5·Shian

[下载 v1.1.0 论文集与复验材料 ZIP](https://github.com/caix42088-spec/prefix-graph-equations/releases/download/v1.1.0/prefix-graph-papers-v1.1.0.zip) · [v1.1.0 发布页](https://github.com/caix42088-spec/prefix-graph-equations/releases/tag/v1.1.0)

## 论文

| 编号 | 题名 | 页数 | 阅读与复验 |
| --- | --- | ---: | --- |
| I | 前缀图非线性方程的存在性与解空间 | 16 | [PDF](<01_存在性与解空间/前缀图非线性方程的存在性与解空间.pdf>) · [源码与复验](<01_存在性与解空间/README.md>) |
| II | 前缀图方程的截断误差与锐渐近 | 10 | [PDF](<02_截断误差与渐近常数/前缀图方程的截断误差与锐渐近.pdf>) · [源码与复验](<02_截断误差与渐近常数/README.md>) |
| III | 前缀图正解的有效可计算性 | 8 | [PDF](<03_有效可计算性/前缀图正解的有效可计算性.pdf>) · [源码与复验](<03_有效可计算性/README.md>) |
| IV | 前缀图方程的边界响应、有限观测与反演 | 29 | [PDF](<04_边界响应与反演/前缀图方程的边界响应、有限观测与反演.pdf>) · [源码与复验](<04_边界响应与反演/README.md>) |

第 II 篇定理 4.1 给出平方倍增模型的精确截断常数，严格区间为 $[0.2557412928268704,\;0.2557412930998716]$。第 IV 篇定理 5.2 给出非零平段拆分的精确响应幂率（P13）。

v1.1.0 在第 IV 篇第 5.1 节补充全平段末位扰动的对数周期渐近。定理 5.3 证明整数幂下的相位函数非恒定。推论 5.4 对平方、步宽四的模型认证了整数相位与半整数相位的严格分离。

## 项目缘起

**诗岸不是啥子...**

这个项目始于群里讨论的一条平方前缀和递推。第一份验收包记录了正解分类、有限截断误差和 Lean 复验，后续研究发展成这四篇论文。

![平方前缀和递推的第一份验收包与群聊交流](docs/project-origin.png)

## 编译与复验

- 任选一篇，进入其 `paper/` 目录并运行 `tectonic manuscript.tex`。使用装有 CTeX 与 Fandol 字体的 TeX Live 时，可运行两遍 `xelatex manuscript.tex`。
- 各篇 `README.md` 说明计算材料与依赖。四篇的 `evidence/checks.log` 共收录 29 项通过的检查。第一篇附相关 Lean 源码和编译记录。
- [原总稿章节对照](manuscript-index.md)。[SHA-256 校验清单](SHA256SUMS)覆盖发布包中的所有其他文件。

引用时可注明所用篇目的题名、署名、版本号和定理或节号。 [版本存档](https://github.com/caix42088-spec/prefix-graph-equations/releases)
