# 双输入四维 STLC 论文的题面对应

核对版本为 Haibo Lu 的 [论文源码](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/6953e66695d086ca32c725e39c96f580ec72e622/paper.tex#L62-L140)及 [PDF 第 1–2 页](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/6953e66695d086ca32c725e39c96f580ec72e622/paper.pdf)，主仓提交为 `6953e66695d086ca32c725e39c96f580ec72e622`。本项目覆盖定理 1.1 和 1.2。有限切换推论 1.3 不在范围内。所有声明都针对同一双输入系统，另篇单输入论文与本项目无关。

## 两条完整声明的证明来源

| 论文 | 独立题面 | Solution 中的同名声明 | 原向量核对 | 原坐标证明 |
| --- | --- | --- | --- | --- |
| 1.1 | [`Paper.theorem_1_1`](Challenge.lean#L109-L117) | [`exact check11`](Solution.lean#L17-L25) | [`Paper.check11`](Audit.lean#L149-L172) | [`STLC.theorem_1_1`](STLC/Theorem11.lean#L15) |
| 1.2 | [`Paper.theorem_1_2`](Challenge.lean#L122-L125) | [`exact check12`](Solution.lean#L30-L33) | [`Paper.check12`](Audit.lean#L191-L194) | [`STLC.theorem_1_2`](STLC/Theorem12.lean#L123) |

[Paper.lean](Paper.lean#L74-L85) 保留主仓的 `statement11`、`statement12`。两端直接展开这两个命题的正文。Challenge 在本文件内给出所需定义，只显式导入 Mathlib。Solution 只导入 Audit，后者导入 Paper 和 STLC。两端各自编译，证明侧没有导入题面占位声明。[核对脚本](verification/alignment.py) 同时比对定义、完整命题正文、证明调用和 Comparator 目标。

## 系统、控制与可达性

| 原文位置 | Lean 对应与核对 |
| --- | --- |
| 第 63–74 行 | [`E`、`Fields`](Challenge.lean#L32-L40) 采用 `EuclideanSpace ℝ (Fin 4)`，按 0、1、2、3 排列 $x,y,h,z$。三元组场按漂移、第一控制场、第二控制场排列。 |
| 第 63–74 行 | [`endpoints F T`](Challenge.lean#L80-L90) 先选实数 $0\leq\tau\leq T$，允许两个端点。再选绝对连续的向量轨线 $p$ 和控制对 $w=(u,v)$，要求 $p(0)=0$、$p(\tau)=q$。控制对在限制到 $[0,\tau]$ 的 Lebesgue 测度下 `NullMeasurable`，即对完备化可测。固定值域约束和向量微分方程都几乎处处成立。区间外不加约束。 |
| 第 70–74 行 | [`stlc F`](Challenge.lean#L92-L94) 对每个正实数 $T$ 要求原点在可达集内部。控制界恒为 1，不随 $T$ 变化。 |
| 式 (1.2)–(1.3) | [`qPlus`、`qMinus` 及三个场](Challenge.lean#L42-L57) 逐项给出 $2xh+y$、$2xh+4y$ 及 $X_0,X_1,X_2$。[原有展开等式](Audit.lean#L65-L70) 的前三分量是 $(u,h,v)$，第四分量是 $((1+u)/2)q_+^2+((1-u)/2)q_-^2-x^2y^2$。 |
| 式 (1.4) | [`Y k`](Challenge.lean#L58-L60) 保留两个控制场，仅向漂移加入 $x^{2k}e_z$。[原有扰动等式](Audit.lean#L72-L78) 核对符号、系数和坐标。基系统单独记作 $X$，不使用 $Y(0)$ 表示它。 |

[`Paper.endpoints_eq`](Audit.lean#L80-L93) 对任意三元组和时间预算证明向量版与坐标版可达集相等。双向转换保留时长、轨线、控制值和终点。[绝对连续性和导数的坐标转换](Audit.lean#L23-L42) 以及 [`fields_X`、`fields_Y`](Audit.lean#L52-L63) 连接两个表述。原有 [`Motion.solves` 和 `reachable_iff`](STLC/Motion.lean#L59-L88) 在需要时以导数恢复可测控制。这里没有增加光滑控制、有限段控制或其他终端约束。

## 定理 1.1 的量词

1. 先定义固定的 $X$，再量化 $N,k,T$。[`analytic`](Challenge.lean#L62-L64) 包括零输入时漂移在原点消失、三个场在每点实解析。多项式系统满足这一较原文局部解析性更强的结论。[`controllable_X`](STLC/Lower.lean#L91-L96) 给出每个 $T>0$ 的内点结论。
2. 对每个整数 $k\geq1$，先给出 $T_k>0$，再对**全部** $0<T\leq T_k$ 证明式 (1.5) 的包含关系。[`Peak.section_bound`](STLC/Peak.lean#L91-L106) 只限制终点 $x=0$，保留 $y,h$ 任意。[`not_controllable_Y`](STLC/Peak.lean#L110-L120) 以任意正半径球中的负轴点排除 STLC。
3. 取任意 $N,k\in\mathbb N$ 且 $2k>N$，同时得到式 (1.1) 的等式和 STLC 失败。$N=0$ 包含在内，$2k>N$ 已蕴含 $k\geq1$。[`mixed`、`jets`](Challenge.lean#L66-L78) 逐个量化三个场、所有 $0\leq n\leq N$ 和每条长度为 $n$ 的坐标序列。空序列给函数值，重复指标和任意混合顺序都允许。[`jet_Y`](STLC/Jet.lean#L73) 给出各分量高阶 Fréchet 导数的等式，[`mixed_eq`](Audit.lean#L105) 和 [`vector_jets`](Audit.lean#L134) 把它们传到向量坐标偏导。
4. 原证明还单列每个 $N$ 的存在性结论，见证为 $k=N+1$。上面的全称结论与存在性结论同时进入比较，扰动次数无公共上限。

## 定理 1.2 的两个极限

[式 (1.6) 的两个上确界](Challenge.lean#L96-L102) 都使用基系统 $X$。$b(T)$ 要求 $r>0$ 且以零为中心的整个欧氏开球可达。$d(T)$ 要求 $s\geq0$ 且 $-s e_z$ 可达。[`ball_iff`](Audit.lean#L127-L132) 核实开球由四坐标平方和严格小于 $r^2$ 给出。[`b_eq`、`d_eq`、`radii`](Audit.lean#L174-L189) 核实半径定义和每个 $T>0$ 时的 $0<b(T)\leq d(T)$。[`radii_sandwich`](STLC/Theorem12.lean#L17-L40) 处理上确界所需的非空和上界条件，无须假设达到上确界。

[式 (1.7)](Challenge.lean#L122-L125) 是两个 `Tendsto` 的合取。源滤子均为 `𝓝[>] 0`，即从正时间趋于零。两项分别为 $T^2\log b(T)$ 和 $T^2\log d(T)$，均使用自然对数，目标均为实数 $-1120/9$。[`lower_balls`](STLC/Lower.lean#L74) 和 [`Sharp.upper_axis`](STLC/Theorem12.lean#L91) 提供原来的两端估计，[`rate_interval`](STLC/Theorem12.lean#L108) 同时夹住两项。两个完整极限均由原定理给出。

## 本次迁移的边界

原 Lean 证明有些中间估计与论文采用的形式不同，详见原仓的[对应表](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/6953e66695d086ca32c725e39c96f580ec72e622/formalization/CORRESPONDENCE.md)。本次保留这些既有论证。25 个实质模块的差异可以机械逆转为公开源码，唯一涉及 tactic 文本的是 [`Lip.shift`](STLC/Join.lean#L46-L54) 行末不再起作用的 `<;> try rfl`。未引入新的引理假设、计算公理或数学证明。两个额外审计程序单独适配新模块系统。详见 [VERIFICATION.md](VERIFICATION.md)。
