# 四维小时间局部可控性的两个 Lean 定理

对应 [预印本第 1 节](../paper.tex#L62) 的定理 1.1、1.2。两条定理都已证明，没有待补的数学假设。复核可从只依赖 mathlib 的 [Paper.lean](Paper.lean) 开始。该文件直接写矢量场、二维控制和坐标混合偏导。[Audit.lean](Audit.lean) 将两条证明移到这套声明上。

| 原文 | 证明入口，导入 `STLC` | 独立声明 | 独立核验入口，导入 `Audit` |
| --- | --- | --- | --- |
| [定理 1.1](../paper.tex#L108) | [`STLC.theorem_1_1`](STLC/Theorem11.lean#L11) | [`Paper.statement11`](Paper.lean#L70) | [`Paper.check11`](Audit.lean#L145) |
| [定理 1.2](../paper.tex#L134) | [`STLC.theorem_1_2`](STLC/Theorem12.lean#L119) | [`Paper.statement12`](Paper.lean#L79) | [`Paper.check12`](Audit.lean#L187) |

[`check.sh`](check.sh) · [外部检查文件](verification/Check.lean) · [源码校验表](verification/sources.sha256)

## 原文、约定与声明的对应

| `paper.tex` | Lean 中的对象与核对方法 |
| --- | --- |
| [63–74 行，状态、方程和时间](../paper.tex#L63) | [`Paper.E` 和 `Fields`](Paper.lean#L18) 取 `EuclideanSpace ℝ (Fin 4)`，坐标编号 0、1、2、3 依次为 $x,y,h,z$。三个场的编号是 0、1、2。[`endpoints F T`](Paper.lean#L52) 量化 $0\le\tau\le T$、$p(0)=0$、$p(\tau)=q$、$p$ 在 $[0,\tau]$ 上绝对连续。满足方程和输入约束均按此区间上的 Lebesgue 测度几乎处处理解。 |
| [69–74 行，控制和 STLC](../paper.tex#L69) | 控制是一个 `w : ℝ → ℝ × ℝ`，在 `volume.restrict (Icc 0 τ)` 下 `NullMeasurable`，即相对于完备化的测度可测。其值几乎处处落在固定的 `Icc (-1) 1 ×ˢ Icc (-1) 1`。函数写在整条实轴上，区间外没有可测性或控制值要求。区间端点构成零测集。[`stlc F`](Paper.lean#L61) 要求每个实数 $T>0$ 都有 $0\in\operatorname{int}\mathcal R_F(T)$。 |
| [76–83 行，Taylor 数据](../paper.tex#L76) | [`Paper.mixed` 和 `jets`](Paper.lean#L40) 对每个场、每个 $0\le n\le N$、每个坐标序列 `Fin n → Fin 4` 逐次对 $t\mapsto f(p+t e_i)$ 在零点求普通导数。重复和混合指标都允许，空序列表示函数值。这覆盖每个总阶不超过 $N$ 的多重指标，且包括每种求导顺序。[`mixed_eq`](Audit.lean#L101) 和 [`vector_jets`](Audit.lean#L130) 从坐标分量的高阶 Fréchet 导数严格推出这些等式。 |
| [85–106 行，固定系统和扰动](../paper.tex#L85) | [`Paper.X₀, X₁, X₂, X, Y`](Paper.lean#L24) 逐项列出论文的场。[`equations` 和 `perturbation`](Audit.lean#L61) 分别展开后得到 $(u,h,v,Q_u-x^2y^2)$ 和 $(u,h,v,Q_u-x^2y^2+x^{2k})$。其中 $q_+=2xh+y$、$q_-=2xh+4y$，权重为 $(1+u)/2$ 和 $(1-u)/2$。只在漂移的第四分量加 $x^{2k}$。 |
| [108–121 行，定理 1.1](../paper.tex#L108) | [`analytic_X, analytic_Y`](STLC/Jet.lean#L32) 证明漂移在零点消失以及各场处处实解析，因而满足原文在零点附近实解析的要求。[`controllable_X`](STLC/Lower.lean#L87) 对同一个 $X$ 给出 STLC。[`Peak.section_bound`](STLC/Peak.lean#L87) 给出整个 $x=0$ 截面的障碍。[`jet_Y`](STLC/Jet.lean#L69) 和 [`not_controllable_Y`](STLC/Peak.lean#L106) 给出任意 $2k>N$ 时的结论。 |
| [123–132 行，半径](../paper.tex#L123) | [`Paper.b, Paper.d`](Paper.lean#L64) 分别取实数上确界。前者要求 $r>0$ 且**整颗开球**可达，后者要求 $s\ge0$ 且 $(-s)e_z$ 可达。[`ball_iff`](Audit.lean#L123) 证明正半径的球内条件正是 $x^2+y^2+h^2+z^2<r^2$。[`b_eq, d_eq, radii`](Audit.lean#L170) 核实两个定义和 $0<b(T)\le d(T)$ 对任意 $T>0$ 成立。 |
| [134–140 行，定理 1.2](../paper.tex#L134) | [`rate_interval`](STLC/Theorem12.lean#L104) 同时给出两个量在任意开区间内的最终估计。两个 `Tendsto` 的源滤子都是 `𝓝[>] 0`，即 $T\downarrow0$，函数都是 $T^2$ 乘以自然对数 `Real.log`，目标都是实数 $-1120/9$ 的邻域滤子。 |

### 控制类别的两个转换

1. [`Paper.endpoints_eq`](Audit.lean#L76) 对任意三元组场 $F$ 和实数 $T$ 证明向量版与[坐标版](STLC/Model.lean#L69)的可达集相等。它把控制对投影成两个可测实分量，也把两个分量配回同一控制对。轨线、持续时间和端点逐一保留。绝对连续性和向量导数的双向转换由 [`coords_ac, coords_deriv`](Audit.lean#L19) 给出。
2. 对本题三角系统，[`reachable_iff`](STLC/Motion.lean#L71) 把可达性化为逐坐标的绝对连续运动和几乎处处满足的 `Step`。反向由 [`Motion.solves`](STLC/Motion.lean#L55) 取 $u=\operatorname{deriv}x$、$v=\operatorname{deriv}h$，证明其可测并满足原方程。这一步排除了只逐点选值却得不到可测控制的问题。

允许 $\tau=0$，也允许 $\tau=T$。下界证明构造了一些具体的分段轨线。截面障碍和上界对定义中的所有可测控制成立，不要求有限次切换、有限次变向或额外终端条件。

## 定理 1.1 的量词

- $X$ 是先定义好的常量，与 $N$、$k$ 和 $T$ 都无关。可达性和两个半径全程用同一个 $X$。
- 对每个自然数 $k\ge1$，先给出 $T_k>0$，再对**所有** $0<T\le T_k$ 证明 $\mathcal R_{Y_k}(T)\cap\{x=0\}\subseteq\{z\ge0\}$。终点的 $y,h$ 任意。任何以零为中心、半径 $r>0$ 的开球都含 $-(r/2)e_z$，故 $Y_k$ 不满足 STLC。
- 对每个 $N\in\mathbb N$ 和每个 $k\in\mathbb N$，若 $2k>N$，则 $Y_k$ 与 $X$ 截至 $N$ 阶的全部 Taylor 数据相同，并且 $Y_k$ 失去 STLC。这里包含 $N=0$。证明还把“每阶存在一个扰动”单列，见证为 $k=N+1$。没有对扰动次数设置公共上界。

## 两条定理共用的证明路线

以下给出与原文各节的关系和本实现选用的中间估计。验收对象为两个定理。没有逐字形式化各节的所有辅助命题，也未处理另列的有限切换推论。

### 原文第 2 节，负向位移和可达球

[Join](STLC/Join.lean) 和 [Curve](STLC/Curve.lean) 用实际积分构造第四分量，证明时间平移、初始高度平移和轨线拼接。按 $\theta$ 缩放 $y,h,v$ 时，高度变化缩放为 $\theta^2$，控制界在 $|\theta|\le1$ 时保留。

给定 $\ell>56/9$，对充分小的 $a>0$ 取
$$
 b_0=a e^{-\ell/a^2},\qquad S=a^6 e^{-5\ell/(2a^2)},\qquad
 R=S^2a^4=a^{16}e^{-5\ell/a^2}.
$$
[Profile](STLC/Profile.lean) 先沿 $x$ 轴到达 $b_0$，随后在 $b_0\le t\le a$ 使用
$$
 x=t,\qquad F=a^2\bigl(\log(t/b_0)-1+b_0/t\bigr),\qquad
 y=S\sqrt{a}\,F/\sqrt t .
$$
$F$ 与 $tF'$ 在 $b_0$ 都为零。由 $S\sqrt a=a^4b_0^2\sqrt{b_0}$ 控制加速度。[Outward](STLC/Outward.lean) 用导数支配实际代价的原函数估计去程。[Loop](STLC/Loop.lean#L104) 在 $x=a$ 用时 $2a^4$ 匹配转向速度，回程取 $y$ 正比于 $x^2$。两段负项合出 $1/2+1/7=9/14$。归一化后主项 $4\ell-9\ell^2/14<0$，显式误差由小 $a$ 吸收。所得回路用时 $2a+2a^4$ 且 $\Delta z\le -2R$。

[Bridge](STLC/Bridge.lean#L105) 以两段常加速度连接指定 $(y,h)$。[Cover](STLC/Cover.lean#L82) 还构造了 $x=0$ 的正向回路。取辅助时长 $a^2$，先计算末段把前三个坐标送到目标的高度代价，再在此前插入一个适当缩放的回路补齐第四坐标。两种符号所需时间均至多 $2a+8a^2$。这里的 $R$ 采用了与[原文回路引理](../paper.tex#L275)不同的多项式因子，取对数并乘 $T^2$ 后给出相同的锐常数。

[`lower_balls`](STLC/Lower.lean#L70) 对每个 $L>1120/9$ 先选 $\ell>56/9$ 和 $0<\alpha<1/2$ 使 $5\ell/\alpha^2<L$，再令 $a=\alpha T$。充分小的正 $T$ 同时满足时间预算和
$$
 B(0,R)\subseteq\mathcal R_X(T),\qquad
 T^2\log R\ \ge -16T/\alpha-5\ell/\alpha^2>-L.
$$
用[可达集的时间单调性](STLC/Model.lean#L102)即可得到每个 $T>0$ 时的内点结论。

### 原文第 3 节，扰动后的整个截面

[Weight](STLC/Weight.lean#L116) 对高度使用光滑修正 $z-xw(x)y^2$，其中 $w(x)=(4+\log(1+x^2 e^B))^{-1}$。在引理给出的范围内，除附加漂移外，其导数几乎处处至少为 $-2e^{-B}h^2$。[Calculus](STLC/Calculus.lean) 由绝对连续函数的微积分基本定理得到端点比较。

[Peak](STLC/Peak.lean#L34) 取实际轨线的峰值 $a=\max|x|$。若 $a=0$，直接用 $Q_u\ge0$，这也覆盖零时长。否则取 $B=1/(4a)$，两端 $x=0$ 使修正项消失。峰值时刻 $s$ 前的 $[s-a/2,s]$ 上有 $|x|\ge a/2$，附加漂移至少贡献 $(a/2)^{2k+1}$。由指数函数的幂级数界，取
$$
 K_k=(2k+1)!\,8^{2k+1},\qquad T_k=\min\{1/20,1/(2K_k)\}
$$
即可抵消至多 $2\tau^3 e^{-1/(4a)}$ 的损失。[Jet](STLC/Jet.lean#L41) 独立用乘积的高阶微分估计归纳证明 $x^m$ 在原点的所有 $n<m$ 阶导数均为零。

### 原文第 4 节，轴向深度上界和完整极限

[Scales](STLC/Scales.lean#L39) 选 $23<L<224/9$、$c>1/4$、$cL<p<56/9$，令 $\delta=e^{-L/T^2}$。所有对 $T$ 的小量条件均由 [`eventually_ready`](STLC/Scales.lean#L58) 证明最终成立。在符号为 $e=\pm1$ 的区间，记 $\xi=e x\ge\delta$，正侧取 $r=\tau-t$，负侧取 $r=t$。从 $x(0)=x(\tau)=0$ 和速度界得 $\xi\le r$ 且 $r+\xi\le T$。[Outer](STLC/Outer.lean#L137) 用
$$
 W=\frac9{56}(r+\xi)^2-\frac{(\xi)^2}2+
 \frac{T^2}{p+cT^2\log \xi}-\frac9{56}T^2
$$
修正高度为 $z-xWy^2$。它的导数至少为 $(1-1/(4c))Q_u$。

[Trace](STLC/Trace.lean#L141) 只估计切换修正项时可能造成损失的端点，即正侧的左端或负侧的右端。在该端点 $s$，要么 $|y(s)|\le 10^4\delta^2$，要么存在长度至少 $\delta/100$ 的子区间，其上两个 $|q_\pm|$ 都至少为 $|y(s)|/1000$。证明用 $h$ 的 Lipschitz 界比较两个短时间段的线性近似。[Excursion](STLC/Excursion.lean#L54) 将端点损失吸收到预留的平方项中，余项至多 $10^8\delta^5$。

[Upper](STLC/Upper.lean#L70) 只拆出达到 $|x|>T^4$ 的区间。这样的区间每次至少占用 $T^4/2$ 时间，故可按长度归纳，任意多次小幅过界统一由光滑修正控制。对每个 $0\le\tau\le T$ 且 $x(\tau)=0$ 的轨线得到
$$
 z(\tau)\ \ge -\,2\cdot10^8\,\delta^5/T^4 .
$$
于是 [`Sharp.upper_axis`](STLC/Theorem12.lean#L87) 对任意 $H>-1120/9$ 给出全部可达轴向深度的正上界 $u$，满足 $T^2\log u<H$。这里 $5\cdot224/9=20\cdot56/9=1120/9$。

[`radii_sandwich`](STLC/Theorem12.lean#L13) 显式证明两个上确界所需的非空性和有界性。若开球半径为 $r$，就用每个 $0\le s<r$ 的轴向点，避免假定球面点可达。另由 $\lvert y\rvert\le T^2$ 和 $Q_u\ge0$ 得到对任意正时间有效的粗界 $s\le T^7$。因此两个对数的自变量都严格为正。

最终对任意 $l<-1120/9<H$，有
$$
 l<T^2\log b(T)\le T^2\log d(T)<H
$$
在所有充分小的正 $T$ 上成立。由 `tendsto_order` 分别给出每个函数的上、下邻域条件，得到两个完整右极限。

## 实际使用的公开库接口

下列链接固定到本次构建的 mathlib 提交。各接口负责通用分析步骤，回路、截面障碍和锐上界的估计在本工程单独证明。

| 通用接口 | 本工程的用途 |
| --- | --- |
| [`NullMeasurable.aemeasurable`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/MeasureTheory/Measure/AEMeasurable.lean#L377) 和 [`aemeasurable_deriv`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/Analysis/Calculus/FDeriv/Measurable.lean#L412) | [拆分控制向量](Audit.lean#L76)和[从坐标导数恢复控制](STLC/Motion.lean#L55)。前者适用于这里的可数生成目标可测空间。 |
| [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225) | [端点增量比较](STLC/Calculus.lean#L48)，适用于只有几乎处处导数信息的绝对连续曲线。 |
| [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725) | [由区间积分构造高度](STLC/Curve.lean#L38)，在各光滑段内部使用被积函数的连续性。 |
| [`norm_iteratedFDeriv_mul_le`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/Analysis/Calculus/ContDiff/Bounds.lean#L275) | [单项式在原点的低阶导数消失](STLC/Jet.lean#L41)。 |
| [`iteratedFDeriv_succ_apply_left'`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean#L835) 和 [`ContinuousLinearMap.iteratedFDeriv_comp_left`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/Analysis/Calculus/ContDiff/Basic.lean#L255) | [逐阶坐标求导](Audit.lean#L101)和[对每个输出坐标进行投影](Audit.lean#L130)。可微性由已证的解析性提供。 |
| [`EuclideanSpace.norm_sq_eq`](https://github.com/leanprover-community/mathlib4/blob/10a27d43a0ba47a71bd183dd034a42b5af5b1d36/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L152) | [计算四维开球](Audit.lean#L123)的平方和表达式。 |
