# Finite jets and reachable balls in four dimensions

This Lean 4 project packages the existing proofs of Theorems 1.1 and 1.2 in Haibo Lu’s [two-input STLC paper](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/6953e66695d086ca32c725e39c96f580ec72e622/paper.pdf). Both the paper and the [joint Lean development](https://github.com/h-lu/four-dimensional-stlc-counterexample/tree/6953e66695d086ca32c725e39c96f580ec72e622/formalization) are pinned to the same public commit.

## The two claims

How much can a finite list of derivatives tell us about the states a controlled system can reach in a very short time? The example fixes a single polynomial system on Euclidean four-space. With coordinates $(x,y,h,z)$ put $q_+=2xh+y$, $q_-=2xh+4y$. The equations are

$$
\dot x=u,\qquad \dot y=h,\qquad \dot h=v,\qquad
\dot z=\frac{1+u}{2}q_+^2+\frac{1-u}{2}q_-^2-x^2y^2.
$$

Start at zero. A time budget $T$ allows any duration $0\leq\tau\leq T$. The trajectory is absolutely continuous. The control pair is Lebesgue measurable on that interval, takes values in the fixed square $[-1,1]^2$ almost everywhere and satisfies the equations with the trajectory almost everywhere.

**Theorem 1.1.** Every positive time budget gives a reachable neighborhood of zero. Adding $x^{2k}$ only to the fourth drift coordinate changes this for each integer $k\geq 1$. There is a $T_k>0$ such that every reachable endpoint with $x=0$ has $z\geq 0$ whenever $0<T\leq T_k$. For every integer $N\geq 0$ and **every** $k$ with $2k>N$, the three fields retain all their derivatives at zero through order $N$, yet small-time local controllability fails. The Lean statement also records analyticity, equilibrium and a witness at each order.

**Theorem 1.2.** For the same base system, let $b(T)$ be the supremum of positive radii of open Euclidean balls centered at zero contained in the reachable set. Let $d(T)$ be the supremum of nonnegative depths $s$ with $-s e_z$ reachable. The two right-hand limits are

$$
\lim_{T\downarrow 0} T^2\log b(T)
=\lim_{T\downarrow 0} T^2\log d(T)=-\frac{1120}{9}.
$$

Thus the example also quantifies how rapidly the guaranteed neighborhood shrinks. The claims concern measurable two-input controls. Corollary 1.3 on finite switching and other systems are outside the scope.

## Reading and checking the proofs

| Result | Comparator target | Published vector check | Published proof |
| --- | --- | --- | --- |
| 1.1 | [`Paper.theorem_1_1`](Solution.lean#L17) | [`Paper.check11`](Audit.lean#L149) | [`STLC.theorem_1_1`](STLC/Theorem11.lean#L15) |
| 1.2 | [`Paper.theorem_1_2`](Solution.lean#L30) | [`Paper.check12`](Audit.lean#L191) | [`STLC.theorem_1_2`](STLC/Theorem12.lean#L123) |

[Challenge.lean](Challenge.lean) uses only Mathlib imports. Its two intentional theorem holes serve as the comparison interface. [Solution.lean](Solution.lean) imports [Audit.lean](Audit.lean) and applies the existing checks directly. Both types are written out in both modules. Import only `Solution` to use the results. The sole [Comparator configuration](comparator.json) selects both theorems together and permits precisely `propext`, `Quot.sound` and `Classical.choice`.

With Elan, Python 3.11 or newer, Bash and GNU coreutils, run from this directory.

```sh
lake exe cache get
./check.sh
lake comparator --config comparator.json
```

The Comparator command needs Linux with working Bubblewrap isolation. [VERIFICATION.md](VERIFICATION.md) explains the separate export, kernel and independent replay checks. [SEMANTIC.md](SEMANTIC.md) maps equations, definitions, hypotheses and quantifiers to Lean.

## Provenance and scope

The full proof sources are included. The port reuses the [earlier 1.1 package](https://github.com/h-lu/four-dimensional-stlc-palomar/tree/694312c2aa9bd99a387e7d20326bd5344886e262) as a reference for module visibility and pinned dependencies. That package has a different proof development and covers only the first theorem. This distribution preserves the joint release’s vector formulation and both proofs. No new mathematical result or priority is claimed.

Haibo Lu is the author and responsible maintainer. The paper discloses AI assistance. OpenAI Codex prepared this compatibility port and performed local checks. [formalization.yaml](formalization.yaml) records the available production history and limits of review. There is no claim of external peer review or Palomar registration.

The original software and Lean code are distributed under [Apache-2.0](LICENSE). The [scope notice](LICENSE-SCOPE.md) preserves the terms of the paper, third-party material and dependencies. This source distribution contains no copy of the manuscript.
