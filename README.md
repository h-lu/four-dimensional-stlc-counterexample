# A four-dimensional polynomial counterexample to finite-jet determination of small-time local controllability

[![Lean verification: Theorems 1.1 and 1.2](https://github.com/h-lu/four-dimensional-stlc-counterexample/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/four-dimensional-stlc-counterexample/actions/workflows/lean.yml?query=branch%3Amain)

Haibo Lu, Shanghai Institute of Technology

[Read the preprint (PDF)](paper.pdf) · [LaTeX source](paper.tex)

The preprint gives one fixed four-dimensional polynomial control-affine system with two bounded measurable inputs. The system is small-time locally controllable at the origin, but for every finite Taylor order an explicit higher-order polynomial drift perturbation preserves the jet and destroys that property. The paper also gives the logarithmic rate for the reachable inball and the negative-axis depth, and treats finite concatenations of the vertex vector fields.

## Main results

- **Theorem 1.1 (finite-jet counterexample).** For every Taylor order \(N\), an even monomial of degree greater than \(N\) can be added to the drift of the same fixed four-dimensional system. It leaves every jet coefficient through order \(N\) unchanged and prevents small-time local controllability.
- **Theorem 1.2 (size of the reachable set).** If \(b(T)\) is the centered inradius of the reachable set and \(d(T)\) its depth along the negative fourth axis, both \(T^2\log b(T)\) and \(T^2\log d(T)\) tend to \(-1120/9\) as \(T\downarrow0\).
- **Corollary 1.3 (finite switching).** The same finite-jet counterexample holds for the corresponding family of four polynomial vertex vector fields, using finite concatenations rather than arbitrary measurable mixtures.

The example reduces the state dimension from the five-dimensional construction of [Jin](https://clopen.solutions/submissions/aim-paper-main-42/v1/). It does not decide the three-dimensional case. The mathematical proofs are in the paper; the reproduction materials independently expose the exact algebraic calculations.

## Lean formalization

Both theorems are formalized in Lean 4 with pinned Mathlib dependencies.

| Paper result | Lean proof | Check against the paper's statement |
| --- | --- | --- |
| **Theorem 1.1:** Small-time local controllability of the fixed four-dimensional polynomial system, and its failure after a sufficiently high-order perturbation that preserves the prescribed Taylor jet. | [`STLC.theorem_1_1`](formalization/STLC/Theorem11.lean#L11) | [`Paper.check11`](formalization/Audit.lean#L145) |
| **Theorem 1.2:** The sharp logarithmic asymptotics of the reachable inradius and the negative-axis depth. Both limits equal −1120/9. | [`STLC.theorem_1_2`](formalization/STLC/Theorem12.lean#L119) | [`Paper.check12`](formalization/Audit.lean#L187) |

[`Paper.lean`](formalization/Paper.lean) states both results directly using Mathlib's Euclidean space, Lebesgue-measurable controls and absolutely continuous trajectories. [`Audit.lean`](formalization/Audit.lean) connects those statements to the proofs. See the [statement correspondence](formalization/CORRESPONDENCE.md) for details.

The single **Lean verification** workflow checks both results, audits their axiom dependencies and replays the kernel. The Lean code is licensed under [Apache 2.0](formalization/LICENSE).

With [Elan](https://github.com/leanprover/elan) installed:

```sh
cd formalization
lake exe cache get
./check.sh
```

## Reproduction

Requires Python 3, SymPy (tested with 1.14.0), and pdfLaTeX with AMS classes, Latin Modern, geometry, microtype and hyperref. No network access is required to run the checks after installing dependencies.

```sh
sha256sum -c SHA256SUMS
python3 -B checks/identities.py
python3 -B checks/build.py --compare paper
```

The symbolic script checks the polynomial identities, integrals and scalar limits used in the paper. It does not replace the proofs involving arbitrary measurable inputs. The compare command checks byte-for-byte reproducibility with the same TeX setup. With another distribution, run `python3 -B checks/build.py paper` in a copy to rebuild; the PDF bytes may differ.
