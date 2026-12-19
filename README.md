# A four-dimensional polynomial counterexample to finite-jet determination of small-time local controllability

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-3951a3)](#lean-formalization)
[![Lean verification](https://github.com/h-lu/four-dimensional-stlc-counterexample/actions/workflows/lean.yml/badge.svg?branch=lean-theorem-1.1)](https://github.com/h-lu/four-dimensional-stlc-counterexample/actions/workflows/lean.yml)

Haibo Lu, Shanghai Institute of Technology

[Read the preprint (PDF)](paper.pdf) · [LaTeX source](paper.tex)

The preprint gives one fixed four-dimensional polynomial control-affine system with two bounded measurable inputs. The system is small-time locally controllable at the origin, but for every finite Taylor order an explicit higher-order polynomial drift perturbation preserves the jet and destroys that property. The paper also gives the logarithmic rate for the reachable inball and the negative-axis depth, and treats finite concatenations of the vertex vector fields.

## Main results

- **Theorem 1.1 (finite-jet counterexample).** For every Taylor order \(N\), an even monomial of degree greater than \(N\) can be added to the drift of the same fixed four-dimensional system. It leaves every jet coefficient through order \(N\) unchanged and prevents small-time local controllability.
- **Theorem 1.2 (size of the reachable set).** If \(b(T)\) is the centered inradius of the reachable set and \(d(T)\) its depth along the negative fourth axis, both \(T^2\log b(T)\) and \(T^2\log d(T)\) tend to \(-1120/9\) as \(T\downarrow0\).
- **Corollary 1.3 (finite switching).** The same finite-jet counterexample holds for the corresponding family of four polynomial vertex vector fields, using finite concatenations rather than arbitrary measurable mixtures.

The example reduces the state dimension from the five-dimensional construction of [Jin](https://clopen.solutions/submissions/aim-paper-main-42/v1/). It does not decide the three-dimensional case. The mathematical proofs are in the paper; the reproduction materials independently expose the exact algebraic calculations.

## Lean formalization

[Theorem 1.1](paper.pdf) is formalized in Lean 4. The proof establishes
small-time local controllability of one fixed polynomial system on four
real coordinates for bounded measurable controls. It also proves that, for each
positive perturbation index, the reachable set of the perturbed system stays
in the half-section `z ≥ 0` whenever `x = 0` and the time budget is small
enough. Thus for every finite order, all the perturbations of the specified
sufficiently high even degree preserve the jets through that order but destroy
small-time local controllability.

- [Lean theorem](formalization/FourDimensionalSTLC/Thm1_1.lean) and [full paper quantifiers](formalization/VerifyPaperTheorem1_1.lean)
- [Statement correspondence](formalization/CORRESPONDENCE.md)
- [Tagged snapshot](https://github.com/h-lu/four-dimensional-stlc-counterexample/tree/lean-thm1.1-v1.0.0)

With [Elan](https://github.com/leanprover/elan) installed:

```sh
cd formalization
lake exe cache get
./check.sh
```

The check builds with pinned Lean and Mathlib, replays the kernel, checks for
proof placeholders, and audits dependencies against the three standard Lean
axioms. This release does **not** formalize the sharp rates in Theorem 1.2
or the finite-switching result in Corollary 1.3.

## Reproduction

Requires Python 3, SymPy (tested with 1.14.0), and pdfLaTeX with AMS classes, Latin Modern, geometry, microtype and hyperref. No network access is required to run the checks after installing dependencies.

```sh
sha256sum -c SHA256SUMS
python3 -B checks/identities.py
python3 -B checks/build.py --compare paper
```

The symbolic script checks the polynomial identities, integrals and scalar limits used in the paper. It does not replace the proofs involving arbitrary measurable inputs. The compare command checks byte-for-byte reproducibility with the same TeX setup. With another distribution, run `python3 -B checks/build.py paper` in a copy to rebuild; the PDF bytes may differ.
