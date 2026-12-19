# Theorem 1.1: statement correspondence

| Preprint | Lean |
| --- | --- |
| Fixed polynomial vector fields on four real coordinates | `State := Fin 4 → ℝ`, `field 0`, and `rhs 0` in `Defs.lean` and `Statement.lean` |
| Two inputs in `[-1,1]`, measurable, with Carathéodory trajectories | `admissible` and coordinatewise absolutely continuous `Trajectory`, with the differential equation imposed almost everywhere |
| Small-time local controllability of the fixed base system | `base_stlc_proved`: for every positive time budget the origin is interior to the reachable set, in the usual topology of the four real coordinates |
| Nonnegativity on the whole section `x=0` for each perturbation `x^(2k)e_z`, for sufficiently small positive time | `section_nonnegative_all` |
| Every `N,k` with `2*k>N`: matching derivatives through order `N` for each vector field and loss of STLC | `paperTheoremOneOne` in `VerifyPaperTheorem1_1.lean`, by `field_jet_agreement` and `not_stlc_of_sectionNonnegative` |

The compiled project entry point is `FourDimensionalSTLC.theorem1_1_proved`, and the independent verification file spells out the universal quantifier in the paper. The finite-dimensional product norm used in Lean induces the same interior as the Euclidean norm. This topological equivalence suffices for Theorem 1.1. Theorem 1.2 (sharp logarithmic rates) and Corollary 1.3 (finite switching) are outside this release.

The source snapshot that passed independent clean rebuilding has 7,739 lines across 27 Lean files, excluding Mathlib. This release also contains the short full-quantifier verification file and the CI runner. The proof entry points use only `propext`, `Classical.choice`, and `Quot.sound`.
