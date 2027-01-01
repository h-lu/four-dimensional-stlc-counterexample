module

public import Audit

public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Paper

/-- Theorem 1.1. The fixed analytic system is small-time locally controllable
at zero. Each k ≥ 1 gives a short-time obstruction on the entire x = 0
section. For every order N, every k with 2k > N preserves all derivatives
through order N and destroys controllability. The last clause also records
existence at every order, including zero. -/
theorem theorem_1_1 :
  analytic X ∧ stlc X ∧
  (∀ k : ℕ, 1 ≤ k → analytic (Y k) ∧
    ∃ Tₖ : ℝ, 0 < Tₖ ∧ ∀ T : ℝ, 0 < T → T ≤ Tₖ →
      endpoints (Y k) T ∩ {p : E | p 0 = 0} ⊆ {p | 0 ≤ p 3}) ∧
  (∀ N k : ℕ, 2 * k > N → jets N (Y k) X ∧ ¬stlc (Y k)) ∧
  (∀ N : ℕ, ∃ k : ℕ, 1 ≤ k ∧ 2 * k > N ∧ analytic (Y k) ∧
    jets N (Y k) X ∧ ¬stlc (Y k)) := by
  exact check11

/-- Theorem 1.2. For the base system both the centered inradius and
the depth along the negative fourth axis have the same sharp logarithmic
limit, with T tending to zero through positive values. -/
theorem theorem_1_2 :
  Tendsto (fun T : ℝ => T ^ 2 * Real.log (b T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) ∧
  Tendsto (fun T : ℝ => T ^ 2 * Real.log (d T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) := by
  exact check12

end Paper
