module

public import STLC.Jet
public import STLC.Peak
public import STLC.Lower

@[expose] public section

/-! Theorem 1.1. The system X is fixed before any quantification over jet orders. -/
noncomputable section
open Set

namespace STLC

theorem theorem_1_1 :
    analyticSystem X ∧ controllable X ∧
    (∀ k : ℕ, 1 ≤ k → analyticSystem (Y k) ∧
      ∃ Tₖ : ℝ, 0 < Tₖ ∧ ∀ T : ℝ, 0 < T → T ≤ Tₖ →
        reachable (Y k) T ∩ {p : State | p 0 = 0} ⊆ {p | 0 ≤ p 3}) ∧
    (∀ N k : ℕ, 2 * k > N → sameJet N (Y k) X ∧ ¬controllable (Y k)) ∧
    (∀ N : ℕ, ∃ k : ℕ, 1 ≤ k ∧ 2 * k > N ∧ analyticSystem (Y k) ∧
      sameJet N (Y k) X ∧ ¬controllable (Y k)) := by
  refine ⟨analytic_X, controllable_X, fun k hk => ⟨analytic_Y hk, Peak.section_bound k⟩,
    fun _ k h => ⟨jet_Y h, not_controllable_Y k⟩, ?_⟩
  intro N
  exact ⟨N + 1, by omega, by omega, analytic_Y (by omega), jet_Y (by omega),
    not_controllable_Y _⟩

end STLC
