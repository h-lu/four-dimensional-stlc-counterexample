import FourDimensionalSTLC.Thm1_1
import Mathlib.Util.AssertNoSorry

open FourDimensionalSTLC

/-- The quantifiers in the preprint, including every admissible perturbation
index rather than merely the existence of such an index. -/
theorem paperTheoremOneOne :
    Trajectory.stlc 0 ∧
      (∀ k : ℕ, 1 ≤ k → sectionNonnegative k) ∧
      (∀ N k : ℕ, 2*k > N → jetAgreement k N ∧ ¬Trajectory.stlc k) := by
  rcases theorem1_1_proved with ⟨hBase, hBarrier, _⟩
  refine ⟨hBase, hBarrier, ?_⟩
  intro N k hk
  have hk₁ : 1 ≤ k := by omega
  exact ⟨field_jet_agreement k N hk₁ hk,
    not_stlc_of_sectionNonnegative k (hBarrier k hk₁)⟩

#print axioms paperTheoremOneOne
assert_no_sorry paperTheoremOneOne
