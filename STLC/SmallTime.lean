module

public import STLC.Model

@[expose] public section

/-! Right limits at zero and an elementary bound on the natural logarithm. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace STLC

lemma right_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

lemma right_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma right_mul {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => α * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using right_zero.const_mul α
  · filter_upwards [right_pos] with t ht
    exact mul_pos hα ht

lemma log_floor {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ log x := by
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / x)
  rw [one_div, log_inv] at hh
  rw [one_div]
  linarith

end STLC
