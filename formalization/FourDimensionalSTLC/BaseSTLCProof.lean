import FourDimensionalSTLC.BaseReachability
import FourDimensionalSTLC.SteeringHeight

namespace FourDimensionalSTLC
open MeasureTheory Set Metric
noncomputable section

lemma base_stlc_proved : Trajectory.stlc 0 := by
  intro T hT
  let τ : ℝ := min T 1
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  have hτT : τ ≤ T := by
    exact min_le_left _ _
  have hτ1 : τ ≤ 1 := by
    exact min_le_right _ _
  let S : ℝ := τ / 2
  let Δ : ℝ := τ / 2
  have hS : 0 < S := by
    dsimp [S]
    linarith
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    linarith
  have hS1 : S ≤ 1 := by
    dsimp [S]
    linarith
  have hΔ1 : Δ ≤ 1 := by
    dsimp [Δ]
    linarith
  rcases vertical_interval_with_lipschitz hS hS1 with ⟨ρ, hρ, hvert⟩
  let r : ℝ := min (Δ^2 / 10) (min (ρ / 2) (ρ / (6000 * Δ)))
  have hr : 0 < r := by
    dsimp [r]
    have hden : 0 < 6000 * Δ := by positivity
    exact lt_min (by positivity) (lt_min (by positivity) (div_pos hρ hden))
  have hball : Metric.ball (0 : State) r ⊆ Trajectory.reachable 0 T := by
    intro p hp
    have hEp : ‖p‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hrA : r ≤ Δ^2 / 10 := min_le_left _ _
    have hrB : r ≤ ρ / 2 := by
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hrC : r ≤ ρ / (6000 * Δ) := by
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hE : ‖p‖ ≤ Δ^2 / 10 := le_trans hEp.le hrA
    have hE0 : 0 ≤ ‖p‖ := norm_nonneg _
    have hEΔ : ‖p‖ ≤ Δ := by
      have hsq : Δ^2 ≤ Δ := by nlinarith
      nlinarith
    have hE1 : ‖p‖ ≤ 1 := le_trans hEΔ hΔ1
    have hH := steering_height_abs_bound_of_norm hΔ hΔ1 hE
    let H : ℝ := ∫ s in (0 : ℝ)..Δ, steerIntegrand Δ p s
    have hH' : |H| ≤ 3000 * Δ * ‖p‖^2 := by
      simpa [H] using hH
    have hE2 : ‖p‖^2 ≤ ‖p‖ := by nlinarith
    have hmulE : Δ * ‖p‖^2 ≤ Δ * ‖p‖ :=
      mul_le_mul_of_nonneg_left hE2 hΔ.le
    have hDr : 3000 * Δ * r ≤ ρ / 2 := by
      have hden : 0 < 6000 * Δ := by positivity
      have hprod : r * (6000 * Δ) ≤ ρ := by
        exact (le_div_iff₀ hden).mp hrC
      nlinarith
    have hHrho : |H| ≤ ρ / 2 := by
      calc
        |H| ≤ 3000 * Δ * ‖p‖^2 := hH'
        _ ≤ 3000 * Δ * ‖p‖ := by nlinarith [hmulE]
        _ ≤ 3000 * Δ * r := by gcongr
        _ ≤ ρ / 2 := hDr
    have hpz : |z p| ≤ ‖p‖ := coord_abs_le_norm p 3
    have hpzrho : |z p| ≤ ρ / 2 := by
      exact le_trans hpz (le_trans hEp.le hrB)
    let ζ : ℝ := z p - H
    have hζ : |ζ| ≤ ρ := by
      calc
        |ζ| = |z p - H| := by rfl
        _ ≤ |z p| + |H| := abs_sub _ _
        _ ≤ ρ / 2 + ρ / 2 := add_le_add hpzrho hHrho
        _ = ρ := by ring
    rcases hvert ζ hζ with ⟨τg, hτg0, hτgS, γ, hγ, hLip⟩
    have hctrl := steering_controls_bound_of_norm hΔ hΔ1 hE
    let η := steeringAppendTrajectory hτg0 hΔ γ ζ p hγ hctrl.1 hctrl.2 hLip
    have htotal : τg + Δ ≤ T := by
      have hsum : τg + Δ ≤ τ := by
        have hτgS' : τg ≤ τ / 2 := by simpa [S] using hτgS
        dsimp [Δ]
        linarith
      exact hsum.trans hτT
    refine ⟨τg + Δ, ?_, htotal, η, ?_⟩
    · exact add_nonneg hτg0 hΔ.le
    · have hend := steeringAppendTrajectory_endpoint hτg0 hΔ γ ζ p hγ
        hctrl.1 hctrl.2 hLip
      rw [hend]
      funext i
      fin_cases i <;> simp [η, ζ, H, z]
  have hnhds : Trajectory.reachable 0 T ∈ nhds (0 : State) := by
    apply (Metric.mem_nhds_iff).2
    refine ⟨r, hr, ?_⟩
    intro q hq
    exact hball hq
  exact mem_interior_iff_mem_nhds.mpr hnhds

end
end FourDimensionalSTLC
