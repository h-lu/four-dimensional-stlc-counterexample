import FourDimensionalSTLC.SteeringBounds

namespace FourDimensionalSTLC
open MeasureTheory Set Metric
noncomputable section

lemma steering_integrand_abs_bound_of_norm {Δ : ℝ} {ξ : State} {t : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : ‖ξ‖ ≤ Δ^2 / 10)
    (ht : t ∈ Icc (0 : ℝ) Δ) :
    |steerIntegrand Δ ξ t| ≤ 3000 * ‖ξ‖^2 := by
  have hE0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hEΔ : ‖ξ‖ ≤ Δ := by
    have hsq : Δ^2 ≤ Δ := by nlinarith
    nlinarith
  have hE1 : ‖ξ‖ ≤ 1 := le_trans hEΔ hΔ1
  have hctrl := steering_controls_bound_of_norm hΔ hΔ1 hE
  have hU : |steerU Δ ξ| ≤ 1 := hctrl.1
  have hcoord := steering_coordinate_bounds_of_norm hΔ hΔ1 hE ht
  have hx : |steerX Δ ξ t| ≤ ‖ξ‖ := hcoord.1
  have hy : |steerY Δ ξ t| ≤ 6 * ‖ξ‖ := hcoord.2.1
  have hh : |steerH Δ ξ t| ≤ 10 * ‖ξ‖ / Δ := hcoord.2.2
  have hqplus : |qPlus (steerState Δ ξ t)| ≤ 26 * ‖ξ‖ := by
    rw [qPlus]
    calc
      |2 * steerX Δ ξ t * steerH Δ ξ t + steerY Δ ξ t| ≤
          2 * |steerX Δ ξ t| * |steerH Δ ξ t| + |steerY Δ ξ t| := by
        exact (abs_add_le _ _).trans_eq (by simp [abs_mul])
      _ ≤ 2 * ‖ξ‖ * (10 * ‖ξ‖ / Δ) + 6 * ‖ξ‖ := by gcongr
      _ ≤ 26 * ‖ξ‖ := by
        have hdiv : ‖ξ‖ / Δ ≤ 1 := by
          apply (div_le_iff₀ hΔ).2
          simpa using hEΔ
        have hmul : ‖ξ‖ * ‖ξ‖ / Δ ≤ ‖ξ‖ := by
          calc
            ‖ξ‖ * ‖ξ‖ / Δ = ‖ξ‖ * (‖ξ‖ / Δ) := by ring
            _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hdiv hE0
            _ = ‖ξ‖ := by ring
        have hmul' : 2 * ‖ξ‖ * (10 * ‖ξ‖ / Δ) = 20 * (‖ξ‖ * ‖ξ‖ / Δ) := by ring
        rw [hmul']
        nlinarith [hmul]
  have hqminus : |qMinus (steerState Δ ξ t)| ≤ 44 * ‖ξ‖ := by
    rw [qMinus]
    calc
      |2 * steerX Δ ξ t * steerH Δ ξ t + 4 * steerY Δ ξ t| ≤
          2 * |steerX Δ ξ t| * |steerH Δ ξ t| + 4 * |steerY Δ ξ t| := by
        exact (abs_add_le _ _).trans_eq (by simp [abs_mul])
      _ ≤ 2 * ‖ξ‖ * (10 * ‖ξ‖ / Δ) + 4 * (6 * ‖ξ‖) := by gcongr
      _ ≤ 44 * ‖ξ‖ := by
        have hdiv : ‖ξ‖ / Δ ≤ 1 := by
          apply (div_le_iff₀ hΔ).2
          simpa using hEΔ
        have hmul : ‖ξ‖ * ‖ξ‖ / Δ ≤ ‖ξ‖ := by
          calc
            ‖ξ‖ * ‖ξ‖ / Δ = ‖ξ‖ * (‖ξ‖ / Δ) := by ring
            _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hdiv hE0
            _ = ‖ξ‖ := by ring
        have hmul' : 2 * ‖ξ‖ * (10 * ‖ξ‖ / Δ) = 20 * (‖ξ‖ * ‖ξ‖ / Δ) := by ring
        rw [hmul']
        nlinarith [hmul]
  have hqp2 : (qPlus (steerState Δ ξ t))^2 ≤ (26 * ‖ξ‖)^2 := by
    apply (sq_le_sq).2
    simpa [abs_of_nonneg (by positivity : 0 ≤ (26 : ℝ) * ‖ξ‖)] using hqplus
  have hqm2 : (qMinus (steerState Δ ξ t))^2 ≤ (44 * ‖ξ‖)^2 := by
    apply (sq_le_sq).2
    simpa [abs_of_nonneg (by positivity : 0 ≤ (44 : ℝ) * ‖ξ‖)] using hqminus
  have hcost0 : 0 ≤ squareCost (steerU Δ ξ) (steerState Δ ξ t) := by
    dsimp [squareCost]
    have hp : 0 ≤ (1 + steerU Δ ξ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_le.mp hU |>.1]
    have hm : 0 ≤ (1 - steerU Δ ξ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_le.mp hU |>.2]
    positivity
  have hcost : squareCost (steerU Δ ξ) (steerState Δ ξ t) ≤
      2612 * ‖ξ‖^2 := by
    dsimp [squareCost]
    have hp : 0 ≤ (1 + steerU Δ ξ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_le.mp hU |>.1]
    have hm : 0 ≤ (1 - steerU Δ ξ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_le.mp hU |>.2]
    have hple : (1 + steerU Δ ξ) / 2 ≤ 1 := by linarith [abs_le.mp hU |>.2]
    have hmle : (1 - steerU Δ ξ) / 2 ≤ 1 := by linarith [abs_le.mp hU |>.1]
    calc
      (1 + steerU Δ ξ) / 2 * (qPlus (steerState Δ ξ t))^2 +
          (1 - steerU Δ ξ) / 2 * (qMinus (steerState Δ ξ t))^2 ≤
          1 * (qPlus (steerState Δ ξ t))^2 +
            1 * (qMinus (steerState Δ ξ t))^2 := by gcongr
      _ ≤ (26 * ‖ξ‖)^2 + (44 * ‖ξ‖)^2 := by nlinarith [hqp2, hqm2]
      _ = 2612 * ‖ξ‖^2 := by ring
  have hterm : (steerX Δ ξ t)^2 * (steerY Δ ξ t)^2 ≤ 36 * ‖ξ‖^2 := by
    have hx2 : (steerX Δ ξ t)^2 ≤ ‖ξ‖^2 := by
      apply (sq_le_sq).2
      simpa [abs_of_nonneg hE0] using hx
    have hy2 : (steerY Δ ξ t)^2 ≤ (6 * ‖ξ‖)^2 := by
      apply (sq_le_sq).2
      simpa [abs_of_nonneg (by positivity : 0 ≤ 6 * ‖ξ‖)] using hy
    have hprod : (steerX Δ ξ t)^2 * (steerY Δ ξ t)^2 ≤
        ‖ξ‖^2 * (6 * ‖ξ‖)^2 := by gcongr
    have hE2 : ‖ξ‖^2 ≤ 1 := by nlinarith
    have hE4 : ‖ξ‖^4 ≤ ‖ξ‖^2 := by nlinarith [sq_nonneg (‖ξ‖^2 - 1)]
    calc
      (steerX Δ ξ t)^2 * (steerY Δ ξ t)^2 ≤
          ‖ξ‖^2 * (6 * ‖ξ‖)^2 := hprod
      _ = 36 * ‖ξ‖^4 := by ring
      _ ≤ 36 * ‖ξ‖^2 := by nlinarith
  calc
    |steerIntegrand Δ ξ t| ≤
        squareCost (steerU Δ ξ) (steerState Δ ξ t) +
          (steerX Δ ξ t)^2 * (steerY Δ ξ t)^2 := by
      unfold steerIntegrand
      have hh := abs_sub (squareCost (steerU Δ ξ) (steerState Δ ξ t))
        ((steerX Δ ξ t)^2 * (steerY Δ ξ t)^2)
      have hterm0 : 0 ≤ (steerX Δ ξ t)^2 * (steerY Δ ξ t)^2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [abs_of_nonneg hcost0, abs_of_nonneg hterm0] at hh
      exact hh
    _ ≤ 3000 * ‖ξ‖^2 := by nlinarith

lemma steering_height_abs_bound_of_norm {Δ : ℝ} {ξ : State}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : ‖ξ‖ ≤ Δ^2 / 10) :
    |∫ s in (0 : ℝ)..Δ, steerIntegrand Δ ξ s| ≤
      3000 * Δ * ‖ξ‖^2 := by
  have hcont := steerIntegrand_continuous hΔ.ne' ξ
  have hi : IntervalIntegrable (steerIntegrand Δ ξ) volume 0 Δ :=
    (hcont.intervalIntegrable 0 Δ)
  have hbound : ∀ s ∈ uIoc (0 : ℝ) Δ,
      ‖steerIntegrand Δ ξ s‖ ≤ 3000 * ‖ξ‖^2 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) Δ := by
      have hs0 : 0 < s := by simpa [uIoc, hΔ.le] using hs |>.1
      have hs1 : s ≤ Δ := by simpa [uIoc, hΔ.le] using hs |>.2
      exact ⟨hs0.le, hs1⟩
    simpa [Real.norm_eq_abs] using
      steering_integrand_abs_bound_of_norm hΔ hΔ1 hE hs'
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hn
  simpa [abs_of_pos hΔ, Real.norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using hn


end
end FourDimensionalSTLC
