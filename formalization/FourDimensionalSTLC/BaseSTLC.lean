import FourDimensionalSTLC.NegativeInterval

namespace FourDimensionalSTLC
open MeasureTheory Set Metric
noncomputable section

lemma coord_abs_le_norm (p : State) (i : Fin 4) : |p i| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm p i)

lemma steering_controls_bound_of_norm {Δ : ℝ} {ξ : State}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : ‖ξ‖ ≤ Δ^2 / 10) :
    |steerU Δ ξ| ≤ 1 ∧
      ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1 := by
  have hE0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hEΔ : ‖ξ‖ ≤ Δ := by
    have hsq : Δ^2 ≤ Δ := by nlinarith
    nlinarith
  have hx : |x ξ| ≤ ‖ξ‖ := coord_abs_le_norm ξ 0
  have hy : |y ξ| ≤ ‖ξ‖ := coord_abs_le_norm ξ 1
  have hh : |h ξ| ≤ ‖ξ‖ := coord_abs_le_norm ξ 2
  constructor
  · rw [steerU, abs_div, abs_of_pos hΔ]
    apply (div_le_iff₀ hΔ).2
    simpa using le_trans hx hEΔ
  · intro t ht
    have hr0 : 0 ≤ t / Δ := div_nonneg ht.1 hΔ.le
    have hr1 : t / Δ ≤ 1 := (div_le_iff₀ hΔ).2 (by simpa using ht.2)
    have hc1 : |6 - 12 * (t / Δ)| ≤ 6 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hc2 : |6 * (t / Δ) - 2| ≤ 4 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hterm1 : |6 - 12 * (t / Δ)| / Δ^2 * |y ξ| ≤
        6 / Δ^2 * ‖ξ‖ := by
      gcongr
    have hterm2 : |6 * (t / Δ) - 2| / Δ * |h ξ| ≤
        4 / Δ * ‖ξ‖ := by
      gcongr
    have hsmall : 6 / Δ^2 * ‖ξ‖ + 4 / Δ * ‖ξ‖ ≤ 1 := by
      have hd2 : 0 < Δ^2 := sq_pos_of_pos hΔ
      have h1 : 6 / Δ^2 * ‖ξ‖ ≤ 3 / 5 := by
        calc
          6 / Δ^2 * ‖ξ‖ = (6 * ‖ξ‖) / Δ^2 := by ring
          _ ≤ 3 / 5 := by
            apply (div_le_iff₀ hd2).2
            nlinarith [hE]
      have h2 : 4 / Δ * ‖ξ‖ ≤ 2 / 5 := by
        calc
          4 / Δ * ‖ξ‖ = (4 * ‖ξ‖) / Δ := by ring
          _ ≤ 2 / 5 := by
            apply (div_le_iff₀ hΔ).2
            nlinarith [hE]
      nlinarith
    calc
      |steerV Δ ξ t| ≤
          |6 - 12 * (t / Δ)| / Δ^2 * |y ξ| +
            |6 * (t / Δ) - 2| / Δ * |h ξ| := by
        rw [steerV]
        exact (abs_add_le _ _).trans_eq (by
          simp [abs_mul, abs_div, abs_of_pos hΔ])
      _ ≤ 6 / Δ^2 * ‖ξ‖ + 4 / Δ * ‖ξ‖ := add_le_add hterm1 hterm2
      _ ≤ 1 := hsmall

lemma steering_coordinate_bounds_of_norm {Δ : ℝ} {ξ : State} {t : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hE : ‖ξ‖ ≤ Δ^2 / 10)
    (ht : t ∈ Icc (0 : ℝ) Δ) :
    |steerX Δ ξ t| ≤ ‖ξ‖ ∧
    |steerY Δ ξ t| ≤ 6 * ‖ξ‖ ∧
    |steerH Δ ξ t| ≤ 10 * ‖ξ‖ / Δ := by
  have hE0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hx : |x ξ| ≤ ‖ξ‖ := coord_abs_le_norm ξ 0
  have hy : |y ξ| ≤ ‖ξ‖ := coord_abs_le_norm ξ 1
  have hh : |h ξ| ≤ ‖ξ‖ := coord_abs_le_norm ξ 2
  have hr0 : 0 ≤ t / Δ := div_nonneg ht.1 hΔ.le
  have hr1 : t / Δ ≤ 1 := (div_le_iff₀ hΔ).2 (by simpa using ht.2)
  have hA : |3 * (t / Δ)^2 - 2 * (t / Δ)^3| ≤ 5 := by
    calc
      |3 * (t / Δ)^2 - 2 * (t / Δ)^3| ≤
          |3 * (t / Δ)^2| + |2 * (t / Δ)^3| := abs_sub _ _
      _ ≤ 3 + 2 := by
        rw [abs_mul, abs_mul]
        have hrpow2 : |t / Δ|^2 ≤ 1 := by
          rw [sq_abs]
          nlinarith
        have hrpow3 : |t / Δ|^3 ≤ 1 := by
          have hnon : 0 ≤ |t / Δ| := abs_nonneg _
          nlinarith [hrpow2]
        have h3 : |(3 : ℝ)| = 3 := by norm_num
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h3, h2, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (by positivity : 0 ≤ (t / Δ)^3)]
        have hp2 : (t / Δ)^2 ≤ 1 := by nlinarith [hr1]
        have hp3 : (t / Δ)^3 ≤ 1 := by nlinarith [hr1, hp2, hr0]
        nlinarith
      _ = 5 := by norm_num
  have hB : |Δ * ((t / Δ)^3 - (t / Δ)^2)| ≤ Δ := by
    rw [abs_mul, abs_of_pos hΔ]
    have hdiff : |(t / Δ)^3 - (t / Δ)^2| ≤ 1 := by
      rw [abs_le]
      constructor
      · have hnon : 0 ≤ t / Δ := hr0
        have hsq : (t / Δ)^2 ≤ t / Δ := by nlinarith
        have hcube : (t / Δ)^3 ≤ (t / Δ)^2 := by nlinarith
        nlinarith
      · have hsq : (t / Δ)^2 ≤ 1 := by nlinarith
        have hcube : (t / Δ)^3 ≤ 1 := by nlinarith
        nlinarith
    exact mul_le_of_le_one_right hΔ.le hdiff
  have hC : |6 * (t / Δ) - 6 * (t / Δ)^2| ≤ 6 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hD : |3 * (t / Δ)^2 - 2 * (t / Δ)| ≤ 4 := by
    rw [abs_le]
    constructor <;> nlinarith
  constructor
  · rw [steerX, abs_mul]
    have hr : |t / Δ| ≤ 1 := by rw [abs_of_nonneg hr0]; linarith
    exact (mul_le_of_le_one_left (abs_nonneg (x ξ)) hr).trans hx
  · constructor
    · calc
        |steerY Δ ξ t| ≤
            |3 * (t / Δ)^2 - 2 * (t / Δ)^3| * |y ξ| +
              |Δ * ((t / Δ)^3 - (t / Δ)^2)| * |h ξ| := by
          rw [steerY]
          exact (abs_add_le _ _).trans_eq (by simp [abs_mul])
        _ ≤ 5 * ‖ξ‖ + Δ * ‖ξ‖ := by gcongr
        _ ≤ 6 * ‖ξ‖ := by nlinarith
    · calc
        |steerH Δ ξ t| ≤
            |6 * (t / Δ) - 6 * (t / Δ)^2| / Δ * |y ξ| +
              |3 * (t / Δ)^2 - 2 * (t / Δ)| * |h ξ| := by
          rw [steerH]
          calc
            |(6 * (t / Δ) - 6 * (t / Δ)^2) / Δ * y ξ +
                (3 * (t / Δ)^2 - 2 * (t / Δ)) * h ξ| ≤
                |(6 * (t / Δ) - 6 * (t / Δ)^2) / Δ * y ξ| +
                  |(3 * (t / Δ)^2 - 2 * (t / Δ)) * h ξ| := abs_add_le _ _
            _ = |6 * (t / Δ) - 6 * (t / Δ)^2| / Δ * |y ξ| +
                |3 * (t / Δ)^2 - 2 * (t / Δ)| * |h ξ| := by
              rw [abs_mul, abs_div, abs_mul, abs_of_pos hΔ]
        _ ≤ 6 / Δ * ‖ξ‖ + 4 * ‖ξ‖ := by gcongr
        _ ≤ 10 * ‖ξ‖ / Δ := by
          have hd : 0 < Δ := hΔ
          have hΔle : Δ ≤ 1 := hΔ1
          field_simp
          nlinarith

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
      rw [abs_of_nonneg hcost0, abs_of_nonneg (by positivity)] at hh
      exact hh
    _ ≤ 3000 * ‖ξ‖^2 := by nlinarith

end
end FourDimensionalSTLC
