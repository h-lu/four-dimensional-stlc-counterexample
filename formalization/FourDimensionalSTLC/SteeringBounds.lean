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


end
end FourDimensionalSTLC
