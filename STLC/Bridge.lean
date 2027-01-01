module

public import STLC.Curve

@[expose] public section

/-! Elementary maneuvers. Two constant accelerations suffice both for
the turn of the logarithmic loop and for steering the final two coordinates. -/
noncomputable section
open Set Real
namespace STLC

lemma slide {x u d : ℝ} (hd : 0 ≤ d) (hu : |u| ≤ 1) (hx : u * d = x) :
    Leg 0 (x, 0, 0) d 0 := by
  have hc : Curve (fun t => u * t) (fun _ => 0) (fun _ => 0) u 0 d := by
    refine ⟨hd, hu, fun t _ => ?_, fun t _ => hasDerivAt_const t 0,
      fun t _ => ⟨0, hasDerivAt_const t 0, by norm_num⟩⟩
    simpa using (hasDerivAt_id' t).const_mul u
  simpa [toll, cost, Q, qp, qm, hx, show (0 : Triple) = (0, 0, 0) from rfl] using hc.leg

namespace Bridge

variable {x y h j v d H A : ℝ}

lemma cost_bound (hx : |x| ≤ 1) (hhh : |x * h| ≤ 2 * A) (hy : |y| ≤ 5 * A) :
    |cost 0 x y h| ≤ 600 * A ^ 2 := by
  have hA : 0 ≤ A := by linarith [abs_nonneg y]
  have hq : |qp x y h| ≤ 9 * A := by
    unfold qp
    rw [mul_assoc]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hr : |qm x y h| ≤ 24 * A := by
    unfold qm
    rw [mul_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul 2, abs_mul 4, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hc : |x * y| ≤ 5 * A := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg y) hx).trans hy
  have aux {p r : ℝ} (h : |p| ≤ r) := sq_le_sq.mpr (h.trans (le_abs_self r))
  unfold cost Q
  rw [abs_le]
  constructor <;> nlinarith only [aux hc, aux hq, aux hr, sq_nonneg A,
    sq_nonneg (x * y), sq_nonneg (qp x y h), sq_nonneg (qm x y h)]

private def speed (h v t : ℝ) := h + v * t
private def posY (y h v t : ℝ) := y + h * t + v * t ^ 2 / 2

private lemma linear_speed (hh : |h| ≤ 2 * H) (hj : |h + v * d| ≤ 2 * H)
    {t : ℝ} (ht : t ∈ Icc 0 d) : |speed h v t| ≤ 2 * H := by
  unfold speed
  obtain ⟨hh₁, hh₂⟩ := abs_le.mp hh
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  rcases le_total 0 v with hv | hv
  · exact abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · exact abs_le.mpr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩

private lemma ramp (hd : 0 < d) (hx : |x| ≤ 1) (hxH : |x| * H ≤ A)
    (hH : d * H ≤ A) (hy : |y| ≤ 3 * A)
    (hh : |h| ≤ 2 * H) (hj : |j| ≤ 2 * H) (hstep : |j - h| ≤ d) :
    ∃ Z, Leg (x, y, h) (x, y + d * (h + j) / 2, j) d Z ∧
      |Z| ≤ 600 * A ^ 2 * d ∧ (x = 0 → 0 ≤ Z) := by
  let v := (j - h) / d
  have he : h + v * d = j := by unfold v; field_simp; ring
  have hv : |v| ≤ 1 := by
    unfold v
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hstep
  have c : Curve (fun _ => x) (posY y h v) (speed h v) 0 0 d := by
    refine ⟨hd.le, by norm_num, fun t _ => hasDerivAt_const t x, ?_, ?_⟩
    · intro t _
      apply ((((hasDerivAt_id' t).const_mul h).const_add y).add
        (((hasDerivAt_id' t).fun_pow 2).const_mul v |>.div_const 2)).congr_deriv
      unfold speed
      norm_num
      ring
    · intro t _
      exact ⟨v, (((hasDerivAt_id' t).const_mul v).const_add h).congr_deriv (mul_one _), hv⟩
  refine ⟨toll (fun _ => x) (posY y h v) (speed h v) 0 0 d, ?_, ?_, ?_⟩
  · have endy : posY y h v d = y + d * (h + j) / 2 := by
      unfold posY
      linear_combination d / 2 * he
    have y0 : posY y h v 0 = y := by simp [posY]
    simpa only [endy, speed, he, sub_zero, mul_zero, add_zero, y0] using c.leg
  · have h := toll_bound (x := fun _ => x) (y := posY y h v) (h := speed h v)
      (u := 0) (C := 600 * A ^ 2) hd.le (by
      intro t ht
      have hv' := linear_speed hh (show |h + v * d| ≤ 2 * H by rw [he]; exact hj) ht
      apply cost_bound hx
      · rw [abs_mul]
        linarith only [mul_le_mul_of_nonneg_left hv' (abs_nonneg x), hxH]
      · have heq : posY y h v t = y + t * (h + speed h v t) / 2 := by unfold posY speed; ring
        rw [heq]
        apply (abs_add_le _ _).trans
        rw [abs_div, abs_mul, abs_of_nonneg ht.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs := (abs_add_le h (speed h v t)).trans (add_le_add hh hv')
        have hh0 : 0 ≤ H := by linarith [abs_nonneg h]
        nlinarith [mul_le_mul_of_nonneg_left hs ht.1, mul_le_mul_of_nonneg_right ht.2 hh0])
    simpa using h
  · rintro rfl
    apply intervalIntegral.integral_nonneg hd.le
    intro t ht
    simp only [cost, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]
    exact Q_nonneg (by norm_num) _ _ _

/-- The middle velocity is determined by the required change of position. -/
theorem connect {y' : ℝ} (hd : 0 < d) (hx : |x| ≤ 1)
    (hxH : |x| * H ≤ A) (hH : d * H ≤ A) (hv : 3 * H ≤ d)
    (hy : |y| ≤ A) (hdiff : |y' - y| ≤ d * H) (hh : |h| ≤ H) (hj : |j| ≤ H) :
    ∃ Z, Leg (x, y, h) (x, y', j) (2 * d) Z ∧ |Z| ≤ 1200 * A ^ 2 * d ∧ (x = 0 → 0 ≤ Z) := by
  let m := (y' - y) / d - (h + j) / 2
  have hH0 := (abs_nonneg h).trans hh
  have hm : |m| ≤ 2 * H := by
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_pos hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |y' - y| / d ≤ H := (div_le_iff₀ hd).mpr (by linarith)
    linarith [abs_add_le h j]
  have hr : |y + d * (h + m) / 2| ≤ 3 * A := by
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul_of_nonneg_left ((abs_add_le h m).trans (add_le_add hh hm)) hd.le
    nlinarith [abs_nonneg y]
  obtain ⟨U, hU, hu, hpu⟩ := ramp (h := h) (j := m) hd hx hxH hH
    (by linarith [abs_nonneg y] : |y| ≤ 3 * A) (by linarith) hm (by linarith [abs_sub m h])
  obtain ⟨V, hV, hv', hpv⟩ := ramp (h := m) (j := j) hd hx hxH hH hr hm
    (by linarith) (by linarith [abs_sub j m])
  refine ⟨U + V, ?_, (abs_add_le U V).trans (by linarith), fun e => add_nonneg (hpu e) (hpv e)⟩
  have he : y + d * (h + m) / 2 + d * (m + j) / 2 = y' := by unfold m; field_simp; ring
  rw [he] at hV
  rw [two_mul]
  exact hU.join hV

end Bridge
end STLC
