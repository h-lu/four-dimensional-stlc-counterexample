module

public import STLC.Calculus

@[expose] public section

/-!
A smooth version of the logarithmic cutoff in §3. The transition is
at x² exp B = 1. With this choice the chain rule needs no level-set lemma.
-/
noncomputable section
open Set Real
namespace STLC

/-- Interpolation of the two endpoint inequalities for a coefficient affine in u. -/
lemma interpolate {u p m A D L : ℝ} (hu : |u| ≤ 1)
    (hp : L ≤ p + A + D) (hm : L ≤ m + A - D) :
    L ≤ (1 + u) / 2 * p + (1 - u) / 2 * m + A + u * D := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (1 + u) / 2 by linarith),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 - u) / 2 by linarith)]

namespace Rough

def weight (B x : ℝ) := (4 + log (1 + x ^ 2 * exp B))⁻¹
def factor (B x : ℝ) := 2 * (x ^ 2 * exp B) / (1 + x ^ 2 * exp B)
def pot (B x y : ℝ) := -(x * weight B x * y ^ 2)

variable {B a x y h u : ℝ}

lemma den (B x : ℝ) : 4 ≤ 4 + log (1 + x ^ 2 * exp B) :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (by positivity)))

lemma w_pos (B x : ℝ) : 0 < weight B x := inv_pos.mpr (by linarith [den B x])

lemma w_small (B x : ℝ) : weight B x ≤ 1 / 4 := by
  rw [weight, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (den B x)

lemma w_lower (hB : 0 ≤ B) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hab : 2 * a * (5 + B) ≤ 1) (hx : |x| ≤ a) : 2 * a ≤ weight B x := by
  have hx' : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx.trans ha1)]
  have h1 : 1 ≤ exp B := Real.one_le_exp_iff.mpr hB
  have hlog := log_le_log (show 0 < 1 + x ^ 2 * exp B by positivity)
    (show 1 + x ^ 2 * exp B ≤ 2 * exp B by nlinarith)
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hlog
  have hu : 4 + log (1 + x ^ 2 * exp B) ≤ 5 + B := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [weight, ← one_div, le_div_iff₀ (by linarith [den B x])]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * a)).trans hab

lemma factor_bounds (B x : ℝ) : 0 ≤ factor B x ∧ factor B x ≤ 2 := by
  unfold factor
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩

lemma factor_outer (hx : exp (-B) ≤ x ^ 2) : 1 ≤ factor B x := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)] at hx
  rw [factor, le_div_iff₀ (by positivity)]
  linarith

lemma smooth (B : ℝ) : ContDiff ℝ 1 (weight B) := by
  have cd : ContDiff ℝ 1 (fun x : ℝ => 1 + x ^ 2 * exp B) := by fun_prop
  exact (contDiff_const.add (cd.log (fun x => by positivity))).inv
    (fun x => ne_of_gt (by linarith [den B x]))

lemma deriv_pot {f g : ℝ → ℝ} {t : ℝ} (B : ℝ)
    (hx : HasDerivAt f u t) (hy : HasDerivAt g h t) :
    HasDerivAt (fun s => pot B (f s) (g s))
      (u * (factor B (f t) * weight B (f t) ^ 2 - weight B (f t)) * g t ^ 2
        - 2 * f t * weight B (f t) * g t * h) t := by
  have hd := ((((hx.fun_pow 2).mul_const (exp B)).const_add 1).log (by positivity)).const_add 4
  have hi := hd.inv (ne_of_gt (by linarith [den B (f t)]))
  have hp := ((hx.mul hi).mul (hy.fun_pow 2)).neg
  convert hp using 1 <;> try rfl
  norm_num [factor, weight, div_eq_mul_inv]
  ring

private lemma complete (q w y : ℝ) :
    q ^ 2 / 2 - w ^ 2 * y ^ 2 / 2 ≤ q ^ 2 - w * y * q := by
  nlinarith only [sq_nonneg (q - w * y)]

private lemma plus (hw : 2 * |x| ≤ weight B x) (y h : ℝ) :
    -2 * exp (-B) * h ^ 2 ≤ qp x y h ^ 2 +
      (-x ^ 2 * y ^ 2 - 2 * x * weight B x * y * h) +
      (factor B x * weight B x ^ 2 - weight B x) * y ^ 2 := by
  let w := weight B x
  have hw2 : x ^ 2 ≤ w ^ 2 / 4 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hw 2, sq_abs x]
  have hw4 : w ^ 2 ≤ 1 / 16 := by
    have : 0 < w := w_pos _ _
    nlinarith [show w ≤ 1 / 4 from w_small _ _]
  have hq := complete (qp x y h) w y
  change -2 * exp (-B) * h ^ 2 ≤ qp x y h ^ 2 + (-x ^ 2 * y ^ 2 - 2 * x * w * y * h) +
      (factor B x * w ^ 2 - w) * y ^ 2
  have hc := mul_le_mul_of_nonneg_right hw2 (sq_nonneg y)
  unfold qp at *
  rcases le_total (exp (-B)) (x ^ 2) with hx | hx
  · have hf := mul_le_mul_of_nonneg_right (factor_outer hx) (by positivity : 0 ≤ w ^ 2 * y ^ 2)
    linarith only [hq, hc, hf, sq_nonneg (2 * x * h + y), mul_nonneg (sq_nonneg w) (sq_nonneg y),
      mul_nonneg (exp_pos (-B)).le (sq_nonneg h)]
  · have hf := mul_nonneg (factor_bounds B x).1 (by positivity : 0 ≤ w ^ 2 * y ^ 2)
    linarith only [hq, hc, hf, sq_nonneg (2 * x * h + y / 2),
      mul_le_mul_of_nonneg_right hw4 (sq_nonneg y), sq_nonneg y,
      mul_le_mul_of_nonneg_right hx (sq_nonneg h)]

private lemma minus (hw : 2 * |x| ≤ weight B x) (y h : ℝ) :
    -2 * exp (-B) * h ^ 2 ≤ qm x y h ^ 2 +
      (-x ^ 2 * y ^ 2 - 2 * x * weight B x * y * h) -
      (factor B x * weight B x ^ 2 - weight B x) * y ^ 2 := by
  have hw2 : x ^ 2 ≤ weight B x ^ 2 / 4 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hw 2, sq_abs x]
  have hslack : x ^ 2 + factor B x * weight B x ^ 2 + weight B x ^ 2 / 2 ≤ 5 * weight B x := by
    nlinarith [w_pos B x, w_small B x,
      mul_le_mul_of_nonneg_right (factor_bounds B x).2 (sq_nonneg (weight B x))]
  have hq := complete (qm x y h) (weight B x) y
  unfold qm at *
  linarith only [hq, mul_le_mul_of_nonneg_right hslack (sq_nonneg y),
    sq_nonneg (2 * x * h + 4 * y), mul_nonneg (exp_pos (-B)).le (sq_nonneg h)]

theorem differential (hu : |u| ≤ 1) (hw : 2 * |x| ≤ weight B x) (y h : ℝ) :
    -2 * exp (-B) * h ^ 2 ≤ cost u x y h +
      (u * (factor B x * weight B x ^ 2 - weight B x) * y ^ 2 - 2 * x * weight B x * y * h) := by
  unfold cost Q
  linarith only [interpolate hu (plus hw y h) (minus hw y h)]

section
variable {R : ℝ → ℝ} {τ a b A B r : ℝ}

def lift (m : Motion R τ) (B t : ℝ) := m.z t + pot B (m.x t) (m.y t)

lemma lift_eq (m : Motion R τ) (B t : ℝ) (ht : m.x t = 0) : lift m B t = m.z t := by
  simp [lift, pot, ht]

lemma increment (m : Motion R τ) (w : Window τ a b)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hAB : 2 * A * (5 + B) ≤ 1)
    (hx : ∀ t ∈ Icc a b, |m.x t| ≤ A)
    (hr : ∀ t ∈ Icc a b, r ≤ R (m.x t)) :
    (b - a) * (r - 2 * exp (-B) * τ ^ 2) ≤ lift m B b - lift m B a := by
  have hw := ac_comp (l := -A) (r := A) w.le (w.cut m.ax)
    (fun t ht => abs_le.mp (hx t ht)) (smooth B).contDiffOn
  have ac : AC (lift m B) a b :=
    (w.cut m.az).add ((((w.cut m.ax).mul hw).mul (ac_sq (w.cut m.ay))).neg)
  apply gain w.le ac
  filter_upwards [m.steps w] with t hstep ht
  obtain ⟨u, v, hu, hv, dx, dy, dh, dz⟩ := hstep ht
  refine ⟨_, dz.add (deriv_pot B dx dy), ?_⟩
  have hwt := (mul_le_mul_of_nonneg_left (hx t ht) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (w_lower hB hA hA1 hAB (hx t ht))
  have hh : m.h t ^ 2 ≤ τ ^ 2 :=
    sq_le_sq.mpr ((m.h_bound (w.mem ht)).trans ((w.mem ht).2.trans (le_abs_self _)))
  linarith only [differential hu hwt (m.y t) (m.h t), hr t ht,
    mul_le_mul_of_nonneg_left hh (exp_pos (-B)).le]

end

end Rough
end STLC
