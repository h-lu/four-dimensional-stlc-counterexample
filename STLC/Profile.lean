module

public import STLC.Cover
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
Logarithmic outward motion. Instead of a compactly supported ramp for
the logarithmic derivative, use 1 − b/t. It gives a double zero at b.
The endpoint slope is left free, since the turn accepts both velocities.
-/
noncomputable section
open Set Real
namespace STLC.Out

def cut (ℓ a : ℝ) := a * exp (-(ℓ / a ^ 2))
def amp (ℓ a : ℝ) := a ^ 6 * exp (-(ℓ / a ^ 2) * (5 / 2))
def radius (ℓ a : ℝ) := amp ℓ a ^ 2 * a ^ 4

structure Scale (ℓ a b S : ℝ) : Prop where
  big : 1 ≤ ℓ
  pos : 0 < a
  small : a ≤ 1
  start : 0 < b
  le : b ≤ a
  length : log (a / b) = ℓ / a ^ 2
  sp : 0 < S
  size : S ≤ a ^ 6
  accel : S * √a = a ^ 4 * (b ^ 2 * √b)

variable {ℓ a b S t : ℝ}

theorem make_scale (hl : 1 ≤ ℓ) (ha : 0 < a) (ha1 : a ≤ 1) :
    Scale ℓ a (cut ℓ a) (amp ℓ a) := by
  have hl' : 0 < ℓ := by linarith
  have h : -(ℓ / a ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
  unfold cut amp
  refine ⟨hl, ha, ha1, by positivity, mul_le_of_le_one_right ha.le (exp_le_one_iff.mpr h),
    ?_, by positivity, mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h (by norm_num))), ?_⟩
  · rw [log_div ha.ne' (by positivity), log_mul ha.ne' (exp_pos _).ne', log_exp]
    ring
  · rw [sqrt_mul ha.le, ← exp_half, mul_pow, ← exp_nat_mul]
    rw [show -(ℓ / a ^ 2) * (5 / 2) = (2 : ℕ) * (-(ℓ / a ^ 2)) + (-(ℓ / a ^ 2)) / 2 by push_cast; ring,
      exp_add]
    ring

def F (a b t : ℝ) := a ^ 2 * (log (t / b) - 1 + b / t)
def G (a b t : ℝ) := a ^ 2 * (1 - b / t)
def Y (a b S t : ℝ) := S * √a * F a b t / √t
def H (a b S t : ℝ) := S * √a * (G a b t - F a b t / 2) / (t * √t)
def V (a b S t : ℝ) :=
  S * √a * (a ^ 2 * (b / t) - 2 * G a b t + 3 * F a b t / 4) / (t ^ 2 * √t)

lemma dF (hb : 0 < b) (ht : 0 < t) (a : ℝ) :
    HasDerivAt (F a b) (G a b t / t) t := by
  have h₁ := ((hasDerivAt_id' t).div_const b).log (by positivity)
  have h₂ := (hasDerivAt_const t b).fun_div (hasDerivAt_id' t) ht.ne'
  apply (((h₁.sub_const 1).add h₂).const_mul (a ^ 2)).congr_deriv
  unfold G
  field_simp
  ring

lemma dG (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (G a b) (a ^ 2 * (b / t) / t) t := by
  have h₂ := (hasDerivAt_const t b).fun_div (hasDerivAt_id' t) ht.ne'
  apply ((h₂.const_sub 1).const_mul (a ^ 2)).congr_deriv
  field_simp
  ring

lemma dY (hb : 0 < b) (ht : 0 < t) (a S : ℝ) : HasDerivAt (Y a b S) (H a b S t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  apply (((dF hb ht a).const_mul (S * √a)).fun_div hs (by positivity)).congr_deriv
  unfold H
  field_simp
  rw [sq_sqrt ht.le]
  ring

lemma dH (hb : 0 < b) (ht : 0 < t) (a S : ℝ) : HasDerivAt (H a b S) (V a b S t) t := by
  have h₁ := ((dG ht a b).sub ((dF hb ht a).div_const 2)).const_mul (S * √a)
  have h₂ := (hasDerivAt_id' t).mul (Real.hasDerivAt_sqrt ht.ne')
  apply (h₁.fun_div h₂ (by dsimp; positivity)).congr_deriv
  simp only [Pi.sub_apply, Pi.mul_apply, V]
  field_simp
  rw [sq_sqrt ht.le]
  ring

namespace Scale
variable (c : Scale ℓ a b S)
include c

lemma bounds (ht : t ∈ Icc b a) :
    0 ≤ F a b t ∧ F a b t ≤ ℓ ∧ 0 ≤ G a b t ∧ G a b t ≤ a ^ 2 := by
  have hb := c.start
  have hp := hb.trans_le ht.1
  have hu : b / t ≤ 1 := (div_le_one hp).2 ht.1
  have hv : 0 ≤ b / t := by positivity
  have h₁ := log_le_sub_one_of_pos (show 0 < b / t by positivity)
  rw [log_div hb.ne' hp.ne'] at h₁
  have h₂ := (log_le_log (by positivity : 0 < t / b)
    (div_le_div_of_nonneg_right ht.2 hb.le)).trans_eq c.length
  have h₃ : 0 ≤ log (t / b) - 1 + b / t := by
    rw [log_div hp.ne' hb.ne']
    linarith
  unfold F G
  refine ⟨by positivity, ?_, mul_nonneg (sq_nonneg _) (by linarith),
    mul_le_of_le_one_right (sq_nonneg _) (by linarith)⟩
  have ha := c.pos
  exact (mul_le_mul_of_nonneg_left (by linarith : log (t / b) - 1 + b / t ≤ ℓ / a ^ 2)
    (sq_nonneg a)).trans_eq (by field_simp)

lemma finish : F a b a = ℓ - G a b a := by
  have ha := c.pos
  unfold F G
  rw [c.length]
  field_simp
  ring

lemma velocity (ht : t ∈ Icc b a) : |G a b t - F a b t / 2| ≤ 2 * (ℓ + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.bounds ht
  have h := c.big
  rw [abs_le]
  constructor <;> nlinarith [c.pos, c.small]

lemma acceleration (hs : 6 * (ℓ + 1) * a ≤ 1) (ht : t ∈ Icc b a) : |V a b S t| ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.bounds ht
  have ha := c.pos
  have hb := c.start
  have hp := hb.trans_le ht.1
  have hl := c.big
  have h1 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le c.small
  have hbt : a ^ 2 * (b / t) ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hp).mpr ht.1)).trans h1
  have hv : |a ^ 2 * (b / t) - 2 * G a b t + 3 * F a b t / 4| ≤ 6 * (ℓ + 1) := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ a ^ 2 * (b / t) by positivity]
  have he : S * √a ≤ a * (t ^ 2 * √t) := by
    rw [c.accel]
    exact mul_le_mul (pow_le_of_le_one ha.le c.small (by norm_num))
      (mul_le_mul (pow_le_pow_left₀ hb.le ht.1 _) (sqrt_le_sqrt ht.1) (by positivity) (sq_nonneg _))
      (by positivity) ha.le
  have sp := c.sp
  rw [V, abs_div, abs_mul, abs_of_pos (by positivity : 0 < S * √a),
    abs_of_pos (by positivity : 0 < t ^ 2 * √t), div_le_iff₀ (by positivity), one_mul]
  apply (mul_le_mul he hv (abs_nonneg _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ t ^ 2 * √t)]

lemma curve (hs : 6 * (ℓ + 1) * a ≤ 1) :
    Curve (fun t => t) (Y a b S) (H a b S) 1 b a := by
  refine ⟨c.le, by norm_num, fun t _ => hasDerivAt_id' t,
    fun t ht => dY c.start (c.start.trans_le ht.1) a S, ?_⟩
  intro t ht
  exact ⟨_, dH c.start (c.start.trans_le ht.1) a S, c.acceleration hs ht⟩

end Scale
end STLC.Out
