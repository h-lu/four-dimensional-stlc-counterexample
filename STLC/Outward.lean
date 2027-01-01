module

public import STLC.Profile

@[expose] public section

/-! A primitive dominating the outward cost, with the sharp leading gain.
The elementary correction −a² F/2 avoids a limit under an integral. -/
noncomputable section
open Set Real
namespace STLC.Out

variable {a b S ℓ t : ℝ}

def prim (a b S t : ℝ) :=
  S ^ 2 * a * (4 * a ^ 4 * log (t / b) - t ^ 2 * (F a b t ^ 2 / 2 - a ^ 2 * F a b t / 2))

def rate (a b S t : ℝ) :=
  S ^ 2 * a * (4 * a ^ 4 / t - t * (F a b t ^ 2 - a ^ 2 * F a b t + G a b t * (F a b t - a ^ 2 / 2)))

lemma dprim (hb : 0 < b) (ht : 0 < t) (a S : ℝ) :
    HasDerivAt (prim a b S) (rate a b S t) t := by
  have df := dF hb ht a
  have dlog := ((hasDerivAt_id' t).div_const b).log (by positivity)
  have dc := ((df.fun_pow 2).div_const 2).sub ((df.const_mul (a ^ 2)).div_const 2)
  apply (((dlog.const_mul (4 * a ^ 4)).sub (((hasDerivAt_id' t).fun_pow 2).mul dc)).const_mul
    (S ^ 2 * a)).congr_deriv
  simp only [Pi.sub_apply, rate]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

lemma cost_eq (ha : 0 < a) (ht : 0 < t) (b S : ℝ) :
    cost 1 t (Y a b S t) (H a b S t) =
      S ^ 2 * a * (4 * G a b t ^ 2 / t - t * F a b t ^ 2) := by
  have eq : qp t (Y a b S t) (H a b S t) = 2 * S * √a * G a b t / √t := by
    unfold qp Y H
    field_simp
    ring
  unfold cost Q
  rw [eq, Y]
  norm_num
  simp only [div_pow, mul_pow, sq_sqrt ha.le, sq_sqrt ht.le]
  field_simp
  ring

namespace Scale
variable (c : Scale ℓ a b S)
include c

lemma dominant (ht : t ∈ Icc b a) :
    cost 1 t (Y a b S t) (H a b S t) ≤ rate a b S t := by
  have hp := c.start.trans_le ht.1
  obtain ⟨hf, _, hg, hg'⟩ := c.bounds ht
  rw [cost_eq c.pos hp, rate]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) c.pos.le)
  apply sub_le_sub
  · apply div_le_div_of_nonneg_right _ hp.le
    linarith only [pow_le_pow_left₀ hg hg' 2]
  · apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_right hg' hf, mul_nonneg hg (sq_nonneg a)]

lemma work (hs : 6 * (ℓ + 1) * a ≤ 1) :
    toll (fun t => t) (Y a b S) (H a b S) 1 b a ≤
      S ^ 2 * a ^ 3 * (4 * ℓ - F a b a ^ 2 / 2 + a ^ 2 * F a b a / 2) := by
  have hb := c.start
  have ha := c.pos
  have hne : ∀ t ∈ Icc b a, t ≠ 0 := fun _ ht => (hb.trans_le ht.1).ne'
  have cf : ContinuousOn (F a b) (Icc b a) := fun t ht =>
    (dF hb (hb.trans_le ht.1) a).continuousAt.continuousWithinAt
  have cg : ContinuousOn (G a b) (Icc b a) := fun t ht =>
    (dG (hb.trans_le ht.1) a b).continuousAt.continuousWithinAt
  have cr : ContinuousOn (rate a b S) (Icc b a) := by unfold rate; fun_prop
  apply ((c.curve hs).le_primitive
    (fun t ht => dprim hb (hb.trans_le ht.1) a S) cr (fun t ht => c.dominant ht)).trans
  have h0 : F a b b = 0 := by simp [F, hb.ne']
  rw [prim, prim, c.length, h0, div_self hb.ne', log_one]
  apply le_of_eq
  field_simp
  ring

theorem outward (hs : 6 * (ℓ + 1) * a ≤ 1) :
    ∃ Z, Leg 0 (a, S * F a b a, S * (G a b a - F a b a / 2) / a) a Z ∧
      Z ≤ S ^ 2 * a ^ 3 * (4 * ℓ - F a b a ^ 2 / 2 + a ^ 2 * F a b a / 2) := by
  have hb := c.start
  have ha := c.pos
  have hf : F a b b = 0 := by simp [F, hb.ne']
  have hg : G a b b = 0 := by simp [G, hb.ne']
  have h₁ : Y a b S b = 0 := by simp [Y, hf]
  have h₂ : H a b S b = 0 := by simp [H, hf, hg]
  have h₃ : Y a b S a = S * F a b a := by unfold Y; field_simp
  have h₄ : H a b S a = S * (G a b a - F a b a / 2) / a := by unfold H; field_simp
  have leg := (c.curve hs).leg
  rw [h₁, h₂, h₃, h₄] at leg
  refine ⟨_, ?_, c.work hs⟩
  simpa only [zero_add, show b + (a - b) = a by ring] using
    (slide hb.le (by norm_num : |(1 : ℝ)| ≤ 1) (one_mul b)).join leg

end Scale
end STLC.Out
