module

public import STLC.Scales

@[expose] public section

/-!
On a component with sign e, the spatial coordinate is X = e x.
The clock is remaining time for e = 1 and elapsed time for e = −1.
This encodes both sides without time-reversing an a.e. assertion.
-/
noncomputable section
open Set Real Filter
namespace STLC.Sharp

def clock (e τ t : ℝ) := (1 + e) / 2 * τ - e * t
def J (X r : ℝ) := 9 / 28 * X * (r + X)
def diff (c X r U w u x y h : ℝ) :=
  (J X r * y ^ 2 - 2 * x * w * y * h) + u * ((c * U ^ 2 + X ^ 2 - w - J X r) * y ^ 2)

variable {T τ a b L p c X x y h r e t u w D K : ℝ}

lemma value_bounds (hx : 0 ≤ X) (hr : X ≤ r) (ht : r + X ≤ T) :
    0 ≤ V X r ∧ V X r ≤ M T := by
  unfold V M
  constructor
  · nlinarith [sq_nonneg (r - X)]
  · nlinarith [pow_le_pow_left₀ (by linarith) ht 2, sq_nonneg X]

lemma return_slack (hx : 0 ≤ X) (hr : X ≤ r) :
    0 ≤ 5 * V X r + 2 * J X r - 2 * X ^ 2 := by
  unfold V J
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 5 * r + 19 * X)]

private lemma square (hc : 0 < c) (hw : 0 ≤ w) (hu : w ≤ K) (q y : ℝ) :
    0 ≤ (1 - ε c) * q ^ 2 - w * y * q + c * K ^ 2 * y ^ 2 := by
  have hd : 4 * c * (1 - ε c) = 1 := by unfold ε; field_simp; ring
  have hs := mul_nonneg (by positivity : 0 ≤ (2 * c * y) ^ 2)
    (sub_nonneg.mpr (pow_le_pow_left₀ hw hu 2))
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4 * c)
  linarith only [sq_nonneg (q - 2 * c * w * y), hs, congrArg (fun z => z * q ^ 2) hd]

private lemma algebra (hu : |u| ≤ 1) (hc : 0 < c)
    (hx : 0 ≤ X) (hr : X ≤ r) (hX : X ^ 2 = x ^ 2) (hw : 0 ≤ w) (hk : w ≤ K)
    (hs : 2 * c * K ^ 2 ≤ 5 * (w - V X r)) (y h : ℝ) :
    ε c * Q u x y h ≤ cost u x y h + diff c X r K w u x y h := by
  have hp : 0 ≤ (1 - ε c) * qp x y h ^ 2 + ((J X r - x ^ 2) * y ^ 2 - 2 * x * w * y * h)
      + (c * K ^ 2 + X ^ 2 - w - J X r) * y ^ 2 := by
    have hq := square hc hw hk (qp x y h) y
    unfold qp at *
    rw [hX]
    linarith only [hq]
  have hm : 0 ≤ (1 - ε c) * qm x y h ^ 2 + ((J X r - x ^ 2) * y ^ 2 - 2 * x * w * y * h)
      - (c * K ^ 2 + X ^ 2 - w - J X r) * y ^ 2 := by
    have he : 2 * c * K ^ 2 ≤ 5 * w + 2 * J X r - 2 * X ^ 2 := by
      linarith only [hs, return_slack hx hr]
    have hq := square hc hw hk (qm x y h) y
    unfold qm at *
    rw [← hX]
    linarith only [hq, mul_le_mul_of_nonneg_right he (sq_nonneg y)]
  unfold cost Q diff
  linarith only [interpolate hu hp hm]

lemma tent (m : Motion 0 τ) (ht : t ∈ Icc 0 τ) (hτ : τ ≤ T) (hend : m.x τ = 0)
    (he : e = 1 ∨ e = -1) :
    e * m.x t ≤ clock e τ t ∧ clock e τ t + e * m.x t ≤ T := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (m.x_bound ht)
  obtain ⟨hx₃, hx₄⟩ := abs_le.mp (m.x_return hend ht)
  unfold clock
  rcases he with rfl | rfl <;> constructor <;> linarith

def outer (m : Motion 0 τ) (e p c T t : ℝ) :=
  m.z t - m.x t * W p c T (e * m.x t) (clock e τ t) * m.y t ^ 2

private lemma chain (hX : X = e * x) (hn : X ≠ 0) :
    x * (9 / 56 * (2 * (r + X) * (-e + e * u)) - (2 * X * (e * u)) / 2 +
        (-(c * K ^ 2) / X) * (e * u)) =
    J X r * (u - 1) - X ^ 2 * u - c * K ^ 2 * u := by
  unfold J
  field_simp
  rw [hX]
  ring

namespace Ready
variable (g : Ready L p c T)
include g

lemma coeff_bounds (hx : δ L T ≤ X) (hr : X ≤ r) (ht : r + X ≤ T) :
    0 ≤ W p c T X r ∧ W p c T X r ≤ U p c T X := by
  have h₁ := (δ_pos L T).le.trans hx
  have h₂ : X ≤ 1 := by linarith [g.small]
  obtain ⟨hv, hv'⟩ := value_bounds h₁ hr ht
  exact ⟨add_nonneg hv ((sq_nonneg _).trans (g.spare hx h₂)), by unfold W; linarith⟩

lemma comparison (hu : |u| ≤ 1) (he : e = 1 ∨ e = -1)
    (hx : δ L T ≤ e * x) (hr : e * x ≤ r) (ht : r + e * x ≤ T) (y h : ℝ) :
    ε c * Q u x y h ≤ cost u x y h +
      diff c (e * x) r (U p c T (e * x)) (W p c T (e * x) r) u x y h := by
  have h₁ := (δ_pos L T).le.trans hx
  have h₂ : e * x ≤ 1 := by linarith [g.small]
  have hX : (e * x) ^ 2 = x ^ 2 := by rcases he with rfl | rfl <;> ring
  obtain ⟨hw, hk⟩ := g.coeff_bounds hx hr ht
  apply algebra hu g.cpos h₁ hr hX hw hk _ y h
  unfold W
  linarith only [g.slack_U hx h₂]

lemma deriv_outer (m : Motion 0 τ) (hx : δ L T ≤ e * m.x t)
    (dx : HasDerivAt m.x u t) (dy : HasDerivAt m.y (m.h t) t)
    (dz : HasDerivAt m.z (cost u (m.x t) (m.y t) (m.h t)) t) :
    HasDerivAt (outer m e p c T)
      (cost u (m.x t) (m.y t) (m.h t) +
        diff c (e * m.x t) (clock e τ t) (U p c T (e * m.x t))
          (W p c T (e * m.x t) (clock e τ t)) u (m.x t) (m.y t) (m.h t)) t := by
  have dX := dx.const_mul e
  have dr : HasDerivAt (clock e τ) (-e) t :=
    (((hasDerivAt_id' t).const_mul e).const_sub ((1 + e) / 2 * τ)).congr_deriv (by ring)
  have dV := (((dr.fun_add dX).fun_pow 2).const_mul (9 / 56)).fun_sub ((dX.fun_pow 2).div_const 2)
  have dW := dV.fun_add (((g.dU hx).comp t dX).sub_const (M T))
  apply (dz.fun_sub ((dx.fun_mul dW).fun_mul (dy.fun_pow 2))).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply]
  rw [chain (X := e * m.x t) rfl ((δ_pos L T).trans_le hx).ne']
  unfold diff W V
  ring

lemma outer_ac (m : Motion 0 τ) (w : Window τ a b)
    (hx : ∀ t ∈ Icc a b, e * m.x t ∈ Icc (δ L T) 1) :
    AC (outer m e p c T) a b := by
  have ax := w.cut m.ax
  have aX := ax.const_mul e
  have ar : AC (clock e τ) a b := (ac_const _).sub (ac_time.const_mul _)
  have av : AC (fun t => V (e * m.x t) (clock e τ t)) a b := by
    unfold V
    simp_rw [div_eq_inv_mul]
    exact ((ac_sq (ar.add aX)).const_mul _).sub ((ac_sq aX).const_mul _)
  have au := ac_comp w.le aX hx g.smooth_U
  have aw := av.add (au.sub (ac_const (M T)))
  exact (w.cut m.az).sub ((ax.mul aw).mul (ac_sq (w.cut m.ay)))

/-- On each subinterval a common lower bound on both squares contributes
a fixed fraction to the increase in the corrected vertical coordinate. -/
theorem outer_gain (m : Motion 0 τ) (w : Window τ a b) (hτ : τ ≤ T) (hend : m.x τ = 0)
    (he : e = 1 ∨ e = -1) (hx : ∀ t ∈ Icc a b, δ L T ≤ e * m.x t)
    (hq : ∀ t ∈ Icc a b, D ≤ qp (m.x t) (m.y t) (m.h t) ^ 2 ∧
      D ≤ qm (m.x t) (m.y t) (m.h t) ^ 2) :
    (b - a) * (ε c * D) ≤ outer m e p c T b - outer m e p c T a := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) := tent m (w.mem ht) hτ hend he
  have hx' (t : ℝ) (ht : t ∈ Icc a b) : e * m.x t ∈ Icc (δ L T) 1 :=
    ⟨hx t ht, by linarith [hh t ht, g.small, δ_pos L T, hx t ht]⟩
  apply gain w.le (g.outer_ac m w hx')
  filter_upwards [m.steps w] with t h ht
  obtain ⟨u, v, hu, _, dx, dy, _, dz⟩ := h ht
  simp only [Pi.zero_apply, add_zero] at dz
  refine ⟨_, g.deriv_outer m (hx t ht) dx dy dz, ?_⟩
  exact (mul_le_mul_of_nonneg_left (Q_lower hu (hq t ht).1 (hq t ht).2) g.eps_pos.le).trans
    (g.comparison hu he (hx t ht) (hh t ht).1 (hh t ht).2 _ _)

end Ready
end STLC.Sharp
