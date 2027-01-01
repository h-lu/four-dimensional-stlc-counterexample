module

public import STLC.Loop
public import STLC.SmallTime

@[expose] public section

/-! Reaching a ball, with the lower logarithmic estimate in a form that
does not yet use boundedness or positivity of either supremum. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace STLC

namespace Out
variable {a T ℓ α : ℝ}

lemma radius_pos (ℓ : ℝ) (ha : 0 < a) : 0 < radius ℓ a := by
  unfold radius amp
  positivity

lemma small_cover (hl : 56 / 9 < ℓ) (ha : 0 < a) (ha' : a ≤ 1 / 1200)
    (ht : 2 * a + 8 * a ^ 2 ≤ T)
    (hn : ∃ Z, Leg 0 0 (2 * a + 2 * a ^ 4) Z ∧ Z ≤ -2 * radius ℓ a) :
    Metric.ball (0 : State) (radius ℓ a) ⊆ reachable X T := by
  have h1 : a ≤ 1 := by linarith
  have c := make_scale (by linarith : 1 ≤ ℓ) ha h1
  have hr : radius ℓ a ≤ a ^ 16 := by
    unfold radius
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.sp.le c.size 2)
      (by positivity : 0 ≤ a ^ 4)).trans_eq
    ring
  have aux (n : ℕ) (hn : n + 1 ≤ 16) : radius ℓ a ≤ a * a ^ n :=
    hr.trans ((pow_le_pow_of_le_one ha.le h1 hn).trans_eq (by rw [pow_succ, mul_comm]))
  have h2 := pow_le_of_le_one ha.le h1 (by norm_num : (2 : ℕ) ≠ 0)
  obtain ⟨Z, hz, hZ⟩ := hn
  apply cover (d := a ^ 2) hz (by positivity) (by linarith) (radius_pos ℓ ha) hZ
  · linarith only [aux 14 (by norm_num), mul_le_mul_of_nonneg_right ha'
      (by positivity : 0 ≤ a ^ 14), pow_pos ha 14]
  · linarith only [aux 4 (by norm_num), mul_le_mul_of_nonneg_right ha'
      (by positivity : 0 ≤ a ^ 4), pow_pos ha 4]
  · have hr' : radius ℓ a ≤ 1 / 1200 := (hr.trans (pow_le_of_le_one ha.le h1 (by norm_num))).trans ha'
    nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg a)]
  · linarith [pow_le_pow_of_le_one ha.le h1 (by norm_num : (2 : ℕ) ≤ 4), sq_nonneg a]
  · linarith

lemma balls (hl : 56 / 9 < ℓ) (hp : 0 < α) (hs : α < 1 / 2) :
    ∀ᶠ T : ℝ in 𝓝[>] 0,
      Metric.ball (0 : State) (radius ℓ (α * T)) ⊆ reachable X T := by
  have h := right_mul hp
  have h₀ : Tendsto (fun T : ℝ => 2 * α + 8 * α ^ 2 * T) (𝓝[>] 0) (𝓝 (2 * α)) := by
    simpa using (right_zero.const_mul (8 * α ^ 2)).const_add (2 * α)
  filter_upwards [right_pos, h.eventually (loops hl), (tendsto_nhdsWithin_iff.mp h).1.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 1200), h₀.eventually_lt_const (by linarith : 2 * α < 1)]
    with T ht hloop ha' hb
  exact small_cover hl (mul_pos hp ht) ha'.le
    (by linarith only [mul_le_mul_of_nonneg_right hb.le ht.le]) hloop

lemma radius_log (hp : 0 < α) (ht : 0 < T) (ℓ : ℝ) :
    -16 * T / α - 5 * ℓ / α ^ 2 ≤ T ^ 2 * log (radius ℓ (α * T)) := by
  have ha := mul_pos hp ht
  rw [radius, log_mul (by unfold amp; positivity) (by positivity), log_pow, amp,
    log_mul (by positivity) (by positivity), log_pow, log_exp, log_pow]
  push_cast
  calc
    _ ≤ T ^ 2 * (16 * (1 - 1 / (α * T)) - 5 * (ℓ / (α * T) ^ 2)) := by
      field_simp
      nlinarith [show 0 ≤ α ^ 2 * T ^ 2 by positivity]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (log_floor ha) (sq_nonneg T)]

end Out

/-- A vertical margin of size exp(−L/T²), for every L above the critical cost. -/
theorem lower_balls {L : ℝ} (hL : 1120 / 9 < L) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : State) r ⊆ reachable X T ∧
      -L < T ^ 2 * log r := by
  obtain ⟨ℓ, hl, hu⟩ := exists_between (show (56 : ℝ) / 9 < L / 20 by linarith)
  have hc : Tendsto (fun α : ℝ => L * α ^ 2) (𝓝[<] (1 / 2)) (𝓝 (L * (1 / 2) ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (show ContinuousAt (fun α : ℝ => L * α ^ 2) (1 / 2) by fun_prop)
  have he : ∀ᶠ α : ℝ in 𝓝[<] (1 / 2), 0 < α ∧ α < 1 / 2 ∧ 5 * ℓ < L * α ^ 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin, hc.eventually_const_lt (by linarith : 5 * ℓ < L * (1 / 2) ^ 2)]
      with α hp hs hh using ⟨hp, hs, hh⟩
  obtain ⟨α, hp, hs, hh⟩ := he.exists
  have hlt : -L < -(5 * ℓ / α ^ 2) := neg_lt_neg ((div_lt_iff₀ (by positivity)).mpr hh)
  have lim : Tendsto (fun T : ℝ => -16 * T / α - 5 * ℓ / α ^ 2) (𝓝[>] 0) (𝓝 (-(5 * ℓ / α ^ 2))) := by
    simpa using (((right_zero.const_mul (-16)).div_const α).sub_const (5 * ℓ / α ^ 2))
  filter_upwards [Out.balls hl hp hs, right_pos, lim.eventually_const_lt hlt] with T hb ht h
  exact ⟨_, Out.radius_pos ℓ (mul_pos hp ht), hb, h.trans_le (Out.radius_log hp ht ℓ)⟩

theorem controllable_X : controllable X := by
  intro T hT
  have he := (lower_balls (by norm_num : (1120 : ℝ) / 9 < 125)).and (right_zero.eventually_lt_const hT)
  obtain ⟨t, ⟨r, hr, hb, _⟩, ht⟩ := he.exists
  exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨r, hr, hb.trans (reach_mono X ht.le)⟩)

end STLC
