module

public import STLC.Upper
public import STLC.Lower

@[expose] public section

/-! The two logarithmic limits. All uses of real suprema below include
the relevant nonemptiness and boundedness proofs. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace STLC

variable {T L r u : ℝ}

lemma radii_sandwich (hr : 0 < r) (hball : Metric.ball (0 : State) r ⊆ reachable X T)
    (hub : ∀ s : ℝ, (-s) • ez ∈ reachable X T → s ≤ u) :
    r ≤ b T ∧ b T ≤ d T ∧ d T ≤ u := by
  let A := {s : ℝ | 0 ≤ s ∧ (-s) • ez ∈ reachable X T}
  let C := {v : ℝ | 0 < v ∧ Metric.ball (0 : State) v ⊆ reachable X T}
  have ha : BddAbove A := ⟨u, fun s hs => hub s hs.2⟩
  have h0 : (0 : ℝ) ∈ A := by
    refine ⟨le_rfl, hball ?_⟩
    simpa using Metric.mem_ball_self (x := (0 : State)) hr
  have hd0 : 0 ≤ d T := le_csSup ha h0
  -- An open ball gives all smaller depths. Its own radius need not be attained.
  have hdb : d T ∈ upperBounds C := by
    intro v hv
    by_contra! h
    obtain ⟨s, hds, hsv⟩ := exists_between h
    have hs := hd0.trans hds.le
    have hsm : (-s) • ez ∈ Metric.ball (0 : State) v := by
      rwa [Metric.mem_ball, dist_zero_right, axis_norm, abs_of_nonneg hs]
    exact hds.not_ge (le_csSup ha (show s ∈ A from ⟨hs, hv.2 hsm⟩))
  have hc : r ∈ C := ⟨hr, hball⟩
  exact ⟨le_csSup (show BddAbove C from ⟨d T, hdb⟩) hc,
    csSup_le (show C.Nonempty from ⟨r, hc⟩) (fun _ h => hdb h),
    csSup_le (show A.Nonempty from ⟨0, h0⟩) (fun s h => hub s h.2)⟩

/-- A coarse bound suffices to justify the suprema even away from the
small-time interval. It is not used for the sharp upper estimate. -/
private lemma bounded_axis {s : ℝ} (h : (-s) • ez ∈ reachable X T) : s ≤ T ^ 7 := by
  rw [axis_eq] at h
  obtain ⟨τ, hτ, m, hq⟩ := (reachable_iff (R := 0)).1 h
  have ht := hτ.1.trans hτ.2
  have hz : m.z τ = -s := congrArg (fun p : State => p 3) hq
  have hy (t : ℝ) (hmem : t ∈ Icc 0 τ) : |m.y t| ≤ T ^ 2 := by
    have dy := m.dy_linear (c := T) ⟨le_rfl, hmem.1, hmem.2⟩ 0 (by
      intro r hr
      rw [sub_zero]
      exact (m.h_bound ⟨hr.1, hr.2.trans hmem.2⟩).trans (hr.2.trans (hmem.2.trans hτ.2)))
    simp only [m.y0, sub_zero, mul_zero] at dy
    rw [sq]
    exact dy.trans (mul_le_mul_of_nonneg_right (hmem.2.trans hτ.2) ht)
  have hi : (τ - 0) * (-(T ^ 6)) ≤ m.z τ - m.z 0 := by
    apply gain hτ.1 m.az
    filter_upwards [m.step] with t hs hmem
    obtain ⟨u, _, hu, _, _, _, _, dz⟩ := hs hmem
    refine ⟨_, dz, ?_⟩
    have h₁ := pow_le_pow_left₀ (abs_nonneg _)
      ((m.x_bound hmem).trans (hmem.2.trans hτ.2)) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hy t hmem) 2
    rw [sq_abs] at h₁ h₂
    simp only [Pi.zero_apply, add_zero, cost]
    linarith only [Q_nonneg hu (m.x t) (m.y t) (m.h t),
      mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)]
  rw [m.z0, hz] at hi
  linarith only [hi, mul_le_mul_of_nonneg_right hτ.2 (by positivity : 0 ≤ T ^ 6)]

theorem radii_positive {T : ℝ} (ht : 0 < T) : 0 < b T ∧ b T ≤ d T ∧ 0 < d T := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (controllable_X T ht))
  obtain ⟨hrb, hbd, _⟩ := radii_sandwich hr hb (fun _ h => bounded_axis h)
  exact ⟨hr.trans_le hrb, hbd, hr.trans_le (hrb.trans hbd)⟩

namespace Sharp

lemma charge_log (ht : 0 < T) (L : ℝ) :
    T ^ 2 * log (charge L T) ≤ T ^ 2 * log 200000000 - 5 * L + 4 * T := by
  have hd := δ_pos L T
  rw [charge, log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_δ, log_pow]
  push_cast
  calc
    _ ≤ T ^ 2 * (log 200000000 + 5 * (-(L / T ^ 2)) - 4 * (1 - 1 / T)) :=
      mul_le_mul_of_nonneg_left (by linarith only [log_floor ht]) (sq_nonneg T)
    _ = T ^ 2 * log 200000000 - 5 * L + 4 * T - 4 * T ^ 2 := by field_simp; ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem upper_axis {A : ℝ} (ha : -1120 / 9 < A) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ u : ℝ, 0 < u ∧
      (∀ s : ℝ, (-s) • ez ∈ reachable X T → s ≤ u) ∧ T ^ 2 * log u < A := by
  obtain ⟨L, hl, hu⟩ := exists_between
    (show max 23 (-A / 5) < (224 : ℝ) / 9 from max_lt (by norm_num) (by linarith))
  obtain ⟨hl, hl'⟩ := max_lt_iff.mp hl
  obtain ⟨p, c, hp⟩ := choose_params hl hu
  have ht : Tendsto (fun T : ℝ => T ^ 2 * log 200000000 - 5 * L + 4 * T) (𝓝[>] 0) (𝓝 (-5 * L)) := by
    simpa using ((((right_zero.pow 2).mul_const (log 200000000)).sub_const (5 * L)).add
      (right_zero.const_mul 4))
  filter_upwards [hp.eventually_ready, ht.eventually_lt_const (by linarith : -5 * L < A)]
    with T g h
  exact ⟨charge L T, g.charge_pos, fun _ => g.axis_bound, (charge_log g.pos L).trans_lt h⟩

end Sharp

/-- A simultaneous open-interval squeeze. Neither radius is assumed attained. -/
theorem rate_interval {l h : ℝ} (hl : l < -1120 / 9) (hh : -1120 / 9 < h) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < b T ∧ b T ≤ d T ∧
      l < T ^ 2 * log (b T) ∧ T ^ 2 * log (b T) ≤ T ^ 2 * log (d T) ∧ T ^ 2 * log (d T) < h := by
  filter_upwards [lower_balls (by linarith : 1120 / 9 < -l), Sharp.upper_axis hh]
    with T hlo hup
  obtain ⟨r, hr, hball, h₁⟩ := hlo
  obtain ⟨u, _, hub, h₂⟩ := hup
  obtain ⟨hrb, hbd, hdu⟩ := radii_sandwich hr hball hub
  have hb := hr.trans_le hrb
  have hd := hb.trans_le hbd
  rw [neg_neg] at h₁
  exact ⟨hb, hbd, h₁.trans_le (mul_le_mul_of_nonneg_left (log_le_log hr hrb) (sq_nonneg _)),
    mul_le_mul_of_nonneg_left (log_le_log hb hbd) (sq_nonneg _),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_le_log hd hdu) (sq_nonneg _)) h₂⟩

theorem theorem_1_2 :
    Tendsto (fun T : ℝ => T ^ 2 * Real.log (b T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) ∧
    Tendsto (fun T : ℝ => T ^ 2 * Real.log (d T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) := by
  have below (l : ℝ) (hl : l < -1120 / 9) := rate_interval hl (by norm_num : (-1120 : ℝ) / 9 < 0)
  have above (h : ℝ) (hh : -1120 / 9 < h) := rate_interval (by norm_num : (-125 : ℝ) < -1120 / 9) hh
  constructor <;> apply tendsto_order.mpr <;> constructor
  · intro l hl
    filter_upwards [below l hl] with T h using h.2.2.1
  · intro u hu
    filter_upwards [above u hu] with T h using h.2.2.2.1.trans_lt h.2.2.2.2
  · intro l hl
    filter_upwards [below l hl] with T h using h.2.2.1.trans_le h.2.2.2.1
  · intro u hu
    filter_upwards [above u hu] with T h using h.2.2.2.2

end STLC
