module

public import STLC.Weight

@[expose] public section

/-! A comparison on arbitrary short subintervals, and the hyperplane
obstruction for each even drift. We keep the peak of the actual trajectory. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace STLC

namespace Peak

def K (k : ℕ) : ℝ := ((2 * k + 1).factorial : ℝ) * 8 ^ (2 * k + 1)

lemma K_pos (k : ℕ) : 0 < K k := by unfold K; positivity

/-- Exponential decay against the cost of a half-height, half-width interval. -/
lemma scale (k : ℕ) {a : ℝ} (ha : 0 < a) :
    exp (-(1 / (4 * a))) ≤ K k * (a / 2) ^ (2 * k + 1) := by
  let n := 2 * k + 1
  have h := Real.pow_div_factorial_le_exp (1 / (4 * a)) (by positivity) n
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  change 1 ≤ (n.factorial : ℝ) * 8 ^ n * (a / 2) ^ n * exp (1 / (4 * a))
  calc
    _ = (n.factorial : ℝ) * 8 ^ n * (a / 2) ^ n * ((1 / (4 * a)) ^ n / n.factorial) := by
      rw [mul_assoc (n.factorial : ℝ), ← mul_pow, ← mul_div_assoc,
        mul_assoc (n.factorial : ℝ), ← mul_pow]
      have : 8 * (a / 2) * (1 / (4 * a)) = 1 := by field_simp; ring
      rw [this, one_pow, mul_one, div_self hf.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

variable {k : ℕ} {τ : ℝ}

lemma at_peak (m : Motion (fun x => x ^ (2 * k)) τ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1 / 20)
    (hcost : 2 * τ ^ 3 * K k ≤ 1) (hx : m.x τ = 0)
    {s : ℝ} (hs : s ∈ Icc 0 τ) (hm : ∀ t ∈ Icc 0 τ, |m.x t| ≤ |m.x s|) :
    0 ≤ m.z τ := by
  let a := |m.x s|
  have hsa : a ≤ s := m.x_bound hs
  have hat := hsa.trans hs.2
  rcases (abs_nonneg (m.x s)).eq_or_lt with hzero | hpos
  · have h := gain (c := 0) hτ m.az (by
      filter_upwards [m.step] with t ht hmem
      obtain ⟨u, v, hu, _, _, _, _, hz⟩ := ht hmem
      have hxt : m.x t = 0 := abs_nonpos_iff.mp (by linarith [hm t hmem])
      refine ⟨_, hz, ?_⟩
      have hn : 0 ≤ m.x t ^ (2 * k) := Even.pow_nonneg (even_two_mul _) _
      unfold cost
      rw [hxt, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_mul, sub_zero]
      exact add_nonneg (Q_nonneg hu _ _ _) (by rw [hxt] at hn; exact hn))
    simpa [m.z0] using h
  have ha : 0 < a := hpos
  let B := 1 / (4 * a)
  have hB : 0 ≤ B := by unfold B; positivity
  have hAB : 2 * a * (5 + B) ≤ 1 := by
    rw [show 2 * a * (5 + B) = 10 * a + 1 / 2 by unfold B; field_simp; ring]
    linarith
  let r := s - a / 2
  have hr : 0 ≤ r := by unfold r; linarith
  have hrs : r ≤ s := by unfold r; linarith
  -- The penalty is bounded below separately on three adjacent intervals.
  -- Only the middle interval needs a positive lower bound.
  have cmp := fun {l d floor : ℝ} (w : Window τ l d) =>
    Rough.increment (r := floor) m w ha.le (by linarith) hB hAB (fun t ht => hm t (w.mem ht))
  have nonneg : ∀ t, 0 ≤ m.x t ^ (2 * k) := fun _ => Even.pow_nonneg (even_two_mul _) _
  have h₁ := cmp (l := 0) (d := r) ⟨le_rfl, hr, hrs.trans hs.2⟩ (floor := 0) (fun t _ => nonneg t)
  have h₂ := cmp (l := r) (d := s) ⟨hr, hrs, hs.2⟩ (floor := (a / 2) ^ (2 * k)) (by
    intro t ht
    have hd := m.dx ⟨hr.trans ht.1, ht.2, hs.2⟩
    have hl : a / 2 ≤ |m.x t| := by
      have hdiff : a - |m.x t| ≤ s - t := (abs_sub_abs_le_abs_sub _ _).trans hd
      have ht' : s - a / 2 ≤ t := ht.1
      linarith
    exact (pow_le_pow_left₀ (by positivity) hl (2 * k)).trans_eq ((even_two_mul k).pow_abs _))
  have h₃ := cmp (l := s) (d := τ) ⟨hs.1, hs.2, le_rfl⟩ (floor := 0) (fun t _ => nonneg t)
  rw [Rough.lift_eq m B 0 m.x0, m.z0] at h₁
  rw [Rough.lift_eq m B τ hx] at h₃
  have loss : 2 * τ ^ 3 * exp (-B) ≤ (a / 2) ^ (2 * k + 1) := calc
    _ ≤ 2 * τ ^ 3 * (K k * (a / 2) ^ (2 * k + 1)) :=
      mul_le_mul_of_nonneg_left (scale k ha) (by positivity)
    _ = (2 * τ ^ 3 * K k) * (a / 2) ^ (2 * k + 1) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hcost
  rw [pow_succ (a / 2)] at loss
  unfold r at h₁ h₂
  linarith only [h₁, h₂, h₃, loss]

theorem section_bound (k : ℕ) :
    ∃ Tₖ : ℝ, 0 < Tₖ ∧ ∀ T : ℝ, 0 < T → T ≤ Tₖ →
      reachable (Y k) T ∩ {p : State | p 0 = 0} ⊆ {p | 0 ≤ p 3} := by
  have hk := K_pos k
  refine ⟨min (1 / 20) (1 / (2 * K k)), by positivity, ?_⟩
  rintro T _ ht p ⟨hp, hx⟩
  obtain ⟨τ, hτ, m, rfl⟩ := (reachable_iff (R := fun x => x ^ (2 * k))).1 hp
  have hs := hτ.2.trans (ht.trans (min_le_left _ _))
  have hcost : 2 * τ ^ 3 * K k ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * K k)).mp
      (hτ.2.trans (ht.trans (min_le_right _ _)))
    have hpw : τ ^ 3 ≤ τ := pow_le_of_le_one hτ.1 (by linarith) (by norm_num)
    linarith only [h, mul_le_mul_of_nonneg_right hpw hk.le]
  obtain ⟨s, hs', hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ.1)
    (m.x_cont hτ.1).abs
  exact at_peak m hτ.1 hs hcost hx hs' (fun _ ht' => hm ht')

end Peak

theorem not_controllable_Y (k : ℕ) : ¬controllable (Y k) := by
  obtain ⟨T, ht, hsec⟩ := Peak.section_bound k
  intro h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h T ht))
  have hq : (-(r / 2)) • ez ∈ reachable (Y k) T := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, axis_norm, abs_of_pos (by positivity)]
    linarith
  rw [axis_eq] at hq
  have bad : 0 ≤ -(r / 2) := hsec T ht le_rfl ⟨hq, rfl⟩
  linarith

end STLC
