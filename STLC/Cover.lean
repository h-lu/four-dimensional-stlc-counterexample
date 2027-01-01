module

public import STLC.Bridge

@[expose] public section

/-! From one negative loop to an open Euclidean ball. Positive height
is obtained at x = 0 with a constant-position middle segment. -/
noncomputable section
open Set Real
namespace STLC

variable {d D E U V s R T : ℝ}

private lemma hold (hd : 0 ≤ d) (y : ℝ) :
    Leg (0, y, 0) (0, y, 0) d ((17 / 2) * y ^ 2 * d) := by
  have hc : Curve (fun _ => 0) (fun _ => y) (fun _ => 0) 0 0 d :=
    ⟨hd, by norm_num, fun t _ => hasDerivAt_const t 0, fun t _ => hasDerivAt_const t y,
      fun t _ => ⟨0, hasDerivAt_const t 0, by norm_num⟩⟩
  have h := hc.leg
  rw [sub_zero, toll, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  convert h using 1
  unfold cost Q qp qm
  ring

lemma positive_loop (hd : 0 < d) (hd' : d ≤ 1 / 3) :
    ∃ Z, Leg 0 0 (5 * d) Z ∧ d ^ 7 ≤ Z := by
  have hv : 3 * d ^ 2 ≤ d := by nlinarith
  have h₁ : |(0 : ℝ)| * d ^ 2 ≤ d ^ 3 := by simpa using pow_nonneg hd.le 3
  have h₂ : d * d ^ 2 ≤ d ^ 3 := by exact le_of_eq (by ring)
  obtain ⟨U, hU, _, hu⟩ := Bridge.connect (y := 0) (y' := d ^ 3) (h := 0) (j := 0)
    hd (by norm_num) h₁ h₂ hv (by simp; positivity)
    (by rw [sub_zero, abs_of_pos (by positivity)]; exact le_of_eq (by ring))
    (by simp; positivity) (by simp; positivity)
  obtain ⟨V, hV, _, hv'⟩ := Bridge.connect (y := d ^ 3) (y' := 0) (h := 0) (j := 0)
    hd (by norm_num) h₁ h₂ hv (by rw [abs_of_pos (by positivity)])
    (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; exact le_of_eq (by ring))
    (by simp; positivity) (by simp; positivity)
  refine ⟨U + (17 / 2) * (d ^ 3) ^ 2 * d + V, ?_, ?_⟩
  · rw [show 5 * d = 2 * d + d + 2 * d by ring]
    exact (hU.join (hold hd.le _)).join hV
  · linarith [hu rfl, hv' rfl, pow_pos hd 7]

lemma steer {x y h : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < R)
    (hs : 3 * R ≤ d ^ 2) (hb : 1200 * R * d ≤ 1)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hh : |h| ≤ R) :
    ∃ Z, Leg 0 (x, y, h) (3 * d) Z ∧ |Z| ≤ R := by
  have hr' : R ≤ d := by nlinarith
  have hx' : |x| ≤ d := hx.trans hr'
  have h₁ : |x| * (R / d) ≤ R := calc
    _ ≤ d * (R / d) := mul_le_mul_of_nonneg_right hx' (by positivity)
    _ = _ := by field_simp
  have h₂ : d * (R / d) = R := by field_simp
  have h₃ : 3 * (R / d) ≤ d := by field_simp; linarith
  obtain ⟨Z, hZ, hz, _⟩ := Bridge.connect (y := 0) (y' := y) (h := 0) (j := h)
    hd (hx'.trans hd') h₁ h₂.le h₃ (by simpa using hr.le)
    (by simpa [h₂] using hy) (by simp; positivity)
    (hh.trans ((le_div_iff₀ hd).mpr (mul_le_of_le_one_right hr.le hd')))
  have hslide := slide (u := x / d) hd.le
    (by rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]; exact hx') (div_mul_cancel₀ x hd.ne')
  refine ⟨Z, ?_, hz.trans ?_⟩
  · rw [show 3 * d = d + 2 * d by ring]
    simpa using hslide.join hZ
  · linarith only [mul_le_mul_of_nonneg_right hb hr.le]

private lemma scale_to (hl : Leg 0 0 D U) (hs : 0 ≤ s / U) (hs' : s / U ≤ 1)
    (hu : U ≠ 0) : Leg 0 0 D s := by
  have ht : |√(s / U)| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_one.mpr hs'
  have h := hl.scaled_loop ht
  rwa [sq_sqrt hs, div_mul_cancel₀ _ hu] at h

lemma vertical (hn : Leg 0 0 D U) (hp : Leg 0 0 E V)
    (hr : 0 < R) (hu : U ≤ -2 * R) (hv : 2 * R ≤ V)
    (hs : |s| ≤ 2 * R) : ∃ t, (t = D ∨ t = E) ∧ Leg 0 0 t s := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hs
  rcases le_total s 0 with h | h
  · have hu' : U < 0 := by linarith
    refine ⟨D, Or.inl rfl, scale_to hn (div_nonneg_of_nonpos h hu'.le) ?_ hu'.ne⟩
    exact (div_le_iff_of_neg hu').mpr (by linarith)
  · have hv' : 0 < V := by linarith
    refine ⟨E, Or.inr rfl, scale_to hp (div_nonneg h hv'.le) ?_ hv'.ne'⟩
    exact (div_le_iff₀ hv').mpr (by linarith)

theorem cover (hn : Leg 0 0 D U) (hd : 0 < d) (hd' : d ≤ 1 / 3)
    (hr : 0 < R) (hu : U ≤ -2 * R) (hv : 2 * R ≤ d ^ 7)
    (hs : 3 * R ≤ d ^ 2) (hb : 1200 * R * d ≤ 1) (ht : D + 3 * d ≤ T) (ht' : 8 * d ≤ T) :
    Metric.ball (0 : State) R ⊆ reachable X T := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right] at hp
  have h (i : Fin 4) : |p i| ≤ R := (coord_bound p i).trans hp.le
  obtain ⟨Z, hZ, hz⟩ := steer hd (by linarith) hr hs hb (h 0) (h 1) (h 2)
  obtain ⟨V, hV, hv'⟩ := positive_loop hd hd'
  have hc : |p 3 - Z| ≤ 2 * R := (abs_sub _ _).trans (by linarith [h 3])
  obtain ⟨t, he, hloop⟩ := vertical hn hV hr hu (hv.trans hv') hc
  have ht'' : t + 3 * d ≤ T := by rcases he with rfl | rfl <;> linarith
  simpa using (hloop.join hZ).reach ht''

end STLC
