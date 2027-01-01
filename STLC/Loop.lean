module

public import STLC.Outward

@[expose] public section

/-! Matching the two legs at fixed x. The turn lasts 2a⁴. Its cost
is one power of a smaller than the leading gain. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace STLC.Out
variable {a b ℓ S k : ℝ}

private lemma returning (ha : 0 < a) (hk : |2 * k| ≤ 1) :
    ∃ Z, Leg (a, k * a ^ 2, -2 * k * a) 0 a Z ∧ Z ≤ -(k ^ 2 * a ^ 7 / 7) := by
  let x := fun t => a - t
  let y := fun t => k * (a - t) ^ 2
  let h := fun t => -2 * k * (a - t)
  have dx (t : ℝ) : HasDerivAt x (-1) t := (hasDerivAt_id' t).const_sub a
  have c : Curve x y h (-1) 0 a := by
    refine ⟨ha.le, by norm_num, fun t _ => dx t, ?_, ?_⟩
    · intro t _
      apply ((dx t |>.fun_pow 2).const_mul k).congr_deriv
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, x, h]
      ring
    · intro t _
      exact ⟨2 * k, ((dx t).const_mul (-2 * k)).congr_deriv (by ring), hk⟩
  let f := fun t => k ^ 2 * (a - t) ^ 7 / 7
  let g := fun t => -(k ^ 2 * (a - t) ^ 6)
  have df (t : ℝ) (_ : t ∈ Icc 0 a) : HasDerivAt f (g t) t := by
    apply (((dx t |>.fun_pow 7).const_mul (k ^ 2)).div_const 7).congr_deriv
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, x, g]
    ring
  have he (t : ℝ) (_ : t ∈ Icc 0 a) : cost (-1) (x t) (y t) (h t) ≤ g t := by
    apply le_of_eq
    unfold cost Q qm qp x y h g
    ring
  refine ⟨toll x y h (-1) 0 a, ?_, ?_⟩
  · simpa [x, y, h, show (0 : Triple) = (0, 0, 0) from rfl] using c.leg
  · simpa [f] using c.le_primitive df (by unfold g; fun_prop) he

namespace Scale
variable (c : Scale ℓ a b S)
include c

private lemma size_turn (hs : 6 * (ℓ + 1) * a ≤ 1) :
    3 * (2 * (ℓ + 1) * S / a) ≤ a ^ 4 := by
  have ha := c.pos
  have hl := c.big
  field_simp
  linarith only [mul_le_mul_of_nonneg_left c.size (by linarith : 0 ≤ 6 * (ℓ + 1)),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ a ^ 5)]

lemma turn (hs : 6 * (ℓ + 1) * a ≤ 1) :
    ∃ Z, Leg (a, S * F a b a, S * (G a b a - F a b a / 2) / a)
      (a, S * F a b a, -2 * S * F a b a / a) (2 * a ^ 4) Z ∧
      |Z| ≤ 1200 * (2 * (ℓ + 1) * S) ^ 2 * a ^ 4 := by
  have ha := c.pos
  have hl := c.big
  have sp := c.sp
  have he : a * (2 * (ℓ + 1) * S / a) = 2 * (ℓ + 1) * S := by field_simp
  have hH : 0 ≤ 2 * (ℓ + 1) * S / a := by
    have : 0 < ℓ := by linarith
    positivity
  have hm : a ^ 4 * (2 * (ℓ + 1) * S / a) ≤ 2 * (ℓ + 1) * S :=
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le c.small (by norm_num)) hH).trans_eq he
  have hf := c.bounds (right_mem_Icc.mpr c.le)
  have h₁ : |S * F a b a| ≤ 2 * (ℓ + 1) * S := by
    rw [abs_of_nonneg (mul_nonneg sp.le hf.1)]
    nlinarith [hf.2.1]
  have h₂ : |S * (G a b a - F a b a / 2) / a| ≤ 2 * (ℓ + 1) * S / a := by
    rw [abs_div, abs_of_pos ha, abs_mul, abs_of_pos sp]
    apply div_le_div_of_nonneg_right _ ha.le
    linarith only [mul_le_mul_of_nonneg_left (c.velocity (right_mem_Icc.mpr c.le)) sp.le]
  have h₃ : |-2 * S * F a b a / a| ≤ 2 * (ℓ + 1) * S / a := by
    rw [abs_div, abs_of_pos ha, abs_of_nonpos (by
      have := mul_nonneg sp.le hf.1
      linarith : -2 * S * F a b a ≤ 0)]
    apply div_le_div_of_nonneg_right _ ha.le
    nlinarith [hf.2.1]
  obtain ⟨Z, hZ, hz, _⟩ := Bridge.connect (y' := S * F a b a)
    (by positivity : 0 < a ^ 4) (by rw [abs_of_pos ha]; exact c.small : |a| ≤ 1)
    (by rw [abs_of_pos ha]; exact he.le : |a| * (2 * (ℓ + 1) * S / a) ≤ 2 * (ℓ + 1) * S)
    hm (c.size_turn hs) h₁ (by rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) hH) h₂ h₃
  exact ⟨Z, hZ, hz⟩

lemma inward (hs : 6 * (ℓ + 1) * a ≤ 1) :
    ∃ Z, Leg (a, S * F a b a, -2 * S * F a b a / a) 0 a Z ∧
      Z ≤ -(S ^ 2 * a ^ 3 * F a b a ^ 2 / 7) := by
  have ha := c.pos
  have sp := c.sp
  have hf := c.bounds (right_mem_Icc.mpr c.le)
  have hb : |2 * (S * F a b a / a ^ 2)| ≤ 1 := by
    have hh := c.size_turn hs
    rw [abs_of_nonneg (by have := hf.1; positivity)]
    field_simp at hh ⊢
    have h1 : a ^ 5 ≤ a ^ 2 := pow_le_pow_of_le_one ha.le c.small (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hf.2.1 sp.le,
      mul_nonneg sp.le (show 0 ≤ ℓ by linarith [c.big])]
  obtain ⟨Z, hz, hZ⟩ := returning ha hb
  rw [div_mul_cancel₀ _ (by positivity : a ^ 2 ≠ 0),
    show -2 * (S * F a b a / a ^ 2) * a = -2 * S * F a b a / a by field_simp] at hz
  refine ⟨Z, hz, hZ.trans_eq ?_⟩
  field_simp

/-- A strict gap absorbs the turn, the startup correction and the final radius. -/
theorem negative (hs : 6 * (ℓ + 1) * a ≤ 1)
    (hg : 4 * ℓ - 9 / 14 * ℓ ^ 2 + (2 * ℓ + 4800 * (ℓ + 1) ^ 2 + 2) * a ≤ 0) :
    ∃ Z, Leg 0 0 (2 * a + 2 * a ^ 4) Z ∧ Z ≤ -2 * (S ^ 2 * a ^ 4) := by
  obtain ⟨U, hu, hU⟩ := c.outward hs
  obtain ⟨V, hv, hV⟩ := c.turn hs
  obtain ⟨W, hw, hW⟩ := c.inward hs
  refine ⟨U + V + W, ?_, ?_⟩
  · rw [show 2 * a + 2 * a ^ 4 = a + 2 * a ^ 4 + a by ring]
    exact (hu.join hv).join hw
  have ha := c.pos
  have hl := c.big
  obtain ⟨hf, hf', hg₁, hg₂⟩ := c.bounds (right_mem_Icc.mpr c.le)
  have hsq : ℓ ^ 2 - 2 * ℓ * a ^ 2 ≤ F a b a ^ 2 := by
    nlinarith [c.finish, mul_le_mul_of_nonneg_left hg₂ (by linarith : 0 ≤ ℓ),
      sq_nonneg (ℓ - F a b a)]
  have hgap : 4 * ℓ - F a b a ^ 2 / 2 + a ^ 2 * F a b a / 2 +
      4800 * (ℓ + 1) ^ 2 * a - F a b a ^ 2 / 7 ≤ -2 * a := by
    have hl' : 0 ≤ ℓ := by linarith
    have hla := mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le c.small
      (by norm_num : (2 : ℕ) ≠ 0)) hl'
    linarith only [hg, hsq, mul_le_mul_of_nonneg_left hf' (sq_nonneg a),
      mul_nonneg hl' (sq_nonneg a), hla]
  linarith only [hU, (abs_le.mp hV).2, hW,
    mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ S ^ 2 * a ^ 3)]

end Scale

theorem loops {ℓ : ℝ} (hl : 56 / 9 < ℓ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ Z, Leg 0 0 (2 * a + 2 * a ^ 4) Z ∧ Z ≤ -2 * radius ℓ a := by
  have h₁ : Tendsto (fun a : ℝ => 6 * (ℓ + 1) * a) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (show ContinuousAt (fun a : ℝ => 6 * (ℓ + 1) * a) 0 by fun_prop))
  have h₂ : Tendsto (fun a : ℝ => 4 * ℓ - 9 / 14 * ℓ ^ 2 + (2 * ℓ + 4800 * (ℓ + 1) ^ 2 + 2) * a)
      (𝓝[>] 0) (𝓝 (4 * ℓ - 9 / 14 * ℓ ^ 2)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (show ContinuousAt (fun a : ℝ => 4 * ℓ - 9 / 14 * ℓ ^ 2 + (2 * ℓ + 4800 * (ℓ + 1) ^ 2 + 2) * a) 0
        by fun_prop))
  have hg : 4 * ℓ - 9 / 14 * ℓ ^ 2 < 0 := by nlinarith
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h₂.eventually (gt_mem_nhds hg)] with a ha ha1 hs hgap
  exact (make_scale (by linarith : 1 ≤ ℓ) ha (le_of_lt ha1)).negative (le_of_lt hs)
    (le_of_lt hgap)

end STLC.Out
