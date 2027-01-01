module

public import STLC.Trace
public import STLC.Outer

@[expose] public section

/-!
Comparison across one selected excursion. Only one of its two endpoints
has an adverse boundary contribution. The one-sided trace inside the
excursion absorbs that contribution up to a uniform multiple of δ⁵.
-/
noncomputable section
open Set Real
namespace STLC.Sharp

variable {L p c T τ a b e s : ℝ}

/-- The rate charged per unit time, with half a T⁴ available on each
excursion that reaches the selection threshold. -/
def charge (L T : ℝ) := 200000000 * δ L T ^ 5 / T ^ 4

namespace Ready
variable (g : Ready L p c T)
include g

lemma charge_pos : 0 < charge L T := by
  have := g.pos
  unfold charge δ
  positivity

lemma below (m : Motion 0 τ) (hτ : τ ≤ T) (w : Window τ a b)
    (hx : ∀ t ∈ Icc a b, |m.x t| ≤ T ^ 4) :
    -(b - a) * charge L T ≤ Rough.lift m (B L T) b - Rough.lift m (B L T) a := by
  have ht := g.pos
  have ht4 := pow_le_one₀ ht.le g.small (n := 4)
  have hd := δ_pos L T
  have hd1 : δ L T ≤ 1 := by linarith [g.cut_small]
  have hc : 2 * exp (-(B L T)) * τ ^ 2 ≤ charge L T := by
    rw [exp_B, charge, le_div_iff₀ (by positivity)]
    have hτ2 := pow_le_one₀ w.nonneg (hτ.trans g.small) (n := 2)
    have hs := pow_le_pow_of_le_one hd.le hd1 (by decide : (5 : ℕ) ≤ 8)
    calc
      _ ≤ 2 * δ L T ^ 8 * τ ^ 2 := mul_le_of_le_one_right (by positivity) ht4
      _ ≤ 2 * δ L T ^ 8 := mul_le_of_le_one_right (by positivity) hτ2
      _ ≤ _ := by linarith [pow_pos hd 5]
  apply le_trans _ (Rough.increment m w (by positivity) ht4 g.B_pos g.fit hx
    (r := 0) (fun _ _ => le_rfl))
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr w.le)]

lemma outer_mono (m : Motion 0 τ) (hτ : τ ≤ T) (hend : m.x τ = 0)
    (w : Window τ a b) (he : e = 1 ∨ e = -1)
    (hx : ∀ t ∈ Icc a b, δ L T ≤ e * m.x t) :
    outer m e p c T a ≤ outer m e p c T b := by
  have h := g.outer_gain m w hτ hend he hx (D := 0) (fun _ _ => ⟨sq_nonneg _, sq_nonneg _⟩)
  simpa using h

lemma pay_trace (m : Motion 0 τ) (hτ : τ ≤ T) (hend : m.x τ = 0)
    (w : Window τ a b) (hl : δ L T ≤ b - a)
    (he : (e = 1 ∧ s = a) ∨ (e = -1 ∧ s = b)) (hs : e * m.x s = δ L T)
    (hx : ∀ t ∈ Icc a b, δ L T ≤ e * m.x t) :
    T * δ L T * m.y s ^ 2 - 100000000 * δ L T ^ 5 ≤ outer m e p c T b - outer m e p c T a := by
  have he' : e = 1 ∨ e = -1 := he.imp And.left And.left
  have hd := δ_pos L T
  rcases Trace.inside m w hd hl he hs hx with h | ⟨i, j, hi, hij, hj, hg⟩
  · have h₁ : m.y s ^ 2 ≤ (10000 * δ L T ^ 2) ^ 2 := sq_le_sq.mpr (h.trans (le_abs_self _))
    have h₂ := mul_le_mul_of_nonneg_right g.small (mul_nonneg hd.le (sq_nonneg (m.y s)))
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hd.le, g.outer_mono m hτ hend w he' hx]
  · have hji : i ≤ j := by linarith
    have hm₁ := g.outer_mono m hτ hend (w.sub le_rfl hi (hji.trans hj)) he'
      (fun t ht => hx t (Icc_subset_Icc_right (hji.trans hj) ht))
    have hm₂ := g.outer_mono m hτ hend (w.sub (hi.trans hji) hj le_rfl) he'
      (fun t ht => hx t (Icc_subset_Icc_left (hi.trans hji) ht))
    have hin := g.outer_gain m (w.sub hi hji hj) hτ hend he'
      (fun t ht => hx t (Icc_subset_Icc hi hj ht)) (D := (|m.y s| / 1000) ^ 2) (by
        intro t ht
        obtain ⟨h₁, h₂⟩ := hg t ht
        exact ⟨sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ |m.y s| / 1000)]; exact h₁),
          sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ |m.y s| / 1000)]; exact h₂)⟩)
    rw [div_pow, sq_abs] at hin
    have hc := mul_le_mul hij g.absorb (mul_nonneg (by norm_num) g.pos.le)
      (sub_nonneg.mpr hji)
    linarith only [hm₁, hm₂, hin, pow_pos hd 5, mul_le_mul_of_nonneg_right hc (sq_nonneg (m.y s))]

lemma boundary (m : Motion 0 τ) (hτ : τ ≤ T) (hend : m.x τ = 0)
    (he : e = 1 ∨ e = -1) (ht : s ∈ Icc 0 τ) (hs : e * m.x s = δ L T) :
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ T ∧
      Rough.lift m (B L T) s = outer m e p c T s + m.x s * A * m.y s ^ 2 := by
  have hx : |m.x s| = δ L T := by
    have hh := congrArg abs hs
    rw [abs_mul, abs_of_pos (δ_pos L T)] at hh
    rcases he with rfl | rfl <;> simpa using hh
  obtain ⟨hr, hu⟩ := tent m ht hτ hend he
  have hw := g.coeff_bounds hs.ge hr hu
  have ht₁ := g.value_cut (r := clock e τ s) hs
  refine ⟨W p c T (e * m.x s) (clock e τ s) - Rough.weight (B L T) (m.x s),
    sub_nonneg.mpr ((g.rough_small hx).trans ht₁), ?_, ?_⟩
  · exact (sub_le_self _ (Rough.w_pos _ _).le).trans (hw.2.trans (g.upper hs.ge))
  · unfold Rough.lift outer Rough.pot
    ring

lemma crossing (m : Motion 0 τ) (hτ : τ ≤ T) (hend : m.x τ = 0)
    (w : Window τ a b) (hl : T ^ 4 / 2 ≤ b - a)
    (he : e = 1 ∨ e = -1) (ha : e * m.x a = δ L T) (hb : e * m.x b = δ L T)
    (hx : ∀ t ∈ Icc a b, δ L T ≤ e * m.x t) :
    -(b - a) * charge L T ≤ Rough.lift m (B L T) b - Rough.lift m (B L T) a := by
  have hd := δ_pos L T
  have ht := g.pos
  have hlen : δ L T ≤ b - a := by linarith [g.cut_small]
  obtain ⟨A, hA, hA', hleft⟩ := g.boundary m hτ hend he (w.mem (left_mem_Icc.mpr w.le)) ha
  obtain ⟨D, hD, hD', hright⟩ := g.boundary m hτ hend he (w.mem (right_mem_Icc.mpr w.le)) hb
  have hpay : 100000000 * δ L T ^ 5 ≤ (b - a) * charge L T := calc
    _ = T ^ 4 / 2 * charge L T := by unfold charge; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl g.charge_pos.le
  rw [hright, hleft]
  rcases he with rfl | rfl
  · have hh := g.pay_trace m hτ hend w hlen (Or.inl ⟨rfl, rfl⟩) ha hx
    rw [one_mul] at ha hb
    rw [ha, hb]
    linarith only [hh, hpay, mul_nonneg hD (mul_nonneg hd.le (sq_nonneg (m.y b))),
      mul_le_mul_of_nonneg_right hA' (mul_nonneg hd.le (sq_nonneg (m.y a)))]
  · have hh := g.pay_trace m hτ hend w hlen (Or.inr ⟨rfl, rfl⟩) hb hx
    have ha' : m.x a = -δ L T := by linarith
    have hb' : m.x b = -δ L T := by linarith
    rw [ha', hb']
    linarith only [hh, hpay, mul_nonneg hA (mul_nonneg hd.le (sq_nonneg (m.y a))),
      mul_le_mul_of_nonneg_right hD' (mul_nonneg hd.le (sq_nonneg (m.y b)))]

end Ready
end STLC.Sharp
