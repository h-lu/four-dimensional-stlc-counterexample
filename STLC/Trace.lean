module

public import STLC.Calculus

@[expose] public section

/-!
An elementary trace estimate on the inside of a selected excursion.
At its adverse endpoint s, run time into the excursion with sign e.
After freezing the velocity, the two normalised squares test the affine
expressions y(s) + λ e h(s), where λ lies in one of two short intervals.
The intervals for an early and a later sample are uniformly separated.
-/
noncomputable section
open Set
namespace STLC

namespace Motion
variable {τ s t δ : ℝ} {R : ℝ → ℝ} (m : Motion R τ)

lemma x_lip (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
    |m.x t - m.x s| ≤ |t - s| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact m.dx ⟨hs.1, h, ht.2⟩
  · rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h)]
    exact m.dx ⟨ht.1, h, hs.2⟩

lemma h_lip (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
    |m.h t - m.h s| ≤ |t - s| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact m.dh ⟨hs.1, h, ht.2⟩
  · rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h)]
    exact m.dh ⟨ht.1, h, hs.2⟩

lemma linear_error (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) (hd : |t - s| ≤ δ) :
    |m.y t - m.y s - (t - s) * m.h s| ≤ δ ^ 2 := by
  have hδ := (abs_nonneg _).trans hd
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  rcases le_total s t with h | h
  · have w : Window τ s t := ⟨hs.1, h, ht.2⟩
    apply (m.dy_linear w (m.h s) (c := δ) ?_).trans
    · nlinarith
    · intro r hr
      exact (m.h_lip hs (w.mem hr)).trans (abs_le.mpr
        ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  · have w : Window τ t s := ⟨ht.1, h, hs.2⟩
    rw [show m.y t - m.y s - (t - s) * m.h s = -(m.y s - m.y t - (s - t) * m.h s) by ring, abs_neg]
    apply (m.dy_linear w (m.h s) (c := δ) ?_).trans
    · nlinarith
    · intro r hr
      exact (m.h_lip hs (w.mem hr)).trans (abs_le.mpr
        ⟨by linarith [hr.1], by linarith [hr.2]⟩)

end Motion

namespace Trace

def Bands (δ r l : ℝ) : Prop :=
  (2 * δ + r ≤ l ∧ l ≤ 2 * δ + 3 * r) ∨ (δ / 2 + r ≤ l ∧ l ≤ δ / 2 + 3 * r)

def High (x y h Y : ℝ) : Prop := |Y| / 1000 ≤ |qp x y h| ∧ |Y| / 1000 ≤ |qm x y h|

variable {δ r l e s t τ a b : ℝ}

private lemma separation {r₁ r₂ l₁ l₂ Y H : ℝ}
    (hd : 0 < δ) (hy : 0 < |Y|)
    (ha : r₁ ∈ Icc 0 (δ / 100)) (hb : r₂ ∈ Icc (δ / 8) (δ / 4))
    (h₁ : Bands δ r₁ l₁) (h₂ : Bands δ r₂ l₂)
    (hp : |Y + l₁ * H| ≤ |Y| / 500) (hq : |Y + l₂ * H| ≤ |Y| / 500) : False := by
  have hsep : δ / 16 ≤ |l₁ - l₂| := by
    have he := le_abs_self (l₁ - l₂)
    have hf := neg_le_abs (l₁ - l₂)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      linarith [ha.1, ha.2, hb.1, hb.2]
  have hsmall : δ / 16 * |H| ≤ |Y| / 250 := calc
    _ ≤ |l₁ - l₂| * |H| := mul_le_mul_of_nonneg_right hsep (abs_nonneg _)
    _ = |(Y + l₁ * H) - (Y + l₂ * H)| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hl : |l₁| ≤ 3 * δ := by
    rw [abs_le]
    rcases h₁ with h₁ | h₁ <;> constructor <;> linarith [ha.1, ha.2]
  have hu : |Y| ≤ |Y + l₁ * H| + |l₁| * |H| := by
    rw [← abs_mul]
    simpa using (abs_sub (Y + l₁ * H) (l₁ * H))
  linarith only [hu, hp, hy, hsmall, mul_le_mul_of_nonneg_right hl (abs_nonneg H)]

private lemma approx {X y h Y H : ℝ}
    (hd : 0 < δ) (hr : r ∈ Icc 0 δ) (hx : δ ≤ X) (hxr : X ≤ δ + r)
    (hy : |y - Y - r * H| ≤ δ ^ 2) (hh : |h - H| ≤ δ)
    (hlarge : 10000 * δ ^ 2 < |Y|) (hbad : ¬ High X y h Y) :
    ∃ l, Bands δ r l ∧ |Y + l * H| ≤ |Y| / 500 := by
  have hs : |X * (h - H)| ≤ 2 * δ ^ 2 := by
    rw [abs_mul, abs_of_pos (hd.trans_le hx)]
    nlinarith [mul_le_mul_of_nonneg_left hh (hd.trans_le hx).le, hr.2]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hs
  obtain ⟨h₃, h₄⟩ := abs_le.mp hy
  unfold High at hbad
  by_cases hp : |Y| / 1000 ≤ |qp X y h|
  · have hm : |qm X y h| < |Y| / 1000 := lt_of_not_ge (fun h => hbad ⟨hp, h⟩)
    obtain ⟨hm₁, hm₂⟩ := abs_lt.mp hm
    refine ⟨X / 2 + r, Or.inr ⟨by linarith, by linarith [hr.1]⟩, ?_⟩
    unfold qm at hm₁ hm₂
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨hp₁, hp₂⟩ := abs_lt.mp (lt_of_not_ge hp)
    refine ⟨2 * X + r, Or.inl ⟨by linarith, by linarith⟩, ?_⟩
    unfold qp at hp₁ hp₂
    rw [abs_le]
    constructor <;> linarith

variable (m : Motion 0 τ)

private lemma bad_sample (hd : 0 < δ) (he : e = 1 ∨ e = -1)
    (hs : s ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) (hxs : e * m.x s = δ)
    (hxt : δ ≤ e * m.x t) (hr : e * (t - s) ∈ Icc 0 δ)
    (hlarge : 10000 * δ ^ 2 < |m.y s|)
    (hbad : ¬ High (m.x t) (m.y t) (m.h t) (m.y s)) :
    ∃ l, Bands δ (e * (t - s)) l ∧ |m.y s + l * (e * m.h s)| ≤ |m.y s| / 500 := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hae : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  have hdt : |t - s| = e * (t - s) := by
    calc
      _ = |e * (t - s)| := by rw [abs_mul, hae, one_mul]
      _ = _ := abs_of_nonneg hr.1
  have hdist := hdt.trans_le hr.2
  apply approx (X := e * m.x t) (y := m.y t) (h := e * m.h t) hd hr hxt _ _ _ hlarge
  · simpa [High, qp, qm, show 2 * (e * m.x t) * (e * m.h t) = 2 * m.x t * m.h t by
      linear_combination 2 * m.x t * m.h t * hee] using hbad
  · have h : |e * (m.x t - m.x s)| ≤ e * (t - s) := by
      rw [abs_mul, hae, one_mul]
      exact (m.x_lip hs ht).trans_eq hdt
    linarith [(abs_le.mp h).2]
  · rw [show e * (t - s) * (e * m.h s) = (t - s) * m.h s by linear_combination (t - s) * m.h s * hee]
    exact m.linear_error hs ht hdist
  · rw [← mul_sub, abs_mul, hae, one_mul]
    exact (m.h_lip hs ht).trans hdist

def Good (m : Motion 0 τ) (s a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, High (m.x t) (m.y t) (m.h t) (m.y s)

/-- Inside a selected excursion the sign, the endpoint, and the time
direction are coupled. This is the only trace needed for the comparison. -/
theorem inside (w : Window τ a b) (hd : 0 < δ) (hl : δ ≤ b - a)
    (he : (e = 1 ∧ s = a) ∨ (e = -1 ∧ s = b))
    (hxs : e * m.x s = δ) (hxt : ∀ t ∈ Icc a b, δ ≤ e * m.x t) :
    |m.y s| ≤ 10000 * δ ^ 2 ∨
      ∃ i j, a ≤ i ∧ δ / 100 ≤ j - i ∧ j ≤ b ∧ Good m s i j := by
  by_cases hs : |m.y s| ≤ 10000 * δ ^ 2
  · exact Or.inl hs
  right
  have he' : e = 1 ∨ e = -1 := he.imp And.left And.left
  have hmem : s ∈ Icc a b := by
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact left_mem_Icc.mpr w.le
    · exact right_mem_Icc.mpr w.le
  -- A small sample in each block would place one fixed velocity in incompatible ranges.
  have blocks (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ δ) (hw : δ / 100 ≤ v - u) :
      ∃ i j, a ≤ i ∧ δ / 100 ≤ j - i ∧ j ≤ b ∧
        ∀ t ∈ Icc i j, e * (t - s) ∈ Icc u v := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨s + u, s + v, by linarith, by linarith, by linarith, fun t ht => ?_⟩
      constructor <;> linarith [ht.1, ht.2]
    · refine ⟨s - v, s - u, by linarith, by linarith, by linarith, fun t ht => ?_⟩
      constructor <;> linarith [ht.1, ht.2]
  by_contra hn
  have sample (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ δ) (hw : δ / 100 ≤ v - u) :
      ∃ r ∈ Icc u v, ∃ l, Bands δ r l ∧ |m.y s + l * (e * m.h s)| ≤ |m.y s| / 500 := by
    obtain ⟨i, j, hi, hij, hj, hi'⟩ := blocks u v hu hv hw
    have hb : ¬Good m s i j := fun hg => hn ⟨i, j, hi, hij, hj, hg⟩
    unfold Good at hb
    push Not at hb
    obtain ⟨t, ht, hbad⟩ := hb
    have htm := Icc_subset_Icc hi hj ht
    exact ⟨_, hi' t ht, bad_sample m hd he' (w.mem hmem) (w.mem htm) hxs (hxt t htm)
      (Icc_subset_Icc hu hv (hi' t ht)) (lt_of_not_ge hs) hbad⟩
  obtain ⟨r₁, ha, l₁, h₁, hp⟩ := sample 0 (δ / 100) le_rfl (by linarith) (by linarith)
  obtain ⟨r₂, hb, l₂, h₂, hq⟩ := sample (δ / 8) (δ / 4) (by linarith) (by linarith) (by linarith)
  exact separation hd (by linarith [sq_nonneg δ] : 0 < |m.y s|) ha hb h₁ h₂ hp hq

end Trace
end STLC
