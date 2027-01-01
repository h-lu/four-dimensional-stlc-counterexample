module

public import STLC.Excursion

@[expose] public section

/-!
Split only at excursions that reach T⁴. Induction on a length budget
handles the complement without imposing a bound on threshold crossings.
-/
noncomputable section
open Set Filter Real
open scoped Topology
namespace STLC.Sharp

variable {a b d s τ L p c T : ℝ}

private lemma bracket {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ d) (hb : f b ≤ d) (hs : s ∈ Icc a b) (hd : d < f s) :
    ∃ l r, a ≤ l ∧ l ≤ s ∧ s ≤ r ∧ r ≤ b ∧ f l = d ∧ f r = d ∧
      ∀ t ∈ Icc l r, d ≤ f t := by
  have hl := hf.mono (Icc_subset_Icc_right hs.2)
  have hr := hf.mono (Icc_subset_Icc_left hs.1)
  have comp {u v : ℝ} (hc : ContinuousOn f (Icc u v)) :
      IsCompact {t | t ∈ Icc u v ∧ f t = d} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq hc (continuousOn_const (c := d))) (fun _ ht => ht.1)
  obtain ⟨i, hi, he⟩ := intermediate_value_Icc hs.1 hl (show d ∈ Icc _ _ from ⟨ha, hd.le⟩)
  obtain ⟨j, hj, he'⟩ := intermediate_value_Icc' hs.2 hr (show d ∈ Icc _ _ from ⟨hb, hd.le⟩)
  obtain ⟨l, ⟨⟨hla, hls⟩, hld⟩, hmax⟩ := (comp hl).exists_isGreatest ⟨i, hi, he⟩
  obtain ⟨r, ⟨⟨hrs, hrb⟩, hrd⟩, hmin⟩ := (comp hr).exists_isLeast ⟨j, hj, he'⟩
  refine ⟨l, r, hla, hls, hrs, hrb, hld, hrd, fun t ht => ?_⟩
  by_contra! ht'
  rcases le_total t s with h | h
  · obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc h
      (hl.mono (Icc_subset_Icc_left (hla.trans ht.1))) (show d ∈ Icc _ _ from ⟨ht'.le, hd.le⟩)
    have hle : u ≤ l := hmax ⟨⟨(hla.trans ht.1).trans hu.1, hu.2⟩, hu'⟩
    have hh := le_antisymm (hle.trans ht.1) hu.1
    exact ht'.ne (hh ▸ hu')
  · obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' h
      (hr.mono (Icc_subset_Icc_right (ht.2.trans hrb))) (show d ∈ Icc _ _ from ⟨ht'.le, hd.le⟩)
    have hle : r ≤ u := hmin ⟨⟨hu.1, hu.2.trans (ht.2.trans hrb)⟩, hu'⟩
    have hh := le_antisymm hu.2 (ht.2.trans hle)
    exact ht'.ne (hh ▸ hu')

private lemma split (m : Motion 0 τ) (w : Window τ a b)
    (hd : 0 < d) (ha : |m.x a| ≤ d) (hb : |m.x b| ≤ d)
    (hs : s ∈ Icc a b) (h : d < |m.x s|) :
    ∃ l r e : ℝ, a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ |m.x s| - d ≤ r - l ∧
      (e = 1 ∨ e = -1) ∧ e * m.x l = d ∧ e * m.x r = d ∧
      |m.x l| = d ∧ |m.x r| = d ∧ ∀ t ∈ Icc l r, d ≤ e * m.x t := by
  have hee : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * m.x s = |m.x s| := by
    rcases abs_choice (m.x s) with he | he
    · exact ⟨1, Or.inl rfl, (one_mul _).trans he.symm⟩
    · exact ⟨-1, Or.inr rfl, (neg_one_mul _).trans he.symm⟩
  obtain ⟨e, he, heq⟩ := hee
  have hnorm (t : ℝ) : |e * m.x t| = |m.x t| := by
    rcases he with rfl | rfl <;> simp
  have hf : ContinuousOn (fun t => e * m.x t) (Icc a b) :=
    continuousOn_const.mul ((m.x_cont w.nonneg).mono (fun _ ht => w.mem ht))
  have hx (t : ℝ) : e * m.x t ≤ |m.x t| := (le_abs_self _).trans_eq (hnorm t)
  obtain ⟨l, r, hl, hls, hsr, hr, h₁, h₂, hx'⟩ := bracket hf ((hx a).trans ha) ((hx b).trans hb) hs
    (h.trans_eq heq.symm)
  have hl' : |m.x l| = d := (hnorm l).symm.trans (by rw [h₁, abs_of_pos hd])
  have hr' : |m.x r| = d := (hnorm r).symm.trans (by rw [h₂, abs_of_pos hd])
  refine ⟨l, r, e, hl, hls.trans hsr, hr, ?_, he, h₁, h₂, hl', hr', hx'⟩
  have hm := m.dx (w.sub hl hls hs.2)
  linarith [abs_sub_abs_le_abs_sub (m.x s) (m.x l)]

namespace Ready
variable (g : Ready L p c T) (m : Motion 0 τ)
include g

private lemma induction_bound (hτ : τ ≤ T) (hend : m.x τ = 0) (n : ℕ)
    (w : Window τ a b) (ha : |m.x a| ≤ δ L T) (hb : |m.x b| ≤ δ L T)
    (hn : b - a < n * (T ^ 4 / 2)) :
    -(b - a) * charge L T ≤ Rough.lift m (B L T) b - Rough.lift m (B L T) a := by
  -- Each split spends at least T⁴ / 2. Both remaining windows then have budget n.
  induction n generalizing a b with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith [w.le]
  | succ n ih =>
    by_cases hall : ∀ t ∈ Icc a b, |m.x t| ≤ T ^ 4
    · exact g.below m hτ w hall
    push Not at hall
    obtain ⟨s, hs, hs'⟩ := hall
    have hd := δ_pos L T
    have hc := g.cut_small
    obtain ⟨l, r, e, hl, hlr, hr, hsize, he, hxl, hxr, hl', hr', hx⟩ :=
      split m w hd ha hb hs (by linarith)
    have hmid := g.crossing m hτ hend (w.sub hl hlr hr) (by linarith) he hxl hxr hx
    rw [Nat.cast_succ] at hn
    have hleft := ih (w.sub le_rfl hl (hlr.trans hr)) ha hl'.le (by linarith)
    have hright := ih (w.sub (hl.trans hlr) hr le_rfl) hr'.le hb (by linarith)
    linarith only [hmid, hleft, hright]

theorem return_bound (h0 : 0 ≤ τ) (hτ : τ ≤ T) (hend : m.x τ = 0) :
    -charge L T ≤ m.z τ := by
  have ht := g.pos
  obtain ⟨n, hn⟩ := exists_nat_gt (τ / (T ^ 4 / 2))
  have hb := (div_lt_iff₀ (by positivity : 0 < T ^ 4 / 2)).mp hn
  have h := g.induction_bound m hτ hend n ⟨le_rfl, h0, le_rfl⟩
    (by rw [m.x0, abs_zero]; exact (δ_pos L T).le)
    (by rw [hend, abs_zero]; exact (δ_pos L T).le) (by simpa using hb)
  rw [Rough.lift_eq m _ τ hend, Rough.lift_eq m _ 0 m.x0, m.z0] at h
  linarith only [h, mul_le_mul_of_nonneg_right (hτ.trans g.small) g.charge_pos.le]

theorem axis_bound {s : ℝ} (h : (-s) • ez ∈ reachable X T) : s ≤ charge L T := by
  rw [axis_eq] at h
  obtain ⟨τ, ht, m, hq⟩ := (reachable_iff (R := 0)).1 h
  have hx : m.x τ = 0 := congrArg (fun p : State => p 0) hq
  have hz : m.z τ = -s := congrArg (fun p : State => p 3) hq
  linarith only [g.return_bound m ht.1 ht.2 hx, hz]

end Ready
end STLC.Sharp
