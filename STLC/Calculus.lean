module

public import STLC.Motion

@[expose] public section

/-! Interval estimates for arbitrary absolutely continuous trajectories. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace STLC

abbrev AC (f : ℝ → ℝ) (a b : ℝ) := AbsolutelyContinuousOnInterval f a b

structure Window (τ a b : ℝ) : Prop where
  left : 0 ≤ a
  le : a ≤ b
  right : b ≤ τ

variable {R : ℝ → ℝ} {τ a b s t c : ℝ} {f g : ℝ → ℝ}

lemma Window.nonneg (w : Window τ a b) : 0 ≤ τ := w.left.trans (w.le.trans w.right)

lemma Window.mem (w : Window τ a b) (ht : t ∈ Icc a b) : t ∈ Icc 0 τ :=
  ⟨w.left.trans ht.1, ht.2.trans w.right⟩

lemma Window.sub (w : Window τ a b) (hl : a ≤ s) (h : s ≤ t) (hr : t ≤ b) :
    Window τ s t := ⟨w.left.trans hl, h, hr.trans w.right⟩

lemma Window.cut (w : Window τ a b) (hf : AC f 0 τ) : AC f a b := by
  apply hf.mono
  rw [uIcc_of_le w.le, uIcc_of_le w.nonneg]
  exact fun _ ht => w.mem ht

lemma ac_sq (hf : AC f a b) : AC (fun t => f t ^ 2) a b := by
  simp_rw [sq]
  exact hf.mul hf

lemma ac_const (c : ℝ) : AC (fun _ => c) a b :=
  contDiff_const.contDiffOn.absolutelyContinuousOnInterval

lemma ac_time : AC (fun t => t) a b :=
  contDiff_id.contDiffOn.absolutelyContinuousOnInterval

lemma ac_comp {l r : ℝ} (hab : a ≤ b) (hf : AC f a b)
    (hm : ∀ t ∈ Icc a b, f t ∈ Icc l r)
    (hg : ContDiffOn ℝ 1 g (Icc l r)) : AC (fun t => g (f t)) a b := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (by rw [uIcc_of_le hab]; exact hm) hf

/-- No pointwise differentiability at endpoints or switching times is required. -/
lemma gain (hab : a ≤ b) (hf : AC f a b)
    (hd : ∀ᵐ t, t ∈ Icc a b → ∃ v, HasDerivAt f v t ∧ c ≤ v) :
    (b - a) * c ≤ f b - f a := by
  have h : (fun _ => c) ≤ᵐ[volume.restrict (Icc a b)] deriv f := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd] with t he ht
    obtain ⟨v, hv, hcv⟩ := he ht
    exact hv.deriv.symm ▸ hcv
  have hi := intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
    hf.intervalIntegrable_deriv h
  rwa [hf.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hi

lemma gain_abs (hab : a ≤ b) (hf : AC f a b)
    (hd : ∀ᵐ t, t ∈ Icc a b → ∃ v, HasDerivAt f v t ∧ |v| ≤ c) :
    |f b - f a| ≤ (b - a) * c := by
  have h₁ : (b - a) * (-c) ≤ f b - f a := by
    apply gain hab hf
    filter_upwards [hd] with t he ht
    obtain ⟨v, hv, hcv⟩ := he ht
    exact ⟨v, hv, (abs_le.mp hcv).1⟩
  have h₂ : (b - a) * (-c) ≤ -f b - -f a := by
    apply gain (f := fun t => -f t) hab hf.neg
    filter_upwards [hd] with t he ht
    obtain ⟨v, hv, hcv⟩ := he ht
    exact ⟨-v, hv.neg, neg_le_neg (abs_le.mp hcv).2⟩
  rw [abs_le]
  constructor <;> linarith

namespace Motion

variable (m : Motion R τ)

lemma x_cont (hτ : 0 ≤ τ) : ContinuousOn m.x (Icc 0 τ) := by
  rw [← uIcc_of_le hτ]
  exact m.ax.continuousOn

lemma steps (w : Window τ a b) : ∀ᵐ t, t ∈ Icc a b → Step R m.x m.y m.h m.z t := by
  filter_upwards [m.step] with t ht h
  exact ht (w.mem h)

lemma dx (w : Window τ a b) : |m.x b - m.x a| ≤ b - a := by
  rw [← mul_one (b - a)]
  apply gain_abs w.le (w.cut m.ax)
  filter_upwards [m.steps w] with t ht h
  obtain ⟨u, _, hu, _, hx, _⟩ := ht h
  exact ⟨u, hx, hu⟩

lemma dh (w : Window τ a b) : |m.h b - m.h a| ≤ b - a := by
  rw [← mul_one (b - a)]
  apply gain_abs w.le (w.cut m.ah)
  filter_upwards [m.steps w] with t ht h
  obtain ⟨_, v, _, hv, _, _, hh, _⟩ := ht h
  exact ⟨v, hh, hv⟩

lemma x_bound (ht : t ∈ Icc 0 τ) : |m.x t| ≤ t := by
  simpa [m.x0] using m.dx ⟨le_rfl, ht.1, ht.2⟩

lemma h_bound (ht : t ∈ Icc 0 τ) : |m.h t| ≤ t := by
  simpa [m.h0] using m.dh ⟨le_rfl, ht.1, ht.2⟩

lemma x_return (hx : m.x τ = 0) (ht : t ∈ Icc 0 τ) : |m.x t| ≤ τ - t := by
  simpa [hx] using m.dx ⟨ht.1, ht.2, le_rfl⟩

lemma dy_linear (w : Window τ a b) (h : ℝ) (hh : ∀ t ∈ Icc a b, |m.h t - h| ≤ c) :
    |m.y b - m.y a - (b - a) * h| ≤ (b - a) * c := by
  have ac : AC (fun t => m.y t - h * t) a b :=
    (w.cut m.ay).sub (ac_time.const_mul h)
  rw [show m.y b - m.y a - (b - a) * h = (m.y b - h * b) - (m.y a - h * a) by ring]
  apply gain_abs w.le ac
  filter_upwards [m.steps w] with t ht hmem
  obtain ⟨_, _, _, _, _, hy, _⟩ := ht hmem
  exact ⟨_, hy.sub ((hasDerivAt_id' t).const_mul h), by simpa using hh t hmem⟩

end Motion
end STLC
