module

public import STLC.Join
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! A single smooth horizontal arc with constant first input. The vertical
displacement is an actual integral, and translating or scaling an arc
produces a trajectory with the same input bounds. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace STLC

variable {a b u : ℝ} {x y h f : ℝ → ℝ}

def toll (x y h : ℝ → ℝ) (u a b : ℝ) :=
  ∫ t in a..b, cost u (x t) (y t) (h t)

structure Curve (x y h : ℝ → ℝ) (u a b : ℝ) : Prop where
  le : a ≤ b
  bound : |u| ≤ 1
  dx : ∀ t ∈ Icc a b, HasDerivAt x u t
  dy : ∀ t ∈ Icc a b, HasDerivAt y (h t) t
  dh : ∀ t ∈ Icc a b, ∃ v, HasDerivAt h v t ∧ |v| ≤ 1

lemma cost_scale (u x y h θ : ℝ) :
    cost u x (θ * y) (θ * h) = θ ^ 2 * cost u x y h := by
  unfold cost Q qp qm
  ring

lemma toll_bound (hab : a ≤ b) {C : ℝ}
    (hc : ∀ t ∈ Icc a b, |cost u (x t) (y t) (h t)| ≤ C) :
    |toll x y h u a b| ≤ C * (b - a) := by
  rw [toll, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact hc t (uIcc_of_le hab ▸ uIoc_subset_uIcc ht)

lemma primitive (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Lip (fun s => ∫ t in a..s, f t) a b ∧
    ∀ t ∈ Ioo a b, HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t := by
  have hi {t : ℝ} (ht : t ∈ Icc a b) : IntervalIntegrable f volume a t :=
    (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  constructor
  · obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine ⟨C, (norm_nonneg _).trans (hc a (left_mem_Icc.mpr hab)), ?_⟩
    intro s t hs hst ht
    dsimp only
    rw [intervalIntegral.integral_interval_sub_left (hi ⟨hs.trans hst, ht⟩)
      (hi ⟨hs, hst.trans ht⟩), ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hst)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    apply hc
    exact Icc_subset_Icc hs ht (uIcc_of_le hst ▸ uIoc_subset_uIcc hr)
  · intro t ht
    have hc := hf.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right (hi (Ioo_subset_Icc_self ht))
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (Ioo_mem_nhds ht.1 ht.2))

namespace Curve

variable (c : Curve x y h u a b)
include c

lemma h_cont : ContinuousOn h (Icc a b) := by
  intro t ht
  obtain ⟨v, hv, _⟩ := c.dh t ht
  exact hv.continuousAt.continuousWithinAt

lemma cost_cont : ContinuousOn (fun t => cost u (x t) (y t) (h t)) (Icc a b) := by
  have hx : ContinuousOn x (Icc a b) := fun t ht => (c.dx t ht).continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Icc a b) := fun t ht => (c.dy t ht).continuousAt.continuousWithinAt
  have hh := c.h_cont
  unfold cost Q qp qm
  fun_prop

lemma leg : Leg (x a, y a, h a) (x b, y b, h b) (b - a) (toll x y h u a b) := by
  let z := fun s => toll x y h u a s
  obtain ⟨hz, dz⟩ := primitive c.le c.cost_cont
  have hx : Lip x a b := Lip.of_deriv zero_le_one (fun t ht => ⟨u, c.dx t ht, c.bound⟩)
  have hh : Lip h a b := Lip.of_deriv zero_le_one c.dh
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c.h_cont
  have hy : Lip y a b := Lip.of_deriv ((norm_nonneg _).trans (hC a (left_mem_Icc.mpr c.le)))
    (fun t ht => ⟨h t, c.dy t ht, by simpa using hC t ht⟩)
  refine ⟨sub_nonneg.mpr c.le, fun s Z θ hθ => ?_⟩
  let r := fun t => a + (t - s)
  let p := fun t => point (x (r t)) (θ * y (r t)) (θ * h (r t)) (Z + θ ^ 2 * z (r t))
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p, r, z, toll, stateAt]
  · have he : r (s + (b - a)) = b := by unfold r; ring
    simp only [p, he, stateAt, z]
  · intro i
    fin_cases i
    · exact hx.shift_plain s
    · simpa [p, r] using hy.shift s θ 0
    · simpa [p, r] using hh.shift s θ 0
    · exact hz.shift s (θ ^ 2) Z
  · apply Eventually.of_forall
    intro t ht
    have hin : r t ∈ Ioo a b := by
      unfold r
      constructor <;> linarith [ht.1, ht.2]
    have hi := Ioo_subset_Icc_self hin
    have dr : HasDerivAt r 1 t := ((hasDerivAt_id' t).sub_const s).const_add a
    obtain ⟨v, hv, hv'⟩ := c.dh (r t) hi
    have dz' : HasDerivAt z (cost u (x (r t)) (y (r t)) (h (r t))) (r t) := dz _ hin
    refine ⟨u, θ * v, c.bound, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul hθ hv' (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · exact ((c.dx _ hi).comp t dr).congr_deriv (mul_one _)
    · exact (((c.dy _ hi).comp t dr).const_mul θ).congr_deriv (by simp [p])
    · exact ((hv.comp t dr).const_mul θ).congr_deriv (by rw [mul_one])
    · exact (((dz'.comp t dr).const_mul (θ ^ 2)).const_add Z).congr_deriv
        (by simp [p, cost_scale])

lemma le_primitive {F F' : ℝ → ℝ} (dF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Icc a b))
    (he : ∀ t ∈ Icc a b, cost u (x t) (y t) (h t) ≤ F' t) :
    toll x y h u a b ≤ F b - F a := by
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) c.le
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le c.le]; exact dF) hi]
  exact intervalIntegral.integral_mono_on c.le (c.cost_cont.intervalIntegrable_of_Icc c.le) hi he

end Curve
end STLC
