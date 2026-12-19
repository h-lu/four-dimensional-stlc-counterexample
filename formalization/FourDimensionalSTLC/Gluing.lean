import FourDimensionalSTLC.Loops

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

lemma piecewise_lipschitzOnWith {a c b : ℝ} {K : NNReal} {f g : ℝ → ℝ}
    (hab : a ≤ c) (hcb : c ≤ b)
    (hf : LipschitzOnWith K f (Icc a c))
    (hg : LipschitzOnWith K g (Icc c b))
    (hmatch : f c = g c) :
    LipschitzOnWith K (fun x => if x ≤ c then f x else g x) (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxy : x ≤ c
  · by_cases hyc : y ≤ c
    · have hx' : x ∈ Icc a c := ⟨hx.1, hxy⟩
      have hy' : y ∈ Icc a c := ⟨hy.1, hyc⟩
      simp only [if_pos hxy, if_pos hyc]
      exact hf.dist_le_mul x hx' y hy'
    · have hy' : y ∈ Icc c b := ⟨le_of_not_ge hyc, hy.2⟩
      have hxl : x ∈ Icc a c := ⟨hx.1, hxy⟩
      have h1 := hf.dist_le_mul x hxl c ⟨hab, le_rfl⟩
      have h2 := hg.dist_le_mul c ⟨le_rfl, hcb⟩ y hy'
      simp only [if_pos hxy, if_neg hyc]
      calc
        dist (f x) (g y) ≤ dist (f x) (f c) + dist (f c) (g y) :=
          dist_triangle _ _ _
        _ ≤ (K : ℝ) * dist x c + (K : ℝ) * dist c y :=
          add_le_add h1 (by simpa [hmatch] using h2)
        _ = (K : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [abs_of_nonpos (sub_nonpos.mpr hxy),
            abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hyc)),
            abs_of_nonpos (sub_nonpos.mpr (le_trans hxy (le_of_not_ge hyc)))]
          ring
  · by_cases hyc : y ≤ c
    · have hx' : x ∈ Icc c b := ⟨le_of_not_ge hxy, hx.2⟩
      have hy' : y ∈ Icc a c := ⟨hy.1, hyc⟩
      have h2 := hg.dist_le_mul c ⟨le_rfl, hcb⟩ x hx'
      have h1 := hf.dist_le_mul y hy' c ⟨hab, le_rfl⟩
      simp only [if_neg hxy, if_pos hyc]
      calc
        dist (g x) (f y) ≤ dist (g x) (g c) + dist (g c) (f y) :=
          dist_triangle _ _ _
        _ ≤ (K : ℝ) * dist x c + (K : ℝ) * dist c y := by
          apply add_le_add
          · simpa [dist_comm] using h2
          · simpa [hmatch, dist_comm] using h1
        _ = (K : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy)),
            abs_of_nonneg (sub_nonneg.mpr hyc),
            abs_of_nonneg (sub_nonneg.mpr (le_trans hyc (le_of_not_ge hxy)))]
          ring
    · have hx' : x ∈ Icc c b := ⟨le_of_not_ge hxy, hx.2⟩
      have hy' : y ∈ Icc c b := ⟨le_of_not_ge hyc, hy.2⟩
      simp only [if_neg hxy, if_neg hyc]
      exact hg.dist_le_mul x hx' y hy'

lemma piecewise_absolutelyContinuousOnInterval {a c b : ℝ} {K : NNReal}
    {f g : ℝ → ℝ} (hab : a ≤ c) (hcb : c ≤ b)
    (hf : LipschitzOnWith K f (Icc a c))
    (hg : LipschitzOnWith K g (Icc c b)) (hmatch : f c = g c) :
    AbsolutelyContinuousOnInterval (fun x => if x ≤ c then f x else g x) a b := by
  have h := piecewise_lipschitzOnWith hab hcb hf hg hmatch
  have h' : LipschitzOnWith K (fun x => if x ≤ c then f x else g x) (uIcc a b) := by
    simpa [uIcc_of_le (le_trans hab hcb)] using h
  exact h'.absolutelyContinuousOnInterval

end
end FourDimensionalSTLC
