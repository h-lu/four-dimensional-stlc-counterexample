import FourDimensionalSTLC.SteeringHeight

namespace FourDimensionalSTLC
open MeasureTheory Set Metric
noncomputable section

lemma scaledPositivePath_lipschitzOnWith {S θ : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ i : Fin 4, ∃ K : NNReal, LipschitzOnWith K
      (fun t => scaledPositivePath S θ t i) (Icc 0 S) := by
  have horig := positiveLoopPath_lipschitzOnWith hS
  have hθabs : |θ| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hθsq : |θ^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg θ)]
    nlinarith
  intro i
  fin_cases i
  · simpa [scaledPositivePath, positivePath] using horig 0
  · rcases horig 1 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hK.dist_le_mul s hs t ht
    change dist (θ * positivePath S s 1) (θ * positivePath S t 1) ≤ (K : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : θ * positivePath S s 1 - θ * positivePath S t 1 =
        θ * (positivePath S s 1 - positivePath S t 1) := by ring
    rw [hdiff, abs_mul]
    have h' : |positivePath S s 1 - positivePath S t 1| ≤ (K : ℝ) * |s-t| := by
      simpa [Real.dist_eq] using h
    calc
      |θ| * |positivePath S s 1 - positivePath S t 1| ≤
          |θ| * ((K : ℝ) * |s-t|) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
      _ ≤ (K : ℝ) * |s-t| := by
        have hn : 0 ≤ (K : ℝ) * |s-t| := mul_nonneg K.coe_nonneg (abs_nonneg _)
        nlinarith
      _ = (K : ℝ) * dist s t := by simp [Real.dist_eq]
  · rcases horig 2 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hK.dist_le_mul s hs t ht
    change dist (θ * positivePath S s 2) (θ * positivePath S t 2) ≤ (K : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : θ * positivePath S s 2 - θ * positivePath S t 2 =
        θ * (positivePath S s 2 - positivePath S t 2) := by ring
    rw [hdiff, abs_mul]
    have h' : |positivePath S s 2 - positivePath S t 2| ≤ (K : ℝ) * |s-t| := by
      simpa [Real.dist_eq] using h
    calc
      |θ| * |positivePath S s 2 - positivePath S t 2| ≤
          |θ| * ((K : ℝ) * |s-t|) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
      _ ≤ (K : ℝ) * |s-t| := by
        have hn : 0 ≤ (K : ℝ) * |s-t| := mul_nonneg K.coe_nonneg (abs_nonneg _)
        nlinarith
      _ = (K : ℝ) * dist s t := by simp [Real.dist_eq]
  · rcases horig 3 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hK.dist_le_mul s hs t ht
    change dist (θ^2 * positivePath S s 3) (θ^2 * positivePath S t 3) ≤ (K : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : θ^2 * positivePath S s 3 - θ^2 * positivePath S t 3 =
        θ^2 * (positivePath S s 3 - positivePath S t 3) := by ring
    rw [hdiff, abs_mul]
    have h' : |positivePath S s 3 - positivePath S t 3| ≤ (K : ℝ) * |s-t| := by
      simpa [Real.dist_eq] using h
    calc
      |θ^2| * |positivePath S s 3 - positivePath S t 3| ≤
          |θ^2| * ((K : ℝ) * |s-t|) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
      _ ≤ (K : ℝ) * |s-t| := by
        have hn : 0 ≤ (K : ℝ) * |s-t| := mul_nonneg K.coe_nonneg (abs_nonneg _)
        nlinarith
      _ = (K : ℝ) * dist s t := by simp [Real.dist_eq]

lemma vertical_interval_with_lipschitz {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ζ : ℝ, |ζ| ≤ ρ →
        ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ S ∧ ∃ γ : Trajectory 0 τ,
          γ.endpoint = ![0, 0, 0, ζ] ∧
          (∀ i : Fin 4, ∃ K : NNReal,
            LipschitzOnWith K (fun t => γ.path t i) (Icc 0 τ)) := by
  rcases negative_vertical_interval_reachable_with_lipschitz hS with
    ⟨ρn, hρn, hneg⟩
  let ρp : ℝ := (17/8 : ℝ) * S^9 / 630
  have hρp : 0 < ρp := by
    dsimp [ρp]
    positivity
  let ρ : ℝ := min ρn ρp
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hρn hρp
  refine ⟨ρ, hρ, ?_⟩
  intro ζ hζ
  have hζlower : -ρ ≤ ζ := (abs_le.mp hζ).1
  have hζupper : ζ ≤ ρ := (abs_le.mp hζ).2
  by_cases hζ0 : 0 ≤ ζ
  · let C : ℝ := ρp
    let θ : ℝ := Real.sqrt (ζ / C)
    have hC : 0 < C := by simpa [C] using hρp
    have hζC : ζ ≤ C := by
      exact hζupper.trans (min_le_right _ _)
    have hratio : ζ / C ≤ 1 := by
      apply (div_le_iff₀ hC).2
      nlinarith [hζC]
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]
      positivity
    have hθ1 : θ ≤ 1 := by
      dsimp [θ]
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by simpa using hratio⟩
    have hθsq : θ^2 * C = ζ := by
      dsimp [θ]
      rw [Real.sq_sqrt (div_nonneg hζ0 hC.le)]
      field_simp [hC.ne']
    refine ⟨S, hS.le, le_rfl,
      scaledPositiveTrajectory S θ hS.le hS1 hθ0 hθ1, ?_, ?_⟩
    · rw [scaledPositiveTrajectory_endpoint S θ hS.le hS1 hθ0 hθ1]
      simpa [C, hθsq]
    · exact scaledPositivePath_lipschitzOnWith hS.le hθ0 hθ1
  · have hζnonpos : ζ ≤ 0 := le_of_not_ge hζ0
    have hlow : -ρn ≤ ζ := by
      have hρmin : ρ ≤ ρn := min_le_left _ _
      linarith
    exact hneg ζ hlow hζnonpos

end
end FourDimensionalSTLC
