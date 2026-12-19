import FourDimensionalSTLC.ScaledNegative
import FourDimensionalSTLC.NegativeParameters

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

/-- The logarithmic negative loop can be scaled at fixed duration.  Thus its
negative endpoint fills an entire vertical interval, including zero. -/
lemma negative_vertical_interval_reachable_of_time {T : ℝ} (hT : 0 < T) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ζ : ℝ, -ρ ≤ ζ → ζ ≤ 0 →
        ![0, 0, 0, ζ] ∈ Trajectory.reachable 0 T := by
  let a : ℝ := min (T / 4) 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := min_le_right _ _
  have haT : a ≤ T / 4 := min_le_left _ _
  have hdur : negativeLoopDuration (negativeAmplitude a) a ≤ T := by
    simpa [a] using negative_loop_duration_le_of_time hT
  have hp := negative_parameter_family ha ha1
  dsimp at hp
  rcases hp with ⟨hb, hL, hba, hβ, hL1, hlog, hscale, houterScale,
    hsmall, hreturn, hturn⟩
  have houter : ∀ t ∈ Icc (0 : ℝ) a,
      |negativeOuterV (negativeAmplitude a) (negativeCutoffB a)
        (negativeScaleL a) t| ≤ 1 :=
    negativeOuterV_bound_of_small_scale hβ.le hb hba hL hL1 houterScale hlog
  let ζ₀ : ℝ := negativeOuterZ (negativeAmplitude a) (negativeCutoffB a)
      (negativeScaleL a) a + turnZ (negativeAmplitude a) a
        (turnDuration (negativeAmplitude a) a) +
      returnZ (negativeAmplitude a) a a
  have hζ₀ : ζ₀ < 0 := by
    have hz := negative_parameterized_loop_endpoint_negative ha ha1
    rw [negativeLoopTrajectory_endpoint hb hL.ne' hba hβ hlog houter hreturn] at hz
    simpa [ζ₀, z] using hz
  refine ⟨-ζ₀, by linarith, ?_⟩
  intro ζ hζlower hζupper
  have hζbase : ζ₀ ≤ ζ := by linarith
  let θ : ℝ := Real.sqrt (ζ / ζ₀)
  have hratio0 : 0 ≤ ζ / ζ₀ := div_nonneg_of_nonpos hζupper hζ₀.le
  have hratio1 : ζ / ζ₀ ≤ 1 := by
    apply (div_le_iff_of_neg hζ₀).2
    linarith
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by simpa using hratio1⟩
  have hθsq : θ^2 * ζ₀ = ζ := by
    dsimp [θ]
    rw [Real.sq_sqrt hratio0]
    exact div_mul_cancel₀ ζ (ne_of_lt hζ₀)
  let γ := scaledNegativeLoopTrajectory
    (β := negativeAmplitude a) (b := negativeCutoffB a)
    (L := negativeScaleL a) (a := a) (θ := θ)
    hb hL.ne' hba hβ hlog houter hreturn hθ0 hθ1
  have hdur0 : 0 ≤ negativeLoopDuration (negativeAmplitude a) a := by
    dsimp [negativeLoopDuration, turnDuration]
    positivity
  refine ⟨negativeLoopDuration (negativeAmplitude a) a, hdur0, hdur, γ, ?_⟩
  rw [scaledNegativeLoopTrajectory_endpoint hb hL.ne' hba hβ hlog houter hreturn hθ0 hθ1]
  simp only [ζ₀] at hθsq
  simpa [hθsq]


lemma negative_vertical_interval_reachable_with_lipschitz {T : ℝ} (hT : 0 < T) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ζ : ℝ, -ρ ≤ ζ → ζ ≤ 0 →
        ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧ ∃ γ : Trajectory 0 τ,
          γ.endpoint = ![0, 0, 0, ζ] ∧
          (∀ i : Fin 4, ∃ K : NNReal,
            LipschitzOnWith K (fun t => γ.path t i) (Icc 0 τ)) := by
  let a : ℝ := min (T / 4) 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := min_le_right _ _
  have haT : a ≤ T / 4 := min_le_left _ _
  have hdur : negativeLoopDuration (negativeAmplitude a) a ≤ T := by
    simpa [a] using negative_loop_duration_le_of_time hT
  have hp := negative_parameter_family ha ha1
  dsimp at hp
  rcases hp with ⟨hb, hL, hba, hβ, hL1, hlog, hscale, houterScale,
    hsmall, hreturn, hturn⟩
  have houter : ∀ t ∈ Icc (0 : ℝ) a,
      |negativeOuterV (negativeAmplitude a) (negativeCutoffB a)
        (negativeScaleL a) t| ≤ 1 :=
    negativeOuterV_bound_of_small_scale hβ.le hb hba hL hL1 houterScale hlog
  let ζ₀ : ℝ := negativeOuterZ (negativeAmplitude a) (negativeCutoffB a)
      (negativeScaleL a) a + turnZ (negativeAmplitude a) a
        (turnDuration (negativeAmplitude a) a) +
      returnZ (negativeAmplitude a) a a
  have hζ₀ : ζ₀ < 0 := by
    have hz := negative_parameterized_loop_endpoint_negative ha ha1
    rw [negativeLoopTrajectory_endpoint hb hL.ne' hba hβ hlog houter hreturn] at hz
    simpa [ζ₀, z] using hz
  refine ⟨-ζ₀, by linarith, ?_⟩
  intro ζ hζlower hζupper
  have hζbase : ζ₀ ≤ ζ := by linarith
  let θ : ℝ := Real.sqrt (ζ / ζ₀)
  have hratio0 : 0 ≤ ζ / ζ₀ := div_nonneg_of_nonpos hζupper hζ₀.le
  have hratio1 : ζ / ζ₀ ≤ 1 := by
    apply (div_le_iff_of_neg hζ₀).2
    linarith
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by simpa using hratio1⟩
  have hθsq : θ^2 * ζ₀ = ζ := by
    dsimp [θ]
    rw [Real.sq_sqrt hratio0]
    exact div_mul_cancel₀ ζ (ne_of_lt hζ₀)
  let γ := scaledNegativeLoopTrajectory
    (β := negativeAmplitude a) (b := negativeCutoffB a)
    (L := negativeScaleL a) (a := a) (θ := θ)
    hb hL.ne' hba hβ hlog houter hreturn hθ0 hθ1
  have hdur0 : 0 ≤ negativeLoopDuration (negativeAmplitude a) a := by
    dsimp [negativeLoopDuration, turnDuration]
    positivity
  refine ⟨negativeLoopDuration (negativeAmplitude a) a, hdur0, hdur, γ, ?_, ?_⟩
  · rw [scaledNegativeLoopTrajectory_endpoint hb hL.ne' hba hβ hlog houter hreturn hθ0 hθ1]
    simp only [ζ₀] at hθsq
    simpa [hθsq]
  · exact scaledNegativeLoopPath_lipschitzOnWith hb hL.ne' hba hβ hlog hθ0 hθ1

end
end FourDimensionalSTLC
