import FourDimensionalSTLC.Concatenation

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

def negativeScaleL (a : ℝ) : ℝ := 252 / a^2
def negativeCutoffB (a : ℝ) : ℝ := a / Real.exp (negativeScaleL a)
def negativeAmplitude (a : ℝ) : ℝ :=
  min ((negativeCutoffB a)^((5 : ℝ)/2) / 100)
    (a^((9 : ℝ)/2) / 7560000)

lemma negativeScaleL_pos {a : ℝ} (ha : 0 < a) : 0 < negativeScaleL a := by
  dsimp [negativeScaleL]
  positivity

lemma negativeScaleL_ge_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    1 ≤ negativeScaleL a := by
  dsimp [negativeScaleL]
  have ha2 : a^2 ≤ 1 := by nlinarith
  have ha2pos : 0 < a^2 := sq_pos_of_pos ha
  apply (le_div_iff₀ ha2pos).2
  nlinarith

lemma negativeCutoffB_pos {a : ℝ} (ha : 0 < a) : 0 < negativeCutoffB a := by
  dsimp [negativeCutoffB]
  positivity

lemma negativeCutoffB_le {a : ℝ} (ha : 0 < a) : negativeCutoffB a ≤ a := by
  dsimp [negativeCutoffB]
  have he : 1 ≤ Real.exp (negativeScaleL a) := by
    exact Real.one_le_exp (negativeScaleL_pos ha).le
  exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa using mul_le_mul_of_nonneg_left he ha.le)

lemma negativeCutoffB_log {a : ℝ} (ha : 0 < a) :
    Real.log (a / negativeCutoffB a) = negativeScaleL a := by
  have he : Real.exp (negativeScaleL a) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have ha' : a ≠ 0 := ne_of_gt ha
  rw [show a / negativeCutoffB a = Real.exp (negativeScaleL a) by
    dsimp [negativeCutoffB]
    field_simp [ha', he]]
  exact Real.log_exp _

lemma negativeAmplitude_pos {a : ℝ} (ha : 0 < a) : 0 < negativeAmplitude a := by
  dsimp [negativeAmplitude]
  have hb : 0 < negativeCutoffB a := negativeCutoffB_pos ha
  have h1 : 0 < negativeCutoffB a ^ ((5 : ℝ)/2) / 100 := by positivity
  have h2 : 0 < a^((9 : ℝ)/2) / 7560000 := by positivity
  exact lt_min h1 h2

lemma negativeAmplitude_outer_scale {a : ℝ} (ha : 0 < a) :
    negativeAmplitude a * (negativeCutoffB a)^((-5 : ℝ)/2) ≤ 1 / 100 := by
  have hb : 0 < negativeCutoffB a := negativeCutoffB_pos ha
  have hβ : negativeAmplitude a ≤
      (negativeCutoffB a)^((5 : ℝ)/2) / 100 := by
    simpa [negativeAmplitude] using
      (min_le_left ((negativeCutoffB a)^((5 : ℝ)/2) / 100)
        (a^((9 : ℝ)/2) / 7560000))
  have hpow : (negativeCutoffB a)^((5 : ℝ)/2) *
      (negativeCutoffB a)^((-5 : ℝ)/2) = 1 := by
    rw [← Real.rpow_add hb]
    norm_num
  have hnon : 0 ≤ (negativeCutoffB a)^((-5 : ℝ)/2) := Real.rpow_nonneg hb.le _
  calc
    negativeAmplitude a * (negativeCutoffB a)^((-5 : ℝ)/2) ≤
        ((negativeCutoffB a)^((5 : ℝ)/2) / 100) *
          (negativeCutoffB a)^((-5 : ℝ)/2) :=
      mul_le_mul_of_nonneg_right hβ hnon
    _ = 1 / 100 := by rw [div_mul_eq_mul_div, hpow]

lemma negativeAmplitude_turn_scale {a : ℝ} (ha : 0 < a) :
    270000 * (negativeAmplitude a)^3 * a^((-5 : ℝ)/2) ≤
      (negativeAmplitude a)^2 * a^2 / 28 := by
  have hβ : negativeAmplitude a ≤ a^((9 : ℝ)/2) / 7560000 := by
    simpa [negativeAmplitude] using
      (min_le_right ((negativeCutoffB a)^((5 : ℝ)/2) / 100)
        (a^((9 : ℝ)/2) / 7560000))
  have hnon : 0 ≤ (negativeAmplitude a)^2 * a^((-5 : ℝ)/2) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hβ hnon
  have hpow : a^((9 : ℝ)/2) * a^((-5 : ℝ)/2) = a^2 := by
    rw [← Real.rpow_add ha]
    norm_num
  have hconst : (a^((9 : ℝ)/2) / 7560000) *
      ((negativeAmplitude a)^2 * a^((-5 : ℝ)/2)) =
      (negativeAmplitude a)^2 * a^2 / 7560000 := by
    rw [div_mul_eq_mul_div]
    rw [show a^((9 : ℝ)/2) * ((negativeAmplitude a)^2 * a^((-5 : ℝ)/2)) =
      (negativeAmplitude a)^2 * (a^((9 : ℝ)/2) * a^((-5 : ℝ)/2)) by ring]
    rw [hpow]
  nlinarith [hmul, hconst]

lemma negativeAmplitude_return_scale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    2 * negativeAmplitude a * a^((-5 : ℝ)/2) ≤ 1 := by
  have hβ : negativeAmplitude a ≤ a^((9 : ℝ)/2) / 7560000 := by
    simpa [negativeAmplitude] using
      (min_le_right ((negativeCutoffB a)^((5 : ℝ)/2) / 100)
        (a^((9 : ℝ)/2) / 7560000))
  have hpow : a^((9 : ℝ)/2) * a^((-5 : ℝ)/2) = a^2 := by
    rw [← Real.rpow_add ha]
    norm_num
  have hnon : 0 ≤ a^((-5 : ℝ)/2) := Real.rpow_nonneg ha.le _
  have hmul := mul_le_mul_of_nonneg_right hβ hnon
  have hconst : (a^((9 : ℝ)/2) / 7560000) * a^((-5 : ℝ)/2) =
      a^2 / 7560000 := by
    rw [div_mul_eq_mul_div, hpow]
  have ha2 : a^2 ≤ 1 := by nlinarith
  nlinarith [hmul, hconst, sq_nonneg a]

lemma negativeAmplitude_small_scale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    negativeAmplitude a * a^((-5 : ℝ)/2) ≤ 1 := by
  nlinarith [negativeAmplitude_return_scale ha ha1]

lemma negativeAmplitude_turnDuration_le_half {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    turnDuration (negativeAmplitude a) a ≤ a / 2 := by
  have hβ : negativeAmplitude a ≤ a^((9 : ℝ)/2) / 7560000 := by
    simpa [negativeAmplitude] using
      (min_le_right ((negativeCutoffB a)^((5 : ℝ)/2) / 100)
        (a^((9 : ℝ)/2) / 7560000))
  have hnon : 0 ≤ a^((-3 : ℝ)/2) := Real.rpow_nonneg ha.le _
  have hmul := mul_le_mul_of_nonneg_right hβ hnon
  have hpow : a^((9 : ℝ)/2) * a^((-3 : ℝ)/2) = a^3 := by
    rw [← Real.rpow_add ha]
    norm_num
  have hconst : (a^((9 : ℝ)/2) / 7560000) * a^((-3 : ℝ)/2) =
      a^3 / 7560000 := by
    rw [div_mul_eq_mul_div]
    rw [show a^((9 : ℝ)/2) * a^((-3 : ℝ)/2) = a^3 by exact hpow]
  have ha0 : 0 ≤ a := ha.le
  have ha2 : a^2 ≤ 1 := by nlinarith
  have ha3 : a^3 ≤ a := by
    have hmul := mul_le_mul_of_nonneg_left ha2 ha0
    nlinarith
  rw [turnDuration]
  nlinarith [hmul, hconst]

lemma negative_loop_duration_le_of_time {T : ℝ} (hT : 0 < T) :
    let a := min (T / 4) 1
    negativeLoopDuration (negativeAmplitude a) a ≤ T := by
  dsimp
  have ha : 0 < min (T / 4) 1 := by positivity
  have ha1 : min (T / 4) 1 ≤ 1 := min_le_right _ _
  have haT : min (T / 4) 1 ≤ T / 4 := min_le_left _ _
  have hturn := negativeAmplitude_turnDuration_le_half ha ha1
  dsimp [negativeLoopDuration] at hturn ⊢
  nlinarith

lemma negative_loop_duration_le_five_eighths {T : ℝ} (hT : 0 < T) :
    let a := min (T / 4) 1
    negativeLoopDuration (negativeAmplitude a) a ≤ 5 * T / 8 := by
  dsimp
  have ha : 0 < min (T / 4) 1 := by positivity
  have ha1 : min (T / 4) 1 ≤ 1 := min_le_right _ _
  have haT : min (T / 4) 1 ≤ T / 4 := min_le_left _ _
  have hturn := negativeAmplitude_turnDuration_le_half ha ha1
  dsimp [negativeLoopDuration] at hturn ⊢
  nlinarith

lemma negative_parameter_family {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let L := negativeScaleL a
    let b := negativeCutoffB a
    let β := negativeAmplitude a
    0 < b ∧ 0 < L ∧ b ≤ a ∧ 0 < β ∧ 1 ≤ L ∧
      Real.log (a / b) = L ∧ 252 ≤ L * a^2 ∧
      β * b^((-5 : ℝ)/2) ≤ 1/100 ∧
      β * a^((-5 : ℝ)/2) ≤ 1 ∧
      2 * β * a^((-5 : ℝ)/2) ≤ 1 ∧
      270000 * β^3 * a^((-5 : ℝ)/2) ≤ β^2 * a^2 / 28 := by
  dsimp
  refine ⟨negativeCutoffB_pos ha, negativeScaleL_pos ha, negativeCutoffB_le ha,
    negativeAmplitude_pos ha, negativeScaleL_ge_one ha ha1, negativeCutoffB_log ha, ?_,
    negativeAmplitude_outer_scale ha, negativeAmplitude_small_scale ha ha1,
    negativeAmplitude_return_scale ha ha1, negativeAmplitude_turn_scale ha⟩
  dsimp [negativeScaleL]
  field_simp [ne_of_gt ha]
  norm_num

lemma negative_parameterized_loop_endpoint_negative {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    z ((negativeLoopTrajectory
      (negativeCutoffB_pos ha)
      (negativeScaleL_pos ha).ne'
      (negativeCutoffB_le ha)
      (negativeAmplitude_pos ha)
      (negativeCutoffB_log ha)
      (negativeOuterV_bound_of_small_scale
        (negativeAmplitude_pos ha).le
        (negativeCutoffB_pos ha)
        (negativeCutoffB_le ha)
        (negativeScaleL_pos ha)
        (negativeScaleL_ge_one ha ha1)
        (negativeAmplitude_outer_scale ha)
        (negativeCutoffB_log ha))
      (negativeAmplitude_return_scale ha ha1)).endpoint) < 0 := by
  have hp := negative_parameter_family ha ha1
  dsimp at hp
  rcases hp with ⟨hb, hL, hba, hβ, hL1, hlog, hscale, houterScale,
    hsmall, hreturn, hturn⟩
  have houter : ∀ t ∈ Icc (0 : ℝ) a,
      |negativeOuterV (negativeAmplitude a) (negativeCutoffB a)
        (negativeScaleL a) t| ≤ 1 :=
    negativeOuterV_bound_of_small_scale hβ.le hb hba hL hL1 houterScale hlog
  exact negativeLoop_endpoint_negative_of_explicit_turn_bound
    hb hL hba hβ hlog houter hreturn hsmall hturn hscale

lemma negative_vertical_point_reachable_of_time {T : ℝ} (hT : 0 < T) :
    ∃ ζ : ℝ, ζ < 0 ∧ ![0, 0, 0, ζ] ∈ Trajectory.reachable 0 T := by
  let a : ℝ := min (T / 4) 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := min_le_right _ _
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
  let γ := negativeLoopTrajectory hb hL.ne' hba hβ hlog houter hreturn
  let ζ : ℝ := negativeOuterZ (negativeAmplitude a) (negativeCutoffB a)
      (negativeScaleL a) a + turnZ (negativeAmplitude a) a
        (turnDuration (negativeAmplitude a) a) +
      returnZ (negativeAmplitude a) a a
  have hneg : ζ < 0 := by
    have hz := negativeLoop_endpoint_negative_of_explicit_turn_bound
      hb hL hba hβ hlog houter hreturn hsmall hturn hscale
    rw [negativeLoopTrajectory_endpoint hb hL.ne' hba hβ hlog houter hreturn] at hz
    simpa [ζ, z] using hz
  refine ⟨ζ, hneg, ?_⟩
  have hdur0 : 0 ≤ negativeLoopDuration (negativeAmplitude a) a := by
    dsimp [negativeLoopDuration, turnDuration]
    positivity
  refine ⟨negativeLoopDuration (negativeAmplitude a) a,
    hdur0, hdur, γ, ?_⟩
  dsimp [γ, ζ]
  exact negativeLoopTrajectory_endpoint hb hL.ne' hba hβ hlog houter hreturn

end
end FourDimensionalSTLC
