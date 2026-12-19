import FourDimensionalSTLC.Barrier
namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

def positiveY (T t : ℝ) : ℝ := (1/2 : ℝ) * t^2 * (T-t)^2
def positiveH (T t : ℝ) : ℝ := t * (T-t) * (T-2*t)
def positiveAccel (T t : ℝ) : ℝ := T^2 - 6*T*t + 6*t^2
def positiveZ (T t : ℝ) : ℝ := (17/8 : ℝ) *
  (T^4*t^5/5 - (2/3 : ℝ)*T^3*t^6 + (6/7 : ℝ)*T^2*t^7 - (1/2 : ℝ)*T*t^8 + t^9/9)
def positivePath (T t : ℝ) : State := ![0, positiveY T t, positiveH T t, positiveZ T t]
def positiveU (_t : ℝ) : ℝ := 0

def positiveLoopControlV (T t : ℝ) : ℝ := positiveAccel T t

lemma positiveY_deriv (T t : ℝ) :
    HasDerivAt (fun s => positiveY T s) (positiveH T t) t := by
  have hA := (hasDerivAt_id t).pow 2
  have hB := ((hasDerivAt_const t T).sub (hasDerivAt_id t)).pow 2
  have h := (hA.mul hB).const_mul (1/2 : ℝ)
  convert h using 1
  · funext s
    simp [positiveY, Function.id_def]
    ring
  · simp [positiveY, positiveH, Function.id_def]
    ring

lemma positiveH_deriv (T t : ℝ) :
    HasDerivAt (fun s => positiveH T s) (positiveAccel T t) t := by
  have hA := (hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t))
  have hB := (hasDerivAt_const t T).sub ((hasDerivAt_id t).const_mul 2)
  have h := hA.mul hB
  convert h using 1
  · funext s
    simp [positiveH, Function.id_def]
    
  · simp [positiveH, positiveAccel, Function.id_def]
    ring

lemma positiveZ_deriv (T t : ℝ) :
    HasDerivAt (fun s => positiveZ T s)
      ((17/8 : ℝ) * t^4 * (T-t)^4) t := by
  unfold positiveZ
  have h1 := (hasDerivAt_const t (T^4 / 5)).mul ((hasDerivAt_id t).pow 5)
  have h2 := (hasDerivAt_const t ((2/3 : ℝ)*T^3)).mul ((hasDerivAt_id t).pow 6)
  have h3 := (hasDerivAt_const t ((6/7 : ℝ)*T^2)).mul ((hasDerivAt_id t).pow 7)
  have h4 := (hasDerivAt_const t ((1/2 : ℝ)*T)).mul ((hasDerivAt_id t).pow 8)
  have h5 := (hasDerivAt_const t (1/9 : ℝ)).mul ((hasDerivAt_id t).pow 9)
  have h := (h1.sub h2).add (h3.sub h4) |>.add h5
  have hc := h.const_mul (17/8 : ℝ)
  convert hc using 1 <;> simp [Function.id_def] <;> ring

private lemma positivePath_ac (T : ℝ) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun t => positivePath T t i) 0 T := by
  fin_cases i <;> simp [positivePath, positiveY, positiveH, positiveZ]
  all_goals
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop

private lemma positivePath_deriv (T t : ℝ) :
    ∀ i : Fin 4, HasDerivAt (fun s => positivePath T s i)
      (rhs 0 (positivePath T t) (positiveU t) (positiveLoopControlV T t) i) t := by
  intro i
  fin_cases i
  · convert (hasDerivAt_const t (0 : ℝ)) using 1 <;>
      simp [positivePath, positiveU, positiveLoopControlV, rhs, pertDrift,
        baseDrift, controlOne, controlTwo, ez, squareCost, qPlus, qMinus,
        smul_eq_mul]
  · convert (positiveY_deriv T t) using 1 <;>
      simp [positivePath, positiveU, positiveLoopControlV, rhs_y]
  · convert (positiveH_deriv T t) using 1 <;>
      simp [positivePath, positiveU, positiveLoopControlV, rhs_h]
  · change HasDerivAt (fun s => positiveZ T s)
      (rhs 0 (positivePath T t) (positiveU t) (positiveLoopControlV T t) 3) t
    have hz : rhs 0 (positivePath T t) (positiveU t) (positiveLoopControlV T t) 3 =
        (17/8 : ℝ) * t^4 * (T-t)^4 := by
      rw [rhs_apply]
      simp [positivePath, positiveU, squareCost, qPlus, qMinus, positiveY]
      ring
    rw [hz]
    exact positiveZ_deriv T t

private lemma positive_controls_bound {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, |positiveLoopControlV T t| ≤ 1 := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hs : 0 ≤ (t - T/2)^2 := sq_nonneg _
  have hlow : -(T^2) ≤ positiveAccel T t := by
    dsimp [positiveAccel]
    nlinarith
  have hupp : positiveAccel T t ≤ T^2 := by
    dsimp [positiveAccel]
    nlinarith
  have hT2 : T^2 ≤ 1 := by nlinarith
  change |positiveAccel T t| ≤ 1
  rw [abs_le]
  constructor <;> nlinarith

 def positiveLoopTrajectory (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1) : Trajectory 0 T where
  path := positivePath T
  initial := by
    funext i
    fin_cases i <;> simp [positivePath, positiveY, positiveH, positiveZ]
  ac := positivePath_ac T
  controlU := positiveU
  controlV := positiveLoopControlV T
  controls := by
    refine ⟨?_, ?_, ?_⟩
    · have hm : Measurable positiveU := by
        change Measurable (fun _ : ℝ => (0 : ℝ))
        fun_prop
      exact hm.aestronglyMeasurable
    · have hm : Measurable (positiveLoopControlV T) := by
        unfold positiveLoopControlV positiveAccel
        fun_prop
      exact hm.aestronglyMeasurable
    · refine ae_of_all volume ?_
      intro t ht
      exact ⟨by simp [positiveU], positive_controls_bound hT hT1 t ht⟩
  equation := by
    refine ae_of_all volume ?_
    intro t ht
    exact positivePath_deriv T t

lemma positiveLoop_endpoint (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    (positiveLoopTrajectory T hT hT1).endpoint =
      ![0, 0, 0, (17/8 : ℝ) * T^9 / 630] := by
  funext i
  fin_cases i
  · change positivePath T T 0 = 0
    simp [positivePath]
  · change positivePath T T 1 = 0
    simp [positivePath, positiveY]
  · change positivePath T T 2 = 0
    simp [positivePath, positiveH]
  · change positivePath T T 3 = (17/8 : ℝ) * T^9 / 630
    simp [positivePath, positiveZ]
    ring

def scaledPositivePath (T θ t : ℝ) : State :=
  ![0, θ * positiveY T t, θ * positiveH T t, θ^2 * positiveZ T t]
def scaledPositiveControlV (T θ t : ℝ) : ℝ := θ * positiveAccel T t

private lemma scaledPositivePath_ac (T θ : ℝ) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun t => scaledPositivePath T θ t i) 0 T := by
  fin_cases i <;> simp [scaledPositivePath, positiveY, positiveH, positiveZ]
  all_goals
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop

private lemma scaledPositivePath_deriv (T θ t : ℝ) :
    ∀ i : Fin 4, HasDerivAt (fun s => scaledPositivePath T θ s i)
      (rhs 0 (scaledPositivePath T θ t) (positiveU t)
        (scaledPositiveControlV T θ t) i) t := by
  intro i
  fin_cases i
  · convert (hasDerivAt_const t (0 : ℝ)) using 1 <;>
      simp [scaledPositivePath, positiveU, scaledPositiveControlV, rhs, pertDrift,
        baseDrift, controlOne, controlTwo, ez, squareCost, qPlus, qMinus,
        smul_eq_mul]
  · convert (positiveY_deriv T t).const_mul θ using 1 <;>
      simp [scaledPositivePath, positiveU, scaledPositiveControlV, rhs_y]
  · convert (positiveH_deriv T t).const_mul θ using 1 <;>
      simp [scaledPositivePath, positiveU, scaledPositiveControlV, rhs_h]
  · have hz : rhs 0 (scaledPositivePath T θ t) (positiveU t)
        (scaledPositiveControlV T θ t) 3 =
        θ^2 * ((17/8 : ℝ) * t^4 * (T-t)^4) := by
      rw [rhs_apply]
      simp [scaledPositivePath, positiveU, scaledPositiveControlV, squareCost,
        qPlus, qMinus, positiveY]
      ring
    have hder := (positiveZ_deriv T t).const_mul (θ^2)
    convert hder using 1
    · simp [scaledPositivePath]
    · exact hz

private lemma scaledPositive_controls_bound {T θ : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, |scaledPositiveControlV T θ t| ≤ 1 := by
  intro t ht
  rw [scaledPositiveControlV, abs_mul]
  have hθabs : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ha := positive_controls_bound hT hT1 t ht
  have hacc : 0 ≤ |positiveAccel T t| := abs_nonneg _
  calc
    |θ| * |positiveAccel T t| ≤ 1 * |positiveAccel T t| :=
      mul_le_mul_of_nonneg_right hθabs hacc
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = 1 := by ring

def scaledPositiveTrajectory (T θ : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : Trajectory 0 T where
  path := scaledPositivePath T θ
  initial := by
    funext i
    fin_cases i <;> simp [scaledPositivePath, positiveY, positiveH, positiveZ]
  ac := scaledPositivePath_ac T θ
  controlU := positiveU
  controlV := scaledPositiveControlV T θ
  controls := by
    refine ⟨?_, ?_, ?_⟩
    · have hm : Measurable positiveU := by
        change Measurable (fun _ : ℝ => (0 : ℝ))
        fun_prop
      exact hm.aestronglyMeasurable
    · have hm : Measurable (scaledPositiveControlV T θ) := by
        unfold scaledPositiveControlV positiveAccel
        fun_prop
      exact hm.aestronglyMeasurable
    · refine ae_of_all volume ?_
      intro t ht
      exact ⟨by simp [positiveU], scaledPositive_controls_bound hT hT1 hθ0 hθ1 t ht⟩
  equation := by
    refine ae_of_all volume ?_
    intro t ht
    exact scaledPositivePath_deriv T θ t

lemma scaledPositiveTrajectory_endpoint (T θ : ℝ)
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (scaledPositiveTrajectory T θ hT hT1 hθ0 hθ1).endpoint =
      ![0, 0, 0, θ^2 * ((17/8 : ℝ) * T^9 / 630)] := by
  funext i
  fin_cases i
  · change scaledPositivePath T θ T 0 = 0
    simp [scaledPositivePath]
  · change scaledPositivePath T θ T 1 = 0
    simp [scaledPositivePath, positiveY]
  · change scaledPositivePath T θ T 2 = 0
    simp [scaledPositivePath, positiveH]
  · change scaledPositivePath T θ T 3 = θ^2 * ((17/8 : ℝ) * T^9 / 630)
    dsimp [scaledPositivePath, positiveZ]
    ring

lemma positive_vertical_endpoint_reachable {T ζ : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ (17/8 : ℝ) * T^9 / 630) :
    ![0, 0, 0, ζ] ∈ Trajectory.reachable 0 T := by
  let C : ℝ := (17/8 : ℝ) * T^9 / 630
  let θ : ℝ := Real.sqrt (ζ / C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hζC : ζ ≤ C := by simpa [C] using hζ
    have hratio : ζ / C ≤ 1 := (div_le_iff₀ hC).2 (by linarith)
    simpa using hratio
  have hθsq : θ^2 * C = ζ := by
    dsimp [θ]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hC.ne']
  refine ⟨T, hT.le, le_rfl,
    scaledPositiveTrajectory T θ hT.le hT1 hθ0 hθ1, ?_⟩
  rw [scaledPositiveTrajectory_endpoint T θ hT.le hT1 hθ0 hθ1]
  simp [C, hθsq]

end
end FourDimensionalSTLC
