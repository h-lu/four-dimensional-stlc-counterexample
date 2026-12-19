import FourDimensionalSTLC.Concatenation

namespace FourDimensionalSTLC
open MeasureTheory Set Filter
noncomputable section

/-- The homogeneity used in the paper's peak-compensation step.  The horizontal
first coordinate is kept fixed, while the double-integrator coordinates and
height are scaled by `θ` and `θ²`. -/
def scaleState (θ : ℝ) (p : State) : State :=
  ![x p, θ * y p, θ * h p, θ^2 * z p]

def scaledNegativeLoopPath {β b L a : ℝ} (θ : ℝ) (t : ℝ) : State :=
  scaleState θ (negativeLoopPath β b L a t)

def scaledNegativeLoopU {a β : ℝ} : ℝ → ℝ := negativeLoopU a β
def scaledNegativeLoopV {β b L a θ : ℝ} : ℝ → ℝ :=
  fun t => θ * negativeLoopV β b L a t

lemma rhs_scaleState (θ : ℝ) (p : State) (u v : ℝ) :
    rhs 0 (scaleState θ p) u (θ * v) =
      ![u, θ * rhs 0 p u v 1, θ * rhs 0 p u v 2,
        θ^2 * rhs 0 p u v 3] := by
  funext i
  fin_cases i
  · simp [scaleState, rhs_x]
  · simp [scaleState, rhs_y]
  · simp [scaleState, rhs_h]
  · change rhs 0 (scaleState θ p) u (θ * v) 3 = θ^2 * rhs 0 p u v 3
    rw [rhs_apply, rhs_apply]
    simp [scaleState, squareCost, qPlus, qMinus, x, y, h]
    ring

lemma scaledNegativeLoopPath_ac {β b L a θ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L) :
    ∀ i : Fin 4,
      AbsolutelyContinuousOnInterval
        (fun t => scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ t i) 0
          (negativeLoopDuration β a) := by
  have horig := negativeLoopPath_ac hb hL ha hβ hlog
  intro i
  fin_cases i
  · simpa [scaledNegativeLoopPath, scaleState] using horig 0
  · simpa [scaledNegativeLoopPath, scaleState] using
      (horig 1).const_mul θ
  · simpa [scaledNegativeLoopPath, scaleState] using
      (horig 2).const_mul θ
  · simpa [scaledNegativeLoopPath, scaleState] using
      (horig 3).const_mul (θ^2)

lemma scaledNegativeLoopPath_lipschitzOnWith {β b L a θ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ i : Fin 4, ∃ K : NNReal, LipschitzOnWith K
      (fun t => scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ t i)
      (Icc 0 (negativeLoopDuration β a)) := by
  have horig := negativeLoopPath_lipschitzOnWith hb hL ha hβ hlog
  have hθabs : |θ| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hθsq : |θ^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg θ)]
    nlinarith
  intro i
  fin_cases i
  · simpa [scaledNegativeLoopPath, scaleState] using horig 0
  · rcases horig 1 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hK.dist_le_mul s hs t ht
    change dist (θ * negativeLoopPath β b L a s 1)
      (θ * negativeLoopPath β b L a t 1) ≤ (K : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : θ * negativeLoopPath β b L a s 1 - θ * negativeLoopPath β b L a t 1 =
        θ * (negativeLoopPath β b L a s 1 - negativeLoopPath β b L a t 1) := by ring
    rw [hdiff, abs_mul]
    have h' : |negativeLoopPath β b L a s 1 - negativeLoopPath β b L a t 1| ≤
        (K : ℝ) * |s-t| := by simpa [Real.dist_eq] using h
    calc
      |θ| * |negativeLoopPath β b L a s 1 - negativeLoopPath β b L a t 1| ≤
          |θ| * ((K : ℝ) * |s-t|) :=
        mul_le_mul_of_nonneg_left h' (abs_nonneg _)
      _ ≤ (K : ℝ) * |s-t| := by
        have hn : 0 ≤ (K : ℝ) * |s-t| := mul_nonneg K.coe_nonneg (abs_nonneg _)
        nlinarith
      _ = (K : ℝ) * dist s t := by simp [Real.dist_eq]
  · rcases horig 2 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hK.dist_le_mul s hs t ht
    change dist (θ * negativeLoopPath β b L a s 2)
      (θ * negativeLoopPath β b L a t 2) ≤ (K : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : θ * negativeLoopPath β b L a s 2 - θ * negativeLoopPath β b L a t 2 =
        θ * (negativeLoopPath β b L a s 2 - negativeLoopPath β b L a t 2) := by ring
    rw [hdiff, abs_mul]
    have h' : |negativeLoopPath β b L a s 2 - negativeLoopPath β b L a t 2| ≤
        (K : ℝ) * |s-t| := by simpa [Real.dist_eq] using h
    calc
      |θ| * |negativeLoopPath β b L a s 2 - negativeLoopPath β b L a t 2| ≤
          |θ| * ((K : ℝ) * |s-t|) :=
        mul_le_mul_of_nonneg_left h' (abs_nonneg _)
      _ ≤ (K : ℝ) * |s-t| := by
        have hn : 0 ≤ (K : ℝ) * |s-t| := mul_nonneg K.coe_nonneg (abs_nonneg _)
        nlinarith
      _ = (K : ℝ) * dist s t := by simp [Real.dist_eq]
  · rcases horig 3 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hK.dist_le_mul s hs t ht
    change dist (θ^2 * negativeLoopPath β b L a s 3)
      (θ^2 * negativeLoopPath β b L a t 3) ≤ (K : ℝ) * dist s t
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : θ^2 * negativeLoopPath β b L a s 3 - θ^2 * negativeLoopPath β b L a t 3 =
        θ^2 * (negativeLoopPath β b L a s 3 - negativeLoopPath β b L a t 3) := by ring
    rw [hdiff, abs_mul]
    have h' : |negativeLoopPath β b L a s 3 - negativeLoopPath β b L a t 3| ≤
        (K : ℝ) * |s-t| := by simpa [Real.dist_eq] using h
    calc
      |θ^2| * |negativeLoopPath β b L a s 3 - negativeLoopPath β b L a t 3| ≤
          |θ^2| * ((K : ℝ) * |s-t|) :=
        mul_le_mul_of_nonneg_left h' (abs_nonneg _)
      _ ≤ (K : ℝ) * |s-t| := by
        have hn : 0 ≤ (K : ℝ) * |s-t| := mul_nonneg K.coe_nonneg (abs_nonneg _)
        nlinarith
      _ = (K : ℝ) * dist s t := by simp [Real.dist_eq]

lemma scaledNegativeLoopPath_equation_ae {β b L a θ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 (negativeLoopDuration β a) →
      ∀ i : Fin 4, HasDerivAt (fun s => scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ s i)
        (rhs 0 (scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ t)
          (scaledNegativeLoopU (a := a) (β := β) t)
          (scaledNegativeLoopV (β := β) (b := b) (L := L) (a := a) (θ := θ) t) i) t := by
  have horig := negativeLoopPath_equation_ae hb hL ha hβ hlog
  filter_upwards [horig] with t ht
  intro htI i
  have ho := ht htI i
  have hu : scaledNegativeLoopU (a := a) (β := β) t = negativeLoopU a β t := rfl
  have hv : scaledNegativeLoopV (β := β) (b := b) (L := L) (a := a) (θ := θ) t = θ * negativeLoopV β b L a t := rfl
  rw [hu, hv]
  have hs := rhs_scaleState θ (negativeLoopPath β b L a t)
      (negativeLoopU a β t) (negativeLoopV β b L a t)
  fin_cases i
  · change HasDerivAt (fun s => negativeLoopPath β b L a s 0) _ t
    simpa [scaledNegativeLoopPath, scaleState, rhs_x] using ho
  · change HasDerivAt (fun s => θ * negativeLoopPath β b L a s 1) _ t
    have hd := ho.const_mul θ
    simpa [scaledNegativeLoopPath, scaleState, rhs_y, hs] using hd
  · change HasDerivAt (fun s => θ * negativeLoopPath β b L a s 2) _ t
    have hd := ho.const_mul θ
    simpa [scaledNegativeLoopPath, scaleState, rhs_h, hs] using hd
  · change HasDerivAt (fun s => θ^2 * negativeLoopPath β b L a s 3) _ t
    have hd := ho.const_mul (θ^2)
    change HasDerivAt (fun s => θ^2 * negativeLoopPath β b L a s 3)
      (rhs 0 (scaleState θ (negativeLoopPath β b L a t))
        (negativeLoopU a β t) (θ * negativeLoopV β b L a t) 3) t
    rw [congrFun hs 3]
    exact hd

lemma scaledNegativeLoopPath_endpoint {β b L a θ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ
      (negativeLoopDuration β a)) =
      ![0, 0, 0, θ^2 *
        (negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a a)] := by
  have hbase := negativeLoopTrajectory_endpoint hb hL ha hβ hlog houter hreturn
  change scaleState θ (negativeLoopPath β b L a (negativeLoopDuration β a)) = _
  have hpath : negativeLoopPath β b L a (negativeLoopDuration β a) =
      ![0, 0, 0, negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
        returnZ β a a] := by
    simpa [Trajectory.endpoint, negativeLoopTrajectory] using hbase
  rw [hpath]
  funext i
  fin_cases i <;> simp [scaleState]

/-- A negative logarithmic loop with the same duration for every `θ`. -/
def scaledNegativeLoopTrajectory {β b L a θ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Trajectory 0 (negativeLoopDuration β a) where
  path := scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ
  initial := by
    have h : negativeLoopPath β b L a 0 = 0 := by
      simpa [negativeLoopTrajectory] using
        (negativeLoopTrajectory hb hL ha hβ hlog houter hreturn).initial
    simp [scaledNegativeLoopPath, scaleState, h]
  ac := scaledNegativeLoopPath_ac hb hL ha hβ hlog
  controlU := scaledNegativeLoopU (a := a) (β := β)
  controlV := scaledNegativeLoopV (β := β) (b := b) (L := L) (a := a) (θ := θ)
  controls := by
    refine ⟨?_, ?_, ?_⟩
    · exact (negativeLoopTrajectory hb hL ha hβ hlog houter hreturn).controls.1
    · have hm : AEStronglyMeasurable (negativeLoopV β b L a) volume :=
        (negativeLoopTrajectory hb hL ha hβ hlog houter hreturn).controls.2.1
      exact hm.const_mul θ
    · have hctrl := (negativeLoopTrajectory hb hL ha hβ hlog houter hreturn).controls.2.2
      filter_upwards [hctrl] with t ht
      intro htin
      have hc := ht htin
      rcases hc with ⟨hu, hv⟩
      refine ⟨hu, ?_⟩
      rw [scaledNegativeLoopV, abs_mul]
      have hθabs : |θ| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      calc
        |θ| * |negativeLoopV β b L a t| ≤ 1 * 1 :=
          mul_le_mul hθabs hv (abs_nonneg (negativeLoopV β b L a t)) (by positivity)
        _ = 1 := by norm_num
  equation := scaledNegativeLoopPath_equation_ae hb hL ha hβ hlog

lemma scaledNegativeLoopTrajectory_endpoint {β b L a θ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (scaledNegativeLoopTrajectory hb hL ha hβ hlog houter hreturn hθ0 hθ1).endpoint =
      ![0, 0, 0, θ^2 *
        (negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a a)] := by
  change (scaledNegativeLoopPath (β := β) (b := b) (L := L) (a := a) θ
      (negativeLoopDuration β a)) = _
  exact scaledNegativeLoopPath_endpoint hb hL ha hβ hlog houter hreturn hθ0 hθ1

end
end FourDimensionalSTLC
