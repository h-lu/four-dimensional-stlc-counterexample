import FourDimensionalSTLC.NegativeProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

def steerX (Δ : ℝ) (ξ : State) (t : ℝ) : ℝ := (t / Δ) * x ξ
def steerY (Δ : ℝ) (ξ : State) (t : ℝ) : ℝ :=
  (3 * (t / Δ)^2 - 2 * (t / Δ)^3) * y ξ +
    Δ * ((t / Δ)^3 - (t / Δ)^2) * h ξ
def steerH (Δ : ℝ) (ξ : State) (t : ℝ) : ℝ :=
  (6 * (t / Δ) - 6 * (t / Δ)^2) / Δ * y ξ +
    (3 * (t / Δ)^2 - 2 * (t / Δ)) * h ξ
def steerU (Δ : ℝ) (ξ : State) : ℝ := x ξ / Δ
def steerV (Δ : ℝ) (ξ : State) (t : ℝ) : ℝ :=
  (6 - 12 * (t / Δ)) / Δ^2 * y ξ +
    (6 * (t / Δ) - 2) / Δ * h ξ
def steerState (Δ : ℝ) (ξ : State) (t : ℝ) : State :=
  ![steerX Δ ξ t, steerY Δ ξ t, steerH Δ ξ t, 0]
def steerIntegrand (Δ : ℝ) (ξ : State) (t : ℝ) : ℝ :=
  squareCost (steerU Δ ξ) (steerState Δ ξ t) -
    (steerX Δ ξ t)^2 * (steerY Δ ξ t)^2
def steerZ (Δ : ℝ) (ξ : State) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, steerIntegrand Δ ξ s
def steerPath (Δ : ℝ) (ξ : State) (t : ℝ) : State :=
  ![steerX Δ ξ t, steerY Δ ξ t, steerH Δ ξ t, steerZ Δ ξ t]

lemma steerX_deriv {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) (t : ℝ) :
    HasDerivAt (steerX Δ ξ) (steerU Δ ξ) t := by
  have h := ((hasDerivAt_id t).div_const Δ).const_mul (x ξ)
  convert h using 1
  · funext s
    simp [steerX, Function.id_def]
    ring
  · simp [steerU]
    ring

lemma steerY_deriv {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) (t : ℝ) :
    HasDerivAt (steerY Δ ξ) (steerH Δ ξ t) t := by
  unfold steerY steerH
  have harg := (hasDerivAt_id t).div_const Δ
  have h2 := harg.pow 2
  have h3 := harg.pow 3
  have hy := ((h2.const_mul (3 : ℝ)).sub (h3.const_mul (2 : ℝ))).mul
    (hasDerivAt_const t (y ξ))
  have hh := ((h3.sub h2).const_mul Δ).mul (hasDerivAt_const t (h ξ))
  convert hy.add hh using 1
  · funext s
    simp [Function.id_def, Pi.mul_apply]
  · simp [Function.id_def, Pi.mul_apply]
    field_simp [hΔ]
    ring

lemma steerH_deriv {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) (t : ℝ) :
    HasDerivAt (steerH Δ ξ) (steerV Δ ξ t) t := by
  unfold steerH steerV
  have harg := (hasDerivAt_id t).div_const Δ
  have h2 := harg.pow 2
  have hy := (((harg.const_mul (6 : ℝ)).sub (h2.const_mul (6 : ℝ))).div_const Δ).mul
    (hasDerivAt_const t (y ξ))
  have hh := ((h2.const_mul (3 : ℝ)).sub (harg.const_mul (2 : ℝ))).mul
    (hasDerivAt_const t (h ξ))
  convert hy.add hh using 1
  · funext s
    simp [Function.id_def, Pi.mul_apply]
  · simp [Function.id_def, Pi.mul_apply]
    field_simp [hΔ]
    ring

lemma steerIntegrand_continuous {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) :
    Continuous (steerIntegrand Δ ξ) := by
  unfold steerIntegrand steerState steerX steerY steerH steerU
  unfold squareCost qPlus qMinus
  simp [x, y, h]
  fun_prop

lemma steerIntegrand_intervalIntegrable {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State)
    (t : ℝ) : IntervalIntegrable (steerIntegrand Δ ξ) volume 0 t := by
  exact (steerIntegrand_continuous hΔ ξ).intervalIntegrable 0 t

lemma steerZ_ac {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) (hΔ0 : 0 ≤ Δ) :
    AbsolutelyContinuousOnInterval (steerZ Δ ξ) 0 Δ := by
  exact (steerIntegrand_intervalIntegrable hΔ ξ Δ).absolutelyContinuousOnInterval_intervalIntegral
    (by simpa [uIcc_of_le hΔ0] using hΔ0)

lemma steerPath_ac {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) (hΔ0 : 0 ≤ Δ) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun t => steerPath Δ ξ t i) 0 Δ := by
  fin_cases i
  · unfold steerPath
    simpa using (ContDiffOn.absolutelyContinuousOnInterval
      (show ContDiffOn ℝ 1 (steerX Δ ξ) (uIcc 0 Δ) by
        unfold steerX
        fun_prop))
  · unfold steerPath
    simpa using (ContDiffOn.absolutelyContinuousOnInterval
      (show ContDiffOn ℝ 1 (steerY Δ ξ) (uIcc 0 Δ) by
        unfold steerY
        fun_prop))
  · unfold steerPath
    simpa using (ContDiffOn.absolutelyContinuousOnInterval
      (show ContDiffOn ℝ 1 (steerH Δ ξ) (uIcc 0 Δ) by
        unfold steerH
        fun_prop))
  · exact steerZ_ac hΔ ξ hΔ0

lemma steerPath_equation {Δ : ℝ} (hΔ : Δ ≠ 0) (ξ : State) (t : ℝ) :
    ∀ i : Fin 4, HasDerivAt (fun s => steerPath Δ ξ s i)
      (rhs 0 (steerPath Δ ξ t) (steerU Δ ξ) (steerV Δ ξ t) i) t := by
  intro i
  fin_cases i
  · change HasDerivAt (fun s => steerX Δ ξ s)
      (rhs 0 (steerPath Δ ξ t) (steerU Δ ξ) (steerV Δ ξ t) 0) t
    rw [rhs_x]
    exact steerX_deriv hΔ ξ t
  · change HasDerivAt (fun s => steerY Δ ξ s)
      (rhs 0 (steerPath Δ ξ t) (steerU Δ ξ) (steerV Δ ξ t) 1) t
    rw [rhs_y]
    exact steerY_deriv hΔ ξ t
  · change HasDerivAt (fun s => steerH Δ ξ s)
      (rhs 0 (steerPath Δ ξ t) (steerU Δ ξ) (steerV Δ ξ t) 2) t
    rw [rhs_h]
    exact steerH_deriv hΔ ξ t
  · change HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, steerIntegrand Δ ξ s)
      (rhs 0 (steerPath Δ ξ t) (steerU Δ ξ) (steerV Δ ξ t) 3) t
    have hc := steerIntegrand_continuous hΔ ξ
    have hi := steerIntegrand_intervalIntegrable hΔ ξ t
    have hd := intervalIntegral.integral_hasDerivAt_right hi
      (hc.stronglyMeasurableAtFilter volume (nhds t)) (hc.continuousAt)
    change HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, steerIntegrand Δ ξ s)
      (steerIntegrand Δ ξ t) t at hd
    have hz : steerIntegrand Δ ξ t = rhs 0 (steerPath Δ ξ t)
        (steerU Δ ξ) (steerV Δ ξ t) 3 := by
      simp [steerIntegrand, steerPath, steerState, rhs_apply, squareCost,
        qPlus, qMinus, x, y, h]
    rw [← hz]
    simpa [steerZ] using hd

def steeringTrajectory {Δ : ℝ} (hΔ : 0 < Δ) (ξ : State)
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) : Trajectory 0 Δ where
  path := steerPath Δ ξ
  initial := by
    funext i
    fin_cases i
    · simp [steerPath, steerX]
    · simp [steerPath, steerY]
    · simp [steerPath, steerH]
    · simp [steerPath, steerZ]
  ac := steerPath_ac hΔ.ne' ξ hΔ.le
  controlU := fun _ => steerU Δ ξ
  controlV := steerV Δ ξ
  controls := by
    refine ⟨(measurable_const : Measurable (fun _ : ℝ => steerU Δ ξ)).aestronglyMeasurable,
      ?_, ?_⟩
    · have hmV : Measurable (steerV Δ ξ) := by
        unfold steerV
        fun_prop
      exact hmV.aestronglyMeasurable
    · refine ae_of_all volume ?_
      intro t ht
      exact ⟨hU, hV t ht⟩
  equation := by
    refine ae_of_all volume ?_
    intro t ht
    exact steerPath_equation hΔ.ne' ξ t

lemma steeringTrajectory_endpoint {Δ : ℝ} (hΔ : 0 < Δ) (ξ : State)
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) :
    (steeringTrajectory hΔ ξ hU hV).endpoint =
      ![x ξ, y ξ, h ξ, ∫ s in (0 : ℝ)..Δ, steerIntegrand Δ ξ s] := by
  funext i
  fin_cases i
  · simp [steeringTrajectory, Trajectory.endpoint, steerPath, steerX, hΔ.ne']
  · simp [steeringTrajectory, Trajectory.endpoint, steerPath, steerY, hΔ.ne']
    ring
  · simp [steeringTrajectory, Trajectory.endpoint, steerPath, steerH, hΔ.ne']
    ring
  · rfl

end
end FourDimensionalSTLC
