import FourDimensionalSTLC.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

/-- The `u=-1,v=1` polynomial excursion.  The convention `k=0` denotes
 the unperturbed system, while `k≥1` denotes `X^(k)`. -/
def negativePath (k : ℕ) (t : ℝ) : State :=
  ![-t, t^2 / 2, t, -t^7 / 28 + (if k = 0 then 0 else t^(2*k+1) / (2*k+1))]
def negativeU (_t : ℝ) : ℝ := -1
def negativeV (_t : ℝ) : ℝ := 1

private lemma negativePath_ac (k : ℕ) (T : ℝ) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun t => negativePath k t i) 0 T := by
  fin_cases i
  · simpa [negativePath] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun t : ℝ => -t) (uIcc 0 T) by fun_prop))
  · simpa [negativePath] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun t : ℝ => t^2 / 2) (uIcc 0 T) by fun_prop))
  · simpa [negativePath] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun t : ℝ => t) (uIcc 0 T) by fun_prop))
  · by_cases hk : k = 0
    · subst k
      simpa [negativePath] using
        (ContDiffOn.absolutelyContinuousOnInterval
          (show ContDiffOn ℝ 1 (fun t : ℝ => -t^7 / 28) (uIcc 0 T) by fun_prop))
    · simpa [negativePath, hk] using
        (ContDiffOn.absolutelyContinuousOnInterval
          (show ContDiffOn ℝ 1 (fun t : ℝ => -t^7 / 28 + t^(2*k+1) / (2*k+1)) (uIcc 0 T) by fun_prop))

private lemma negativePath_deriv (k : ℕ) (t : ℝ) :
    ∀ i : Fin 4, HasDerivAt (fun s : ℝ => negativePath k s i)
      (rhs k (negativePath k t) (negativeU t) (negativeV t) i) t := by
  intro i
  fin_cases i
  · change HasDerivAt (fun s : ℝ => -s)
      (rhs k (negativePath k t) (negativeU t) (negativeV t) 0) t
    rw [rhs_x]
    change HasDerivAt (-id) (-1) t
    exact (hasDerivAt_id t).neg
  · change HasDerivAt (fun s : ℝ => s^2 / 2)
      (rhs k (negativePath k t) (negativeU t) (negativeV t) 1) t
    rw [rhs_y]
    change HasDerivAt (fun s : ℝ => s^2 / 2) t t
    convert ((hasDerivAt_id t).pow 2).div_const (2 : ℝ) using 1 <;>
      simp [Function.id_def] <;> ring
  · change HasDerivAt (fun s : ℝ => s)
      (rhs k (negativePath k t) (negativeU t) (negativeV t) 2) t
    rw [rhs_h]
    change HasDerivAt id 1 t
    exact hasDerivAt_id t
  · by_cases hk : k = 0
    · subst k
      have h := ((hasDerivAt_id t).pow 7).const_mul (-1 / 28 : ℝ)
      have hq : qMinus (negativePath 0 t) = 0 := by
        simp [negativePath, qMinus, x, y, h]
        ring
      have hcost : squareCost (-1) (negativePath 0 t) = 0 := by
        simp [squareCost, qMinus, qPlus, x, y, h, negativePath]
        ring
      have he : rhs 0 (negativePath 0 t) (negativeU t) (negativeV t) 3 = -t^6 / 4 := by
        rw [rhs_apply]
        norm_num [squareCost, qMinus, qPlus, x, y, h, negativePath, negativeU, negativeV]
        ring
      have ht : HasDerivAt (fun s : ℝ => -s^7 / 28) (-t^6 / 4) t := by
        convert h using 1
        · simp only [Pi.pow_apply, id_eq]
          ring
        · norm_num [Function.id_def, pow_succ]
          ring
      convert ht using 1
      · funext s
        simp [negativePath]
      · simpa [negativePath] using he
    · have h7 := ((hasDerivAt_id t).pow 7).const_mul (-1 / 28 : ℝ)
      have hm := (hasDerivAt_id t).pow (2*k+1)
      have hm' := hm.div_const (2*k+1 : ℝ)
      have h := h7.add hm'
      have hq : qMinus (negativePath k t) = 0 := by
        simp [negativePath, qMinus, hk]
        ring
      have hcost : squareCost (-1) (negativePath k t) = 0 := by
        simp [squareCost, qMinus, qPlus, x, y, h, negativePath, hk]
        ring
      have he : rhs k (negativePath k t) (negativeU t) (negativeV t) 3 =
          -t^6 / 4 + t^(2*k) := by
        rw [rhs_apply]
        norm_num [squareCost, qMinus, qPlus, x, y, h, negativePath, negativeU, negativeV, hk]
        ring
      have ht : HasDerivAt (fun s : ℝ => -s^7 / 28 + s^(2*k+1) / (2*k+1))
          (-t^6 / 4 + t^(2*k)) t := by
        convert h using 1
        · funext s
          simp only [Pi.add_apply, Pi.pow_apply, id_eq]
          rw [pow_succ]
          ring
        · norm_num [Function.id_def, pow_succ]
          field_simp
          ring
      convert ht using 1
      · funext s
        simp [negativePath, hk, pow_succ, Nat.cast_add, Nat.cast_mul]
      · simpa [negativePath, hk] using he

/-- The concrete trajectory is absolutely continuous, has measurable bounded controls,
and satisfies the vector equation a.e. (indeed at every time). -/
def negativeTrajectory (k : ℕ) (T : ℝ) : Trajectory k T where
  path := negativePath k
  initial := by
    funext i
    fin_cases i <;> simp [negativePath]
  ac := negativePath_ac k T
  controlU := negativeU
  controlV := negativeV
  controls := by
    refine ⟨(measurable_const : Measurable negativeU).aestronglyMeasurable,
      (measurable_const : Measurable negativeV).aestronglyMeasurable, ?_⟩
    refine ae_of_all volume ?_
    intro t ht
    simp [negativeU, negativeV]
  equation := by
    refine ae_of_all volume ?_
    intro t ht
    exact negativePath_deriv k t

lemma negativeTrajectory_endpoint (k : ℕ) (T : ℝ) :
    (negativeTrajectory k T).endpoint = negativePath k T := rfl

lemma negative_base_height (T : ℝ) :
    z ((negativeTrajectory 0 T).endpoint) = -T^7 / 28 := by
  simp [negativeTrajectory_endpoint, negativePath, z]

lemma negative_height_for_perturbation (k : ℕ) (hk : 1 ≤ k) (T : ℝ) :
    z ((negativeTrajectory k T).endpoint) = -T^7 / 28 + T^(2*k+1) / (2*k+1) := by
  simp [negativeTrajectory_endpoint, negativePath, z, Nat.ne_of_gt hk]

lemma negative_base_endpoint_reachable (T : ℝ) (hT : 0 ≤ T) :
    (negativeTrajectory 0 T).endpoint ∈ Trajectory.reachable 0 T := by
  refine ⟨T, hT, le_rfl, negativeTrajectory 0 T, rfl⟩

end
end FourDimensionalSTLC
