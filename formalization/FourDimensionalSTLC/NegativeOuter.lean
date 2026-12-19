import FourDimensionalSTLC.NegativeProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FourDimensionalSTLC
open MeasureTheory Set Filter
noncomputable section

def negativeOuterU (_t : ℝ) : ℝ := 1
def negativeOuterY (β b L t : ℝ) : ℝ := cutoffY β b L t
def negativeOuterH (β b L t : ℝ) : ℝ := cutoffH β b L t
def negativeOuterV (β b L t : ℝ) : ℝ := cutoffV β b L t
def negativeOuterIntegrand (β b L t : ℝ) : ℝ :=
  (2 * t * negativeOuterH β b L t + negativeOuterY β b L t)^2 -
    t^2 * (negativeOuterY β b L t)^2
def negativeOuterZ (β b L t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, negativeOuterIntegrand β b L s
def negativeOuterPath (β b L t : ℝ) : State :=
  ![t, negativeOuterY β b L t, negativeOuterH β b L t,
    negativeOuterZ β b L t]

lemma cutoffY_continuousAt_of_ne {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (hx : 0 < x) (hxb : x ≠ b) :
    ContinuousAt (cutoffY β b L) x := by
  by_cases hle : x ≤ b
  · have hlt : x < b := lt_of_le_of_ne hle hxb
    have heq : (fun r => cutoffY β b L r) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      have hr' : r < b := hr
      simp [cutoffY, le_of_lt hr']
    exact continuousAt_const.congr_of_eventuallyEq heq
  · have hgt : b < x := lt_of_not_ge hle
    have heq : (fun r => cutoffY β b L r) =ᶠ[nhds x] (fun r => pY β b L r) := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      have hr' : b < r := hr
      simp [cutoffY, not_le.mpr hr']
    exact (pY_continuousAt hb hL hx).congr_of_eventuallyEq heq

lemma cutoffH_continuousAt_of_ne {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (hx : 0 < x) (hxb : x ≠ b) :
    ContinuousAt (cutoffH β b L) x := by
  by_cases hle : x ≤ b
  · have hlt : x < b := lt_of_le_of_ne hle hxb
    have heq : (fun r => cutoffH β b L r) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      have hr' : r < b := hr
      simp [cutoffH, le_of_lt hr']
    exact continuousAt_const.congr_of_eventuallyEq heq
  · have hgt : b < x := lt_of_not_ge hle
    have heq : (fun r => cutoffH β b L r) =ᶠ[nhds x] (fun r => pH β b L r) := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      have hr' : b < r := hr
      simp [cutoffH, not_le.mpr hr']
    exact (pH_continuousAt hb hL hx).congr_of_eventuallyEq heq

lemma negativeOuterIntegrand_continuousOn {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    ContinuousOn (negativeOuterIntegrand β b L) (uIcc 0 a) := by
  have hy := (cutoffY_absolutelyContinuousOnInterval (β := β) hb hL ha).continuousOn
  have hh := (cutoffH_absolutelyContinuousOnInterval (β := β) hb hL ha).continuousOn
  have hq : ContinuousOn
      (fun t => 2 * t * negativeOuterH β b L t + negativeOuterY β b L t)
      (uIcc 0 a) := by
    unfold negativeOuterY negativeOuterH
    exact ((continuousOn_const.mul continuousOn_id).mul hh).add hy
  unfold negativeOuterIntegrand
  exact hq.pow 2 |>.sub ((continuousOn_id.pow 2).mul (hy.pow 2))

lemma negativeOuterIntegrand_intervalIntegrable {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    IntervalIntegrable (negativeOuterIntegrand β b L) volume 0 a := by
  exact (negativeOuterIntegrand_continuousOn hb hL ha).intervalIntegrable

lemma negativeOuterIntegrand_measurable {β b L : ℝ} :
    Measurable (negativeOuterIntegrand β b L) := by
  have hy : Measurable (cutoffY β b L) := by
    unfold cutoffY
    have hp : Measurable (pY β b L) := by
      unfold pY pg
      fun_prop
    exact Measurable.ite measurableSet_Iic measurable_const hp
  have hh : Measurable (cutoffH β b L) := by
    unfold cutoffH
    have hp : Measurable (pH β b L) := by
      unfold pH pg pg1
      fun_prop
    exact Measurable.ite measurableSet_Iic measurable_const hp
  unfold negativeOuterIntegrand negativeOuterY negativeOuterH
  fun_prop

lemma negativeOuterIntegrand_continuousAt {β b L a t : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (ht : 0 < t) (hta : t ≤ a) (htb : t ≠ b) :
    ContinuousAt (negativeOuterIntegrand β b L) t := by
  have hy := cutoffY_continuousAt_of_ne (β := β) hb hL ht htb
  have hh := cutoffH_continuousAt_of_ne (β := β) hb hL ht htb
  have hq : ContinuousAt
      (fun t => 2 * t * negativeOuterH β b L t + negativeOuterY β b L t) t := by
    unfold negativeOuterY negativeOuterH
    exact ((continuousAt_const.mul continuousAt_id).mul hh).add hy
  unfold negativeOuterIntegrand
  exact hq.pow 2 |>.sub ((continuousAt_id.pow 2).mul (hy.pow 2))

lemma negativeOuterPath_ac {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) (i : Fin 4) :
    AbsolutelyContinuousOnInterval (fun t => negativeOuterPath β b L t i) 0 a := by
  fin_cases i
  · simpa [negativeOuterPath] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun t : ℝ => t) (uIcc 0 a) by fun_prop))
  · simpa [negativeOuterPath, negativeOuterY] using
      (cutoffY_absolutelyContinuousOnInterval (β := β) hb hL ha)
  · simpa [negativeOuterPath, negativeOuterH] using
      (cutoffH_absolutelyContinuousOnInterval (β := β) hb hL ha)
  · exact (negativeOuterIntegrand_intervalIntegrable hb hL ha).absolutelyContinuousOnInterval_intervalIntegral
      (by simpa [uIcc_of_le (le_trans hb.le ha)] using (le_trans hb.le ha))

lemma negativeOuterPath_equation_ae {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 a →
      ∀ i : Fin 4, HasDerivAt (fun s => negativeOuterPath β b L s i)
        (rhs 0 (negativeOuterPath β b L t) (negativeOuterU t)
          (negativeOuterV β b L t) i) t := by
  have hy := cutoffY_deriv_ae (β := β) hb hL ha
  have hh := cutoffH_deriv_ae (β := β) hb hL ha
  have hneB : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
  have hneA : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
  filter_upwards [hy, hh, hneB, hneA] with t hyt hht htb hta
  intro ht i
  fin_cases i
  · change HasDerivAt (fun s => s)
      (rhs 0 (negativeOuterPath β b L t) (negativeOuterU t)
        (negativeOuterV β b L t) 0) t
    rw [rhs_x]
    simpa [negativeOuterU, Function.id_def] using (hasDerivAt_id t)
  · change HasDerivAt (fun s => negativeOuterY β b L s)
      (rhs 0 (negativeOuterPath β b L t) (negativeOuterU t)
        (negativeOuterV β b L t) 1) t
    rw [rhs_y]
    change HasDerivAt (fun s => negativeOuterY β b L s)
      (negativeOuterH β b L t) t
    simpa [negativeOuterY, negativeOuterH] using hyt ht
  · change HasDerivAt (fun s => negativeOuterH β b L s)
      (rhs 0 (negativeOuterPath β b L t) (negativeOuterU t)
        (negativeOuterV β b L t) 2) t
    rw [rhs_h]
    change HasDerivAt (fun s => negativeOuterH β b L s)
      (negativeOuterV β b L t) t
    simpa [negativeOuterH, negativeOuterV] using hht ht
  · change HasDerivAt (fun s => negativeOuterZ β b L s)
      (rhs 0 (negativeOuterPath β b L t) (negativeOuterU t)
        (negativeOuterV β b L t) 3) t
    have hcont := negativeOuterIntegrand_continuousOn (β := β) hb hL ha
    have hi : IntervalIntegrable (negativeOuterIntegrand β b L) volume 0 t := by
      have hsub : uIcc 0 t ⊆ uIcc 0 a :=
        uIcc_subset_uIcc
          (by simpa [uIcc_of_le (le_trans hb.le ha)] using (le_trans hb.le ha))
          (by simpa [uIcc_of_le (le_trans hb.le ha)] using (show 0 ≤ t ∧ t ≤ a from ⟨ht.1.le, ht.2⟩))
      exact (hcont.mono hsub).intervalIntegrable
    have hc := negativeOuterIntegrand_continuousAt (β := β) hb hL ha ht.1 ht.2 htb
    have hmeas : AEStronglyMeasurable (negativeOuterIntegrand β b L) volume :=
      (negativeOuterIntegrand_measurable (β := β) (b := b) (L := L)).aestronglyMeasurable
    have hd := intervalIntegral.integral_hasDerivAt_right hi
      hmeas.stronglyMeasurableAtFilter hc
    have hz : negativeOuterIntegrand β b L t =
        rhs 0 (negativeOuterPath β b L t) (negativeOuterU t)
          (negativeOuterV β b L t) 3 := by
      simp [negativeOuterIntegrand, negativeOuterPath, negativeOuterY,
        negativeOuterH, rhs_apply, negativeOuterU, negativeOuterV,
        squareCost, qPlus, qMinus, x, y, h]
    rw [← hz]
    simpa [negativeOuterZ] using hd

def negativeOuterTrajectory {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) (hV : ∀ t ∈ Icc (0 : ℝ) a,
      |negativeOuterV β b L t| ≤ 1) : Trajectory 0 a where
  path := negativeOuterPath β b L
  initial := by
    funext i
    fin_cases i
    · simp [negativeOuterPath]
    · simp [negativeOuterPath, negativeOuterY, cutoffY, hb.le]
    · simp [negativeOuterPath, negativeOuterH, cutoffH, hb.le]
    · simp [negativeOuterPath, negativeOuterZ]
  ac := negativeOuterPath_ac hb hL ha
  controlU := negativeOuterU
  controlV := negativeOuterV β b L
  controls := by
    refine ⟨?_, ?_, ?_⟩
    · exact (measurable_const : Measurable negativeOuterU).aestronglyMeasurable
    · have hm : Measurable (pV β b L) := by
        unfold pV pg pg1 pg2
        fun_prop
      have hmCut : Measurable (cutoffV β b L) := by
        unfold cutoffV
        exact Measurable.ite measurableSet_Iic measurable_const hm
      exact hmCut.aestronglyMeasurable
    · refine ae_of_all volume ?_
      intro t ht
      exact ⟨by simp [negativeOuterU], hV t ht⟩
  equation := negativeOuterPath_equation_ae hb hL ha

lemma negativeOuterTrajectory_endpoint {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) (hV : ∀ t ∈ Icc (0 : ℝ) a,
      |negativeOuterV β b L t| ≤ 1)
    (hlog : Real.log (a / b) = L) :
    (negativeOuterTrajectory hb hL ha hV).endpoint =
      ![a, β * a^((-1 : ℝ)/2), -β * a^((-3 : ℝ)/2) / 2,
        negativeOuterZ β b L a] := by
  funext i
  fin_cases i
  · rfl
  · change cutoffY β b L a = β * a^((-1 : ℝ)/2)
    rw [cutoffY_outer_value hb ha hL hlog]
  · change cutoffH β b L a = -β * a^((-3 : ℝ)/2) / 2
    rw [cutoffH_outer_value hb ha hL hlog]
  · rfl

end
end FourDimensionalSTLC
