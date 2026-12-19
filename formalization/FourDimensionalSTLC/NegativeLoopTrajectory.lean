import FourDimensionalSTLC.NegativeLoop

namespace FourDimensionalSTLC
open MeasureTheory Set Filter
noncomputable section

lemma hasDerivAt_shift_sub_const {f : ℝ → ℝ} {f' c t : ℝ}
    (hf : HasDerivAt f f' (t - c)) :
    HasDerivAt (fun s => f (s - c)) f' t := by
  have hi := (hasDerivAt_id t).sub_const c
  convert hf.comp t hi using 1 <;> simp [Function.comp_def]

lemma hasDerivAt_shift_add_sub_const {f : ℝ → ℝ} {f' c z₀ t : ℝ}
    (hf : HasDerivAt f f' (t - c)) :
    HasDerivAt (fun s => z₀ + f (s - c)) f' t := by
  exact (hasDerivAt_shift_sub_const hf).const_add z₀

lemma negativeLoopPath_equation_ae {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 (negativeLoopDuration β a) →
      ∀ i : Fin 4, HasDerivAt (fun s => negativeLoopPath β b L a s i)
        (rhs 0 (negativeLoopPath β b L a t)
          (negativeLoopU a β t) (negativeLoopV β b L a t) i) t := by
  have ha0 : 0 < a := lt_of_lt_of_le hb ha
  let d : ℝ := turnDuration β a
  have hd : 0 < d := by simpa [d] using turnDuration_pos hβ ha0
  have ho := negativeOuterPath_equation_ae (β := β) hb hL ha
  have ht := turnPath_equation_ae (β := β) hβ ha0
  have hr := returnPath_equation_ae (β := β) (a := a) ha0 ha0.le
  have hts := (quasiMeasurePreserving_add_left volume (-a)).tendsto_ae ht
  have hrs := (quasiMeasurePreserving_add_left volume (-(a + d))).tendsto_ae hr
  have hna : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    simp [ae_iff, measure_singleton]
  have hnd : ∀ᵐ t : ℝ ∂volume, t ≠ a + d := by
    simp [ae_iff, measure_singleton]
  filter_upwards [ho, hts, hrs, hna, hnd] with t hto htt htr hta htd
  intro htI i
  have hT0 : 0 < t := htI.1
  have hTd : t ≤ 2 * a + d := by simpa [negativeLoopDuration, d] using htI.2
  by_cases h₁ : t < a
  · have hta' : t ≤ a := h₁.le
    have hseg : t ∈ Ioc 0 a := ⟨htI.1, hta'⟩
    have hbase := hto hseg i
    have hev : (fun s => negativeLoopPath β b L a s i) =ᶠ[nhds t]
        (fun s => negativeOuterPath β b L s i) := by
      filter_upwards [eventually_lt_nhds h₁] with s hs
      simp [negativeLoopPath, hs.le]
    have hder := hbase.congr_of_eventuallyEq hev
    simpa [negativeLoopPath, negativeLoopU, negativeLoopV, negativeOuterU, h₁.le] using hder
  · have h₁' : a < t := lt_of_le_of_ne (le_of_not_gt h₁) (Ne.symm hta)
    by_cases h₂ : t < a + d
    · have hs0 : 0 < t - a := sub_pos.mpr h₁'
      have hsd : t - a < d := sub_lt_iff_lt_add'.mpr h₂
      have hseg : t - a ∈ Ioc 0 d := ⟨hs0, hsd.le⟩
      have hmid := htt (by simpa [d, add_comm] using hseg) i
      have hmid' : HasDerivAt (fun s => turnPath β a s i)
          (rhs 0 (turnPath β a (t-a)) 0 (turnV β a (t-a)) i) (t-a) := by
        simpa [sub_eq_add_neg, add_comm] using hmid
      have hshift : HasDerivAt
          (fun s => turnShiftPath β a (negativeOuterZ β b L a) (s-a) i)
          (rhs 0 (turnPath β a (t-a)) 0 (turnV β a (t-a)) i) t := by
        have hc := hmid'.comp t ((hasDerivAt_id t).sub_const a)
        fin_cases i
        · change HasDerivAt (fun _ : ℝ => a)
            (rhs 0 (turnPath β a (t-a)) 0 (turnV β a (t-a)) 0) t
          rw [rhs_x]
          exact hasDerivAt_const t a
        · simpa [turnShiftPath, turnPath, Function.comp_def] using hc
        · simpa [turnShiftPath, turnPath, Function.comp_def] using hc
        · simpa [turnShiftPath, turnPath, Function.comp_def] using
            (hc.const_add (negativeOuterZ β b L a))
      have hev : (fun s => negativeLoopPath β b L a s i) =ᶠ[nhds t]
          (fun s => turnShiftPath β a (negativeOuterZ β b L a) (s-a) i) := by
        filter_upwards [eventually_gt_nhds h₁', eventually_lt_nhds h₂] with s hs₁ hs₂
        have hs₂' : s < a + turnDuration β a := by simpa [d] using hs₂
        have hs₂le : s ≤ a + turnDuration β a := hs₂'.le
        simp [negativeLoopPath, not_le.mpr hs₁, hs₂le]
      have hder := hshift.congr_of_eventuallyEq hev
      have hU : negativeLoopU a β t = 0 := by
        have h₂le : t ≤ a + turnDuration β a := by simpa [d] using h₂.le
        simp [negativeLoopU, not_le.mpr h₁', h₂le]
      have hV : negativeLoopV β b L a t = turnV β a (t-a) := by
        have h₂le : t ≤ a + turnDuration β a := by simpa [d] using h₂.le
        simp [negativeLoopV, not_le.mpr h₁', h₂le]
      have hstate : rhs 0 (negativeLoopPath β b L a t) 0 (turnV β a (t-a)) i =
          rhs 0 (turnPath β a (t-a)) 0 (turnV β a (t-a)) i := by
        have hnot : ¬ t ≤ a := by linarith
        have hle : t ≤ a + turnDuration β a := by simpa [d] using h₂.le
        fin_cases i
        · simp [negativeLoopPath, hnot, hle, rhs_x]
        · simp [negativeLoopPath, hnot, hle, rhs_y, turnShiftPath, turnPath, x, y, h]
        · simp [negativeLoopPath, hnot, hle, rhs_h, turnShiftPath, turnPath, x, y, h]
        · change rhs 0 (negativeLoopPath β b L a t) 0 (turnV β a (t-a)) 3 =
            rhs 0 (turnPath β a (t-a)) 0 (turnV β a (t-a)) 3
          rw [rhs_apply, rhs_apply]
          simp [negativeLoopPath, hnot, hle, turnShiftPath, turnPath,
            squareCost, qPlus, qMinus, x, y, h]
      rw [hU, hV, hstate]
      exact hder
    · have h₂' : a + d < t := lt_of_le_of_ne (le_of_not_gt h₂) (Ne.symm htd)
      have hr0 : 0 < t - (a+d) := sub_pos.mpr h₂'
      have hrT : t - (a+d) ≤ a := by linarith [hTd]
      have hseg : t - (a+d) ∈ Ioc 0 a := ⟨hr0, hrT⟩
      have hret := htr (by simpa [sub_eq_add_neg, add_comm] using hseg) i
      have hret' : HasDerivAt (fun s => returnPath β a s i)
          (rhs 0 (returnPath β a (t-(a+d))) (returnU (t-(a+d)))
            (2 * β * a^((-5 : ℝ)/2)) i) (t-(a+d)) := by
        simpa [sub_eq_add_neg, add_comm] using hret
      let z₀ : ℝ := negativeOuterZ β b L a + turnZ β a d
      have hshift : HasDerivAt
          (fun s => returnShiftPath β a z₀ (s-(a+d)) i)
          (rhs 0 (returnPath β a (t-(a+d))) (returnU (t-(a+d)))
            (2 * β * a^((-5 : ℝ)/2)) i) t := by
        have hc := hret'.comp t ((hasDerivAt_id t).sub_const (a+d))
        fin_cases i
        · simpa [returnShiftPath, returnPath, Function.comp_def, z₀, d] using hc
        · simpa [returnShiftPath, returnPath, Function.comp_def, z₀, d] using hc
        · simpa [returnShiftPath, returnPath, Function.comp_def, z₀, d] using hc
        · simpa [returnShiftPath, returnPath, Function.comp_def, z₀, d] using
            (hc.const_add z₀)
      have hev : (fun s => negativeLoopPath β b L a s i) =ᶠ[nhds t]
          (fun s => returnShiftPath β a z₀ (s-(a+d)) i) := by
        filter_upwards [eventually_gt_nhds h₂', eventually_gt_nhds h₁'] with s hs₂ hs₁
        have hs₂a : a + d < s := hs₂
        have hsle : ¬ s ≤ a := by linarith
        simp [negativeLoopPath, hsle, not_le.mpr hs₂a, z₀, d]
      have hder := hshift.congr_of_eventuallyEq hev
      have hU : negativeLoopU a β t = -1 := by
        have hnot : ¬ t ≤ a := by linarith
        have hnot' : ¬ t ≤ a + turnDuration β a := by simpa [d] using (not_le.mpr h₂')
        simp [negativeLoopU, hnot, hnot']
      have hV : negativeLoopV β b L a t = 2 * β * a^((-5 : ℝ)/2) := by
        have hnot : ¬ t ≤ a := by linarith
        have hnot' : ¬ t ≤ a + turnDuration β a := by simpa [d] using (not_le.mpr h₂')
        simp [negativeLoopV, hnot, hnot']
      have hstate : rhs 0 (negativeLoopPath β b L a t) (-1)
          (2 * β * a^((-5 : ℝ)/2)) i =
          rhs 0 (returnPath β a (t-(a+d))) (returnU (t-(a+d)))
            (2 * β * a^((-5 : ℝ)/2)) i := by
        have hnot : ¬ t ≤ a := by linarith
        have hnot' : ¬ t ≤ a + turnDuration β a := by simpa [d] using (not_le.mpr h₂')
        fin_cases i
        · simp [negativeLoopPath, hnot, hnot', rhs_x, returnU, d]
        · simp [negativeLoopPath, hnot, hnot', rhs_y, returnShiftPath, returnPath,
            returnX, returnY, returnH, x, y, h, d]
        · simp [negativeLoopPath, hnot, hnot', rhs_h, returnShiftPath, returnPath,
            returnX, returnY, returnH, x, y, h, d]
        · change rhs 0 (negativeLoopPath β b L a t) (-1) (2 * β * a^((-5 : ℝ)/2)) 3 =
            rhs 0 (returnPath β a (t-(a+d))) (returnU (t-(a+d)))
              (2 * β * a^((-5 : ℝ)/2)) 3
          rw [rhs_apply, rhs_apply]
          simp [negativeLoopPath, hnot, hnot', returnShiftPath, returnPath,
            squareCost, qPlus, qMinus, returnX, returnY, returnH, x, y, h, d, returnU]
      rw [hU, hV, hstate]
      exact hder

def negativeLoopTrajectory {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1) :
    Trajectory 0 (negativeLoopDuration β a) where
  path := negativeLoopPath β b L a
  initial := by
    have ha0 : 0 < a := lt_of_lt_of_le hb ha
    funext i
    fin_cases i <;> simp [negativeLoopPath, negativeOuterPath, negativeLoopDuration,
      negativeOuterY, negativeOuterH, negativeOuterZ, cutoffY, cutoffH,
      turnShiftPath, returnShiftPath, ha0.le, hb.le]
  ac := negativeLoopPath_ac hb hL ha hβ hlog
  controlU := negativeLoopU a β
  controlV := negativeLoopV β b L a
  controls := by
    refine ⟨?_, ?_, ?_⟩
    · have hm : Measurable (negativeLoopU a β) := by
        apply Measurable.ite measurableSet_Iic measurable_const
        apply Measurable.ite measurableSet_Iic measurable_const measurable_const
      exact hm.aestronglyMeasurable
    · have hmO : Measurable (negativeOuterV β b L) := by
        unfold negativeOuterV cutoffV
        have hp : Measurable (pV β b L) := by
          unfold pV pg pg1 pg2
          fun_prop
        exact Measurable.ite measurableSet_Iic measurable_const hp
      have hmT : Measurable (turnV β a) := by
        unfold turnV turnProfileDeriv
        fun_prop
      have hmT' : Measurable (fun t : ℝ => turnV β a (t-a)) := by
        fun_prop
      have hm : Measurable (negativeLoopV β b L a) := by
        apply Measurable.ite measurableSet_Iic hmO
        apply Measurable.ite measurableSet_Iic hmT'
        exact measurable_const
      exact hm.aestronglyMeasurable
    · refine ae_of_all volume ?_
      intro t ht
      by_cases h₁ : t ≤ a
      · have htt' : t ∈ Icc (0 : ℝ) a := ⟨ht.1, h₁⟩
        exact ⟨by simp [negativeLoopU, h₁], by simpa [negativeLoopV, h₁] using houter t htt'⟩
      · by_cases h₂ : t ≤ a + turnDuration β a
        · have hs : t - a ∈ Icc (0 : ℝ) (turnDuration β a) := by
            constructor <;> linarith
          have hv := turnV_bound hβ (lt_of_lt_of_le hb ha) (t-a) hs
          exact ⟨by simp [negativeLoopU, h₁, h₂], by simpa [negativeLoopV, h₁, h₂] using hv⟩
        · refine ⟨by simp [negativeLoopU, h₁, h₂], ?_⟩
          have hβ' : 0 ≤ β := hβ.le
          have ha0 : 0 < a := lt_of_lt_of_le hb ha
          have ha' : 0 ≤ a ^ ((-5 : ℝ)/2) := Real.rpow_nonneg ha0.le _
          simpa [negativeLoopV, h₁, h₂, abs_of_nonneg hβ', abs_of_nonneg ha'] using hreturn
  equation := negativeLoopPath_equation_ae hb hL ha hβ hlog

lemma negativeLoopTrajectory_endpoint {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1) :
    (negativeLoopTrajectory hb hL ha hβ hlog houter hreturn).endpoint =
      ![0, 0, 0,
        negativeOuterZ β b L a + turnZ β a (turnDuration β a) + returnZ β a a] := by
  exact negativeLoopPath_endpoint hb hL ha hβ hlog

end
end FourDimensionalSTLC
