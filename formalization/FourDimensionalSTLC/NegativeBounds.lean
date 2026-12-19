import FourDimensionalSTLC.NegativeLoopTrajectory

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

lemma pV_abs_le_of_unit_log {β b L x : ℝ}
    (hβ : 0 ≤ β) (hb : 0 < b) (hL : 0 < L) (hL1 : 1 ≤ L)
    (hx : 0 < x) (hs0 : 0 ≤ Real.log (x / b) / L)
    (hs1 : Real.log (x / b) / L ≤ 1) :
    |pV β b L x| ≤ β * x^((-5 : ℝ)/2) * (3/4 + 3/L + 6/L^2) := by
  have hpg := pg_bounds hs0 hs1
  have hpg1 := pg1_bounds hs0 hs1
  have hpg2 := pg2_abs_le _ hs0 hs1
  have hL0 : 0 ≤ L := hL.le
  have hLsq : 0 < L^2 := sq_pos_of_pos hL
  have hB : |3 * pg (Real.log (x / b) / L) / 4 -
      2 * pg1 (Real.log (x / b) / L) / L +
      pg2 (Real.log (x / b) / L) / L^2| ≤ 3/4 + 3/L + 6/L^2 := by
    calc
      |3 * pg (Real.log (x / b) / L) / 4 -
          2 * pg1 (Real.log (x / b) / L) / L +
          pg2 (Real.log (x / b) / L) / L^2|
          ≤ |3 * pg (Real.log (x / b) / L) / 4| +
            |2 * pg1 (Real.log (x / b) / L) / L| +
            |pg2 (Real.log (x / b) / L) / L^2| := by
              calc
                _ ≤ |3 * pg (Real.log (x / b) / L) / 4 -
                    2 * pg1 (Real.log (x / b) / L) / L| +
                    |pg2 (Real.log (x / b) / L) / L^2| := abs_add_le _ _
                _ ≤ (|3 * pg (Real.log (x / b) / L) / 4| +
                    |2 * pg1 (Real.log (x / b) / L) / L|) +
                    |pg2 (Real.log (x / b) / L) / L^2| := by
                    have hab : |3 * pg (Real.log (x / b) / L) / 4 -
                        2 * pg1 (Real.log (x / b) / L) / L| ≤
                        |3 * pg (Real.log (x / b) / L) / 4| +
                        |2 * pg1 (Real.log (x / b) / L) / L| := by
                      have hab0 := abs_sub
                        (3 * pg (Real.log (x / b) / L) / 4)
                        (2 * pg1 (Real.log (x / b) / L) / L)
                      simpa using hab0
                    gcongr
      _ = 3 * |pg (Real.log (x / b) / L)| / 4 +
          2 * |pg1 (Real.log (x / b) / L)| / L +
          |pg2 (Real.log (x / b) / L)| / L^2 := by
            simp [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hLsq]
      _ ≤ 3/4 + 3/L + 6/L^2 := by
        rw [abs_of_nonneg hpg.1, abs_of_nonneg hpg1.1]
        gcongr <;> nlinarith [hpg.2, hpg1.2, hpg2]
  simp only [pV, abs_mul, abs_of_nonneg hβ,
    abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  gcongr

lemma negativeOuterV_bound_of_profile {β b L a : ℝ}
    (hβ : 0 ≤ β) (hb : 0 < b) (ha : b ≤ a) (hL : 0 < L)
    (hL1 : 1 ≤ L)
    (hscale : β * b^((-5 : ℝ)/2) * (3/4 + 3/L + 6/L^2) ≤ 1)
    (hlog : Real.log (a / b) = L) :
    ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1 := by
  intro t ht
  by_cases htb : t ≤ b
  · simp [negativeOuterV, cutoffV, htb]
  · have htb' : b < t := lt_of_not_ge htb
    have ht0 : 0 < t := lt_of_lt_of_le hb (le_of_lt htb')
    have hratio0 : 0 < t / b := div_pos ht0 hb
    have hratioa : t / b ≤ a / b := by
      exact (div_le_div_iff_of_pos_right hb).2 ht.2
    have hs0 : 0 ≤ Real.log (t / b) / L := by
      have hlog0 : 0 ≤ Real.log (t / b) := by
        have := Real.strictMonoOn_log.monotoneOn (show t / b ∈ Ioi (0 : ℝ) from hratio0)
          (show a / b ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr (div_pos (lt_of_lt_of_le hb ha) hb))
          hratioa
        have hlogb : Real.log (1 : ℝ) ≤ Real.log (t / b) := by
          apply Real.strictMonoOn_log.monotoneOn
          · simp
          · exact hratio0
          · exact (le_div_iff₀ hb).2 (by simpa using (le_of_lt htb'))
        simpa using hlogb
      exact div_nonneg hlog0 hL.le
    have hs1 : Real.log (t / b) / L ≤ 1 := by
      have hlogt : Real.log (t / b) ≤ L := by
        rw [← hlog]
        exact Real.strictMonoOn_log.monotoneOn
          (show t / b ∈ Ioi (0 : ℝ) from hratio0)
          (show a / b ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr
            (div_pos (lt_of_lt_of_le hb ha) hb)) hratioa
      exact (div_le_iff₀ hL).2 (by linarith)
    have hp := pV_abs_le_of_unit_log hβ hb hL hL1 ht0 hs0 hs1
    have hpow : t^((-5 : ℝ)/2) ≤ b^((-5 : ℝ)/2) := by
      exact Real.rpow_le_rpow_of_nonpos hb (le_of_lt htb') (by norm_num)
    have hmul : β * t^((-5 : ℝ)/2) ≤ β * b^((-5 : ℝ)/2) := by
      exact mul_le_mul_of_nonneg_left hpow hβ
    rw [negativeOuterV, cutoffV, if_neg (not_le.mpr htb')]
    calc
      |pV β b L t| ≤ β * t^((-5 : ℝ)/2) * (3/4 + 3/L + 6/L^2) := hp
      _ ≤ β * b^((-5 : ℝ)/2) * (3/4 + 3/L + 6/L^2) := by
        gcongr
      _ ≤ 1 := hscale

lemma negativeOuterV_bound_of_small_scale {β b L a : ℝ}
    (hβ : 0 ≤ β) (hb : 0 < b) (ha : b ≤ a) (hL : 0 < L)
    (hL1 : 1 ≤ L) (hscale : β * b^((-5 : ℝ)/2) ≤ 1/100)
    (hlog : Real.log (a / b) = L) :
    ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1 := by
  have hLi : 1 / L ≤ (1 : ℝ) := by
    exact (div_le_iff₀ hL).2 (by linarith)
  have hLi2 : 1 / L^2 ≤ (1 : ℝ) := by
    have hLsq : 0 < L^2 := sq_pos_of_pos hL
    exact (div_le_iff₀ hLsq).2 (by nlinarith [hL1])
  have hcoef : 3/4 + 3/L + 6/L^2 ≤ (39/4 : ℝ) := by
    calc
      3/4 + 3/L + 6/L^2 = 3/4 + 3 * (1/L) + 6 * (1/L^2) := by ring
      _ ≤ 3/4 + 3 * 1 + 6 * 1 := by gcongr <;> positivity
      _ = 39/4 := by norm_num
  have hprod : β * b^((-5 : ℝ)/2) * (3/4 + 3/L + 6/L^2) ≤ 1 := by
    have hnon : 0 ≤ β * b^((-5 : ℝ)/2) :=
      mul_nonneg hβ (Real.rpow_nonneg hb.le _)
    nlinarith [mul_le_mul_of_nonneg_left hcoef hnon]
  exact negativeOuterV_bound_of_profile hβ hb ha hL hL1 hprod hlog

lemma negativeOuterIntegrand_eq_outerGainIntegrand {β b L a t : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) (ht : t ∈ Icc b a) :
    negativeOuterIntegrand β b L t = outerGainIntegrand β b L t := by
  by_cases htb : t ≤ b
  · have htb' : t = b := le_antisymm htb ht.1
    subst t
    simp [negativeOuterIntegrand, outerGainIntegrand, negativeOuterY,
      negativeOuterH, cutoffY_at_cutoff, cutoffH_at_cutoff, pY_at_cutoff,
      pH_at_cutoff, hb, hL]
  · have htb' : b < t := lt_of_not_ge htb
    simp [negativeOuterIntegrand, outerGainIntegrand, negativeOuterY,
      negativeOuterH, cutoffY, cutoffH, not_le.mpr htb']

lemma outerGainIntegrand_upper_bound {β b L x : ℝ}
    (hβ : 0 ≤ β) (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x)
    (hs0 : 0 ≤ Real.log (x / b) / L)
    (hs1 : Real.log (x / b) / L ≤ 1) :
    outerGainIntegrand β b L x ≤ 9 * β^2 / (L^2 * x) := by
  rw [outerGainIntegrand_formula hb hL hx]
  have hpg1 := pg1_bounds hs0 hs1
  have hsq : pg1 (Real.log (x / b) / L)^2 ≤ (3/2 : ℝ)^2 := by
    nlinarith [sq_nonneg (pg1 (Real.log (x / b) / L))]
  have hneg : 0 ≤ β^2 * x * pg (Real.log (x / b) / L)^2 := by positivity
  have hxpow : x^((-1 : ℝ)) = 1 / x := by
    rw [Real.rpow_neg_one]
    simp [one_div]
  rw [hxpow]
  have hLsq : 0 < L^2 := sq_pos_of_ne_zero hL
  have hmain : 4 * β^2 * (1 / x) * pg1 (Real.log (x / b) / L)^2 / L^2 ≤
      9 * β^2 / (L^2 * x) := by
    have hcoef : 4 * pg1 (Real.log (x / b) / L)^2 ≤ (9 : ℝ) := by
      nlinarith [hsq]
    have hpos : 0 ≤ β^2 * (1 / x) / L^2 := by positivity
    calc
      4 * β^2 * (1 / x) * pg1 (Real.log (x / b) / L)^2 / L^2 =
          (β^2 * (1 / x) / L^2) *
            (4 * pg1 (Real.log (x / b) / L)^2) := by ring
      _ ≤ (β^2 * (1 / x) / L^2) * 9 :=
        mul_le_mul_of_nonneg_left hcoef hpos
      _ = 9 * β^2 / (L^2 * x) := by field_simp [hx.ne', hL]
      _ = 9 * β^2 / (L^2 * x) := by field_simp [hx.ne', hL]
  nlinarith [hmain, hneg]

lemma negativeOuterZ_upper_bound {β b L a : ℝ}
    (hβ : 0 ≤ β) (hb : 0 < b) (ha : b ≤ a) (hL : 0 < L)
    (hlog : Real.log (a / b) = L) :
    negativeOuterZ β b L a ≤ 9 * β^2 / L := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hcont := negativeOuterIntegrand_intervalIntegrable (β := β) hb hLne ha
  have hba : IntervalIntegrable (negativeOuterIntegrand β b L) volume b a := by
    have h0a : 0 ≤ a := le_trans hb.le ha
    apply hcont.mono_set
    simpa [uIcc_of_le ha, uIcc_of_le h0a] using
      (show Icc b a ⊆ Icc 0 a from by
        intro t ht
        exact ⟨le_trans hb.le ht.1, ht.2⟩)
  have h0b : IntervalIntegrable (negativeOuterIntegrand β b L) volume 0 b := by
    apply hcont.mono_set
    simpa [uIcc_of_le hb.le, uIcc_of_le (le_trans hb.le ha)] using
      (show Icc 0 b ⊆ Icc 0 a from by
        intro t ht
        exact ⟨ht.1, le_trans ht.2 ha⟩)
  have hz : ∫ t in (0 : ℝ)..b, negativeOuterIntegrand β b L t = 0 := by
    calc
      ∫ t in (0 : ℝ)..b, negativeOuterIntegrand β b L t =
          ∫ t in (0 : ℝ)..b, (0 : ℝ) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with t ht
            have htt : 0 < t ∧ t ≤ b := by simpa [uIoc, hb.le] using ht
            have htb : t ≤ b := htt.2
            simp [negativeOuterIntegrand, negativeOuterY, negativeOuterH, cutoffY,
              cutoffH, htb]
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0b hba
  have houter : negativeOuterZ β b L a =
      (∫ t in (0 : ℝ)..b, negativeOuterIntegrand β b L t) +
        (∫ t in b..a, negativeOuterIntegrand β b L t) := by
    rw [negativeOuterZ]
    exact hsplit.symm
  have hbound : ∀ t ∈ Icc (b : ℝ) a,
      negativeOuterIntegrand β b L t ≤ 9 * β^2 / (L^2 * t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hb ht.1
    have hratio : t / b ≤ a / b := (div_le_div_iff_of_pos_right hb).2 ht.2
    have hs0 : 0 ≤ Real.log (t / b) / L := by
      have h1 : 1 ≤ t / b := (le_div_iff₀ hb).2 (by simpa using ht.1)
      have hl : 0 ≤ Real.log (t / b) := by
        have := Real.strictMonoOn_log.monotoneOn (show (1 : ℝ) ∈ Ioi 0 by simp)
          (show t / b ∈ Ioi 0 by exact div_pos ht0 hb) h1
        simpa using this
      exact div_nonneg hl hL.le
    have hs1 : Real.log (t / b) / L ≤ 1 := by
      have hl : Real.log (t / b) ≤ L := by
        rw [← hlog]
        exact Real.strictMonoOn_log.monotoneOn (show t / b ∈ Ioi 0 by exact div_pos ht0 hb)
          (show a / b ∈ Ioi 0 by exact div_pos (lt_of_lt_of_le hb ha) hb) hratio
      exact (div_le_iff₀ hL).2 (by linarith)
    rw [negativeOuterIntegrand_eq_outerGainIntegrand hb hLne ha ht]
    exact outerGainIntegrand_upper_bound hβ hb hLne ht0 hs0 hs1
  have hrecip : IntervalIntegrable (fun t : ℝ => 1 / t) volume b a := by
    have hc : ContinuousOn (fun t : ℝ => 1 / t) (uIcc b a) := by
      apply continuousOn_const.div continuousOn_id
      intro t ht
      have ht' : b ≤ t := by simpa [min_eq_left ha] using ht.1
      exact ne_of_gt (lt_of_lt_of_le hb ht')
    exact hc.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on ha hba
    (hrecip.const_mul (9 * β^2 / L^2)) (by
      intro t ht
      have hb' := hbound t ht
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hb')
  have hlogint : (∫ t in b..a, (1 / t)) = L := by
    have hder : ∀ t ∈ uIcc (b : ℝ) a,
        HasDerivAt Real.log (1 / t) t := by
      intro t ht
      have ht' : b ≤ t := by simpa [min_eq_left ha] using ht.1
      simpa [one_div] using (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hb ht')))
    have hi : IntervalIntegrable (fun t : ℝ => (1 / t)) volume b a := hrecip
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi]
    exact (Real.log_div (ne_of_gt (lt_of_lt_of_le hb ha)) hb.ne').symm.trans hlog
  rw [intervalIntegral.integral_const_mul, hlogint] at hmono
  calc
    negativeOuterZ β b L a =
        (∫ t in (0 : ℝ)..b, negativeOuterIntegrand β b L t) +
          ∫ t in b..a, negativeOuterIntegrand β b L t := houter
    _ = ∫ t in b..a, negativeOuterIntegrand β b L t := by rw [hz, zero_add]
    _ ≤ 9 * β^2 / L := by
      convert hmono using 1 <;> field_simp [hLne]

lemma negativeLoop_endpoint_negative_of_bounds {β b L a : ℝ}
    (hb : 0 < b) (hL0 : 0 < L) (ha : b ≤ a) (hβ : 0 < β)
    (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hturn : turnZ β a (turnDuration β a) ≤ β^2 * a^2 / 28)
    (hscale : 252 ≤ L * a^2) :
    z ((negativeLoopTrajectory hb hL0.ne' ha hβ hlog houter hreturn).endpoint) < 0 := by
  have hz := negativeLoopTrajectory_endpoint hb hL0.ne' ha hβ hlog houter hreturn
  rw [hz]
  change negativeOuterZ β b L a + turnZ β a (turnDuration β a) + returnZ β a a < 0
  have hout := negativeOuterZ_upper_bound (β := β) (b := b) (a := a)
    hβ.le hb ha hL0 hlog
  have hret := returnZ_endpoint (β := β) (a := a) (lt_of_lt_of_le hb ha)
  have hout' : 9 * β^2 / L ≤ β^2 * a^2 / 28 := by
    apply (div_le_iff₀ hL0).2
    nlinarith [hscale, sq_nonneg β]
  nlinarith [hout, hturn, hret, hout']

lemma turnPrimitive_abs_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |turnPrimitive r| ≤ 6 := by
  rw [abs_le]
  dsimp [turnPrimitive]
  constructor <;> nlinarith [hr.1, hr.2, sq_nonneg r, sq_nonneg (1-r)]

lemma turnY_abs_le_crude {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hs : s ∈ Icc (0 : ℝ) (turnDuration β a))
    (hsmall : β * a^((-5 : ℝ)/2) ≤ 1) :
    |turnY β a s| ≤ 55 * β * a^((-1 : ℝ)/2) := by
  have hd : 0 < turnDuration β a := turnDuration_pos hβ ha
  have hr : s / turnDuration β a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hs.1 hd.le
    · exact (div_le_iff₀ hd).2 (by simpa using hs.2)
  have hp := turnPrimitive_abs_le hr
  have hpow0 : 0 ≤ a^((-1 : ℝ)/2) := Real.rpow_nonneg ha.le _
  have hpow1 : 0 ≤ a^((-3 : ℝ)/2) := Real.rpow_nonneg ha.le _
  have hterm : |β * a^((-3 : ℝ)/2) * turnDuration β a *
      turnPrimitive (s / turnDuration β a)| ≤ 54 * β^2 * a^(-3 : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hpow1,
      abs_of_nonneg hd.le]
    rw [turnDuration]
    have hpow : a^((-3 : ℝ)/2) * a^((-3 : ℝ)/2) = a^(-3 : ℝ) := by
      rw [← Real.rpow_add ha]
      norm_num
    calc
      β * a^((-3 : ℝ)/2) * (9 * β * a^((-3 : ℝ)/2)) *
          |turnPrimitive (s / (9 * β * a^((-3 : ℝ)/2)))| =
          9 * β^2 * (a^((-3 : ℝ)/2) * a^((-3 : ℝ)/2)) *
            |turnPrimitive (s / (9 * β * a^((-3 : ℝ)/2)))| := by ring
      _ = 9 * β^2 * a^(-3 : ℝ) *
            |turnPrimitive (s / (9 * β * a^((-3 : ℝ)/2)))| := by rw [hpow]
      _ ≤ 54 * β^2 * a^(-3 : ℝ) := by
        have hp' : |turnPrimitive (s / (9 * β * a^((-3 : ℝ)/2)))| ≤ 6 := by
          simpa [turnDuration] using hp
        calc
          9 * β^2 * a^(-3 : ℝ) *
              |turnPrimitive (s / (9 * β * a^((-3 : ℝ)/2)))| =
              (9 * β^2 * a^(-3 : ℝ)) *
                |turnPrimitive (s / (9 * β * a^((-3 : ℝ)/2)))| := by ring
          _ ≤ (9 * β^2 * a^(-3 : ℝ)) * 6 :=
            mul_le_mul_of_nonneg_left hp' (by positivity)
          _ = 54 * β^2 * a^(-3 : ℝ) := by ring
  have hrel : β^2 * a^(-3 : ℝ) ≤ β * a^((-1 : ℝ)/2) := by
    have hnon : 0 ≤ β * a^((-1 : ℝ)/2) := mul_nonneg hβ.le hpow0
    have hpow : a^((-5 : ℝ)/2) * a^((-1 : ℝ)/2) = a^(-3 : ℝ) := by
      rw [← Real.rpow_add ha]
      norm_num
    have hm := mul_le_mul_of_nonneg_right hsmall hnon
    calc
      β^2 * a^(-3 : ℝ) =
          (β * a^((-5 : ℝ)/2)) * (β * a^((-1 : ℝ)/2)) := by
        rw [← hpow]
        ring
      _ ≤ 1 * (β * a^((-1 : ℝ)/2)) := by
        exact mul_le_mul_of_nonneg_right hsmall hnon
      _ = β * a^((-1 : ℝ)/2) := by ring
  rw [turnY]
  calc
    |β * a^((-1 : ℝ)/2) + β * a^((-3 : ℝ)/2) * turnDuration β a *
        turnPrimitive (s / turnDuration β a)| ≤
        |β * a^((-1 : ℝ)/2)| +
          |β * a^((-3 : ℝ)/2) * turnDuration β a *
            turnPrimitive (s / turnDuration β a)| := abs_add_le _ _
    _ ≤ β * a^((-1 : ℝ)/2) + 54 * β^2 * a^(-3 : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg hβ.le hpow0)]
      simpa [add_comm] using add_le_add_left hterm (β * a^((-1 : ℝ)/2))
    _ ≤ 55 * β * a^((-1 : ℝ)/2) := by
      nlinarith [hrel]

lemma turnH_abs_le_crude {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hs : s ∈ Icc (0 : ℝ) (turnDuration β a)) :
    |turnH β a s| ≤ 2 * β * a^((-3 : ℝ)/2) := by
  have hd : 0 < turnDuration β a := turnDuration_pos hβ ha
  have hr : s / turnDuration β a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hs.1 hd.le
    · exact (div_le_iff₀ hd).2 (by simpa using hs.2)
  have hp := turnProfile_bounds.1 _ hr
  rw [turnH, abs_mul, abs_mul, abs_of_pos hβ,
    abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  convert (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ β * a^((-3 : ℝ)/2) by positivity)) using 1 <;> ring

lemma turnIntegrand_upper_bound_crude {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hs : s ∈ Icc (0 : ℝ) (turnDuration β a))
    (hsmall : β * a^((-5 : ℝ)/2) ≤ 1) :
    turnIntegrand β a s ≤ 30000 * β^2 * a^(-1 : ℝ) := by
  have hy := turnY_abs_le_crude hβ ha hs hsmall
  have hh := turnH_abs_le_crude hβ ha hs
  have hpow : a * a^((-3 : ℝ)/2) = a^((-1 : ℝ)/2) := by
    calc
      a * a^((-3 : ℝ)/2) = a^1 * a^((-3 : ℝ)/2) := by simp
      _ = a^((1 : ℝ) + (-3 : ℝ)/2) :=
        (Real.rpow_add ha (1 : ℝ) ((-3 : ℝ)/2)).symm
      _ = a^((-1 : ℝ)/2) := by norm_num
  have hqp : |qPlus (turnState β a s)| ≤ 59 * β * a^((-1 : ℝ)/2) := by
    simp [qPlus, turnState]
    calc
      |2 * a * turnH β a s + turnY β a s| ≤
          |2 * a * turnH β a s| + |turnY β a s| := abs_add_le _ _
      _ ≤ 2 * a * (2 * β * a^((-3 : ℝ)/2)) +
          55 * β * a^((-1 : ℝ)/2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
          abs_of_nonneg ha.le]
        gcongr
      _ = 59 * β * a^((-1 : ℝ)/2) := by
        calc
          2 * a * (2 * β * a^((-3 : ℝ)/2)) +
              55 * β * a^((-1 : ℝ)/2) =
              4 * β * (a * a^((-3 : ℝ)/2)) +
                55 * β * a^((-1 : ℝ)/2) := by ring
          _ = 59 * β * a^((-1 : ℝ)/2) := by rw [hpow]; ring
  have hqm : |qMinus (turnState β a s)| ≤ 224 * β * a^((-1 : ℝ)/2) := by
    simp [qMinus, turnState]
    calc
      |2 * a * turnH β a s + 4 * turnY β a s| ≤
          |2 * a * turnH β a s| + |4 * turnY β a s| := abs_add_le _ _
      _ ≤ 2 * a * (2 * β * a^((-3 : ℝ)/2)) +
          4 * (55 * β * a^((-1 : ℝ)/2)) := by
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
          abs_of_nonneg ha.le, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ))]
        gcongr
      _ = 224 * β * a^((-1 : ℝ)/2) := by
        calc
          2 * a * (2 * β * a^((-3 : ℝ)/2)) +
              4 * (55 * β * a^((-1 : ℝ)/2)) =
              4 * β * (a * a^((-3 : ℝ)/2)) +
                220 * β * a^((-1 : ℝ)/2) := by ring
          _ = 224 * β * a^((-1 : ℝ)/2) := by rw [hpow]; ring
  have hqp' : |qPlus (turnState β a s)| ≤
      |59 * β * a^((-1 : ℝ)/2)| := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ 59 * β * a^((-1 : ℝ)/2))] using hqp
  have hqm' : |qMinus (turnState β a s)| ≤
      |224 * β * a^((-1 : ℝ)/2)| := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ 224 * β * a^((-1 : ℝ)/2))] using hqm
  have hqpsq : qPlus (turnState β a s)^2 ≤
      (59 * β * a^((-1 : ℝ)/2))^2 := by
    exact (sq_le_sq.mpr hqp')
  have hqmsq : qMinus (turnState β a s)^2 ≤
      (224 * β * a^((-1 : ℝ)/2))^2 := by
    exact (sq_le_sq.mpr hqm')
  have hpow2 : a^((-1 : ℝ)/2) * a^((-1 : ℝ)/2) = a^(-1 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  change qPlus (turnState β a s)^2 / 2 + qMinus (turnState β a s)^2 / 2 -
      (x (turnState β a s))^2 * (y (turnState β a s))^2 ≤
      30000 * β^2 * a^(-1 : ℝ)
  have hconst :
      ((59 * β * a^((-1 : ℝ)/2))^2 +
        (224 * β * a^((-1 : ℝ)/2))^2) / 2 ≤
        30000 * β^2 * a^(-1 : ℝ) := by
    rw [show (59 * β * a^((-1 : ℝ)/2))^2 =
      59^2 * β^2 * (a^((-1 : ℝ)/2) * a^((-1 : ℝ)/2)) by ring,
      show (224 * β * a^((-1 : ℝ)/2))^2 =
      224^2 * β^2 * (a^((-1 : ℝ)/2) * a^((-1 : ℝ)/2)) by ring,
      hpow2]
    nlinarith
  nlinarith [hqpsq, hqmsq, hconst, sq_nonneg (y (turnState β a s))]

lemma turnZ_upper_bound_crude {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hsmall : β * a^((-5 : ℝ)/2) ≤ 1) :
    turnZ β a (turnDuration β a) ≤ 270000 * β^3 * a^((-5 : ℝ)/2) := by
  have hd : 0 < turnDuration β a := turnDuration_pos hβ ha
  have hint : IntervalIntegrable (turnIntegrand β a) volume 0 (turnDuration β a) :=
    turnIntegrand_intervalIntegrable
  have hc : IntervalIntegrable (fun _ : ℝ => 30000 * β^2 * a^(-1 : ℝ)) volume
      0 (turnDuration β a) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hd.le hint hc (by
    intro s hs
    exact turnIntegrand_upper_bound_crude hβ ha hs hsmall)
  rw [turnZ]
  calc
    ∫ r in (0 : ℝ)..turnDuration β a, turnIntegrand β a r ≤
        ∫ r in (0 : ℝ)..turnDuration β a, (30000 * β^2 * a^(-1 : ℝ)) := hmono
    _ = turnDuration β a * (30000 * β^2 * a^(-1 : ℝ)) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    _ = 270000 * β^3 * a^((-5 : ℝ)/2) := by
      rw [turnDuration]
      have hpow : a^((-3 : ℝ)/2) * a^(-1 : ℝ) = a^((-5 : ℝ)/2) := by
        rw [← Real.rpow_add ha]
        norm_num
      calc
        9 * β * a^((-3 : ℝ)/2) * (30000 * β^2 * a^(-1 : ℝ)) =
            270000 * β^3 * (a^((-3 : ℝ)/2) * a^(-1 : ℝ)) := by ring
        _ = 270000 * β^3 * a^((-5 : ℝ)/2) := by rw [hpow]

lemma negativeLoop_endpoint_negative_of_explicit_turn_bound {β b L a : ℝ}
    (hb : 0 < b) (hL0 : 0 < L) (ha : b ≤ a) (hβ : 0 < β)
    (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hsmall : β * a^((-5 : ℝ)/2) ≤ 1)
    (hturnscale : 270000 * β^3 * a^((-5 : ℝ)/2) ≤ β^2 * a^2 / 28)
    (hscale : 252 ≤ L * a^2) :
    z ((negativeLoopTrajectory hb hL0.ne' ha hβ hlog houter hreturn).endpoint) < 0 := by
  apply negativeLoop_endpoint_negative_of_bounds hb hL0 ha hβ hlog houter hreturn
  · exact le_trans (turnZ_upper_bound_crude hβ (lt_of_lt_of_le hb ha) hsmall) hturnscale
  · exact hscale

end
end FourDimensionalSTLC
