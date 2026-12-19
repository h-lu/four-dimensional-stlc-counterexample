import FourDimensionalSTLC.NegativeOuter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FourDimensionalSTLC
open MeasureTheory Set Filter
noncomputable section

lemma intervalPrimitive_lipschitzOnWith {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f)
    (hb : 0 ≤ b) :
    ∃ K : NNReal, LipschitzOnWith K (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 b) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 b)
  · intro x hx
    have hi : IntervalIntegrable f volume 0 x := hf.continuousOn.intervalIntegrable
    have hc : ContinuousAt f x := hf.continuousAt
    have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
    have hd := intervalIntegral.integral_hasDerivAt_right hi
      hm.stronglyMeasurableAtFilter hc
    exact hd.differentiableAt
  · intro x hx
    have hi : IntervalIntegrable f volume 0 x := hf.continuousOn.intervalIntegrable
    have hc : ContinuousAt f x := hf.continuousAt
    have hm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
    have hd := intervalIntegral.integral_hasDerivAt_right hi
      hm.stronglyMeasurableAtFilter hc
    rw [hd.deriv]
    change ‖f x‖ ≤ max C 0
    exact le_trans (hC x hx) (le_max_left _ _)
  · exact convex_Icc 0 b

lemma intervalPrimitive_lipschitzOnWith_of_bound {f : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b)
    (hint : ∀ x ∈ Icc (0 : ℝ) b, IntervalIntegrable f volume 0 x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) b, ‖f x‖ ≤ C) :
    LipschitzOnWith ⟨max C 0, le_max_right _ _⟩
      (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hix := hint x hx
  have hiy := hint y hy
  have hsub : ∀ t ∈ uIoc y x, ‖f t‖ ≤ max C 0 := by
    intro t ht
    have hty : t ∈ Icc (0 : ℝ) b := by
      rcases le_total y x with hyx | hxy
      · have ht' : y < t ∧ t ≤ x := by simpa [uIoc, hyx] using ht
        exact ⟨le_trans hy.1 (le_of_lt ht'.1), le_trans ht'.2 hx.2⟩
      · have ht' : x < t ∧ t ≤ y := by simpa [uIoc, hxy] using ht
        exact ⟨le_trans hx.1 (le_of_lt ht'.1), le_trans ht'.2 hy.2⟩
    exact le_trans (hbound t hty) (le_max_left _ _)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) hsub
  have hrel : (∫ s in (0 : ℝ)..x, f s) - ∫ s in (0 : ℝ)..y, f s = ∫ s in y..x, f s :=
    intervalIntegral.integral_interval_sub_left hix hiy
  rw [Real.dist_eq, Real.dist_eq, hrel]
  change |∫ s in y..x, f s| ≤ max C 0 * |x - y|
  simpa [Real.norm_eq_abs, mul_comm] using hn

def returnU (_r : ℝ) : ℝ := -1
def returnIntegrand (β a r : ℝ) : ℝ :=
  (2 * returnX a r * returnH β a r + 4 * returnY β a r)^2 -
    returnX a r^2 * returnY β a r^2
def returnZ (β a r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, returnIntegrand β a s
def returnPath (β a r : ℝ) : State :=
  ![returnX a r, returnY β a r, returnH β a r, returnZ β a r]

lemma returnIntegrand_continuous {β a : ℝ} :
    Continuous (returnIntegrand β a) := by
  unfold returnIntegrand returnX returnY returnH
  fun_prop

lemma returnIntegrand_intervalIntegrable {β a r : ℝ} :
    IntervalIntegrable (returnIntegrand β a) volume 0 r := by
  exact (returnIntegrand_continuous (β := β) (a := a)).continuousOn.intervalIntegrable

lemma negativeOuterZ_lipschitzOnWith {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    ∃ K : NNReal, LipschitzOnWith K (negativeOuterZ β b L) (Icc 0 a) := by
  have hcont : ContinuousOn (negativeOuterIntegrand β b L) (Icc 0 a) := by
    simpa [uIcc_of_le (le_trans hb.le ha)] using
      (negativeOuterIntegrand_continuousOn (β := β) (b := b) (L := L) (a := a)
        hb hL ha)
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
  have hint : ∀ x ∈ Icc (0 : ℝ) a,
      IntervalIntegrable (negativeOuterIntegrand β b L) volume 0 x := by
    intro x hx
    apply (hcont.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc (le_refl 0) hx.2
  have hbound : ∀ x ∈ Icc (0 : ℝ) a,
      ‖negativeOuterIntegrand β b L x‖ ≤ C := hC
  have hlip := intervalPrimitive_lipschitzOnWith_of_bound
    (f := negativeOuterIntegrand β b L) (b := a) (C := C)
      (le_trans hb.le ha) hint hbound
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  change LipschitzOnWith ⟨max C 0, le_max_right _ _⟩
    (fun t => ∫ s in (0 : ℝ)..t, negativeOuterIntegrand β b L s) (Icc 0 a)
  exact hlip

lemma cutoffY_lipschitzOnWith {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) :
    ∃ K : NNReal, LipschitzOnWith K (cutoffY β b L) (Icc 0 a) := by
  rcases pY_lipschitzOnWith (β := β) hb hL ha with ⟨K, hK⟩
  have hz : LipschitzOnWith K (fun _ : ℝ => (0 : ℝ)) (Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (mul_nonneg (show 0 ≤ (K : ℝ) from NNReal.coe_nonneg K)
      (dist_nonneg : 0 ≤ dist (x : ℝ) y))
  refine ⟨K, ?_⟩
  have hp := piecewise_lipschitzOnWith (a := 0) (c := b) (b := a)
    (le_of_lt hb) ha hz hK (pY_at_cutoff (β := β) (L := L) hb).symm
  change LipschitzOnWith K (fun x => if x ≤ b then 0 else pY β b L x) (Icc 0 a)
  exact hp

lemma cutoffH_lipschitzOnWith {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) :
    ∃ K : NNReal, LipschitzOnWith K (cutoffH β b L) (Icc 0 a) := by
  rcases pH_lipschitzOnWith (β := β) hb hL ha with ⟨K, hK⟩
  have hz : LipschitzOnWith K (fun _ : ℝ => (0 : ℝ)) (Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (mul_nonneg (show 0 ≤ (K : ℝ) from NNReal.coe_nonneg K)
      (dist_nonneg : 0 ≤ dist (x : ℝ) y))
  refine ⟨K, ?_⟩
  have hp := piecewise_lipschitzOnWith (a := 0) (c := b) (b := a)
    (le_of_lt hb) ha hz hK (pH_at_cutoff (β := β) (L := L) hb hL).symm
  change LipschitzOnWith K (fun x => if x ≤ b then 0 else pH β b L x) (Icc 0 a)
  exact hp

lemma returnPath_ac {β a r : ℝ} :
    ∀ i : Fin 4, AbsolutelyContinuousOnInterval (fun s => returnPath β a s i) 0 r := by
  intro i
  fin_cases i
  · simpa [returnPath, returnX] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun s : ℝ => a - s) (uIcc 0 r) by fun_prop))
  · simpa [returnPath, returnY] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun s : ℝ => β * a^((-5 : ℝ)/2) * (a-s)^2)
          (uIcc 0 r) by fun_prop))
  · simpa [returnPath, returnH] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun s : ℝ => -2 * β * a^((-5 : ℝ)/2) * (a-s))
          (uIcc 0 r) by fun_prop))
  · have hi := returnIntegrand_intervalIntegrable (β := β) (a := a) (r := r)
    exact hi.absolutelyContinuousOnInterval_intervalIntegral (by simp [uIcc])

lemma returnPath_equation_ae {β a : ℝ} (ha : 0 < a) (hr : 0 ≤ a) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 a →
      ∀ i : Fin 4, HasDerivAt (fun s => returnPath β a s i)
        ((rhs 0 (returnPath β a t) (returnU t)
          (2 * β * a^((-5 : ℝ)/2))) i) t := by
  have hneA : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
  filter_upwards [hneA] with t hta
  intro ht i
  fin_cases i
  · change HasDerivAt (fun s => returnX a s)
      (rhs 0 (returnPath β a t) (returnU t) (2 * β * a^((-5 : ℝ)/2)) 0) t
    rw [rhs_x]
    change HasDerivAt (fun s : ℝ => a - s) (-1) t
    convert (hasDerivAt_const t a).sub (hasDerivAt_id t) using 1
    · funext s
      simp [returnX, returnU, Function.id_def]
    · simp [returnX, returnU, Function.id_def]
  · change HasDerivAt (fun s => returnY β a s)
      (rhs 0 (returnPath β a t) (returnU t) (2 * β * a^((-5 : ℝ)/2)) 1) t
    rw [rhs_y]
    change HasDerivAt (returnY β a) (returnH β a t) t
    exact returnY_deriv (β := β) (a := a) (r := t) ha
  · change HasDerivAt (fun s => returnH β a s)
      (rhs 0 (returnPath β a t) (returnU t) (2 * β * a^((-5 : ℝ)/2)) 2) t
    rw [rhs_h]
    change HasDerivAt (returnH β a) (returnV β a t) t
    exact returnH_deriv (β := β) (a := a) (r := t) ha
  · change HasDerivAt (fun s => returnZ β a s)
      (rhs 0 (returnPath β a t) (returnU t) (2 * β * a^((-5 : ℝ)/2)) 3) t
    have hi := returnIntegrand_intervalIntegrable (β := β) (a := a) (r := t)
    have hc : ContinuousAt (returnIntegrand β a) t :=
      (returnIntegrand_continuous (β := β) (a := a)).continuousAt
    have hmeas : AEStronglyMeasurable (returnIntegrand β a) volume :=
      (returnIntegrand_continuous (β := β) (a := a)).aestronglyMeasurable
    have hd := intervalIntegral.integral_hasDerivAt_right hi
      hmeas.stronglyMeasurableAtFilter hc
    have hz : returnIntegrand β a t =
        rhs 0 (returnPath β a t) (returnU t) (2 * β * a^((-5 : ℝ)/2)) 3 := by
      simp [returnIntegrand, returnPath, returnU, rhs_apply, squareCost,
        qPlus, qMinus, x, y, h, returnX, returnY, returnH]
    rw [← hz]
    simpa [returnZ] using hd

lemma returnPath_values {β a : ℝ} (ha : 0 < a) :
    returnPath β a 0 =
      ![a, β * a^((-1 : ℝ)/2), -2 * β * a^((-3 : ℝ)/2), 0] := by
  have hv := return_endpoint_values (β := β) (a := a) ha
  funext i
  fin_cases i
  · simp [returnPath, returnX]
  · simpa [returnPath, returnY] using hv.2.1
  · simpa [returnPath, returnH] using hv.2.2.1
  · simp [returnPath, returnZ]

lemma returnX_lipschitzOnWith {a : ℝ} :
    LipschitzOnWith (1 : NNReal) (returnX a) (Icc 0 a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa [returnX] using (dist_sub_left a x y).le

lemma returnY_lipschitzOnWith {β a : ℝ} (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (returnY β a) (Icc 0 a) := by
  have hc : ContinuousOn (returnH β a) (Icc 0 a) := by
    unfold returnH
    fun_prop
  rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 a)
  · intro r hr
    exact (returnY_deriv (β := β) (a := a) (r := r) ha).differentiableAt
  · intro r hr
    rw [(returnY_deriv (β := β) (a := a) (r := r) ha).deriv]
    change ‖returnH β a r‖ ≤ max C 0
    exact le_trans (hC r hr) (le_max_left _ _)
  · exact convex_Icc 0 a

lemma returnH_lipschitzOnWith {β a : ℝ} (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (returnH β a) (Icc 0 a) := by
  have hc : ContinuousOn (returnV β a) (Icc 0 a) := by
    unfold returnV
    fun_prop
  rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 a)
  · intro r hr
    exact (returnH_deriv (β := β) (a := a) (r := r) ha).differentiableAt
  · intro r hr
    rw [(returnH_deriv (β := β) (a := a) (r := r) ha).deriv]
    change ‖returnV β a r‖ ≤ max C 0
    exact le_trans (hC r hr) (le_max_left _ _)
  · exact convex_Icc 0 a

lemma returnZ_lipschitzOnWith {β a : ℝ} (ha : 0 ≤ a) :
    ∃ K : NNReal, LipschitzOnWith K (returnZ β a) (Icc 0 a) := by
  exact intervalPrimitive_lipschitzOnWith
    (returnIntegrand_continuous (β := β) (a := a)) ha

lemma returnZ_endpoint {β a : ℝ} (ha : 0 < a) :
    returnZ β a a = -β^2 * a^2 / 7 := by
  have hi := returnIntegrand_intervalIntegrable (β := β) (a := a) (r := a)
  have hder : ∀ s ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun r : ℝ => β^2 * a^(-5 : ℝ) * (a-r)^7 / 7)
        (returnIntegrand β a s) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) a := by
      simpa [uIcc_of_le ha.le] using hs
    have hpoly : HasDerivAt (fun r : ℝ => (a-r)^7)
        (-7 * (a-s)^6) s := by
      have hpow := ((hasDerivAt_const s a).sub (hasDerivAt_id s)).pow 7
      convert hpow using 1
      · funext r
        simp [Function.id_def]
      · simp [Function.id_def]
    have hc := hpoly.const_mul (β^2 * a^(-5 : ℝ) / 7)
    convert hc using 1
    · funext r
      simp [Function.id_def]
      ring
    · rw [show returnIntegrand β a s =
        -β^2 * a^(-5 : ℝ) * (a-s)^6 by
          simpa [returnIntegrand] using
            (return_negative_integrand (β := β) (a := a) (r := s) ha hs'.1 hs'.2)]
      ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  rw [show returnZ β a a = ∫ s in (0 : ℝ)..a, returnIntegrand β a s by rfl]
  rw [he]
  simp [ha.ne']
  field_simp [ha.ne']

def turnState (β a s : ℝ) : State :=
  ![a, turnY β a s, turnH β a s, 0]
def turnIntegrand (β a s : ℝ) : ℝ :=
  (qPlus (turnState β a s))^2 / 2 +
    (qMinus (turnState β a s))^2 / 2 -
      (x (turnState β a s))^2 * (y (turnState β a s))^2
def turnZ (β a s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, turnIntegrand β a r

lemma turnIntegrand_continuous {β a : ℝ} :
    Continuous (turnIntegrand β a) := by
  unfold turnIntegrand turnState turnY turnH turnPrimitive turnProfile
    qPlus qMinus x y h
  fun_prop

lemma turnIntegrand_intervalIntegrable {β a s : ℝ} :
    IntervalIntegrable (turnIntegrand β a) volume 0 s := by
  exact (turnIntegrand_continuous (β := β) (a := a)).continuousOn.intervalIntegrable

lemma turnZ_lipschitzOnWith {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (turnZ β a) (Icc 0 (turnDuration β a)) := by
  exact intervalPrimitive_lipschitzOnWith
    (turnIntegrand_continuous (β := β) (a := a)) (turnDuration_pos hβ ha).le

def turnPath (β a s : ℝ) : State :=
  ![a, turnY β a s, turnH β a s, turnZ β a s]

lemma turnY_deriv_all {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    HasDerivAt (fun r => turnY β a r) (turnH β a s) s := by
  have hd := turnDuration_pos hβ ha
  have hne : turnDuration β a ≠ 0 := ne_of_gt hd
  have harg : HasDerivAt (fun r : ℝ => r / turnDuration β a)
      (1 / turnDuration β a) s := (hasDerivAt_id s).div_const _
  have hp := (turnPrimitive_deriv (s / turnDuration β a)).comp s harg
  have hmul := hp.const_mul (β * a^((-3 : ℝ)/2) * turnDuration β a)
  have htot := hmul.add (hasDerivAt_const s (β * a^((-1 : ℝ)/2)))
  convert htot using 1
  · funext r
    simp [turnY, Function.comp_def]
    ring
  · simp [turnH]
    field_simp [hne]

lemma turnH_deriv_all {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    HasDerivAt (fun r => turnH β a r) (turnV β a s) s := by
  have hd := turnDuration_pos hβ ha
  have hne : turnDuration β a ≠ 0 := ne_of_gt hd
  have harg : HasDerivAt (fun r : ℝ => r / turnDuration β a)
      (1 / turnDuration β a) s := (hasDerivAt_id s).div_const _
  have hp := (turnProfile_deriv (s / turnDuration β a)).comp s harg
  have hmul := hp.const_mul (β * a^((-3 : ℝ)/2))
  convert hmul using 1
  · funext r
    simp [turnH, Function.comp_def]
  · simp [turnV, turnDuration]
    field_simp [hne]

lemma turnY_lipschitzOnWith {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (turnY β a) (Icc 0 (turnDuration β a)) := by
  have hd := turnDuration_pos hβ ha
  have hc : ContinuousOn (turnH β a) (Icc 0 (turnDuration β a)) := by
    unfold turnH turnProfile
    fun_prop
  rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 (turnDuration β a))
  · intro s hs
    exact (turnY_deriv_all hβ ha).differentiableAt
  · intro s hs
    rw [(turnY_deriv_all hβ ha).deriv]
    change ‖turnH β a s‖ ≤ max C 0
    exact le_trans (hC s hs) (le_max_left _ _)
  · exact convex_Icc 0 (turnDuration β a)

lemma turnH_lipschitzOnWith {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ K : NNReal, LipschitzOnWith K (turnH β a) (Icc 0 (turnDuration β a)) := by
  have hd := turnDuration_pos hβ ha
  have hc : ContinuousOn (turnV β a) (Icc 0 (turnDuration β a)) := by
    unfold turnV turnProfileDeriv
    fun_prop
  rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 (turnDuration β a))
  · intro s hs
    exact (turnH_deriv_all hβ ha).differentiableAt
  · intro s hs
    rw [(turnH_deriv_all hβ ha).deriv]
    change ‖turnV β a s‖ ≤ max C 0
    exact le_trans (hC s hs) (le_max_left _ _)
  · exact convex_Icc 0 (turnDuration β a)

lemma turnPath_ac {β a d : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hd : d = turnDuration β a) :
    ∀ i : Fin 4, AbsolutelyContinuousOnInterval (fun s => turnPath β a s i) 0 d := by
  intro i
  fin_cases i
  · simpa [turnPath] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun _ : ℝ => a) (uIcc 0 d) by fun_prop))
  · have hp : ContDiffOn ℝ 1 (fun s => turnY β a s) (uIcc 0 d) := by
      unfold turnY turnPrimitive
      fun_prop
    exact hp.absolutelyContinuousOnInterval
  · have hp : ContDiffOn ℝ 1 (fun s => turnH β a s) (uIcc 0 d) := by
      unfold turnH turnProfile
      fun_prop
    exact hp.absolutelyContinuousOnInterval
  · have hi := turnIntegrand_intervalIntegrable (β := β) (a := a) (s := d)
    exact hi.absolutelyContinuousOnInterval_intervalIntegral (by simp [uIcc])

lemma turnPath_equation_ae {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 (turnDuration β a) →
      ∀ i : Fin 4, HasDerivAt (fun s => turnPath β a s i)
        ((rhs 0 (turnPath β a t) 0 (turnV β a t)) i) t := by
  let d := turnDuration β a
  have hd : 0 < d := turnDuration_pos hβ ha
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hned : ∀ᵐ t : ℝ ∂volume, t ≠ d := by simp [ae_iff, measure_singleton]
  filter_upwards [hne0, hned] with t ht0 htd
  intro ht i
  have htpos : 0 < t := ht.1
  have htd' : t < d := lt_of_le_of_ne ht.2 htd
  fin_cases i
  · change HasDerivAt (fun _ : ℝ => a)
      ((rhs 0 (turnPath β a t) 0 (turnV β a t)) 0) t
    rw [rhs_x]
    simpa using (hasDerivAt_const t a)
  · change HasDerivAt (fun s => turnY β a s)
      ((rhs 0 (turnPath β a t) 0 (turnV β a t)) 1) t
    rw [rhs_y]
    change HasDerivAt (fun s => turnY β a s) (turnH β a t) t
    exact turnY_deriv hβ ha htpos htd'
  · change HasDerivAt (fun s => turnH β a s)
      ((rhs 0 (turnPath β a t) 0 (turnV β a t)) 2) t
    rw [rhs_h]
    change HasDerivAt (fun s => turnH β a s) (turnV β a t) t
    exact turnH_deriv hβ ha htpos htd'
  · change HasDerivAt (fun s => turnZ β a s)
      ((rhs 0 (turnPath β a t) 0 (turnV β a t)) 3) t
    have hi := turnIntegrand_intervalIntegrable (β := β) (a := a) (s := t)
    have hc : ContinuousAt (turnIntegrand β a) t :=
      (turnIntegrand_continuous (β := β) (a := a)).continuousAt
    have hmeas : AEStronglyMeasurable (turnIntegrand β a) volume :=
      (turnIntegrand_continuous (β := β) (a := a)).aestronglyMeasurable
    have hd' := intervalIntegral.integral_hasDerivAt_right hi
      hmeas.stronglyMeasurableAtFilter hc
    have hz : turnIntegrand β a t =
        (rhs 0 (turnPath β a t) 0 (turnV β a t)) 3 := by
      simp [turnIntegrand, turnState, turnPath, rhs_apply, squareCost,
        qPlus, qMinus, x, y, h]
      ring
    rw [← hz]
    simpa [turnZ] using hd'

lemma turnPath_endpoint_values {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    turnPath β a 0 =
        ![a, β * a^((-1 : ℝ)/2), -β * a^((-3 : ℝ)/2) / 2, 0] ∧
    turnPath β a (turnDuration β a) =
        ![a, β * a^((-1 : ℝ)/2), -2 * β * a^((-3 : ℝ)/2),
          turnZ β a (turnDuration β a)] := by
  have hy := turnY_endpoint_values hβ ha
  have hh := turnH_endpoint_values hβ ha
  constructor
  · funext i
    fin_cases i
    · simp [turnPath]
    · simpa [turnPath] using hy.1
    · simp [turnPath]
      convert hh.1 using 1 <;> ring
    · simp [turnPath, turnZ]
  · funext i
    fin_cases i
    · simp [turnPath]
    · simpa [turnPath] using hy.2
    · simp [turnPath]
      convert hh.2 using 1 <;> ring
    · rfl

end
end FourDimensionalSTLC
