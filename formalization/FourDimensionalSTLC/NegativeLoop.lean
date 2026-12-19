import FourDimensionalSTLC.NegativeReturn

namespace FourDimensionalSTLC
open MeasureTheory Set Filter
noncomputable section

lemma lipschitzOnWith_mono_coeff {f : ℝ → ℝ} {s : Set ℝ}
    {K K' : NNReal} (hKK : (K : ℝ) ≤ K')
    (hf : LipschitzOnWith K f s) : LipschitzOnWith K' f s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact le_trans (hf.dist_le_mul x hx y hy)
    (mul_le_mul_of_nonneg_right hKK dist_nonneg)

lemma shift_lipschitzOnWith {f : ℝ → ℝ} {K : NNReal} {c d : ℝ}
    (hf : LipschitzOnWith K f (Icc 0 d)) :
    LipschitzOnWith K (fun t => f (t-c)) (Icc c (c+d)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : x-c ∈ Icc (0 : ℝ) d := by
    constructor <;> linarith [hx.1, hx.2]
  have hy' : y-c ∈ Icc (0 : ℝ) d := by
    constructor <;> linarith [hy.1, hy.2]
  have h := hf.dist_le_mul (x-c) hx' (y-c) hy'
  simpa [Real.dist_eq] using h

lemma shift_add_lipschitzOnWith {f : ℝ → ℝ} {K : NNReal} {c d z₀ : ℝ}
    (hf : LipschitzOnWith K f (Icc 0 d)) :
    LipschitzOnWith K (fun t => z₀ + f (t-c)) (Icc c (c+d)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : x-c ∈ Icc (0 : ℝ) d := by
    constructor <;> linarith [hx.1, hx.2]
  have hy' : y-c ∈ Icc (0 : ℝ) d := by
    constructor <;> linarith [hy.1, hy.2]
  have h := hf.dist_le_mul (x-c) hx' (y-c) hy'
  simpa [Real.dist_eq] using h

lemma constant_lipschitzOnWith {c a b : ℝ} :
    LipschitzOnWith (0 : NNReal) (fun _ : ℝ => c) (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp

lemma id_lipschitzOnWith {a b : ℝ} :
    LipschitzOnWith (1 : NNReal) (fun t : ℝ => t) (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp [Real.dist_eq, abs_sub_comm]

def turnShiftPath (β a z₀ s : ℝ) : State :=
  ![a, turnY β a s, turnH β a s, z₀ + turnZ β a s]

def returnShiftPath (β a z₀ s : ℝ) : State :=
  ![returnX a s, returnY β a s, returnH β a s, z₀ + returnZ β a s]

def negativeLoopDuration (β a : ℝ) : ℝ := 2 * a + turnDuration β a

def negativeLoopPath (β b L a : ℝ) (t : ℝ) : State :=
  if t ≤ a then
    negativeOuterPath β b L t
  else if t ≤ a + turnDuration β a then
    turnShiftPath β a (negativeOuterZ β b L a) (t-a)
  else
    returnShiftPath β a
      (negativeOuterZ β b L a + turnZ β a (turnDuration β a))
      (t - (a + turnDuration β a))

def negativeLoopU (a β : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then 1 else if t ≤ a + turnDuration β a then 0 else -1

def negativeLoopV (β b L a : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then negativeOuterV β b L t
  else if t ≤ a + turnDuration β a then turnV β a (t-a)
  else 2 * β * a^((-5 : ℝ)/2)


lemma negativeLoopPath_ac {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L) :
    ∀ i : Fin 4,
      AbsolutelyContinuousOnInterval
        (fun t => negativeLoopPath β b L a t i) 0 (negativeLoopDuration β a) := by
  have ha0 : 0 < a := lt_of_lt_of_le hb ha
  have hd : 0 < turnDuration β a := turnDuration_pos hβ ha0
  have hfirst : 0 ≤ a := ha0.le
  have hsecond : a ≤ a + turnDuration β a := le_add_of_nonneg_right hd.le
  have htotal : a + turnDuration β a ≤ negativeLoopDuration β a := by
    simp [negativeLoopDuration]
    linarith
  intro i
  fin_cases i
  · have ho : LipschitzOnWith (1 : NNReal)
        (fun t : ℝ => negativeOuterPath β b L t 0) (Icc 0 a) := by
      simpa [negativeOuterPath] using (id_lipschitzOnWith (a := 0) (b := a))
    have ht : LipschitzOnWith (0 : NNReal)
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0)
        (Icc a (a + turnDuration β a)) := by
      simpa [turnShiftPath] using
        (constant_lipschitzOnWith (c := a) (a := a) (b := a + turnDuration β a))
    have hr : LipschitzOnWith (1 : NNReal)
        (fun t : ℝ => returnShiftPath β a
          (negativeOuterZ β b L a + turnZ β a (turnDuration β a)) (t - (a + turnDuration β a)) 0)
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have h := shift_lipschitzOnWith (c := a + turnDuration β a)
        (d := a) (returnX_lipschitzOnWith (a := a))
      convert h using 1 <;>
        simp [returnShiftPath, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
          negativeLoopDuration] <;> ring
    let k : NNReal := 1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by simp [k]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by simp [k]
    have ho' := lipschitzOnWith_mono_coeff (K := (1 : NNReal)) (K' := k)
      hk1 ho
    have ht' := lipschitzOnWith_mono_coeff (K := (0 : NNReal)) (K' := k)
      hk0 ht
    have hr' := lipschitzOnWith_mono_coeff (K := (1 : NNReal)) (K' := k)
      hk1 hr
    have hm1 : (fun t : ℝ => negativeOuterPath β b L t 0) a =
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0) a := by
      simp [negativeOuterPath, turnShiftPath]
    have hm2 : (if a + turnDuration β a ≤ a then
          negativeOuterPath β b L (a + turnDuration β a) 0
        else turnShiftPath β a (negativeOuterZ β b L a)
          (a + turnDuration β a - a) 0) =
        returnShiftPath β a
          (negativeOuterZ β b L a + turnZ β a (turnDuration β a))
          (a + turnDuration β a - (a + turnDuration β a)) 0 := by
      have hna : ¬ (a + turnDuration β a ≤ a) := by linarith
      simp [hna, turnShiftPath, returnShiftPath, returnX]
    have hA := piecewise_lipschitzOnWith
      (a := 0) (c := a) (b := a + turnDuration β a)
      hfirst hsecond ho' ht' hm1
    have hB := piecewise_absolutelyContinuousOnInterval
      (a := 0) (c := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by linarith : 0 ≤ a + turnDuration β a) htotal hA hr' hm2
    have hfun : (fun t => negativeLoopPath β b L a t 0) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then negativeOuterPath β b L t 0
          else turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0
        else returnShiftPath β a
          (negativeOuterZ β b L a + turnZ β a (turnDuration β a))
          (t - (a + turnDuration β a)) 0) := by
      funext t
      by_cases h1 : t ≤ a
      · have h2 : t ≤ a + turnDuration β a := by linarith [hd.le]
        simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath, returnX] <;> ring
      · by_cases h2 : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath, returnX] <;> ring
    have hgoal : AbsolutelyContinuousOnInterval
        (fun t => negativeLoopPath β b L a t (0 : Fin 4)) 0
          (negativeLoopDuration β a) := by
      rw [hfun]
      exact hB
    simpa using hgoal
  · rcases cutoffY_lipschitzOnWith (β := β) hb hL ha with ⟨Ko, ho⟩
    rcases turnY_lipschitzOnWith (β := β) hβ ha0 with ⟨Kt, ht0⟩
    rcases returnY_lipschitzOnWith (β := β) ha0 with ⟨Kr, hr0⟩
    have ht := shift_lipschitzOnWith (c := a) (d := turnDuration β a) ht0
    have hr := shift_lipschitzOnWith (c := a + turnDuration β a) (d := a) hr0
    let k : NNReal := max Ko (max Kt Kr)
    have ho' := lipschitzOnWith_mono_coeff (K := Ko) (K' := k)
      (le_max_left _ _) (by simpa [negativeOuterPath] using ho)
    have ht' := lipschitzOnWith_mono_coeff (K := Kt) (K' := k)
      (le_trans (le_max_left _ _) (le_max_right _ _)) (by simpa [turnShiftPath] using ht)
    have hr' := lipschitzOnWith_mono_coeff (K := Kr) (K' := k)
      (le_trans (le_max_right _ _) (le_max_right _ _)) (by simpa [returnShiftPath] using hr)
    have hr'' : LipschitzOnWith k
        (fun t => returnY β a (t - (a + turnDuration β a)))
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have hdur : negativeLoopDuration β a = a + turnDuration β a + a := by
        simp [negativeLoopDuration]
        ring
      simpa [hdur] using hr'
    have hy := turnY_endpoint_values hβ ha0
    have hm1 : (fun t : ℝ => negativeOuterPath β b L t 1) a =
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 1) a := by
      simp [negativeOuterPath, turnShiftPath]
      change negativeOuterY β b L a = turnY β a 0
      rw [show negativeOuterY β b L a = cutoffY β b L a by rfl]
      rw [cutoffY_outer_value hb ha hL hlog]
      exact hy.1.symm
    have hm2 : (if a + turnDuration β a ≤ a then cutoffY β b L (a + turnDuration β a)
        else turnY β a (a + turnDuration β a - a)) =
        returnY β a (a + turnDuration β a - (a + turnDuration β a)) := by
      have hy := turnY_endpoint_values hβ ha0
      have ry := return_endpoint_values (β := β) (a := a) ha0
      have hna : ¬ (a + turnDuration β a ≤ a) := by linarith
      simp [hna]
      rw [ry.2.1]
      exact hy.2
    have hA := piecewise_lipschitzOnWith
      (a := 0) (c := a) (b := a + turnDuration β a)
      hfirst hsecond ho' ht' hm1
    have hB := piecewise_absolutelyContinuousOnInterval
      (a := 0) (c := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by linarith : 0 ≤ a + turnDuration β a) htotal hA hr'' hm2
    have hfun : (fun t => negativeLoopPath β b L a t 1) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then cutoffY β b L t
          else turnY β a (t-a)
        else returnY β a (t - (a + turnDuration β a))) := by
      funext t
      by_cases h1 : t ≤ a
      · have h2 : t ≤ a + turnDuration β a := by linarith [hd.le]
        simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath,
          negativeOuterPath, negativeOuterY, negativeOuterH, returnX] <;> ring
      · by_cases h2 : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath,
            negativeOuterPath, negativeOuterY, negativeOuterH, returnX] <;> ring
    have hgoal : AbsolutelyContinuousOnInterval
        (fun t => negativeLoopPath β b L a t (1 : Fin 4)) 0
          (negativeLoopDuration β a) := by
      rw [hfun]
      exact hB
    simpa using hgoal
  · rcases cutoffH_lipschitzOnWith (β := β) hb hL ha with ⟨Ko, ho⟩
    rcases turnH_lipschitzOnWith (β := β) hβ ha0 with ⟨Kt, ht0⟩
    rcases returnH_lipschitzOnWith (β := β) ha0 with ⟨Kr, hr0⟩
    have ht := shift_lipschitzOnWith (c := a) (d := turnDuration β a) ht0
    have hr := shift_lipschitzOnWith (c := a + turnDuration β a) (d := a) hr0
    let k : NNReal := max Ko (max Kt Kr)
    have ho' := lipschitzOnWith_mono_coeff (K := Ko) (K' := k)
      (le_max_left _ _) (by simpa [negativeOuterPath] using ho)
    have ht' := lipschitzOnWith_mono_coeff (K := Kt) (K' := k)
      (le_trans (le_max_left _ _) (le_max_right _ _)) (by simpa [turnShiftPath] using ht)
    have hr' := lipschitzOnWith_mono_coeff (K := Kr) (K' := k)
      (le_trans (le_max_right _ _) (le_max_right _ _)) (by simpa [returnShiftPath] using hr)
    have hr'' : LipschitzOnWith k
        (fun t => returnH β a (t - (a + turnDuration β a)))
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have hdur : negativeLoopDuration β a = a + turnDuration β a + a := by
        simp [negativeLoopDuration]
        ring
      simpa [hdur] using hr'
    have hm1 : (fun t : ℝ => negativeOuterPath β b L t 2) a =
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 2) a := by
      simp [negativeOuterPath, turnShiftPath]
      have hoh := cutoffH_outer_value (β := β) (b := b) (L := L) (a := a)
        hb ha hL hlog
      change negativeOuterH β b L a = turnH β a 0
      rw [show negativeOuterH β b L a = cutoffH β b L a by rfl, hoh]
      have hh := turnH_endpoint_values hβ ha0
      convert hh.1.symm using 1 <;> ring
    have hm2 : (if a + turnDuration β a ≤ a then cutoffH β b L (a + turnDuration β a)
        else turnH β a (a + turnDuration β a - a)) =
        returnH β a (a + turnDuration β a - (a + turnDuration β a)) := by
      have hh := turnH_endpoint_values hβ ha0
      have rh := return_endpoint_values (β := β) (a := a) ha0
      have hna : ¬ (a + turnDuration β a ≤ a) := by linarith
      simp [hna]
      rw [rh.2.2.1]
      convert hh.2 using 1 <;> ring
    have hA := piecewise_lipschitzOnWith
      (a := 0) (c := a) (b := a + turnDuration β a)
      hfirst hsecond ho' ht' hm1
    have hB := piecewise_absolutelyContinuousOnInterval
      (a := 0) (c := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by linarith : 0 ≤ a + turnDuration β a) htotal hA hr'' hm2
    have hfun : (fun t => negativeLoopPath β b L a t 2) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then cutoffH β b L t
          else turnH β a (t-a)
        else returnH β a (t - (a + turnDuration β a))) := by
      funext t
      by_cases h1 : t ≤ a
      · have h2 : t ≤ a + turnDuration β a := by linarith [hd.le]
        simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath,
          negativeOuterPath, negativeOuterY, negativeOuterH, returnX] <;> ring
      · by_cases h2 : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath,
            negativeOuterPath, negativeOuterY, negativeOuterH, returnX] <;> ring
    have hgoal : AbsolutelyContinuousOnInterval
        (fun t => negativeLoopPath β b L a t (2 : Fin 4)) 0
          (negativeLoopDuration β a) := by
      rw [hfun]
      exact hB
    simpa using hgoal
  · rcases negativeOuterZ_lipschitzOnWith (β := β) hb hL ha with ⟨Ko, ho⟩
    rcases turnZ_lipschitzOnWith (β := β) hβ ha0 with ⟨Kt, ht0⟩
    rcases returnZ_lipschitzOnWith (β := β) ha0.le with ⟨Kr, hr0⟩
    have ht := shift_add_lipschitzOnWith (c := a) (d := turnDuration β a)
      (z₀ := negativeOuterZ β b L a) ht0
    have hr := shift_add_lipschitzOnWith
      (c := a + turnDuration β a) (d := a)
      (z₀ := negativeOuterZ β b L a + turnZ β a (turnDuration β a)) hr0
    let k : NNReal := max Ko (max Kt Kr)
    have ho' := lipschitzOnWith_mono_coeff (K := Ko) (K' := k)
      (le_max_left _ _) (by simpa [negativeOuterPath] using ho)
    have ht' := lipschitzOnWith_mono_coeff (K := Kt) (K' := k)
      (le_trans (le_max_left _ _) (le_max_right _ _)) (by simpa [turnShiftPath] using ht)
    have hr' := lipschitzOnWith_mono_coeff (K := Kr) (K' := k)
      (le_trans (le_max_right _ _) (le_max_right _ _)) (by simpa [returnShiftPath] using hr)
    have hr'' : LipschitzOnWith k
        (fun t => negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a (t - (a + turnDuration β a)))
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have hdur : negativeLoopDuration β a = a + turnDuration β a + a := by
        simp [negativeLoopDuration]
        ring
      simpa [hdur] using hr'
    have hm1 : (fun t : ℝ => negativeOuterPath β b L t 3) a =
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 3) a := by
      simp [negativeOuterPath, turnShiftPath, negativeOuterZ, turnZ]
    have hm2 : (if a + turnDuration β a ≤ a then negativeOuterZ β b L (a + turnDuration β a)
        else negativeOuterZ β b L a + turnZ β a (a + turnDuration β a - a)) =
        negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a (a + turnDuration β a - (a + turnDuration β a)) := by
      have hna : ¬ (a + turnDuration β a ≤ a) := by linarith
      simp [hna, turnZ, returnZ]
    have hA := piecewise_lipschitzOnWith
      (a := 0) (c := a) (b := a + turnDuration β a)
      hfirst hsecond ho' ht' hm1
    have hB := piecewise_absolutelyContinuousOnInterval
      (a := 0) (c := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by linarith : 0 ≤ a + turnDuration β a) htotal hA hr'' hm2
    have hfun : (fun t => negativeLoopPath β b L a t 3) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then negativeOuterZ β b L t
          else negativeOuterZ β b L a + turnZ β a (t-a)
        else negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a (t - (a + turnDuration β a))) := by
      funext t
      by_cases h1 : t ≤ a
      · have h2 : t ≤ a + turnDuration β a := by linarith [hd.le]
        simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath,
          negativeOuterPath, negativeOuterY, negativeOuterH, returnX] <;> ring
      · by_cases h2 : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, h1, h2, turnShiftPath, returnShiftPath,
            negativeOuterPath, negativeOuterY, negativeOuterH, returnX] <;> ring
    have hgoal : AbsolutelyContinuousOnInterval
        (fun t => negativeLoopPath β b L a t (3 : Fin 4)) 0
          (negativeLoopDuration β a) := by
      rw [hfun]
      exact hB
    simpa using hgoal

lemma returnPath_at_endpoint {β a : ℝ} :
    returnPath β a a = ![0, 0, 0, returnZ β a a] := by
  funext i
  fin_cases i
  · simp [returnPath, returnX]
  · simp [returnPath, returnY]
  · simp [returnPath, returnH]
  · rfl

lemma turnShiftPath_at_zero {β a z₀ : ℝ} :
    turnShiftPath β a z₀ 0 =
      ![a, β * a^((-1 : ℝ)/2), -β * a^((-3 : ℝ)/2) / 2, z₀] := by
  funext i
  fin_cases i
  · simp [turnShiftPath]
  · simp [turnShiftPath, turnY, turnPrimitive]
  · simp [turnShiftPath, turnH, turnProfile]
    ring
  · simp [turnShiftPath, turnZ]

lemma turnShiftPath_at_duration {β a z₀ : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    turnShiftPath β a z₀ (turnDuration β a) =
      ![a, β * a^((-1 : ℝ)/2), -2 * β * a^((-3 : ℝ)/2),
        z₀ + turnZ β a (turnDuration β a)] := by
  have hv := turnH_endpoint_values hβ ha
  have hy := turnY_endpoint_values hβ ha
  funext i
  fin_cases i
  · simp [turnShiftPath]
  · simpa [turnShiftPath] using hy.2
  · simp [turnShiftPath]
    convert hv.2 using 1 <;> ring
  · rfl

lemma negativeLoopPath_endpoint {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L) :
    negativeLoopPath β b L a (negativeLoopDuration β a) =
      ![0, 0, 0,
        negativeOuterZ β b L a + turnZ β a (turnDuration β a) + returnZ β a a] := by
  have hda : 0 < turnDuration β a := turnDuration_pos hβ (lt_of_lt_of_le hb ha)
  have ha0 : 0 < a := lt_of_lt_of_le hb ha
  have hnot : ¬ (2 * a + turnDuration β a ≤ a) := by linarith
  have h2 : ¬ (2 * a ≤ a) := by linarith
  have harg : 2 * a + turnDuration β a - a - turnDuration β a = a := by ring
  have harg2 : 2 * a - a = a := by ring
  simp [negativeLoopPath, negativeLoopDuration, hnot, h2, returnShiftPath,
    returnX, returnY, returnH, harg, harg2]

end
end FourDimensionalSTLC
